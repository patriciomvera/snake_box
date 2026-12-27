import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s35924 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162383) (lf 6789203541226405904404) (lf 57349)) (node (lf 1053944579064422562) (lf 95668451377198) (lf 9003074058645175894072) (lf 1053944579064422562)) (node (lf 8657510449) (lf 86869740716062) (lf 8657510449) (lf 8657510449)) (node (lf 16443547813) (lf 1008919572671742028) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911367) (lf 3178821) (lf 7010564478907416199204) (lf 96217938911367)) (node (lf 8781505959783715618958) (lf 109964250021960) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12249124497688531386436) (lf 95661001654316) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 69826572574767) (lf 1062972118612672548) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3959644179) (lf 3457393) (lf 8707691956389057855526) (lf 3959644179)) (node (lf 93694038668630720082395158) (lf 83566373732376) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 974937) (lf 954858784151732270) (lf 974937) (lf 974937)) (node (lf 132507057660081) (lf 6936615357632695353352) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 127005338427527) (lf 900809546275553310) (lf 9002839867066505691184) (lf 127005338427527)) (node (lf 9224218816401005428890) (lf 6715371534432717832222) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389402717) (lf 131949717749812) (lf 8389402717) (lf 8389402717)) (node (lf 2056315) (lf 9003074032256896827400) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483200005) (lf 3309861) (lf 9445579723841686962196) (lf 2483200005)) (node (lf 1433647) (lf 123156241842228) (lf 8560226102284798001212) (lf 1433647)) (node (lf 1026937276696404162) (lf 783718697226567720) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 62129453998121) (lf 1008919574550937678) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10134659219) (lf 3440975) (lf 7231970443788607258660) (lf 10134659219)) (node (lf 16174686383) (lf 1008919579315667022) (lf 16174686383) (lf 16174686383)) (node (lf 8191291231262545068174) (lf 131948911951916) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773452495) (lf 1004403883382341674) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1302559) (lf 3539325) (lf 9003074048749571244070) (lf 1302559)) (node (lf 9076653869361651925158) (lf 819738698689445912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826967) (lf 927837185985052718) (lf 1826967) (lf 1826967)) (node (lf 16846315699) (lf 9445471630853560107016) (lf 16846315699) (lf 16846315699))) (node (node (lf 31339370061861) (lf 783718705078321192) (lf 7674728336952530599984) (lf 31339370061861)) (node (lf 4228341815) (lf 1008893184392396830) (lf 4228341815) (lf 4228341815)) (node (lf 8657838161) (lf 1080963973643862070) (lf 8657838161) (lf 8657838161)) (node (lf 114852675792889672658288700) (lf 6936741461720796839950) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 7305658333200028598407) (lf 3506479) (lf 6789149506826970382372) (lf 7305658333200028598407)) (node (lf 61026049810447) (lf 954870335600754742) (lf 8560226103384309628990) (lf 61026049810447)) (node (lf 57729259986953) (lf 8264925063722461151272) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638012073) (lf 1004399483054063624) (lf 15638012073) (lf 15638012073))) (node (node (lf 3691192343) (lf 3424599) (lf 8707800041680603316260) (lf 3691192343)) (node (lf 1089973376418857106) (lf 1144037461594194016) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12396716473473078771784) (lf 109956263641132) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129856913457) (lf 950363986791481392) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 303139) (lf 89620398637080) (lf 7010591503803715354666) (lf 303139)) (node (lf 11511025036863824265240) (lf 7600896311467144855576) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101272265) (lf 1008906378532012084) (lf 15101272265) (lf 15101272265)) (node (lf 7986798647) (lf 7674638242969750470664) (lf 7986798647) (lf 7986798647))) (node (node (lf 128104984289447) (lf 102265520603180) (lf 8707691962986127622194) (lf 128104984289447)) (node (lf 34638307647519) (lf 927828389891833886) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990885) (lf 9372026953419035902006) (lf 1990885) (lf 1990885)) (node (lf 9445881521099197104318) (lf 8707718964792682594318) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13490266249) (lf 3178809) (lf 8707628904894762926116) (lf 13490266249)) (node (lf 131404458762415) (lf 1008913531397734458) (lf 8781695128555888640080) (lf 131404458762415)) (node (lf 128107668906181) (lf 8265042157312772997160) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 950352990869733412) (lf 1941613) (lf 1941613))) (node (node (lf 31337759285257) (lf 3342691) (lf 6567833615037838524454) (lf 31337759285257)) (node (lf 64325255864357) (lf 7822131139562495524888) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728659) (lf 113258019799084) (lf 1728659) (lf 1728659)) (node (lf 111225898279994892218925104) (lf 950373883201585212) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 125355601207458) (lf 89620399226904) (lf 9002947950159027896362) (lf 125355601207458)) (node (lf 105016045559979) (lf 83571205832728) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810643) (lf 116553870311476) (lf 1810643) (lf 1810643)) (node (lf 17248985321) (lf 8781496930589865377800) (lf 17248985321) (lf 17248985321))) (node (node (lf 8560081976655523119240) (lf 139651063988268) (lf 9445804920315730313266) (lf 8560081976655523119240)) (node (lf 1144019321196298398) (lf 7822257243650597011486) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7852597349) (lf 927851479636213832) (lf 7852597349) (lf 7852597349)) (node (lf 141304358904033) (lf 8707610881700160389140) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 155659) (lf 3178773) (lf 8707664924895688933396) (lf 155659)) (node (lf 33538124898341) (lf 100066497314868) (lf 7674701321951836094524) (lf 33538124898341)) (node (lf 565315) (lf 8855364983772758523934) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 1080980466318344268) (lf 7047274535) (lf 7047274535))) (node (node (lf 1450127) (lf 3293509) (lf 9002812838871671652388) (lf 1450127)) (node (lf 3288719405) (lf 116559171977292) (lf 3288719405) (lf 3288719405)) (node (lf 61028331806735) (lf 927837185984806956) (lf 61028331806735) (lf 61028331806735)) (node (lf 110620845065368920025317422) (lf 1153037514090479652) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1532059) (lf 3195253) (lf 7231970444888118886438) (lf 1532059)) (node (lf 105015777091763) (lf 83567984345112) (lf 105015777091763) (lf 105015777091763)) (node (lf 974871) (lf 1144009971319865390) (lf 974871) (lf 974871)) (node (lf 141303419117745) (lf 9445399573259522048008) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 8486322021408760414342) (lf 954852741804097566) (lf 7674692308155511570480) (lf 8486322021408760414342)) (node (lf 4094124077) (lf 8264898036627138740254) (lf 4094124077) (lf 4094124077)) (node (lf 15101305045) (lf 8264979114614571089974) (lf 15101305045) (lf 15101305045)) (node (lf 17114816755) (lf 6125057700878335901710) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1006706695) (lf 3227943) (lf 9445588731040941719572) (lf 1006706695)) (node (lf 61026184060971) (lf 10939760692) (lf 8707908141265799938108) (lf 61026184060971)) (node (lf 6912860231) (lf 900812289283031080) (lf 6912860231) (lf 6912860231)) (node (lf 13282160193960348811304) (lf 8855446078252865290324) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7748434236364146507923) (lf 3211601) (lf 8781496945983028166692) (lf 7748434236364146507923)) (node (lf 32439284441139) (lf 1144027565989544014) (lf 32439284441139) (lf 32439284441139)) (node (lf 1712209) (lf 100060658843692) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017710) (lf 1004407181917274154) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 105014032031887) (lf 3441023) (lf 6936768498711723900970) (lf 105014032031887)) (node (lf 9076653868811560468630) (lf 927825091356950552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002143725928598) (lf 8265069182209072152622) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727329415221) (lf 7674593206973476683784) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 57728185999397) (lf 954855490918711336) (lf 8781587024572645507120) (lf 57728185999397)) (node (lf 4228309039) (lf 783713200071098398) (lf 4228309039) (lf 4228309039)) (node (lf 1013431976714764496) (lf 8265069186607118663734) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 70927023726655) (lf 7010555459613533536270) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 9740205143286557491204) (lf 3244337) (lf 8560036937906308562980) (lf 9740205143286557491204)) (node (lf 61027123585039) (lf 1080971125167358006) (lf 8781713133058793504830) (lf 61027123585039)) (node (lf 57729259970569) (lf 837761893560385576) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 1004417075240370184) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268893319) (lf 3490139) (lf 8781695104366632828964) (lf 10268893319)) (node (lf 31339638579221) (lf 1144046257687216240) (lf 31339638579221) (lf 31339638579221)) (node (lf 132506252353743) (lf 1080973869248479276) (lf 132506252353743) (lf 132506252353743)) (node (lf 70926084186217) (lf 1062965522348212272) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1351843) (lf 837759151089598488) (lf 7010609518202224869418) (lf 1351843)) (node (lf 12416524441) (lf 9371783742546483036184) (lf 12416524441) (lf 12416524441)) (node (lf 14564270233) (lf 102259682132020) (lf 14564270233) (lf 14564270233)) (node (lf 2023607) (lf 9002803816279254106120) (lf 2023607) (lf 2023607))) (node (node (lf 101716705222821) (lf 10939367468) (lf 8560136024794692288562) (lf 101716705222821)) (node (lf 105015911309487) (lf 86869740519454) (lf 105015911309487) (lf 105015911309487)) (node (lf 1990887) (lf 954865381221695546) (lf 1990887) (lf 1990887)) (node (lf 70927023841393) (lf 6125057704176870785044) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1171471) (lf 3391803) (lf 6567833613938326896676) (lf 1171471)) (node (lf 131403384971431) (lf 107214866972730) (lf 8781713156148537688168) (lf 131403384971431)) (node (lf 8560262142083443769540) (lf 954855485617045544) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129722466349) (lf 950357388916310052) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 101715094462613) (lf 3260777) (lf 7674638259462424887334) (lf 101715094462613)) (node (lf 64325524299797) (lf 756688303235072024) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762089264516544363790356) (lf 116556554731564) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107185) (lf 1062952873400983612) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1368103) (lf 756694358199435294) (lf 9445795908718429044778) (lf 1368103)) (node (lf 138001394393267) (lf 927825094444171288) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827019) (lf 139646433067060) (lf 1827019) (lf 1827019)) (node (lf 16443580601) (lf 8560145008904202862600) (lf 16443580601) (lf 16443580601))) (node (node (lf 1400875) (lf 878301994572759086) (lf 7674692312553558081592) (lf 1400875)) (node (lf 516157) (lf 9371783745845017919518) (lf 516157) (lf 516157)) (node (lf 7315693605) (lf 109959484899400) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 7674611227969055965204) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335431) (lf 3359007) (lf 7010591491709087449108) (lf 1335431)) (node (lf 59926672416805) (lf 109962102112308) (lf 9002866895261339729980) (lf 59926672416805)) (node (lf 1613893) (lf 954849990743326750) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 123153624596556) (lf 15638257863) (lf 15638257863))) (node (node (lf 14027202703) (lf 3424585) (lf 7231952429390097743908) (lf 14027202703)) (node (lf 7583703087) (lf 131954482479180) (lf 7583703087) (lf 7583703087)) (node (lf 100949364644900102929432590) (lf 1144009971319816236) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735783) (lf 1004399485067329574) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1269909) (lf 3187075) (lf 8781496947082539794470) (lf 1269909)) (node (lf 105015777091751) (lf 1080947480969183256) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777863) (lf 8264961095818015064110) (lf 1777863) (lf 1777863)) (node (lf 9445818464107209818288) (lf 6567779555349635563528) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 31338833174565) (lf 1080953531370700830) (lf 9002857881465015205936) (lf 31338833174565)) (node (lf 68723570860077) (lf 783713199668428830) (lf 68723570860077) (lf 68723570860077)) (node (lf 778319) (lf 7600959378354602573878) (lf 778319) (lf 778319)) (node (lf 16846250171) (lf 8560027918612425900046) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10134560903) (lf 3195179) (lf 8707908119275567382548) (lf 10134560903)) (node (lf 34637904994319) (lf 837769597188259894) (lf 8781713131959281877052) (lf 34637904994319)) (node (lf 13490512007) (lf 1008898681950535720) (lf 13490512007) (lf 13490512007)) (node (lf 15638257833) (lf 9372026969911710318676) (lf 15638257833) (lf 15638257833))) (node (node (lf 10182836929063844724740) (lf 3375445) (lf 8707718976887310499876) (lf 10182836929063844724740)) (node (lf 92487031319405306755432466) (lf 1080980471888609364) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750412361) (lf 1080963973643681836) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372022478413690945710) (lf 1062965521945559082) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 999903581552427150) (lf 123156241842243) (lf 8707655929791062081578) (lf 999903581552427150)) (node (lf 31339772813337) (lf 83571205636120) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973385241) (lf 8855446057362144362542) (lf 5973385241) (lf 5973385241)) (node (lf 13724936101522781798452) (lf 6936741458422261956616) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 57727649128457) (lf 92369916493864) (lf 8781713125362212110384) (lf 57727649128457)) (node (lf 8523341871) (lf 8264925058224903012382) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 8265096208204882935862) (lf 843877) (lf 843877)) (node (lf 115457138711701987074490430) (lf 8707691943194918322190) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 9740205152083657170948) (lf 3391797) (lf 6494019616045590200356) (lf 9740205152083657170948)) (node (lf 97318524510375) (lf 1144021519950659638) (lf 9445804926912800079934) (lf 97318524510375)) (node (lf 99135164195684672269221896) (lf 8264961092519480180776) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726091) (lf 1004407180038225934) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671546503) (lf 3440993) (lf 9003074047650059616292) (lf 10671546503)) (node (lf 64325524299827) (lf 6198817661073102192664) (lf 64325524299827) (lf 64325524299827)) (node (lf 15101206729) (lf 116553870311468) (lf 15101206729) (lf 15101206729)) (node (lf 70926084186161) (lf 1004406082942500914) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1351717) (lf 107212584878104) (lf 8707709972986590625834) (lf 1351717)) (node (lf 34638710399019) (lf 8265042148516679974936) (lf 34638710399019) (lf 34638710399019)) (node (lf 761883) (lf 102262903357492) (lf 761883) (lf 761883)) (node (lf 17114783927) (lf 6936804508817045258248) (lf 17114783927) (lf 17114783927))) (node (node (lf 128105521160357) (lf 116559171977260) (lf 9445579740334361378866) (lf 128105521160357)) (node (lf 140200551866543) (lf 819741998700740638) (lf 140200551866543) (lf 140200551866543)) (node (lf 1925315) (lf 8265069188806141919290) (lf 1925315) (lf 1925315)) (node (lf 8658083953) (lf 6789140490831622602772) (lf 8658083953) (lf 8658083953)))) (node (node (node (lf 9961593105864873598986) (lf 3350935) (lf 7231916400593078714404) (lf 9961593105864873598986)) (node (lf 105015105872015) (lf 927851485340483656) (lf 9445804952201567518828) (lf 105015105872015)) (node (lf 8560262142083443769480) (lf 8855364989270316662824) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 131957302051044) (lf 950362886474530852) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 119309428007049) (lf 3309933) (lf 6789203551122010554406) (lf 119309428007049)) (node (lf 93091568025198314593337364) (lf 7379454317788934766616) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 1144037459110920236) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419363537) (lf 1153044112770859068) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 88859811084653856798556166) (lf 783715955963707422) (lf 8707664940288851722288) (lf 88859811084653856798556166)) (node (lf 105015911211163) (lf 1008889887736987672) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728667) (lf 1144027563506122804) (lf 1728667) (lf 1728667)) (node (lf 17248755897) (lf 8707745983091911983112) (lf 17248755897) (lf 17248755897))) (node (node (lf 90068884478223274941366282) (lf 107214061273134) (lf 9002857885863061717048) (lf 90068884478223274941366282)) (node (lf 516145) (lf 8265042151815214858270) (lf 516145) (lf 516145)) (node (lf 15906709733) (lf 8265096218100487585864) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 6567833605142233874452) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 106663500726406) (lf 3178789) (lf 9445561709443177447444) (lf 106663500726406)) (node (lf 90673421238059478307651620) (lf 113262784528436) (lf 8707746011679214305340) (lf 90673421238059478307651620)) (node (lf 97926681115941660810297348) (lf 9371954882630858309662) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 139646433460300) (lf 16577781927) (lf 16577781927))) (node (node (lf 14027202697) (lf 3457357) (lf 8781478931584518651940) (lf 14027202697)) (node (lf 7583703081) (lf 139651063988300) (lf 7583703081) (lf 7583703081)) (node (lf 131405532717255) (lf 5100699692) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203907735727) (lf 950356289807319082) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1810581) (lf 3416479) (lf 8707718977986822127654) (lf 1810581)) (node (lf 135802102669479) (lf 7379481339386699038744) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023635) (lf 837765196524503086) (lf 2023635) (lf 2023635)) (node (lf 8255348851) (lf 7674584199774221926408) (lf 8255348851) (lf 8255348851))) (node (node (lf 26940786663433) (lf 1144003926154002462) (lf 8707718983484380266544) (lf 26940786663433)) (node (lf 68723570810925) (lf 900806791724892190) (lf 68723570810925) (lf 68723570810925)) (node (lf 1827023) (lf 9371846809433940754486) (lf 1827023) (lf 1827023)) (node (lf 70926889492541) (lf 6936723447322287325198) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 11208351879) (lf 3457325) (lf 9445831925420820168724) (lf 11208351879)) (node (lf 25841409253391) (lf 107214598144054) (lf 9445831947411052724284) (lf 25841409253391)) (node (lf 8486430125394151096454) (lf 783718697629237288) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241449) (lf 1144037459111149664) (lf 15638241449) (lf 15638241449))) (node (node (lf 14295408787) (lf 3490133) (lf 8560172045895129923620) (lf 14295408787)) (node (lf 133603213598867) (lf 1080987066810892384) (lf 133603213598867) (lf 133603213598867)) (node (lf 62127843418185) (lf 102259682132012) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946257) (lf 1153037514493132842) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 794655) (lf 89620398571544) (lf 6936777505910978658346) (lf 794655)) (node (lf 3825639465) (lf 8264961083723387158552) (lf 3825639465) (lf 3825639465)) (node (lf 15101272277) (lf 1144009971320455214) (lf 15101272277) (lf 15101272277)) (node (lf 16443547861) (lf 8707628889501600137224) (lf 16443547861) (lf 16443547861))) (node (node (lf 92919941079177) (lf 107214061027372) (lf 9445831940813982957616) (lf 92919941079177)) (node (lf 69823216705591) (lf 819741997224329246) (lf 69823216705591) (lf 69823216705591)) (node (lf 942187) (lf 8855446061760190873654) (lf 942187) (lf 942187)) (node (lf 141304358887615) (lf 8560136005003482988558) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 110511187370119) (lf 3359031) (lf 7010528450110397169700) (lf 110511187370119)) (node (lf 105015240155303) (lf 107214866579514) (lf 9003074065242245660740) (lf 105015240155303)) (node (lf 110514274869385) (lf 9371783751342576058408) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 950352989795991572) (lf 16040943787) (lf 16040943787))) (node (node (lf 1253401) (lf 3539297) (lf 9445831934216913190948) (lf 1253401)) (node (lf 33538930286629) (lf 6862900447727854010392) (lf 33538930286629) (lf 33538930286629)) (node (lf 696403) (lf 139646433067052) (lf 696403) (lf 696403)) (node (lf 62129454063665) (lf 1004407182856798264) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88255274378863047984037892) (lf 1008895936929988632) (lf 9002866885365735079978) (lf 88255274378863047984037892)) (node (lf 94905178124558541550665770) (lf 927825091357147160) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 614427) (lf 1080973869248479284) (lf 614427) (lf 614427)) (node (lf 16577896633) (lf 7231970428395444469768) (lf 16577896633) (lf 16577896633))) (node (node (lf 128104984289417) (lf 131954482479148) (lf 9002947954557074407474) (lf 128104984289417)) (node (lf 140200551833759) (lf 819742001921966110) (lf 140200551833759) (lf 140200551833759)) (node (lf 1597603) (lf 1008908579434659898) (lf 1597603) (lf 1597603)) (node (lf 8658067553) (lf 8707601874500905631764) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13892706439) (lf 3473729) (lf 9002803831672416895012) (lf 13892706439)) (node (lf 7010555477762724118670) (lf 1008916280780783688) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128656686538946) (lf 1008898683830009896) (lf 128656686538946) (lf 128656686538946)) (node (lf 15906717924) (lf 950373881590972452) (lf 15906717924) (lf 15906717924))) (node (node (lf 7969822186296669536392) (lf 3309935) (lf 8707664934791293583398) (lf 7969822186296669536392)) (node (lf 34638441930791) (lf 8264898033328603856920) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002018649834406036) (lf 819750793317351470) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856721) (lf 1153051261139943532) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 127005338443943) (lf 819744752982736926) (lf 7010591507102250238000) (lf 127005338443943)) (node (lf 7010609527555859234970) (lf 1143997876692549656) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956932425629850) (lf 1144030862041055284) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1153056760913395896) (lf 8781587002582412951560) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 102266259726498) (lf 1008901984982138926) (lf 9445588750832151019576) (lf 102266259726498)) (node (lf 499769) (lf 927828389892030494) (lf 499769) (lf 499769)) (node (lf 16443613413) (lf 1080973870054113352) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 7674638249566820237332) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90117) (lf 3244303) (lf 6936777493816350752788) (lf 90117)) (node (lf 26941055131685) (lf 107214061666350) (lf 9445795916415010439224) (lf 26941055131685)) (node (lf 1056825) (lf 1144001175227039774) (lf 1056825) (lf 1056825)) (node (lf 15369543845) (lf 1080977167783411788) (lf 15369543845) (lf 15369543845))) (node (node (lf 113811198828687) (lf 3195205) (lf 7674647265562168016932) (lf 113811198828687)) (node (lf 8781505959233624260750) (lf 1144024267454660680) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249124504285802504266) (lf 819750793317302316) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 62129856700463) (lf 1071979317867429924) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3959644171) (lf 3482023) (lf 8781478932684030279718) (lf 3959644171)) (node (lf 93696104730989123407855654) (lf 819738698689380376) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 729111) (lf 1008901980485484590) (lf 729111) (lf 729111)) (node (lf 141303419314385) (lf 7674485120582419595272) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 6715398561535624495238) (lf 900827138461597726) (lf 9445561724836340236336) (lf 6715398561535624495238)) (node (lf 9224227823600260169882) (lf 6862945487022662680606) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820749) (lf 1144046255204073524) (lf 6241820749) (lf 6241820749)) (node (lf 8523849851) (lf 9445795890026731372552) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4630683653) (lf 3326245) (lf 8707718968091217477652) (lf 4630683653)) (node (lf 26941189349415) (lf 123151745310772) (lf 8707800054874742849596) (lf 26941189349415)) (node (lf 125358554259650) (lf 92362466754600) (lf 125358554259650) (lf 125358554259650)) (node (lf 13282160193960349040680) (lf 1080977168588996686) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 12013707411) (lf 3457359) (lf 7674692301558441803812) (lf 12013707411)) (node (lf 16174686377) (lf 1080977173353726030) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125297806) (lf 8321925164) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773452463) (lf 950362886877184042) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2080595983) (lf 3359103) (lf 9445804913718660546598) (lf 2080595983)) (node (lf 9076653869361651925142) (lf 837753097467363352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023623) (lf 954858784151928878) (lf 2023623) (lf 2023623)) (node (lf 9224480056519836713138) (lf 6494001586253917896712) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 26940786647049) (lf 92369915904040) (lf 8707746005082144538672) (lf 26940786647049)) (node (lf 4228341807) (lf 1080950779504066590) (lf 4228341807) (lf 4228341807)) (node (lf 106390194929471084095537232) (lf 100063880249398) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 114852675792889672121417788) (lf 7010528438015769264142) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1122313) (lf 3522863) (lf 6936723459416915230756) (lf 1122313)) (node (lf 34637770711055) (lf 1008906383028650038) (lf 8707800055974254477374) (lf 34637770711055)) (node (lf 57729796874309) (lf 8855220874082240544808) (lf 57729796874309) (lf 57729796874309)) (node (lf 8855486620552901755048) (lf 936823494854443016) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3691241495) (lf 3490135) (lf 9002947946860493013028) (lf 3691241495)) (node (lf 8929061901273685835922) (lf 1144037463741677664) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12396716473473078755400) (lf 927851479636181036) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 70926084202577) (lf 1004407182319927344) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 319523) (lf 107212584681496) (lf 8707691958588081111082) (lf 319523)) (node (lf 101717107875993) (lf 8264979098121896673304) (lf 101717107875993) (lf 101717107875993)) (node (lf 1843417) (lf 1080963973643681844) (lf 1843417) (lf 1843417)) (node (lf 2023667) (lf 8560081958509419560968) (lf 2023667) (lf 2023667))) (node (node (lf 101716168335497) (lf 107214866432044) (lf 9002839868166017318962) (lf 101716168335497)) (node (lf 69823216672815) (lf 954849988058710046) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876163) (lf 1144014369366966326) (lf 1876163) (lf 1876163)) (node (lf 9445881518900173848766) (lf 8781505941087655018510) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 110512261243017) (lf 3211577) (lf 8781415881189735350308) (lf 110512261243017)) (node (lf 131403519221903) (lf 1080966176089964602) (lf 8781713142954398154832) (lf 131403519221903)) (node (lf 119310502109321) (lf 8855337967672552390696) (lf 119310502109321) (lf 119310502109321)) (node (lf 68726792478797) (lf 1004396186398179364) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3825410057) (lf 3178857) (lf 6789194543922755797030) (lf 3825410057)) (node (lf 64325255864341) (lf 8264852997332330070040) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 1144027563506122796) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 1004417078730031164) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 125355601207458) (lf 107212585271320) (lf 8707908131370195288106) (lf 125355601207458)) (node (lf 138001528627387) (lf 1143997876692156440) (lf 138001528627387) (lf 138001528627387)) (node (lf 1810635) (lf 123151745384500) (lf 1810635) (lf 1810635)) (node (lf 17248985305) (lf 9445579717244617195528) (lf 17248985305) (lf 17248985305))) (node (node (lf 8560118005452542083208) (lf 95668450787374) (lf 9445831941913494585394) (lf 8560118005452542083208)) (node (lf 1144019321196232862) (lf 8264979101420431556638) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7047258181) (lf 954873077803089992) (lf 7047258181) (lf 7047258181)) (node (lf 17248952545) (lf 6494019607249497178132) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 548875) (lf 3195157) (lf 9002812830075578630164) (lf 548875)) (node (lf 59926403964965) (lf 107214597963828) (lf 8560145037491505184828) (lf 59926403964965)) (node (lf 1614019) (lf 927828392979054622) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 116556554731596) (lf 7449927719) (lf 7449927719))) (node (node (lf 1712271) (lf 3342661) (lf 9445534696641506197540) (lf 1712271)) (node (lf 62125695688749) (lf 116561319460940) (lf 62125695688749) (lf 62125695688749)) (node (lf 100949364644900102929465414) (lf 1008901980485435436) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110621361574202983892762670) (lf 1153044111160246308) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10671579283) (lf 3277173) (lf 7674692302657953431590) (lf 10671579283)) (node (lf 101717107957927) (lf 927825091356885016) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038938879508502) (lf 6863008546213539004462) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9445818464107210014928) (lf 6125057697579801018376) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 8486322024707295297670) (lf 954870333990141982) (lf 8560136023695180660784) (lf 8486322024707295297670)) (node (lf 8389107771) (lf 8855193846986918133790) (lf 8389107771) (lf 8389107771)) (node (lf 1843421) (lf 8855274924974350483510) (lf 1843421) (lf 1843421)) (node (lf 17114816747) (lf 6272631653468280750094) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2617319431) (lf 3309863) (lf 8707800032884510294036) (lf 2617319431)) (node (lf 34637904994343) (lf 13087244340) (lf 8781695117560772362300) (lf 34637904994343)) (node (lf 5302181895) (lf 92364077367336) (lf 5302181895) (lf 5302181895)) (node (lf 13282160193960214593576) (lf 1008922873085821012) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1220629) (lf 3244369) (lf 9002857874867945439268) (lf 1220629)) (node (lf 63225878454323) (lf 1144027568137027662) (lf 63225878454323) (lf 63225878454323)) (node (lf 44535523156041) (lf 927841584031383596) (lf 44535523156041) (lf 44535523156041)) (node (lf 8855513644349823500462) (lf 950367284923760682) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 999886538786652302) (lf 3473791) (lf 7010555475006696325162) (lf 999886538786652302)) (node (lf 1515577) (lf 954846689523826712) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 8855364992568851546158) (lf 1777753) (lf 1777753)) (node (lf 68727329300565) (lf 8560036922513145774088) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 57727112224777) (lf 1008898686447255592) (lf 9002947953457562779696) (lf 57727112224777)) (node (lf 4228309023) (lf 6715398556030482104350) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214564942040) (lf 8855364996966898057270) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 115457138711704186634747998) (lf 9445525677347623534606) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 9740205152082650513412) (lf 3162419) (lf 8707610890496253411364) (lf 9740205152082650513412)) (node (lf 91276186993368266130636814) (lf 100066497888310) (lf 9003074061943710777406) (lf 91276186993368266130636814)) (node (lf 57729796874249) (lf 900812289283096616) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960491) (lf 1044957718224109576) (lf 7449960491) (lf 7449960491))) (node (node (lf 12282175639) (lf 3318163) (lf 9003056033251550101540) (lf 12282175639)) (node (lf 64325255864371) (lf 1144046259834699888) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101206735) (lf 109959484866604) (lf 15101206735) (lf 15101206735)) (node (lf 62129722695761) (lf 1062972119417978928) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1368227) (lf 878304192119652376) (lf 7231970447087142141994) (lf 1368227)) (node (lf 101717040758936) (lf 900803493458673688) (lf 101717040758936) (lf 101717040758936)) (node (lf 1777817) (lf 927843783054671924) (lf 1777817) (lf 1777817)) (node (lf 17114783987) (lf 9445525674049088651272) (lf 17114783987) (lf 17114783987))) (node (node (lf 97318121808009) (lf 13086851116) (lf 8707709977384637136946) (lf 97318121808009)) (node (lf 105015911309471) (lf 1144001175226843166) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892547) (lf 1008908577555447866) (lf 1892547) (lf 1892547)) (node (lf 70927023841377) (lf 6272631656766815633428) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 43433863667727) (lf 3440955) (lf 6789194542823244169252) (lf 43433863667727)) (node (lf 105015105904783) (lf 1144016570873266234) (lf 9003074085033454960744) (lf 105015105904783)) (node (lf 7969930299079227113608) (lf 1008898681950797864) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68726792233005) (lf 1004400584444756004) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 101715094462601) (lf 3309929) (lf 8560081975002093977638) (lf 101715094462601)) (node (lf 64324987297813) (lf 6420223625954293252120) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632852) (lf 1144030862041055276) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363561) (lf 1062972120223285308) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 30239724216359) (lf 878294296917508126) (lf 9003083058147849257002) (lf 30239724216359)) (node (lf 103916399583387) (lf 8265096191712208519192) (lf 103916399583387) (lf 103916399583387)) (node (lf 2056415) (lf 1008919572671742004) (lf 2056415) (lf 2056415)) (node (lf 16443449529) (lf 8707718961494147710984) (lf 16443449529) (lf 16443449529))) (node (node (lf 32438747504683) (lf 837765199141748782) (lf 8560136028093227171896) (lf 32438747504683)) (node (lf 8657559613) (lf 900806791993557022) (lf 8657559613) (lf 8657559613)) (node (lf 7852564549) (lf 8265069196502723313736) (lf 7852564549) (lf 7852564549)) (node (lf 3252619) (lf 8707628896098669903892) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597575) (lf 3473695) (lf 7674674278363839266836) (lf 1597575)) (node (lf 59927477755949) (lf 10939367476) (lf 9445588753031174275132) (lf 59927477755949)) (node (lf 46734412161093) (lf 9371900839435329765406) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 1144037459110920268) (lf 15638257831) (lf 15638257831))) (node (node (lf 1450121) (lf 3457353) (lf 7674674287159932289060) (lf 1450121)) (node (lf 3288703017) (lf 10939760716) (lf 3288703017) (lf 3288703017)) (node (lf 100949364644899552838074382) (lf 100059182432300) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192058063) (lf 950357389050527782) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12684845205) (lf 3219847) (lf 9002857875967457067046) (lf 12684845205)) (node (lf 105015777091735) (lf 83571205570584) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023641) (lf 8855256906177794457646) (lf 2023641) (lf 2023641)) (node (lf 9445818464106941382832) (lf 6789140484234552836104) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 22542605918217) (lf 1080971123556745246) (lf 9445579739234849751088) (lf 22542605918217)) (node (lf 4094074925) (lf 86864908615710) (lf 4094074925) (lf 4094074925)) (node (lf 1040479) (lf 8265042165009354391606) (lf 1040479) (lf 1040479)) (node (lf 1144052310303654074) (lf 8707601871202370748430) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 11208302727) (lf 3244331) (lf 9445777882225291624468) (lf 11208302727)) (node (lf 61027123601455) (lf 878304194132918326) (lf 9003074060844199149628) (lf 61027123601455)) (node (lf 15503843527) (lf 1080956277062205480) (lf 15503843527) (lf 15503843527)) (node (lf 16175145189) (lf 1144030862041382996) (lf 16175145189) (lf 16175145189))) (node (node (lf 83418980840614172431630340) (lf 3391829) (lf 9002866882067200196644) (lf 83418980840614172431630340)) (node (lf 102816619585683) (lf 116561319788628) (lf 102816619585683) (lf 102816619585683)) (node (lf 62127843434569) (lf 100063880069164) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 1071972721200316458) (lf 1974385) (lf 1974385))) (node (node (lf 8191210140077751713934) (lf 734173610880778264) (lf 9002803834970951778346) (lf 8191210140077751713934)) (node (lf 3825655849) (lf 1143997876691959832) (lf 3825655849) (lf 3825655849)) (node (lf 6510288969) (lf 1008901982364893230) (lf 6510288969) (lf 6510288969)) (node (lf 13724904574675183108148) (lf 7010528434717234380808) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 57728185999369) (lf 107213659013160) (lf 9003074054247129382960) (lf 57728185999369)) (node (lf 8523341855) (lf 8855220868584682405918) (lf 8523341855) (lf 8523341855)) (node (lf 876645) (lf 8855392018564662329398) (lf 876645) (lf 876645)) (node (lf 115457101795695841518534718) (lf 9002839848374808018958) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10268778631) (lf 3424565) (lf 6567806592340562624548) (lf 10268778631)) (node (lf 105015240155307) (lf 900822190994817082) (lf 9445831948510564352062) (lf 105015240155307)) (node (lf 99135754527527676485861384) (lf 8855256902879259574312) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726059) (lf 1071979316391034894) (lf 15906726059) (lf 15906726059))) (node (node (lf 12282224791) (lf 3473761) (lf 9445795905419894161444) (lf 12282224791)) (node (lf 29140480991253) (lf 711652306961285144) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948553) (lf 123151745384492) (lf 16174948553) (lf 16174948553)) (node (lf 62129722499121) (lf 1099000916571226162) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 29140078370853) (lf 927831143637172248) (lf 8781496949281563050026) (lf 29140078370853)) (node (lf 33539064487979) (lf 8855337958876459368472) (lf 33539064487979) (lf 33539064487979)) (node (lf 680011) (lf 1144016568389681204) (lf 680011) (lf 680011)) (node (lf 16577781943) (lf 7674674271766769500168) (lf 16577781943) (lf 16577781943))) (node (node (lf 128104447385737) (lf 116561319460908) (lf 8707718984583891894322) (lf 128104447385737)) (node (lf 140200551866527) (lf 7822239229252087496734) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925283) (lf 927843786141843514) (lf 1925283) (lf 1925283)) (node (lf 8658083937) (lf 6936714443421567451156) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 9961593105864873598982) (lf 3375425) (lf 7674638258362913259556) (lf 9961593105864873598982)) (node (lf 131404458746023) (lf 927851487487967304) (lf 9445831973799331790956) (lf 131404458746023)) (node (lf 8560262142083443753096) (lf 927833890537193512) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 131957302051044) (lf 1004406082002976804) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 828746454143238280) (lf 3162479) (lf 6936777503711955402790) (lf 828746454143238280)) (node (lf 93091568025198314593222676) (lf 756688305382555672) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470204565) (lf 131949717749804) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363505) (lf 1062953972912513086) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 88859811120682653817520134) (lf 878297595452440606) (lf 9002812845468741419056) (lf 88859811120682653817520134)) (node (lf 138001528610987) (lf 9371954879332323426328) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056395) (lf 1008922871206674484) (lf 2056395) (lf 2056395)) (node (lf 15638143161) (lf 8781532959386884407304) (lf 15638143161) (lf 15638143161))) (node (node (lf 90068884532266470469812234) (lf 927837191689322542) (lf 9445579743632896262200) (lf 90068884532266470469812234)) (node (lf 8657559601) (lf 8855337962174994251806) (lf 8657559601) (lf 8657559601)) (node (lf 16443580645) (lf 8855446071655795523656) (lf 16443580645) (lf 16443580645)) (node (lf 3449251) (lf 6789194534027151147028) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1409359877) (lf 3195173) (lf 8560136008302017871892) (lf 1409359877)) (node (lf 11068532865974057410602) (lf 116559171977268) (lf 8781532987974186729532) (lf 11068532865974057410602)) (node (lf 97926681115943859833552900) (lf 1080950780309930014) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 954876379022393422) (lf 15503777959) (lf 15503777959))) (node (node (lf 114361021612168) (lf 3490125) (lf 9002839860469435924516) (lf 114361021612168)) (node (lf 11216124826914795126824) (lf 954876381639639118) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 131405532717199) (lf 113254932578348) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507191861423) (lf 1004399485335765034) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14832607381) (lf 3441021) (lf 9002866883166711824422) (lf 14832607381)) (node (lf 105015642841255) (lf 7600842268271616311320) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728663) (lf 7600959373956556062766) (lf 1728663) (lf 1728663)) (node (lf 7852679219) (lf 8560027915313891016712) (lf 7852679219) (lf 7852679219))) (node (node (lf 57727649128487) (lf 1144021518340046878) (lf 8781505959779352690736) (lf 57727649128487)) (node (lf 11658900734477227950124) (lf 86866519228446) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 2089183) (lf 927841584031563830) (lf 2089183) (lf 2089183)) (node (lf 68727329366077) (lf 7010510423617259749390) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13355835527) (lf 3359023) (lf 6272640672762163413028) (lf 13355835527)) (node (lf 61026049810471) (lf 927841589735833654) (lf 7674728344649111994430) (lf 61026049810471)) (node (lf 1646665) (lf 6715398561528040243240) (lf 1646665) (lf 1646665)) (node (lf 16175145161) (lf 1144046255204171888) (lf 16175145161) (lf 16175145161))) (node (node (lf 14295441557) (lf 3539285) (lf 8707745998485074772004) (lf 14295441557)) (node (lf 837769598262853778) (lf 1080987068958376032) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 62128917192781) (lf 1008908577555300396) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946225) (lf 950360688256548912) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 794649) (lf 107212584615960) (lf 8707664936990316838954) (lf 794649)) (node (lf 3825639449) (lf 8855256894083166552088) (lf 3825639449) (lf 3825639449)) (node (lf 14564368585) (lf 837769590141796404) (lf 14564368585) (lf 14564368585)) (node (lf 134706416615636) (lf 8781415865796572561416) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 128104447402149) (lf 13086654508) (lf 6936804531906789441586) (lf 128104447402149)) (node (lf 34638576082975) (lf 837756396002246686) (lf 34638576082975) (lf 34638576082975)) (node (lf 106994141370981130044981282) (lf 1008906380411404342) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204310388927) (lf 8707709957593427836942) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 110512261111943) (lf 3408183) (lf 7231889378995314442276) (lf 110512261111943)) (node (lf 97318524477583) (lf 927843788759089210) (lf 9445795923012080205892) (lf 97318524477583)) (node (lf 128106595147913) (lf 900812289551695912) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846250155) (lf 1153037513016737812) (lf 16846250155) (lf 16846250155))) (node (node (lf 1677910025) (lf 3162467) (lf 6567806593440074252326) (lf 1677910025)) (node (lf 33538930286613) (lf 7379409281792660979736) (lf 33538930286613) (lf 33538930286613)) (node (lf 1745107) (lf 954876376337989676) (lf 1745107) (lf 1745107)) (node (lf 111225898279995991999184944) (lf 1062965522885083192) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 88255274414891845003001860) (lf 1008913529116033048) (lf 9445588743135569625130) (lf 88255274414891845003001860)) (node (lf 94905178124558541550665754) (lf 954846689524023320) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007643) (lf 109959484866612) (lf 1007643) (lf 1007643)) (node (lf 17249001705) (lf 7674692286165279014920) (lf 17249001705) (lf 17249001705))) (node (node (lf 128105521160329) (lf 10939760684) (lf 8781713126461723738162) (lf 128105521160329)) (node (lf 140200551768223) (lf 9371765731446508404766) (lf 140200551768223) (lf 140200551768223)) (node (lf 8929278100447367282850) (lf 9371954898024021098554) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969249) (lf 9002749779680795328532) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11745353871) (lf 3506497) (lf 9445525689442251440164) (lf 11745353871)) (node (lf 8781505959783715651750) (lf 1080973872671359048) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162629) (lf 9371954888128416448552) (lf 59928820162629) (lf 59928820162629)) (node (lf 16108069092) (lf 1004417077119418404) (lf 16108069092) (lf 16108069092))) (node (node (lf 972878684850667656) (lf 3342703) (lf 9445534697741017825318) (lf 972878684850667656)) (node (lf 31339772698647) (lf 756688308603781144) (lf 31339772698647) (lf 31339772698647)) (node (lf 9002984002601856041108) (lf 900815587817979950) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057856689) (lf 1153051261945249900) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 100616656707719) (lf 878301993499017246) (lf 7674674293757002055728) (lf 100616656707719)) (node (lf 9224227824150620029098) (lf 756691601769955358) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810525) (lf 1080987063388209204) (lf 1810525) (lf 1810525)) (node (lf 1108019664322756792) (lf 9002947931467330224136) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1053944579064422562) (lf 1008913530592428078) (lf 8707800052675719594040) (lf 1053944579064422562)) (node (lf 499761) (lf 954849988058906654) (lf 499761) (lf 499761)) (node (lf 15906676933) (lf 9372026963314640552008) (lf 15906676933) (lf 15906676933)) (node (lf 3227913) (lf 8707655917696434176020) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 90119) (lf 3293455) (lf 7010564470111323176980) (lf 90119)) (node (lf 33538393350187) (lf 1144009973803499566) (lf 9445831945212029468728) (lf 33538393350187)) (node (lf 1056817) (lf 7822347315643144585246) (lf 1056817) (lf 1056817)) (node (lf 9003074085041038983332) (lf 113258019799116) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 927837191354310790) (lf 3227973) (lf 8560090981101837107236) (lf 927837191354310790)) (node (lf 1450033) (lf 1144024269602144328) (lf 1450033) (lf 1450033)) (node (lf 12249124504285802504260) (lf 900815587817930796) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 69826438094895) (lf 1098994318561935396) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1302683) (lf 3506545) (lf 9445561719338782097446) (lf 1302683)) (node (lf 93696104730989123407855638) (lf 837753097467297816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974919) (lf 1080959575597154350) (lf 974919) (lf 974919)) (node (lf 141303419314353) (lf 7674512142180183867400) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 8486322024707362447522) (lf 107212987531294) (lf 7010609521500759752752) (lf 8486322024707362447522)) (node (lf 1548349) (lf 7600815249972386922526) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 139646433460276) (lf 8389369941) (lf 8389369941)) (node (lf 8389615675) (lf 9445831918823750402056) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630814725) (lf 3162407) (lf 8781505944386189901844) (lf 4630814725)) (node (lf 34637904994347) (lf 123158389325876) (lf 8781587031169715273788) (lf 34637904994347)) (node (lf 1630279) (lf 819747494782402600) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 9372026966613175435342) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12013723795) (lf 3490127) (lf 8560136017098110894116) (lf 12013723795)) (node (lf 131953275027624) (lf 113260637421646) (lf 131953275027624) (lf 131953275027624)) (node (lf 8781650092566125265038) (lf 139646432870444) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773255855) (lf 1004406082405629994) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 4228112399) (lf 3383707) (lf 6567833617236861780010) (lf 4228112399)) (node (lf 9076626847213796245654) (lf 900803493190074392) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1630359) (lf 1008901980485681198) (lf 1630359) (lf 1630359)) (node (lf 2007157) (lf 6567788562548890320904) (lf 2007157) (lf 2007157))) (node (node (lf 57727649128485) (lf 878304193193394216) (lf 8560226095687728234544) (lf 57727649128485)) (node (lf 4228341791) (lf 86869740453918) (lf 4228341791) (lf 4228341791)) (node (lf 141302345474257) (lf 1144014369366573110) (lf 141302345474257) (lf 141302345474257)) (node (lf 114852675792886373586534460) (lf 8707628892800135020558) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 40134926082057) (lf 3178801) (lf 7010510435711887654948) (lf 40134926082057)) (node (lf 61027123585063) (lf 1008913531129298998) (lf 9445669818923978719294) (lf 61027123585063)) (node (lf 44535120437257) (lf 783718702461075496) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 950373879711924232) (lf 1925227) (lf 1925227))) (node (node (lf 10268893331) (lf 3359067) (lf 9445669804630327558180) (lf 10268893331)) (node (lf 33538930286643) (lf 131952335093872) (lf 33538930286643) (lf 33538930286643)) (node (lf 123709085573321) (lf 954873077803057196) (lf 123709085573321) (lf 123709085573321)) (node (lf 70926084202545) (lf 950367285326413872) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 352291) (lf 819744752580083736) (lf 9002839863767970807850) (lf 352291)) (node (lf 12416639145) (lf 8855274908481676066840) (lf 12416639145) (lf 12416639145)) (node (lf 15101272217) (lf 100063880069172) (lf 15101272217) (lf 15101272217)) (node (lf 2089207) (lf 8707655911099364409352) (lf 2089207) (lf 2089207))) (node (node (lf 128105521160359) (lf 109962102112300) (lf 9445561725935851864114) (lf 128105521160359)) (node (lf 69823216672799) (lf 1008893184392462366) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876131) (lf 8265042167208377647162) (lf 1876131) (lf 1876131)) (node (lf 9408965512754617893054) (lf 9003074035555431710734) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 900812294652502150) (lf 3277113) (lf 9002776810074652622884) (lf 900812294652502150)) (node (lf 105015105904807) (lf 1080971125435793466) (lf 9445795929609149972560) (lf 105015105904807)) (node (lf 128106595131529) (lf 900812292772921384) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930637) (lf 950356289404665892) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 84628054252196339615170568) (lf 3211625) (lf 6936768496512700645414) (lf 84628054252196339615170568)) (node (lf 33538661720085) (lf 8855148807692109463576) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327135043605) (lf 1008922871206674476) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363565) (lf 1062952873400885308) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 125355601207458) (lf 1144003925751349272) (lf 8781713122063677227050) (lf 125355601207458)) (node (lf 103916399648939) (lf 8265069170114444247064) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056413) (lf 131948912148532) (lf 2056413) (lf 2056413)) (node (lf 17248985273) (lf 7231979435594699227144) (lf 17248985273) (lf 17248985273))) (node (node (lf 8560118009301034123400) (lf 107214061076526) (lf 7010609525898806263864) (lf 8560118009301034123400)) (node (lf 1144019320927797406) (lf 8855274911780210950174) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7047258149) (lf 1008916274136842312) (lf 7047258149) (lf 7047258149)) (node (lf 141304291786976) (lf 6567806583544469602324) (lf 141304291786976) (lf 141304291786976))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 9445534687845413175316) (lf 77978150488493595035746308)) (node (lf 59927477723179) (lf 102265520603188) (lf 8707718990081450033212) (lf 59927477723179)) (node (lf 1630403) (lf 8265096195010743402526) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 1144030862041055308) (lf 16040927463) (lf 16040927463))) (node (node (lf 11879440521) (lf 3375433) (lf 6936804524210208047140) (lf 11879440521)) (node (lf 3288719401) (lf 123156241842252) (lf 3288719401) (lf 3288719401)) (node (lf 100948774286038799349235726) (lf 1080959575597105196) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735787) (lf 950352991003951142) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12550660251) (lf 3252619) (lf 8560136018197622521894) (lf 12550660251)) (node (lf 101717107957911) (lf 954846689523761176) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777875) (lf 819750794793762862) (lf 1777875) (lf 1777875)) (node (lf 9445818464107210014896) (lf 6272631650169745866760) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1384489) (lf 1008895937332641822) (lf 8707709976285125509168) (lf 1384489)) (node (lf 33539064504365) (lf 756691607138664478) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810645) (lf 837769594571014198) (lf 1810645) (lf 1810645)) (node (lf 17114816699) (lf 6789140487533087719438) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2617368583) (lf 3326247) (lf 9002947938064399990804) (lf 2617368583)) (node (lf 26941189316623) (lf 139648916504628) (lf 9003056046445689634876) (lf 26941189316623)) (node (lf 13893181639) (lf 927833887449907240) (lf 13893181639) (lf 13893181639)) (node (lf 16175145191) (lf 9371954912317672259668) (lf 16175145191) (lf 16175145191))) (node (node (lf 46730922074117) (lf 3293521) (lf 9445579732637779984420) (lf 46730922074117)) (node (lf 92487031319406406334308386) (lf 1008922875703066708) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53331750412365) (lf 954863182198259756) (lf 53331750412365) (lf 53331750412365)) (node (lf 9372026984762365821102) (lf 950373881993625642) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 999903581552459926) (lf 3506559) (lf 7674638261661448142890) (lf 999903581552459926)) (node (lf 3825655861) (lf 1008889885857579032) (lf 3825655861) (lf 3825655861)) (node (lf 6510288981) (lf 927837189072076846) (lf 6510288981) (lf 6510288981)) (node (lf 68727329300533) (lf 9445480638052814864392) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 31339370061833) (lf 1008913530189774888) (lf 8707908134668730171440) (lf 31339370061833)) (node (lf 8523341879) (lf 6862972508620426952734) (lf 8523341879) (lf 8523341879)) (node (lf 1153045214564942032) (lf 927841587118587958) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 115457138711704186634616894) (lf 7010564466812788293646) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 79791760605869319544422404) (lf 3195187) (lf 9002758795676143108132) (lf 79791760605869319544422404)) (node (lf 91277957943850287122169870) (lf 107214598537270) (lf 9445795919713545322558) (lf 91277957943850287122169870)) (node (lf 57730333745161) (lf 1008898681950601256) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960235) (lf 950352989393338382) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671546515) (lf 3375457) (lf 9445777891021384646692) (lf 10671546515)) (node (lf 33538661834789) (lf 139648916504700) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948559) (lf 1144024264971190316) (lf 16174948559) (lf 16174948559)) (node (lf 62129722695729) (lf 1153037514895786032) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1400995) (lf 900827138058944536) (lf 7674692304856976687146) (lf 1400995)) (node (lf 1531963) (lf 7600959361861928157208) (lf 1531963) (lf 1531963)) (node (lf 761931) (lf 954865381221548084) (lf 761931) (lf 761931)) (node (lf 16577880247) (lf 7674647250169005228040) (lf 16577880247) (lf 16577880247))) (node (node (lf 128104984289445) (lf 113260637044780) (lf 8781496953679609561138) (lf 128104984289445)) (node (lf 140200551866551) (lf 6863008537417445982238) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892515) (lf 1080966172667117626) (lf 1892515) (lf 1892515)) (node (lf 8658083965) (lf 6493992585651732906004) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 9961448981879698046982) (lf 3522875) (lf 6936768495413189017636) (lf 9961448981879698046982)) (node (lf 131404458746027) (lf 1144021520219095098) (lf 9445831971600308535400) (lf 131404458746027)) (node (lf 8560226109437932765320) (lf 1080956277062467624) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 110016824881924623630630956) (lf 950360687451242532) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 101715094446217) (lf 3342697) (lf 8707655927592038826022) (lf 101715094446217)) (node (lf 93089501971846011145191444) (lf 756688303771942936) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307415701) (lf 1080987063388209196) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192074449) (lf 1099000917242314812) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 88858040197222780681601030) (lf 89620801224734) (lf 9445831937515448074282) (lf 88858040197222780681601030)) (node (lf 138001394393259) (lf 9371900836136794882072) (lf 138001394393259) (lf 138001394393259)) (node (lf 1728715) (lf 1080977167783411764) (lf 1728715) (lf 1728715)) (node (lf 17248887001) (lf 8781505937789120135176) (lf 17248887001) (lf 17248887001))) (node (node (lf 90067113590792198824411146) (lf 878304193596047406) (lf 8707709980683172020280) (lf 90067113590792198824411146)) (node (lf 4228325425) (lf 7600959365160463040542) (lf 4228325425) (lf 4228325425)) (node (lf 7852564517) (lf 8855365006862502707272) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 9002776801278559600660) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335443) (lf 3490079) (lf 8707691946493453205524) (lf 1335443)) (node (lf 59927477723173) (lf 13086851124) (lf 7674728343549600366652) (lf 59927477723173)) (node (lf 46734412128261) (lf 8855446048566051340318) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040911047) (lf 131949717749836) (lf 16040911047) (lf 16040911047))) (node (node (lf 1712265) (lf 3375437) (lf 8560118002699601379364) (lf 1712265)) (node (lf 62125695672361) (lf 13087244364) (lf 62125695672361) (lf 62125695672361)) (node (lf 131405666967755) (lf 102258474123308) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192058031) (lf 950362886608748582) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1548443) (lf 3375485) (lf 9445579733737291612198) (lf 1548443)) (node (lf 135802505339063) (lf 1143997876691894296) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777815) (lf 819750798014988334) (lf 1777815) (lf 1777815)) (node (lf 9445818463007429755056) (lf 6936714436824497684488) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 57727112241189) (lf 89620801880094) (lf 7674701315354766327856) (lf 57727112241189)) (node (lf 8389107765) (lf 819741997224263710) (lf 8389107765) (lf 8389107765)) (node (lf 778271) (lf 8855337975369133785142) (lf 778271) (lf 778271)) (node (lf 70926889558125) (lf 9002749776382260445198) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13355786375) (lf 3309867) (lf 9003074038853966594068) (lf 13355786375)) (node (lf 61026184060943) (lf 900819991971561526) (lf 9445795918614033694780) (lf 61026184060943)) (node (lf 13893165191) (lf 92367298592808) (lf 13893165191) (lf 13893165191)) (node (lf 132506789388489) (lf 1080987064193646688) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10182981059645083369476) (lf 3424597) (lf 9445588739837034741796) (lf 10182981059645083369476)) (node (lf 133603213631667) (lf 1144030864524427348) (lf 133603213631667) (lf 133603213631667)) (node (lf 62128917192783) (lf 1144014369366392876) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946281) (lf 1071979318270083114) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 253977) (lf 878288798956634136) (lf 9445525692740786323498) (lf 253977)) (node (lf 3825655833) (lf 7379517368183718068248) (lf 3825655833) (lf 3825655833)) (node (lf 6510288921) (lf 9371954891426951331886) (lf 6510288921) (lf 6510288921)) (node (lf 13724936101521842143284) (lf 7231889363602151653384) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 97318121824421) (lf 1144021519011135528) (lf 9445795912016963928112) (lf 97318121824421)) (node (lf 34638576148527) (lf 783713204902936606) (lf 34638576148527) (lf 34638576148527)) (node (lf 876647) (lf 954863184882860086) (lf 876647) (lf 876647)) (node (lf 141304358985967) (lf 7231970431693979353102) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11342520455) (lf 3506485) (lf 6789167521225479897124) (lf 11342520455)) (node (lf 97318524510351) (lf 900827140340645946) (lf 8707800059272789360708) (lf 97318524510351)) (node (lf 114912455614661) (lf 9371765736944066543656) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846282987) (lf 950349691261059092) (lf 16846282987) (lf 16846282987))) (node (node (lf 12282159239) (lf 3490145) (lf 9003083054849314373668) (lf 12282159239)) (node (lf 64324987412517) (lf 711652307498156056) (lf 64324987412517) (lf 64324987412517)) (node (lf 16175079633) (lf 131948912148524) (lf 16175079633) (lf 16175079633)) (node (lf 70926084153425) (lf 1153037515030003762) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 88253503491431971867082756) (lf 927848735823216664) (lf 9445579735936314867754) (lf 88253503491431971867082756)) (node (lf 34638576115755) (lf 900803496679899160) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007699) (lf 109956263641140) (lf 1007699) (lf 1007699)) (node (lf 17249001717) (lf 8707691939896383438856) (lf 17249001717) (lf 17249001717))) (node (node (lf 101716705222793) (lf 123156241842220) (lf 9002866889763781591090) (lf 101716705222793)) (node (lf 105015642808479) (lf 8264961087021922041886) (lf 105015642808479) (lf 105015642808479)) (node (lf 1990851) (lf 8265096210403906191418) (lf 1990851) (lf 1990851)) (node (lf 70926889525345) (lf 7010501419716539875348) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 10671480967) (lf 3408193) (lf 8560081973902582349860) (lf 10671480967)) (node (lf 131403384938639) (lf 954873083104755784) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663051) (lf 8265096200508301541416) (lf 1663051) (lf 1663051)) (node (lf 131957302051044) (lf 950363985986175012) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 972861642219094152) (lf 3244399) (lf 7674647266661679644710) (lf 972861642219094152)) (node (lf 1499191) (lf 7600815246673852039192) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 1144046255204073516) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507191877809) (lf 1071979319612260414) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 100617059377319) (lf 89620801290270) (lf 9445534703238575964208) (lf 100617059377319)) (node (lf 102816351084699) (lf 1080947481775046680) (lf 102816351084699) (lf 102816351084699)) (node (lf 1663131) (lf 1080980466318344244) (lf 1663131) (lf 1663131)) (node (lf 1153056760913527000) (lf 8560226073697495678984) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 90068884532267569981440010) (lf 954858789453594670) (lf 8707718987882426777656) (lf 90068884532267569981440010)) (node (lf 1056831) (lf 900806795214782494) (lf 1056831) (lf 1056831)) (node (lf 15638241477) (lf 1008916276016054344) (lf 15638241477) (lf 15638241477)) (node (lf 3514795) (lf 6936768486617095995412) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 2483101701) (lf 3227941) (lf 8707709960891962720276) (lf 2483101701)) (node (lf 11068532865973856059428) (lf 116561319460916) (lf 9002893916859104002108) (lf 11068532865973856059428)) (node (lf 116561655931074) (lf 9372026940224896368670) (lf 116561655931074) (lf 116561655931074)) (node (lf 9076870068535266164902) (lf 9371900865823608832078) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1204243) (lf 3359055) (lf 9445561718239270469668) (lf 1204243)) (node (lf 11879702697) (lf 954876383787122766) (lf 11879702697) (lf 11879702697)) (node (lf 131405532684431) (lf 116553870114860) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773485263) (lf 950357389318963242) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1810621) (lf 3473789) (lf 8560226090190170095654) (lf 1810621)) (node (lf 105015642742935) (lf 8264925054926368129048) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827015) (lf 8265042160611307880494) (lf 1827015) (lf 1827015)) (node (lf 16443662515) (lf 8707601867903835865096) (lf 16443662515) (lf 16443662515))) (node (node (lf 57728185999399) (lf 92369915838504) (lf 9002866888664269963312) (lf 57728185999399)) (node (lf 1548474) (lf 927828389891768350) (lf 1548474) (lf 1548474)) (node (lf 1826975) (lf 954863182198439990) (lf 1826975) (lf 1826975)) (node (lf 114852675792889672658419804) (lf 9002758783581515202574) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11208417415) (lf 3440943) (lf 6494001601647080685604) (lf 11208417415)) (node (lf 34637770743823) (lf 927848737836482614) (lf 8560172060188781084734) (lf 34637770743823)) (node (lf 57729259987013) (lf 7379481348182792060968) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145129) (lf 1004392885984198664) (lf 16175145129) (lf 16175145129))) (node (node (lf 116558434312338) (lf 3359063) (lf 9445615761434799013924) (lf 116558434312338)) (node (lf 1089973376620322978) (lf 123156242071648) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 62128917192777) (lf 102262903357484) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084202601) (lf 950362887279837232) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 158336117096472) (lf 783715955561054232) (lf 9445534699940041080874) (lf 158336117096472)) (node (lf 31339638497305) (lf 7379535382582227583000) (lf 31339638497305) (lf 31339638497305)) (node (lf 1777877) (lf 100060658843700) (lf 1777877) (lf 1777877)) (node (lf 2023543) (lf 6936768480020026228744) (lf 2023543) (lf 2023543))) (node (node (lf 101716705222823) (lf 100066497314860) (lf 7010591508201761865778) (lf 101716705222823)) (node (lf 69823216705583) (lf 900806791724957726) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892581) (lf 9371954895824997842998) (lf 1892581) (lf 1892581)) (node (lf 9445881521099734106334) (lf 8781496933888400261134) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11342651529) (lf 3424567) (lf 7674611236765148987428) (lf 11342651529)) (node (lf 131403519221927) (lf 954865386523361338) (lf 9445831951809099235396) (lf 131403519221927)) (node (lf 128107132035269) (lf 7600959370658021179432) (lf 128107132035269) (lf 128107132035269)) (node (lf 15772246187) (lf 1153044110086504468) (lf 15772246187) (lf 15772246187))) (node (node (lf 1677893641) (lf 3195235) (lf 6936741474914936373286) (lf 1677893641)) (node (lf 64325524332597) (lf 711652309108768792) (lf 64325524332597) (lf 64325524332597)) (node (lf 1728707) (lf 1008919572671741996) (lf 1728707) (lf 1728707)) (node (lf 111225898279995991998988336) (lf 1062972119954849848) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 88255274414894044026257412) (lf 1080953530968047640) (lf 7674728333653995716650) (lf 88255274414894044026257412)) (node (lf 94905178124558541550600218) (lf 1008889885857775640) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608356753915930) (lf 1144024264971190324) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249001657) (lf 8560136001704948105224) (lf 17249001657) (lf 17249001657))) (node (node (lf 6789194545579406164104) (lf 13087244332) (lf 9003074055346641010738) (lf 6789194545579406164104)) (node (lf 860289795624386718) (lf 837756397210255390) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1876069) (lf 1080966173472718906) (lf 1876069) (lf 1876069)) (node (lf 17249067249) (lf 9445471637450629873684) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 13892837519) (lf 3522881) (lf 6789203550022498926628) (lf 13892837519)) (node (lf 8781442908838841073806) (lf 1080973874818842696) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947140) (lf 1080956277868068904) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 1044957720103157796) (lf 1957999) (lf 1957999))) (node (node (lf 972878684850651272) (lf 3375473) (lf 6936804525309719674918) (lf 972878684850651272)) (node (lf 65424767508519) (lf 9371702677753190219800) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 95662612316206) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419347153) (lf 1153055659186454644) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 100617059360903) (lf 837759151492251678) (lf 8560118009296671146032) (lf 100617059360903)) (node (lf 9224227824150620029082) (lf 6420223629252828135454) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321749) (lf 123153624596532) (lf 6510321749) (lf 6510321749)) (node (lf 1153056760108089528) (lf 9445669789237164769288) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 128654538793122) (lf 1080959579020197934) (lf 9002947957855609290808) (lf 128654538793122)) (node (lf 1056829) (lf 1008893184392658974) (lf 1056829) (lf 1056829)) (node (lf 15906676901) (lf 1144024264971616328) (lf 15906676901) (lf 15906676901)) (node (lf 3293449) (lf 9002803822876323872788) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 155655) (lf 3326223) (lf 7674647256766074994708) (lf 155655)) (node (lf 59926672416811) (lf 1144021519413788718) (lf 7231979464182001549372) (lf 59926672416811)) (node (lf 11806492702015303909424) (lf 8265069173412979130398) (lf 11806492702015303909424) (lf 11806492702015303909424)) (node (lf 7449944167) (lf 1008922871206674508) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171593) (lf 3260741) (lf 8707664933691781955620) (lf 1171593)) (node (lf 26941189365801) (lf 113262784528460) (lf 26941189365801) (lf 26941189365801)) (node (lf 1695823) (lf 95662612267052) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332567834670) (lf 1099000915631702052) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1269907) (lf 3178869) (lf 7010609516003201613862) (lf 1269907)) (node (lf 93696104730989123407757334) (lf 900803493190008856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 581655) (lf 95665833541678) (lf 581655) (lf 581655)) (node (lf 132506789224625) (lf 8707529810309797806088) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 8486285992611741450374) (lf 927848736225869854) (lf 7231970450385677025328) (lf 8486285992611741450374)) (node (lf 4094124085) (lf 7822176178857304195102) (lf 4094124085) (lf 4094124085)) (node (lf 8389369933) (lf 7379535399074901999670) (lf 8389369933) (lf 8389369933)) (node (lf 8523833403) (lf 8707529813608332689422) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1105927) (lf 3211559) (lf 9002866873271107174420) (lf 1105927)) (node (lf 26941189349391) (lf 131952334995508) (lf 9445669817824467091516) (lf 26941189349391)) (node (lf 5302198343) (lf 837761893560320040) (lf 5302198343) (lf 5302198343)) (node (lf 13282128667113555558440) (lf 1144027563506499662) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12013756563) (lf 3539279) (lf 8707709969688055742500) (lf 12013756563)) (node (lf 1466419) (lf 113262784905294) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 900819985864507436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372026984762366017742) (lf 950363986388828202) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 86441664369572064459407374) (lf 3408255) (lf 6789194546121779052586) (lf 86441664369572064459407374)) (node (lf 9076653869361651826838) (lf 83567984410648) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023575) (lf 1080959575597350958) (lf 2023575) (lf 2023575)) (node (lf 68727329415253) (lf 6936723444023752441864) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 31338833158153) (lf 927833893154439208) (lf 8707800048277673082928) (lf 31338833158153)) (node (lf 8523341883) (lf 1144001175226777630) (lf 8523341883) (lf 8523341883)) (node (lf 9445746397716005191888) (lf 7822347328837284118582) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 2089087) (lf 6936768483318561112078) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9740061028098481635332) (lf 3211569) (lf 7674593222366639472676) (lf 9740061028098481635332)) (node (lf 61026049777679) (lf 1080963977066709046) (lf 8707908142365311565886) (lf 61026049777679)) (node (lf 57730333745221) (lf 9371729708147047514152) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976939) (lf 936823495659749384) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671562903) (lf 3391835) (lf 8707908128071660404772) (lf 10671562903)) (node (lf 31339638579237) (lf 131954482577520) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448521) (lf 1008916274136809516) (lf 14027448521) (lf 14027448521)) (node (lf 62129856716849) (lf 1044957720908464176) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 417827) (lf 878301993096364056) (lf 9445561721537805353002) (lf 417827)) (node (lf 12416639129) (lf 837753101896597528) (lf 12416639129) (lf 12416639129)) (node (lf 1777865) (lf 900822184887795764) (lf 1777865) (lf 1777865)) (node (lf 2023655) (lf 8781442887394336833544) (lf 2023655) (lf 2023655))) (node (node (lf 128104447402121) (lf 109964249595948) (lf 7010609522600271380530) (lf 128104447402121)) (node (lf 69823216607263) (lf 1080950779504132126) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925351) (lf 900822188377571386) (lf 1925351) (lf 1925351)) (node (lf 2105473) (lf 9445795893325266255886) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2885804043) (lf 3359035) (lf 9445498667844487168036) (lf 2885804043)) (node (lf 96218744414351) (lf 102265521143866) (lf 9445831958406169002064) (lf 96218744414351)) (node (lf 128107668906121) (lf 9371846801737359360040) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727060930605) (lf 1004399484933111844) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 84122774184073) (lf 3228009) (lf 7010555472807673069606) (lf 84122774184073)) (node (lf 64325524299813) (lf 711652312329994264) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762974726248130400632900) (lf 1080980466318344236) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107217) (lf 1062965523153518652) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 15302172834) (lf 1144021517937393688) (lf 9003074050948594499626) (lf 15302172834)) (node (lf 103916399648923) (lf 8855364980474223640600) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810587) (lf 8322121780) (lf 1810587) (lf 1810587)) (node (lf 16443580633) (lf 7674701293364533772296) (lf 16443580633) (lf 16443580633))) (node (node (lf 8560118009301034107016) (lf 819750800632234030) (lf 7231970454783723536440) (lf 8560118009301034107016)) (node (lf 4228358193) (lf 837756400431480862) (lf 4228358193) (lf 4228358193)) (node (lf 7315693637) (lf 1080973869248512072) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 6789167512429386874900) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 6936804515414115024916) (lf 1204359)) (node (lf 33538393350181) (lf 107214866432052) (lf 8781505966376422457404) (lf 33538393350181)) (node (lf 1663171) (lf 8855392005370522796062) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 1080987063388209228) (lf 16577798375) (lf 16577798375))) (node (node (lf 14026924169) (lf 3408201) (lf 7010591500505180471332) (lf 14026924169)) (node (lf 62125695688745) (lf 123158389325900) (lf 62125695688745) (lf 62125695688745)) (node (lf 100949364644900102929465358) (lf 95665833492524) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192090799) (lf 950356289538883622) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12550627475) (lf 3449251) (lf 8707709970787567370278) (lf 12550627475)) (node (lf 135802102669491) (lf 1008889885857513496) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827033) (lf 7600878309163263246382) (lf 1827033) (lf 1827033)) (node (lf 8892402629997261095088) (lf 6493992579054663139336) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 26940786663461) (lf 1008913529518686238) (lf 8781496952580097933360) (lf 26940786663461)) (node (lf 68723570860085) (lf 9371702681051725103134) (lf 68723570860085) (lf 68723570860085)) (node (lf 794719) (lf 9371783759039157452854) (lf 794719) (lf 794719)) (node (lf 16846315707) (lf 6936714440123032567822) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 9597689991) (lf 3162411) (lf 9445669795834234535956) (lf 9597689991)) (node (lf 61026184060967) (lf 139651063988276) (lf 9445777904215524180028) (lf 61026184060967)) (node (lf 15503794375) (lf 954855485616783400) (lf 15503794375) (lf 15503794375)) (node (lf 15638257865) (lf 1080980467123880020) (lf 15638257865) (lf 15638257865))) (node (node (lf 46732801155093) (lf 3342673) (lf 7231979450987862016036) (lf 46732801155093)) (node (lf 92487031301390908245950482) (lf 1008922877850550356) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843434573) (lf 1008906378532012076) (lf 62127843434573) (lf 62127843434573)) (node (lf 9372026984762097385646) (lf 1044951123436044330) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 999903581552459918) (lf 3539327) (lf 8560081977201117233194) (lf 999903581552459918)) (node (lf 31339772813353) (lf 1080947480969248792) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973385289) (lf 8265096203806836424750) (lf 5973385289) (lf 5973385289)) (node (lf 68727329169461) (lf 6494019600652427411464) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 57728186064937) (lf 1080956280485314600) (lf 8781695110963702595632) (lf 57728186064937)) (node (lf 4228243487) (lf 7822203200455068467230) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564909264) (lf 9371873831031705026614) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 115457138711704186097745982) (lf 7010591488410552565774) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 9740205152083657170950) (lf 3375413) (lf 9445480653445977653284) (lf 9740205152083657170950)) (node (lf 91277957943850287122137102) (lf 1144014371850010678) (lf 9003083069142965534782) (lf 91277957943850287122137102)) (node (lf 99135754527527676485877828) (lf 1144006672784982056) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16846266603) (lf 1004396184921784334) (lf 16846266603) (lf 16846266603))) (node (node (lf 12282159251) (lf 3408225) (lf 8781713118765142343716) (lf 12282159251)) (node (lf 33538661834773) (lf 139651063988348) (lf 33538661834773) (lf 33538661834773)) (node (lf 132506252353737) (lf 113254932774956) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084186193) (lf 1153044111965552688) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1466531) (lf 89620398833688) (lf 8560136020396645777450) (lf 1466531)) (node (lf 34638710399027) (lf 7822320290746845429784) (lf 34638710399027) (lf 34638710399027)) (node (lf 1007709) (lf 1008908577555300404) (lf 1007709) (lf 1007709)) (node (lf 17114783975) (lf 8560090965708674318344) (lf 17114783975) (lf 17114783975))) (node (node (lf 101716168319113) (lf 113262784528428) (lf 9002857882564526833714) (lf 101716168319113)) (node (lf 105015911243935) (lf 7379517371482252951582) (lf 105015911243935) (lf 105015911243935)) (node (lf 1990891) (lf 102262903504954) (lf 1990891) (lf 1990891)) (node (lf 70927023743073) (lf 6567779561946705330196) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 9961593105863866925062) (lf 3244349) (lf 7010555471708161441828) (lf 9961593105863866925062)) (node (lf 131403384971407) (lf 109964249628744) (lf 9003083094431732973676) (lf 131403384971407)) (node (lf 8560262138234951729288) (lf 8265069178910537269288) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 110016382146554406048989228) (lf 1004403882979688484) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 119309428007061) (lf 3244397) (lf 9445525690541763067942) (lf 119309428007061)) (node (lf 93091568025198314593337380) (lf 6715371531134182948888) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007206597) (lf 123153624596524) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192074417) (lf 1153037515701092412) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88859811120685952419553314) (lf 107212987269150) (lf 6936777509209513541680) (lf 88859811120685952419553314)) (node (lf 105015911276715) (lf 8855446045267516456984) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056403) (lf 113258019799092) (lf 2056403) (lf 2056403)) (node (lf 17248886969) (lf 7674728314962298044424) (lf 17248886969) (lf 17248886969))) (node (node (lf 90068884532267570048622626) (lf 900827139535339566) (lf 8781496956978144444472) (lf 90068884532267570048622626)) (node (lf 516153) (lf 7822320294045380313118) (lf 516153) (lf 516153)) (node (lf 6778560549) (lf 927851482723237960) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 9445498659048394145812) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597587) (lf 3244321) (lf 9002839851673342902292) (lf 1597587)) (node (lf 11068316686594672508964) (lf 113260637044788) (lf 8560172059089269456956) (lf 11068316686594672508964)) (node (lf 97926681079912863791333380) (lf 1008893186271871006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 1144046255204073548) (lf 16040911015) (lf 16040911015))) (node (node (lf 1712305) (lf 3391821) (lf 8707691955289546227748) (lf 1712305)) (node (lf 7583703085) (lf 139648916504652) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967695) (lf 109955995041836) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735759) (lf 1044957720237375526) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1548437) (lf 3391869) (lf 7231979452087373643814) (lf 1548437)) (node (lf 101717107859607) (lf 783709901536215064) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728711) (lf 8264979110216524578862) (lf 1728711) (lf 1728711)) (node (lf 1990771) (lf 7231862342004387381256) (lf 1990771) (lf 1990771))) (node (node (lf 31339370061863) (lf 107212987924510) (lf 8560145030894435418160) (lf 31339370061863)) (node (lf 8389107757) (lf 837756396002181150) (lf 8389107757) (lf 8389107757)) (node (lf 1843423) (lf 900819989354315830) (lf 1843423) (lf 1843423)) (node (lf 70926889558077) (lf 9445471634152094990350) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 10134610055) (lf 3391789) (lf 9445795896623801139220) (lf 10134610055)) (node (lf 34637770743847) (lf 100066497495094) (lf 9445804925813288452156) (lf 34637770743847)) (node (lf 15503777927) (lf 1144006672784916520) (lf 15503777927) (lf 15503777927)) (node (lf 15638241481) (lf 9372026976508780085344) (lf 15638241481) (lf 15638241481))) (node (node (lf 10268876947) (lf 3473749) (lf 7674728330355460833316) (lf 10268876947)) (node (lf 133602945163411) (lf 1144030866671910996) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750395977) (lf 900822184887795756) (lf 53331750395977) (lf 53331750395977)) (node (lf 70926084202605) (lf 1098994318964588586) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 6509813785) (lf 756694357796782104) (lf 6789203553321033809962) (lf 6509813785)) (node (lf 31339772715033) (lf 7600878297068635340824) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973286937) (lf 1080959576402952238) (lf 5973286937) (lf 5973286937)) (node (lf 16443662549) (lf 7674611221371986198536) (lf 16443662549) (lf 16443662549))) (node (node (lf 101716168335525) (lf 95668450738220) (lf 9003083061446384140336) (lf 101716168335525)) (node (lf 34638576148511) (lf 9371729702649489375262) (lf 34638576148511) (lf 34638576148511)) (node (lf 942183) (lf 9371900852629469298742) (lf 942183) (lf 942183)) (node (lf 141304358985919) (lf 7674692289463813898254) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 13490004103) (lf 3522869) (lf 6936741473815424745508) (lf 13490004103)) (node (lf 131403519221931) (lf 102265520750650) (lf 8707908145663846449220) (lf 131403519221931)) (node (lf 128106595147973) (lf 8264979106917989695528) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 1004392886789505044) (lf 16040943819) (lf 16040943819))) (node (node (lf 6715326495144419672198) (lf 3514795) (lf 9445804912619148918820) (lf 6715326495144419672198)) (node (lf 64324987412501) (lf 6715326495137909162008) (lf 64324987412501) (lf 64324987412501)) (node (lf 1080987069898670280) (lf 8322121772) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 70926084153393) (lf 1153044112099770418) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 88255274414894044227608610) (lf 954870333587488792) (lf 8707718980185845383210) (lf 88255274414894044227608610)) (node (lf 94902964506261946789871642) (lf 9371846792941266337816) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1007691) (lf 1008916274136809524) (lf 1007691) (lf 1007691)) (node (lf 16577896681) (lf 7010609499510527197192) (lf 16577896681) (lf 16577896681))) (node (node (lf 128105521225897) (lf 123158389325868) (lf 9445588747533616136242) (lf 128105521225897)) (node (lf 140200551833775) (lf 8855256897381701435422) (lf 140200551833775) (lf 140200551833775)) (node (lf 1990819) (lf 8855446063959214129210) (lf 1990819) (lf 1990819)) (node (lf 8658067569) (lf 7674584206371291693076) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11745222791) (lf 3440961) (lf 8707655926492527198244) (lf 11745222791)) (node (lf 131404458745999) (lf 1008916278633300040) (lf 131404458745999) (lf 131404458745999)) (node (lf 5302231115) (lf 8855446054063609479208) (lf 5302231115) (lf 5302231115)) (node (lf 16108069098) (lf 1004407181514620964) (lf 16108069098) (lf 16108069098))) (node (node (lf 972878684850667668) (lf 3285391) (lf 8560090982201348735014) (lf 972878684850667668)) (node (lf 31339772796967) (lf 7822176175558769311768) (lf 31339772796967) (lf 31339772796967)) (node (lf 8117540287063797563540) (lf 139646433460268) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419347177) (lf 1153051255569743955) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 96218610196615) (lf 107212987334686) (lf 6936804530807277813808) (lf 96218610196615)) (node (lf 138001260109995) (lf 9372026936926361485336) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056347) (lf 116556554731572) (lf 2056347) (lf 2056347)) (node (lf 1153056760913526968) (lf 8707800026287440527368) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 129205167055019) (lf 954870335063883822) (lf 9002866893062316474424) (lf 129205167055019)) (node (lf 4094107697) (lf 9371846796239801221150) (lf 4094107697) (lf 4094107697)) (node (lf 15638241445) (lf 9371954905720602493000) (lf 15638241445) (lf 15638241445)) (node (lf 3178761) (lf 7231916391796985692180) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 4630585349) (lf 3260709) (lf 9002857866071852417044) (lf 4630585349)) (node (lf 11068532865974057410596) (lf 123151745187875) (lf 9445615774628938547260) (lf 11068532865974057410596)) (node (lf 125357748953282) (lf 1144001175227432990) (lf 125357748953282) (lf 125357748953282)) (node (lf 1908841) (lf 8855446074954330406990) (lf 1908841) (lf 1908841))) (node (node (lf 3422724115) (lf 3408207) (lf 7010609514903689986084) (lf 3422724115)) (node (lf 132503030849705) (lf 1008919577168183374) (lf 132503030849705) (lf 132503030849705)) (node (lf 8781650092566125297862) (lf 123151745187884) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773485231) (lf 950360687853895722) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 120958896783508) (lf 3506557) (lf 8781713119864653971494) (lf 120958896783508)) (node (lf 7010591510958326464662) (lf 8855220865286147522584) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023647) (lf 8855337970971087274030) (lf 2023647) (lf 2023647)) (node (lf 16577880243) (lf 9002749773083725561864) (lf 16577880243) (lf 16577880243))) (node (node (lf 57727112241161) (lf 107213658357800) (lf 9445588746434104508464) (lf 57727112241161)) (node (lf 1564735) (lf 954849988058644510) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1008906378532192310) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658419772) (lf 9445480641351349747726) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13356032135) (lf 3457327) (lf 6567788577942053109796) (lf 13356032135)) (node (lf 61027123585067) (lf 954863187500105782) (lf 8781532989073698357310) (lf 61027123585067)) (node (lf 44535120453641) (lf 783718699239850024) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789159081) (lf 950352988990685192) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1237015) (lf 3408215) (lf 8560226089090658467876) (lf 1237015)) (node (lf 1089971177395601554) (lf 123158389555296) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12396716465226540220488) (lf 1144016568389681196) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856913489) (lf 1004406082808283184) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1335331) (lf 878297595049787416) (lf 6936804527508742930474) (lf 1335331)) (node (lf 3825541145) (lf 837753098675372056) (lf 3825541145) (lf 3825541145)) (node (lf 14564368537) (lf 927841584031383604) (lf 14564368537) (lf 14564368537)) (node (lf 8523800631) (lf 7010555456314998652936) (lf 8523800631) (lf 8523800631))) (node (node (lf 97318121824393) (lf 107214597963820) (lf 7674674294856513683506) (lf 97318121824393)) (node (lf 69823216705567) (lf 86866519293982) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925349) (lf 1080963974449463350) (lf 1925349) (lf 1925349)) (node (lf 9445881521099733975230) (lf 9445579720543152078862) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13490135177) (lf 3522871) (lf 8560054952304818077732) (lf 13490135177)) (node (lf 105015240155279) (lf 1008908582051905594) (lf 8707908152260916215888) (lf 105015240155279)) (node (lf 114912455598217) (lf 7822320299542938452008) (lf 114912455598217) (lf 114912455598217)) (node (lf 9224444023324234301610) (lf 1004393987374891044) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3825410069) (lf 3309923) (lf 7231889380094826070054) (lf 3825410069)) (node (lf 31339638464533) (lf 7600770210677578252312) (lf 31339638464533) (lf 31339638464533)) (node (lf 1990867) (lf 1080977167783411756) (lf 1990867) (lf 1990867)) (node (lf 111225898279995991730552880) (lf 950367286131720252) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 11275640994) (lf 1080971123154092056) (lf 8707800044979138199594) (lf 11275640994)) (node (lf 105016045559987) (lf 1080947480969445400) (lf 105016045559987) (lf 105016045559987)) (node (lf 1827037) (lf 113254932774964) (lf 1827037) (lf 1827037)) (node (lf 16577798329) (lf 8707709954294892953608) (lf 16577798329) (lf 16577798329))) (node (node (lf 8560118009301034123428) (lf 139648916504620) (lf 9445795913116475555890) (lf 8560118009301034123428)) (node (lf 1144019321196298414) (lf 7600896314765679738910) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 7315726437) (lf 1144016568390221882) (lf 7315726437) (lf 7315726437)) (node (lf 17249067233) (lf 6936723450620822208532) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13892968591) (lf 3547567) (lf 6936777502612443775012) (lf 13892968591)) (node (lf 8781505959783715651726) (lf 109962102538312) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12249052440094493458500) (lf 1144006672785571880) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 69826572574799) (lf 1062965521542905892) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3959676955) (lf 3408241) (lf 8560118003799113007142) (lf 3959676955)) (node (lf 34638307680295) (lf 783709901133545496) (lf 34638307680295) (lf 34638307680295)) (node (lf 729159) (lf 927837185984856110) (lf 729159) (lf 729159)) (node (lf 141303419347121) (lf 1153055659991761012) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 127005875364007) (lf 878304192522305566) (lf 8707691961886615994416) (lf 127005875364007)) (node (lf 9224227824150619963546) (lf 756691602306826270) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321741) (lf 1144037459110920244) (lf 6510321741) (lf 6510321741)) (node (lf 1153055660596461752) (lf 8707908112678497615880) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 128655344099490) (lf 1080971124630487086) (lf 8781713129760258621496) (lf 128655344099490)) (node (lf 466993) (lf 1080950779504328734) (lf 466993) (lf 466993)) (node (lf 16443547845) (lf 954876376337989708) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 9445525680646158417940) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p35924 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7447ba85e1036e3ca4304818d0fda111c059814905560aa40b385fd0c063ddc7b7840925963cdc95b864902de16ec413891311b94b2e93d87ed088e4b061a6814903fd4afe78280a302ce170416052a18fda111c93fc34d07393cd60a492be9c8f0d341a88f6706120af415d871d01463dec1748f049c87028c96c4c9d922220923f6c1431e52057c0db8f53028e3d340a28f3702921fb478280a302ce170430082c11ef60d9416e8f5a92131da47ba4447888e057a483c1490c020592474c171005a3c0a239c4731049111e2238f4d0292059c3008f7b05a20b5c7ad88e1822e3c123f5c7eb10511fc62dd87f111c1221e0a482cb25912206103821310cb4b3479b47338c9207ba223c7331e0a05240b385c124ee0bd43008f7b01460b040598f4110ca3d6c1b2835f1e6e3d9c22383ed1ea5219616e83e71ea60c247b348638c9e19442bc480b823615e23f9c82512222112399c7331e6e1fb60a481610b7e18047bd82e91eb60d940ff473586ca0d02399c0b31e820524399820725cd1cce17d8f7b05c63d4c0e88f7503d202cc0db92b7031a3d040b085fd1eee192436681ef0d1720bc3f385eb908a0a6a239c7e711c6188a223c1e9031a02cc7a08149036e074479492b71eea18240b788270fd220c40b385fd1eee192410381ee8167052496a8f5325be3c1496580b2887b244c41840b3816606d40af441b82120df2059c0b31ef60bee30081618292059a059cf29029202cc17d8f75039a058217dc7331e9a0bd496a8f5305f23d9c17e8f5b028618240ce82fb0f361e5c7bb8f7d0bfa1bfc33986450c9a194c7bc8f37047602247818067257a209c3f4883103ea0e440f842fba5aa3d4c0ce86090bc24b7c78284730c4e10ec2f58735120e1f9c41282fa85fb052496042fba5aa3d4c2f092df1e0a067430484730c4e10ec2f5873512161fb4443862305fa0bec17c87251c8e390c72287191ede10240118447087a106c28588c10fe6228449492e90d1632743348f768e33102c301841e8d1723cc46d86b30c1217840a18e470bfa19d4322864d0ca616ec7bc8f371e6a1c6435e92bd0f5a1a2c23b848c8bd7138c2728f6f0816180c21044738bc24b7c782814911ca1fa4484873509ca17aa1a0c65303fd02ce79492df1e0a4b54059818d039a3dd42f0860908e6138c2728f6f0816180c210843b0c4e23a43f68865068111ce794814908e617ae9508f6e88e702cc0e68f750c1217840c6814325be3c1401185eb0d66188c47188e50fce1fa4412880b08e6001c05a45eba5be3c140118411081202cc0e68f750c124b542f0818d028617ac3f3882502de0d0443188650fd21fb4441890911d2106439a88810c450d061a08f5291031c9496f8e4511023ddc33392e9193922062fe86730c9a194c79a45eb8812178444088e3120e106c311927f0e6902ce96f8f0525aa3d4c0b18f6f081217ac01184e525d63dd4304819d25da1cd405988250fce2204471841b0c461acc93fc6650cee3dda059cf53033a18240a18f0502de11cc1108007054a1acc31188e50fd2202c93f80b2a5db06743048143120e24243f387e9104a23940b7862304421acc15252eb829205862fb8160a5d3163427e4861922220ba399c14325be3c1496a8f53013e1c6c17b82af10961f9c483886102c63dbc2f584e50e65218696a8f5305ee050c38d92df1e0a027c157884b0fce21840c68341a4fe0d0296fc14925be4b9e7bb92e58bfa059a971c16f055a4b86413891310994b7e96a8f530292059c3008f7b25be3cdc97182dd25c14b8e7bd81171eb61e6c1068ca2a5c3045c7ad52df829249ec96a8f5303fa094c1f78f66a5bb14ec96dc58d09f122164868884a5b31c7416052d784a607e296ac1c902bf05240af41638292180c0b152d3921a2072968c5e900420572967c65d03fd4b361b28f5aa5970b8c964cf7b0c02059a963c6530cf14b161178f79258719640fe52c186be4afe15e85c102cd19ee2c485390b5119de33b85bf0cf54af60a2802d047205c2408c92510214aee78c8f5b05ca3c1279fc14f020e04241604f3b805618240b84f339e663cec79f823f1e8d3cee11482251ed93cce7978f3b04663cca95cc6530401224e4818892a56f3ca47a082231e6d3dce2cb854109a216a203ac07525613cd679a823b1ef2110c7b94f359e6e110c79a52b58336063c78d52b38b2e150c3f185aaa563041409552938b324a4a957d07708f641ca956c46108ae14a2955c65b03f94aa632a86a68f1f1e443c785daa54f4a3c00c44738c1205ca236c4730a2211b2952c40b09e617fc21152a382924a8630181668cab195c32a8578a53f041c00c529d8a9203ea94dc8cf0c57246445946298c5616c431452999232233a94bc47708fd229633f892d09161fd63fa88a4a52b0f3c1e58d10a52710b425248a98f1a1f02357c65904011ab635785c70d59130e1a3854b01f503f60fc81fd0212196c32e857881e703f428a80f286f7111420b84c31106244c454437986f615dc1bc466d8c9219b2948c6070c961a22947c0cd021604ca946c27503154a2e086812ca5130cb41d082a906094a1e154838705e14a1620484bd0976105a941c6bf0d7248a2940c105025949fe78280df1ea549f67bc8f770d763d0293dc5d30b7e059a93cc145047e0d440f7527781460afa93ac14102b1) (ReplayFast.packedGroup 6 0x8ac185814f25e6220493c52f384560c2c0a785c9057949e67a0822b061612740a780031e3205047248189038a3dd42f292f31e6e080c15e82bb0e2e1c7405380a501463dec782802105d6055440c8911105e236c0058f7904e609d47b381331e06019c62483a507422ee2005c64b0c0e002a723c0031e32080c185814f109a2064488882f1c8e019c781928d04e23de47b3864b24f14bce115830b25cf053c15e85cf03fd391e0018f19041e05040f88c490c960d447238f78893b08840a7849d0316003c01c82c31e06173c1138808893b08842e3861704023de41148f3684573d040a78f29093a088495b822f04563de47b3865906de080224ecf4100063c640a0849d122220644268f5b0e6a4bb49738158a5db000c78c85ed25da3dea39ac14f00063c6410182111e6e1cd47bb52ed80063c642f28908a5d3000c78c92e780422382426c14f00063c640a08385041e239c7bd871d109a4b9c7bb85e902ae056495d802524ee028c7b784f3098602f2973c14f0e3a21340018f190282391472485f925c605540ac92bb0bde179493b8f6f1eea0c3c20584f3255a1082971c5f900063c6401280211ede3c1420584f30845239e0a085ed05ce055a24ecf291e8212744178825029e000c78c814105ea239c184816d0b6a182c7b38005005a3de478192e303e23cdc32c826f25da0802971c14f00063c6410782031eb63cdc1b2826f03f112767948f41029e000c78c849d05764b9c0018f19069a0504970882f104a07bc0f685b5000a05c224ec82f1e523d040a780a7014a028c782849d25c60af42e7871d1ef64ba40ff80031e320504175882f104a3cdc97881ef03e2182c00280671ef205b47818e49190209dc7b383b7025a2e4a974c0031e32080c0ff8f36a5c7000c78c92e325cf083c1018864a5c70d340018f19028207bc970449d80063c6441788251e523d040a085b502de05c4002802d1e0612741a68c4925c33cdc1b792c586ca4ba47b34c498282080c0f6449d8c8a000c78c80a31e0a02940538f41029e392415e85c90e3e1c747bd82eb258a3ddc24e81e1187231240ff8f370c963de413b8f67076e04b45bf52c58c8a1924962880984023cda24ec6451c8a392497082011e6e192c7bc86e30d56127440452e180063c640a0864503fe3cdc32582031ef207b413b83a11ecd4b1632486471e6e09bc7bc48e780063c640a082f506163ca40c7816e9103003c15d484d861a029415f48498a7614a2422c71f10131dcc29447e98be6190a3f3c7691ef51dfe01f81888eef0c2c0a5871d0eb20afc00780a5031216e630d852885ff052c0018f191eb64aec16682e71e9a3dec185871d24ed0bf638e82bc81671ddc289877e8007057c00181b71ea602cc1ff8f40855717f40b0400b83e2002c2dd416790922434473410f8c9a19ca004c10f0031000e0598f4100060fec7ad400380064b14004830905f900260598f4107e23d9a001cf4d109a02cc95b888105563204794815f031a213479b814501664adc96281d11eea182400188310fd2209c0b782ff1ece4af4781882f0fce21144408f4104ee3de4360829a80073ca40af92c503a23dd4304884d01664adc79b81451102063415581490b720d4c1aa92e31eb63d9c97088250fce202497381f10006002408b81671e0a180c30080b525e63dba973c84d1e6e052432492e6a5c33ca40af92c503a23dd4304884d01664adc79b8145110206340b892bd000a3c0c0f88277259516e60a281ef03da16e4002800902e24b8415852f58bee0582979c4e51ef54bc60a28825105e05c400281f0a5cb0d7c1ce52c58166057c0a492c503c94b367bc82771e054b2e3258f78a593099c01c81fd0b8e062a426c149109a4b162fb8166a4fb194c339484da4fa21347a9815f01663d040f2826525a949f6440815f055602cc0a492c51e5206ec0fe86530cb249f496442ad82860bdc15652c184424b2c0168f67259a05c2426d2e50cb24b0442652e582be07447ba80b325ca3d02977c71d1ef521360af81d11eea02cc7a0884d25cb3de436088810556052465092e50e1d21364268f4d02be06dc7948881055602cc7a092c504da3d9c64a92ed86ca4ba61f38f5aa5bf17f433952c591020aac0598f4102924b14640484d82be06dc794884d05fe3d9c0e88f7511020aac0598f410292059c2df85fd03fa3ddc13686cd25931c3c650439b87363dea426c84d02be06dc794814305560524156871b259121360af818d036e3ca40e88f750c1221343f4882725be02cc7a08149258a057c0c681b71e5207447ba8609109a1fa441392df25c722041558c8087371e6c1cd52df828608840b7817105fe00b47b3826b1e0522060af818d055602cc7a0814902c216fc2fb85fd0c023dd47bb8f7b040e084c79b8f5b03fa07fc110834d11020d847a68f67028e1c6c96f8f53036e3ca430482ff25c54b7e0598f4102c217f47bb82131eb6081c79b85bf029207fc1b092d587da3d9a966c60b04da3de2965c22102860be40b7816d0c1600b47bc826f1e054afe30386c10c454a8632d8578909724444254e4784e63d9a46ec40b0845221e01f85288fdb00e40c344478d5e3de20b2c14902c90aae0af87ed088e0d340a482ab1ea6221c7a682fb1ef60b8c95f42ab85f61fb422381491ef60aac7a692a11eb6391c9658f368557)) (q (ReplayFast.packedGroup 6 0x3ca44048f74911321341b78f3701123c0c1208f790dd219da437c65303f921962a3852882ab000c78c8141083205549748f5a909b3d9c422c00b07de3d4a419c14f03f120c637d8676903f00e40c544c38196130a40ec54b0e8a1dea406c00b1ea6000c78c82df05c23c143f38f7a9013053c18d8613038209640c247e7829e390a0f9c64b03e51cce7bc8f030cdb192c120806703e1096e12d861303821fb220cc0031e32050420c4231805a08e40a0873302e216c42da81570cda08c2399c141104a209c4888913103220c40ab85b3046110660ab88e702aa17a47bd92e31eed0c3e05182bb829e0aea118c067047207c20f9c23b0c164bc20f7c64500063c640a081f303e20d441108f6706364bca058c58909f1027601f81868017002c04e83091011002e04e830b1e520c247b380b1056a0d3400580031e320504976836506d20d9c79b8237046207bc7bb87331066243440e811700063c640a08f0500424b4417581591ef6065448441ef822e000c78c8e451c923c1418780211ef60bac0f74231813a0c247b3830b1e5202c41b28f37046e002c1b38369056a0c340018f191c8a39241058f77022e3c141878f7b05d63d9c72480890cee4a2c78182a125f1027605880031e3208c47bb809d042a082c432409d84623ddc04e84e31ef6000c78c87e700423c1408b8f5b08321e6c65147e7813a138c7bd80031e321f9c20c92f68fcf000c78c809d09c63dec2f680b1028205743f38f3706ca0dbc404cf5b07d23d9a3f3c819122220bc1188f7700063c64058834d001605043ccc64903e61e5e033877781123c0a336c8611031138e0a7871d057d111e4658888884709540fe4419829e000c78c82e725de0afa1f5c5f10ce10e6e64e8818848b06f412c82a4846302740a782bf016b17042e78678813b02c4005814f00063c647228e49001e029c05280a305723c1404e80b51eb60d941af83691e6e3d9c10582311eee0c3c7bd80890cee4a2c78182a1024a0bac5d440b58016053c0018f190412085479b8f770ca607f41508676813b000c0518f0501620ae404e801708324aec1cd8f77016a3dec2fc80031e3200840a0884c816b000c78c8021028217b40ae881f11ee203412280b48737028c001841925763d6c78280b1069a3c640a092d1103a2434437839b0146000c20c92bb1e32050478292d1103a24344778f5b00063c642f480b10ed21d947ba8f7d0d921e6433683eb1e6e0dbc7b3441980063c640518f05004202c415c80a7001e0d34005814f0282391472492ed06ca0d7c1b48f371ece08c40f782eb1ef60c3c7bb87331066243440e8159031a1da43b58f750eee0654794430f8bf21cec2c685790ca219e20f7c0031e3205040ae8819122220bc0f781ed0c96019c7bc8f0304c63202122c4e309ca3dbc2fd84228463088411b8f29037a060a058c797029e000c78c814101620bd4184830b1ece3ca4118830f08323dd42f28609032a056440c8911104a05bc1108237048a111c79b44198fce08c40018f1905ce4bda187c14f00063c640108f050146045c96c8f5b05ce3dea118c0b106163ca41848f67061e0c3417a8797029e000c78c81411c8a392420c82c125b217042ea8f7b0bda08c40ae8157004a06547b78f75255a107a118c5cf00063c640a08819122220941188f750c1206540b78221046e2022118c81f11ee242c1188730883302c41858f2906123d9c17a87970016000c78c8141002e027405182b71e0a00844228f7b0832213639d84e3016a203447b881f25da057220cc0031e3205042df85dd0be605747ba88190c1206544888825083121160018f19004205042f6815d1032207c48888f7104a203405a84e309ca3dbc21185bf0bea3dd43048195083310640b782371e6d02c63cb800b029e000c78c8141057a0aec2e085d50e3a02740518f7b1e0a17b401082eb02ba206c40f891311ee239440680b50162138c27280d91ede0d2c210818d03ae06f421d8f751e5218243134797829e1c5e0018f190e2e3cdc10487308e2f1c5c398c39d1eb51c5e0018f19042a0d047bb4419829e08040018f190282088412a88e886eb10c400c42318e2e000c78c85ed0ede1cc43cb8f7c84571024272841880173d040018f190016063c794818d0616053c0d28f750c26062401e803f001e39147248845057d002e7a0814f00063c640a0822b061649e41a6823104424b1479b820306ea213472381891eb607149768f7525c21c5c38e8f7b11c22064488882f11b6312400580671ef209d478148e180063c640a088e102ad4b860018f19040608840a7814124ee4bec7828f79004209d40ac8f031032019c488882f03d921360018f190b92185c3098f791eea179497d4375869a00e41ba8f030e3a21347bd52c59e8208ac93c823104ca4b12118c34d0616053c0018f1904620dd40c1818b038a185c7ba8f790bca4b8497dc14f00063c640a082030452192c0f78833121a20740ac802124ee3c121bac30b05ff053c00782be84630d34185814f1c92172438e818b1ef600f401c8f03109a3cdc1b2836f06ea0bfc7b3813304624be60928ba8909b000c78c85ed0282089c101806703da20cc486881d109a055c97bcf5b11c30bac470527984560c2c0a7927925ee1724440c88103154bde0a7830b05794bce0a785c70b9e062c00782c2a4f3) (q (ReplayFast.packedGroup 6 0x1e341e987c4984301f425044f989b613e217ec2fd0fbe30c43ee8c330b3626744cf813902762dec5748075018e152c94092b10f720f6c03e8c21054a23d4616829101ea12d4341808f235113d626d84f491ab235c46a4c358c9a1b8c1f542fd85fa30be2a5854315d204ec61842fd8b3626744cf82fd186204e409d8b7b18922ba217ec74505fa1dd42cd85ab0b5e134461a85650b1213546148c2b0cee1ef46178c330cca104c30687d70c8617d492d52798b360f6c34c87c2905318cc4144f7985524742351c69f0d46176a17ec2fd186e166c7bc8c310a861f7c4734f7982723de45bd4f7d8f0a0e2c3d04f7b8552471a7bcc2fd186e166c4ce899f02762ba42a58c49818e01d49588c2791ea308e04380f492131a3434885da91df152c07b42fd85fa30d2474c6810f5d1e66198830485fb1c944748c2705fa1e6461748258a9620923ccc58509b20e9c1c58799109a247c28088d7117213ac0558585122e30944778c3102722dec09d80d315d2152c1a380f685fb23a461382fd0e4a14f42c68c23071e3de46188597189216ac082876516f6242448b8c25026a2ba405d88249ef3163409c8b7b020a04ec7228ae880eb034403a48e991d2308a485c58b023d23a64748b7b121630bc3928c35072a04e44778c3090bf21fc42f4f6f872a1e627a9c5470c761df27a0c0c501920062794c8cd1e0724944914e478b261cfc1d687ac91d330d44858c2f11d21c94086859d133a267c723812f251600dc724c0cd0031391e1e58c25122e0e54611490b8b1a04244854e458176047a721c5930e7e0f143d64c8183ee176a485cc35189230c42c08c230a7a1c941ca8917027230945bd859d121622045bd4c498b2e30d4611853d05fa0e542d485ab023e1d843b280bb09e62ba419d91eb23ce3dcc04a8c2908923d4261cc5510f4123de1a5877c85fb0bf42ce859718722dea17ec2fd185e30d429e83850e4a163447b8b7b1892309409c8c310b561f7c61b8909122d312617e8c2f073a23dc5bd858d186a14f41c28725121630dc1e685b50fbe30e609c8c30921704e461885a90b56242c4918925122a24243cc490b8766165439984cb185923de17e8c2f0b1a30d439b84db0e4a26744858527019a034c15f8c251212041461a8385133a23dc1ce812f122e30dc3c687c5070609bc07e49178e7e0eb4426490b986a1c9494088f71213161c61548f7873e30d41c2839d07a60f2c61b8c250e7e213217ec3850e4a26744cf88ef186204ec09c8ae916f6152c063859d020a01d494088f501ee0d1c00c84e101520d7c17e48f5816e0062477c8e90b2e162c2a185a90b561f7c61a8c3711de0e7c1d683b3184a2dec069928091df1f7c61b8799123e235c45c89171232249c2c984d9109a1ccc2808c2d09ce13146148413185523a62c28c3491cf162c2d548e1885a11c246dc919122d22d645a87a1121e246a459c2a905e1223e45988899232223a440c3cb01a64a2a426c5930f061f343cc87ad108b245c48c89269067031c07b482fa532245a414c7450b3618b42ed878b0d1a1ef2412c0cb01ed207e26d87390caa176a40ac8d71029203649288729013032c3a883228f331f343cbc7830f411dfe063928a8cf7165c33d47358a7a1de20acc02502b11cce3e387e30fbe30cc61a8c370cfe1e0c3d7471784d24b0a30dc04b0b73209448887f68b6b1e342d9c7510f7d12762f086228833052c30d877e813b052c20c83190a52186c04e441982960614118c7470b71080632985f10cf107fe32c81f3829a07fa0f6c6e90ce5055641487a9121a23d4343400b80063c640a0800b1ea607b47a081a10e2e203439a81551032244441282011e5210644228f6703e63cdc13592c11e0507ce4228f67083208047948717101a1cd40aa88191222002c7a980031e3207b47a081a103e608c4966441980163d4c0018f1903da3d040d0820103ba1e6495b8717101a30e2100c717101a1cd40aa881b1226239440c8911105e07b47a0800b029e000c78c8141108a3d9c18d849d0e664bcc3cb82011e063cdc033866d03e23de42d985b50c92185c7bb818508320fac0f34733908a3d9c38b880d0e6a055440c8911105e000c78c814104ca09cc13887331e6d1e5e01c879703ce060a39ac1ed1e82000c78c820f0e6a3d6a3ccc8330e2f002c7a981ed1e821c5c96a47978c26207a3bbc6b30ced1cc62fc867882ab002c7a980031e3207b47a081a102a91c5e1af800b1ea63d6c0f683f71e8110660058f5300063c640f68f4103421acc37186231ee907be12992b883db053c0f68717109a053c0f692d71e6e1cc440481ed101a106440c8911105e21340f7826125961e5a0f7c0890eee3ddc40481ed101a106440c8911105e21340a780031e320504781806704623ca418d81ef0cda3de430b86e90316003c16185c10ce91dde40481ed101a106440c8911105e213432487770f2f000c78c81410442097c0f880671e051dde3bb8649101207b4406841910322444417884d029e000c78c814100ce08c40f88f2904820c6c7bc8617110107b6404884d00163d4c0018f1902820d341b7835f1e6e3d6c16c820908322064488882f03da1e647bb41ed909a0dbc79b80031e320d7c7ad8209069a002c7a982d91012106440c8911105e0504444879703d92026426800b1ea6000c78c81910352) (ReplayFast.packedGroup 6 0x4d1e03085470c824c8a9a2cc2f09154d0e20984e908fa226644c88b6a683124499fcc2f0f5d4cf6274862b119e163a482c0752679223e2c18413111e13a2444c7f51209113e227888908f94cf60458e491e994cee3c187aca67314547a653378b1a4cd627b84f9266717fc20f53318d061242997c543265b162c2d45313819a02a22ddc6170315003600685baa60f17d420f52e382ea0c9a964c47709154b0e31c841ea56b155c3d152a78d020f0c3d8528d8cfe122a943c64108d923a63c188e89e7717d42104ae98e921dea492c0d5006b00d429449198bf217ec3ba852308d1244e2c485a6819f033c00c4911895e1994487c47d0916227444a44538a96114a40fc737103d0dee204837a921b167495340fd829a03f2481c549260d23ee39f92e290531f7441448f3865a4a1a476c2e92625237e2cc8ae882b317bc0ac48d7829a4b220f7c14d03dd232e0a692c290ff066495a45a3833e3cea0b6c14302d90abe0a5928c828f051c15742b1828e0ac20b8c14302e105be0a1816e83e305140f841f5828a07d220bc409082d055e0a0815682bb05040ae448d8b221232275c4d909d5139e26c84e68b1f163c2d147ad8b261eb2093c595024d1ebe2c987ae8f57164c3d547b38b261eca249c591092512462c8849089171644245448f8b22123a0adc14102b521b643f886c90af21fc42b455d91ae1572461c8d711851fee48687fa9107244c441481b9226206a44cc903113120e648188388a17243c2854853921e214a460c9191181225e48c889690a324644284837923220da462c9251189219e49288669077249441d487190e223ea464c87111d922be43888ae911721c444548ad919622b2402c8cb10091ff646587fc918f24444794801922220022ddc8df0b751576464855c918b23142ae48c1918e1572285c8c10a15230e461850a917f22fc285532b8c1205ce0a181729853163c61452ff820a4be6063812c8f63164c3d852b18a964be2955c54925fd20961a388248cdb05143364423829a108a3f6c14b0fd91c5e0a6871680eb167403a4f4d8b3a4ac278cc14d255522a62cd88a88d5f0534357442188161082391c4df0e4502a627080a88313052c0c4418b8296062a0fcc14d03f116b62cb85ac8b53165c2d445a78b2e169a0c3c14b030d06160a581848307052c0c144fd89b613f227bc4db09ed13ee26d84fa88f3103c23c441d8816107220fc40b083d12862cc84a08b5f165c2d74439881a10e20fdc14d03f507f60a681fc89471664251449f8b32127a252c5990949129e2cc84a68f8b166c3e247bd8b361ef23e0c59b0f81000e0018f188017002c7a642c1829e0b02161c14f05850afe0a782be857b053c15e5277829e49da098c59d026104ae2ce812a825b167409647bf8b361efa3e1c59b0f850d060a6834084b7052c12d52cf829a4b3a947c59d251d4ca600c88f5018a03d2616c58b18594c9e3e388e68267167409952818b3a4a02992c59d00ea021c00c80cd25614c8e21684c708e14c8600780bca63f18ec3ba531d80f64c6e08683cf025f167409753198b36034c1ec9280a62f163408f931581720062229c0f701e6149c021877b0c3e114a989c2e305d64232988c2a921e54c3e22d8528a613165c2a387e32611226e48f88d711354c3645c891ea617109c94b84511113222444b488f911e113a984c4cf0b5d4c1e269805f01ea4c1629284708eff165c3bf530390fa101a980c80d080d22464878890a5ff031c02f80f4a5fb12ac6694923924a164c49187aca5f71e1c2c983b90e7e1eb297cc749068e1df2616c597185930862ce842d098e30822d9c59d07b216ca446c89d111913a626c84e88b57165c2d552f78ada14a2979c8fd0dbd4bc63be86110a511fbe3a28778801b003446587eea5df017c269809a8b6b166c2da52ed8a4a03d245cc8d711714ba62cb85450b552276492889c90df053443752e387864b42970cf0311f94ab63ba92ad10514b762818501060d24064818900a5b71d1c3168774a5b30f4c2cd877ea5ab16743bf528b8b3a4a2a421c87f10854b460b58306907f24ac481883e8643236c43a431f863e149c19052cd871e1e82965c0bb019614fc07b52c58aca159c1be48818b3a2202960c077013516d61e685b4a577017c94e52b980a60062722c59d020a04ac03a808f11ea03d242dc0ff10b5320626d92dc90b70c141ad885b10d324644344c3789b2104c2734c338f06390a42cc92510b122f62c68e448d3f1a7c3a5474f924a22f4285474b8e961d3c2ed4c3189b64b6a43ec87f10f930be49588a39206228a616c4d50b5930ae2ce83d3251530963c78c2491d3164c1e388e8985314cc25e85a2984f137c2bc4c2587920df41bf82b519012dee02988f491cf165c2a188e695d31334252499f8a96309a058c4db01612676173908a914b0c1442ec90f10b9203e487880e8e671d1c3a185da85fb22945bd82fd186e0ecc09a813915d230c42a585970b1616ac39985a8914b0bf461b859d185e267c4ce8c310b1616a4452928101a630941d68732914b0e7c399c4a90fc630cc17e8c370b26132c7b98c2d185230ac399842708ee2292406c80d1245267e2ce899d11ce30c24cec99d02762ba24cec99d133e309e082859d018e04ac03a8c26a56f1e2c3c485daa55b137c3c48722a53309048c74c498b36)))) (q (q (ReplayFast.packedGroup 6 0x52360718046a917182c0b853df80ce4f7a927c171236f18948cec8c9105945ae30b87eca2b3152c3be430385b60b7c8554225844a4674899823f236d08ce1af831b05790896112924f04524562112c225046645aa180c3030a120c02a44c5470a9601929f3c0e727cd521e13381fca90b080c93ac01d24e9108e3298422a7bf192c114829b27be07c2a40c02d2901520e13781fca90318243f9c22d05361fcc0b8547f809651f644587fea00351f480082e520f951f616782cd1fa151ee34287aea8f3109c258848ca37f2a2c54480189c0751e4809909305a646fa6f6cded1bce12c47015479a8f2401c16f9082a8f30b1c1648fd6a8ef51dc16f82c9210d51de84b82d32381378625d8de0a8eb12bc2598de49bc312d425e8de09bdb12b425b8deca8e740ac86082df23f551c601880e700c911962328f3a8c6b017c48180f50c6a149446e846a913314bc44c546f8be217e43ba546d8a6612c42c7546b8a6651a62c0858ea7831e1c9e05467896a19fca3287ab0a0214142c7937709155196495892d1146235424584ff0b1d4dbe33f928d0e7e4dbaa31c0bb0b1a14fc27b84f90bfe107c02f939aa8c318e43bd545f8bea119420f545d84ae07f2892c0bb09ed43de48088d29e47110c6f34f0b9e4606940cd81b11e153c8e87b81ab032a3c8a87bd1251e1d3d3e7a7914f214a080c8c54f4f9e9e0814107905e9e9f41d4104912e9e4b3d3c0d581951e493d3e87b81931e9d516e05182c2a8b3022404b84a0a8af06540cd906ca8ab5154a2b90b10426427aa2bc20f04224832a2ad06f233208548c25175a2ea460c16582c723720bec83d42f39176215c1795453a0ca43441039078a33f0b5481c515ba2b6467c1018207216a0aac92654519a0607ac6a75125833e40f20e5c1cb02bd414e829912522e2080c8435125840e082c8345053a27644941089052a89f513ca28908905c63f3aa28c2e105be402aa27d1c320020bac83e544d8bfa0592157c617055d512e2c485390b5551262bf858ea88f15fc25d858ea88b15fc25b858ea887052c0a481e0a883172c2e886aaa87f16fc355543d8b1a13d2a1dc681233550e62ab848aa86f0af4390871f0f7d508e269863f08e118760bc861ca51f4a3ca118133121a15d421a84a0a86b194423c54338a7611c2a18c1fd0cb2194c388542f87864d16342842708ee4d143d9542d872235f2a15c5f103c14c5e94f9316a853502ca118130a84f1d2c3e1542580ee0062a11c0d100315086083941f80aa0062a0ec7850f41506e03a940b00311a7e3df869f0f814c9603e932501355066030809aa82f232441154158136134c20e5413821a04baa08c5150a4a11baa07c43500f21282a06c21120b14fb603093eca817042c066812ca8130b4418253b5a76a105a989c10b2625501e082811ea80b1894a01c04b28031ff447553ff913a12b49fec477091d39260688e48a51b12e423b842725194fee03d812e8b5b132c2d645418a8213442d753f98f0a19943d153f78a82133c2d753f588f215e29e9d3d3024d22662c1841311314fce2ae891e90ab07e40f9826f0f161f12178c4eb10aa0bc29f8c66b0f454fbe42a88b2a7db18fc269846ca7d7080c108820f22a14fa6104820b23194f9e05080d6a7cb01fc04d4f298f623ca42c7460f8c22183c29453e38d4e09f29f0c57d09d505160a2820302b148e6104820f2269267691c93e1133a47429f0c2d105aa42b291cd0d927c248e2491c9230b1d4c3620984e89ddb4c343cb4ed38e3a49da768ced31dda39cc16a8ed09da74f8c76982e71cd54f8e16882cd1d0d4f8616691e290bf217c497485591722152459c38f1165229639f88a512514f7e21e8846a7bb018c1a180cb25394f6e34c87c29247248c46653d98a8e18ec23453d7856a1cea9a1c52f26854f5634087b0a7a7204c24847ad8f0e0ef43d653d1881e15e29e7c69911514f3634b849ea7971cbc96653c9882648529e3c60d256d4f160be8018a78718342f985daa7830ef49ad53bf82ea077a9dec5f9277719342ed52cd8f0a4b329dcc6410ef94ede0fb837ea76b222c41153b38a8a4ea29d8c63d01651a76350869d0bb54ebe2fd841ea75b1d9407953ab887214a29d4c58b0b554e9e72285a89133139c44c8484a74b160c94b889909cd4e8e3c288c4a743030c619939f8e7e142c49444218bfe1082436c35b10da24829cec7df0fdd4cde05d853f266d4e6e9b980f4a7331e343e25397885a127a9cac0cb01f54e4e02f80f28e471d0c3915391884e4b229c7c54b0c7a0d243be533d8afa14b425b841326794e3603c8018a717020400c42af80720aba9c4c7dd0e8a1df29c3c34900ba03ca9c2c07511e94e0e3a287bca7031cfc99d537f8c72176a9bec60311b94dee0638f4ca6f3149c07d53779146234a9bac4ad25914dce06493289c8b031c722537187b204b29b7c8a312561ec29b6c89709094dae2c980c10e7e230c49687aaa6d3149c096536781a63d329b2c585015e1cbc275536380d204ca961c64125854d861e9935f8f1a1efa9aec9290182142a409c8a310254d6e34087aea6b3148c3be53578aae1eaa489c53912254d560868132a6a71fd448f449b8caa126c23c5351885a12829a7c42709194d362fc8672a697150c3f185aea693162c7b940cf81aa033a2d3c5430fc6169a94dd29b09cd) (ReplayFast.packedGroup 6 0x4552abec7852af955fe392929aaafb0e449f8557b8cd6120aabcd385255554aea959280aaef01f47a65575948e292400c5573a5c631da94dc4b708264a6c2c755718d4a11e2ab7c66b0f3d55b638c84fcaad7017c2a4953d265154e6392853f8a7e54e2ab4c4312a8d0d760f5835caacf015c23855658a261454a415563920221e2a93c3f907fe463404b92229b1f0eac1d28d8ea93f527ca938be8aac3101c190879eaabf1a0c9fe88890db94ff634193fcaabb0a6414b82fca7c70e1c1c58389194544ee334866b1bb944c605e811e9f4b41dc9f4913086ab3eec7c982091f490d462e6814d0ba64f8a1a7c34f22ae474c1a9920c869f0d448a8834f22750d461aa83512395556e93d81f2aab3103426e8528aaaf19a436e545384ba09643e253738a2a4dca899d453226608441019166a26746cc1059132aaab031405451a3a30e41c410a91a281ef143428d80f69d8f3b1c0c455538556079a9f2c2a1099a4f92aa8c14f02960c92aa7c51909be0b041925209a41a481c23d9208a5db1444976554daa9a0fe41ff9192aa9b460c1fd91f2aa97552c1fc83ef07fe4612aa5d54b22f20fec8f2554b87e20fa48bb554988620102a93c3a52a4d551e238846b0bea2372aa2c0bb155a2abc47a48c1924e21a41ad405189b2160c460404f809e00040284c2f8cfe1ec461793fca74703fc9d15543819601741a180faa5c70f5c3a880cb06864b8aaa0c97912f60062a9fc995132e0062a9ec0c900b203d2a9dc5450b1602542d45539817630c2945c3cf25154d4603f84c726a154de332866b174554d603f86a5094954ce06983d5250154c633f84af0db950662699418aa5f132c2d485110a2a1284a96c57502554c362c1930caa5703440508018aa5317340a5814d0ba61a9c13d552787420e9c5ed548183365202a33c7cf28cd4fe62c393f88937158c24d488f8a5e223a48cc5f112313b1e0a58ec69bdb37846f65475896a51d2953c73f254d5456066812aa90b068ca42430385c60c0a9f4c20327d123a63e488e8a9af166ca8a45ad8b1616b2a2ec57d29ad4dfe3c1937ea7cf00c49f3539d8cb251729b8c54327394d96069937082b314c49b241418282056296bc14d25ad549638f85cf0b921aac39087c4a98f14e4a6354398cfe50e43d75523894a10d400c552192021b82424c4db1091547e25884270915547624d8578921f11dc487491188ee161c488551b821a04aaa8cc0c7257203eaa8bc47728f1545626e840d0a961d14294551387164fe2a88c3a3074227a29fdc10527f5543e8af91a7040a488aa86c5350a622aba4ecc9d913ba2a543348ac6916b1cbc45a84eaaa1714f4a1e49d9aa16199433589d8aa172a4433389caaa131cbc51251258b1a4492a83c5390b1213d2a81c40f0ba210342e584cb2a061282a82c9cf13c219fc4ec52618f2615e235dd25f234a1aec930550380fe1aa424f5501a89e405c1638fdaa9ff1aa425354fd8ba2170c33a4f438d0a27fa795c6830cfe281a785c4d329e521fe7858f4310fe41240d18f2aa9f7102c206854908dd0dc61b88578a9f353dc8a18211224d53de101820b22fd53963a894e4a9eb53d425684b714e553d654384b114dd449629f9124a9e7102c206805f0a9211aaa78c4cd27994f2625593c88c6b152431a53cd881e10349e64f439e163d0c83a819321d54f66205840d27b153be0e692eaa9c71f6ca7154ed8a7a53ae2c684f6a9d314f427b54e78a961374206874929cb032c29454e38bb61f5c55f54e1826a263aa6fc7490f85537629e811709ed536e3ee9382a9b3043c338864f0f79535e296858ea98f162427b548382ea0f24193537f8f9a391a1acc3d126bd0d5e1ac855b06ad1e96318937e8f3f1e7c2a787a49d4b199c36e4e9b8cb2520a739ce9b1ce63a941078e629ce708147394e9b9d7e399c1048e9a9d97531ca6b820f042a3b2aa6bce6704263a02a6ac5fb11b91a567458ef1041e3b3a347c6950d1e176a500ca011406176a77ac2411de93bee77d8ef1042a3a2a720c14f029a0e0232fc65f0bb51fce01687f28b47050c2d14e3d9c7a3902a69c5c703f95346a0b8622a99f04d457c54cd82762b42a65c14d03e6174400c4e73840639caa64c13517bd531e7758ebf042239caa62c13b15a5530e09a8ba0a98304d409c8b0ea97f0c441f241ef86c207baa5ec3112977184c0c242b18e360ac2a5cccef0fa633daa5bc9ad13564ae2a5ac63d0fc952ce2fb81d302c952a60e394a8a963231c47154af8ffa208273ec5c70ce9392e71d87d31c6938f671e8e4b034639f271ec1a51c7952b630b81889d8f172c0c080189c83399c72081ab1d8d52ae309818890c300cc017827c8cdb2064430866ca953184ca53c0330311529632481f09c7b06c471e54a38cfe34b2a50c61703093ad601c81828cdf191c3374e9789124a42748c7d90f9a34d2729c033030d393e309818698ab31547278e5f034a3a5a727c19b031e39f262ace671d8e06547484b8f971201ac6374b8197022e3c1e08c5497030f1c1e18b80847b08f472782491d6908f611f823d1ca50e6e1cd8c58a93f0ecc1d683a717995276015948aa937185c0c3549984b20c92423c8470535525e3ed87d10fae38e2a4ac59b0b3a0ec41d783a317d1524e0158172a9231b04a47c6070c493166016824729152e0e5c183b318b1)) (q (ReplayFast.packedGroup 6 0x247c46a945c99f3282c504938b19f15a660b58c4cad2f1c7415e447f882611fab4ac58b2a395a4e2ef860908961b2c31256918bc6168c20b8883104d47c632d81f2a38747c484491cf05b2470a8f8d69121560b1c8f85691858a0b3484d568f8b3a04149e8568d865e05ac15490f0aa5f2274781952ead1705ac12745af8a8616bab44c54b0ef15a1e016822d02e15a16835909503364102b41cfd105ae426ab40c105025d59fe11893aaacfb196c0fd567b8e7e1f4c4915679a072481416f90d8acef136c26f873aa7ab0ec49ea56758ea21f12a97c491091e14149ab456780fa54bc2b1856709424d4e292812aa6431e343de4c918622324280bc5cf0581403e2248416992309c40db8182991300dc01d852901de14f49904c85a01e405c1738fd0936f26dc64689b989aa4d2a4dbcc91191e1f3464786650b0e32443c185430b1626dc9a485a9070a32142659352936f162c2a185ab0f8e4acc64685a9191e324464386770cca132c35684a9136e26e49a49527120a132c6428b9119120ecc09a936f0cfe2bfc641834723fd59ce2a187df0b5559c63a287dd271d4d4e64487a326a64a32b37c5850e5e59b645a8501109959ae32e81fcab4f150c3ef93a88e9b0c7c2e4874d2b4d554606586378e920d1caa8462f8c6e18bc95b565d8fa61f64719549f8fb259729fec4af27f9363e6c7949eaa271f5ca89449b8aea126a48cc54712314f8629693e0ac7b14b4b1e530d8a5e4c32a9ec5492a7954560859514acd319740fd536d8b064db2a5bc05d296d4d162559344a85f1cfca1753a18b264e82985c4ab26150dee00f837aaa27161ca8956678e3a1cea9acc51126b159961d583b31b6d598e2128492acc31f6c717565f8fa62b32b2ec7d31bf9596e1e89398acb31a64a6d5657896a57eab2ac6010e7555961a29564ac830e64b2056538e5e5812b28c5810a5a22d2b27c017017959361af8326ac9717e439d56498f3a0b743d156478f061e8a9e9c4e109be0afa284c7af0f62156c284850527a559163d885052871590e3ee87450fde1dd431e834a91f71f742da4337866e23eab20c6670f4555963a4863d2aca1deab1fc63b08d930961e3947a82ff0f240bf8c24885b131c21655df8f1a577a9e8c4dd27a1520e1a19482ac7b15f427343918f0a199c1c8417f82fe0a02b1dc88311c9309e2ed878f184d10ce21988deac730acc054511da6ee51b27bacf75217e064c88e52c1853a4b02b1bc3d728a60c9ab1ac4330a5156462bf9590a6f3144c9bc48a19142224422855b18212390214ac2952b6158ce00e85e902b5572e0ba95ca8a9b1534245563188262daab17c5452a8505ee0bd80409a170eac685562d90e220b29bac89d26e958ae1b2827e9b1f0ecc6c7562983325272b13d55d052631da640d315190150661519418aa6b05ecaa4442d885a54d2b12c14f029a0de2b11c13516a1588603f869b11bd587e265932cac3b1514b0dc4d52659114621384ab08a1586601c8188a5a3030c1e092d0ac2f17ec2fc84f4ac2b1efc3de869907b9584e2588dfeac23161445a560f91aa51b2998c427266158161cc960487230e443d155d98b0a5762ab3c3752acd583637f8676805f00bc00c560b803a056a685c3af1a15568e33295a2ac1319ac3328cb0ac0f097415256058cce1e7aaedc47d2bb61e72b01c5230f794e462559390ac0304d45b855ff870e3762afec1cf02bd577e34c95deabf70a5c75255f98b0e1e8c2ab847cabef134c38a55f5abea1a5c34c8d28abeb387c3528d30abe71d441e69398abe344942059462abdf0a4c20355ed85265582af5c42d098e551a9f8c587072e4fc2af4c04f0ff6205a41fd1d720520b4c85a424d907e0932af3c2972aad57961bf95e38cba11e2af0c83910f14f3e1e893ce816314e40584375881a0dd2652c395072e3292ab7c3972add577e3a883d70f8957763a883d727b5576e20887252a0d576605788b4abaf080c85647e18fc230b2abec5872af957561d983ab1b79574eae98291052e322aae9cd31051233b2ae8cc4105120bf2ae7c3b3075e34d203cc079003157360bb81e09a230ebc1d58d10ab970f2414055c9898e4a4a03cc0cf02f6015403c84350081571e1d283b31bb5571609a8b38ab171a5cac555c3826a2d0aae0c13516dd56fe09a8b72ab7b04d459655bba3e20b9484d5001a00242348dd82d3201d56e643692ccab6f504407a4e7d8b7a39f21a8c14b06a149862ea85d1081e4982adac40f11e953fe2e5840d0ba2103ca7f4ed79d1639741698ed6ab67014449355b18cd21b82ad7c06103c956b605182c0ab57060c0c2803d046156a691991b3041e4342a63c53901624ccca6355a7830e00f4191445f88be107aacfc1110af1121610790d2890312042a68484ab27567cac955a58a2614541925521aa42247222ec45d260d55c62bc86552ae1568e3358cf4ab43132c23c559f81be038c783559d8bfe2372acdd477202a3f64accc2c72011565e287857882f305e414055958bf217ec27e5593a02a03747aa53a38b2a4e8aac8c477095a1a14ac7d4650f6156362188470a78b12b4a2449b3829a31144d993c4877f19ac1cc879e87770eec1df83c71a2d0eee6ed83bb1a69562e26684a2aadb1634640956cab13455489a820f20cd561e2c68578ab0b07ac58e55838d3601fc251558183d6) (q (ReplayFast.packedGroup 6 0x2dc97f839f2d9618dc0638f4d25fe0e7c6df8533096202ec9ab806928da233444e94790aae545cb4a8f0311025c446c2967b1a895c464408dbf25fe0e7c9c28a2d27022822b65c2212a664e2c67c967b145918de6df80c725fe0f7c31b9384ad2b284c06394d7133d58262a587450fba5b743ba4d55895a35529abc57d26ad229e07a80871e99210e42188a6aa3f031c03d8f4ca6af16046bb4dc1818e55da6dfc0c71e9a152c61144c58086152c07a408f811e28a451593a6811f162c95996db2766023c51684c508be286a047cdbf018e3d342a280fb011e5b626dfd6d927661514063859d0eba556472244c5a7661f1cb6c8545018e3d3403492ff073e289c31b8a09098a02ac04780f4985f1d2419244c58e7e4e04493862b098a285c6178a12898b1314509930d14211dfe1e7877e9b7351b434288cd113a3c0c9ab951e9b6722c444e93909b431f7c6cac74526bd362e44d87a29a871d149b04d138c824572658c7450fbe4d82321c60f0c85314e39b87390d452f5e3e983b12b212cee20991a0948f291c6df4a498fbe0d6245ac5850a5e22d2523cc531676291c09a8bd6948f36846298b3b1492291cb898d8b1a860cec658931d1a260a241cb97110b0e5824a0d839f07a6101c6e096cb10e9195e32b847898a729245238d9518a636ae1a488ee9b2b36546dc97171a8536565248a471b562ceca318db3031a162c7b98d95083a32c433b8da11a86057c209866b02a642ea6d5d7131b1604d45eb96952d020f4c6e0971b1b56159cb8c5695826a2f5c2ce97131b16042403e8dab2e3637043c68c2b0a36149c62496952e315c6eb898d8b026a2f5c98e8d13051a0cfcb888783076251ec497887d080e0e5c6585713ae26350ab8cc13b1b715c4eb8b97131b715c5eb888a471492160409c813b17ae2cecabc94631b2a36846d985332e2b1cbc94d57138a865c54b898b3aae2b162cb398dc10b26150c2d585a92e22291c52493a717ae03fc2658da11b56161c23b93f31b66117e29f876508bd4fce3c284d927e64f2a9d3c58b0a864e9ab89c58b0b52291c5248135120a2f5ab88c7d90f9a36e4ad38dc08c1b16f4306873b0ee94efe2bf84ad277d23be2a5970f00a64ae447a80c511dd5c3e9b980faae1b1f1c9d9515d8a8e11c218fc14f02960c7a807c5e3201d34ae086878d07a60dfa68fcd1f097212ac6954d1f9a3e12bc68d5047a29e443411c8fb89eeb4574823819f1ee945760a881ab1ee911ce23981709e6f45742248f36a16f112485b570ba46e455411d9114a96b1cd4a5a877a91231d241a3854b25621de42f99666851f0a3c341824e88a7104c29785830b1e4cf446880ab1122114ab84d70917920e2c5dd5709870e0e545f3570789be0b02adcc3b72b715c16063812aaaf72f1c5f282a917ad466e1ed92fe9a17161cabd4bad9a162eb45e683a317552eb61d083a91759465e8cb919b0d6a4662024c88b0ffe0122a72c59b29c95c0e06480349a170e94685560b8bda582aab8c14b029a09f23dac59b0f6a55c232ac655092a11e2b80c6810d0a337a645c9b71915321e31082fc936f569c4db8c86adff16d4b3e86af0f792196321874910c94a0eb7f928324421ad491156ffa44a48ac3659230ab77022409553e9ab764fac9f49128ab7741b4853820720ad321637796dc91db321447695baa0fb0b9c83e56fd85a2470ab7dd6fb05960b8483f56fba11a0b548dd42f3872a0cec05782f302b103ae029805f01d64eaab7cc54b06924ee2b7bc6ed2db95bd60e294aa813b56ac18b809cade708bc344551b818e546ab78c89d1e064b2428287aaaddf19ac3328ce6addb032c19156eb8b7a184c39d877aadd3070472756e7905e5122460c2a911824bea9adc78326b55b864938929125e21a442e887d06ae5b8418053bf8d0a11dca32947a853f0a7c17d93beadcb16cc2bb9364adc7141424956e18446101ab6fc03f030d5b76414878929b521b63c2886d0f4156e63c282a9071e56e2b6dc7df27655b662a2932cadaf0e54b6ac32d080d5b4e1e592feada3034c94040598192016494e56cfa46a42b4b66c20b22a95b2e46d96aead9317c405956c78f061f243d556c581a604b2b61c78d07391276364849cad831d143e156bf8fa6536c67b44fdab2a13f427c853b083d5af613386130fd9197e26e84df0ada15bc32f56bb88f6111420b44bf8d72122425f56b98a2a0c5c1cd51cf9c3e1f4c71250898fb233b2805c467261d0e6e20c8189007a14a2174c39b02b50b9617482e5239e0b9c166900a85d35ae417490ab05ae41fa174c2cf05d24222b5ccfcf1fa60b447ed51cf85ca400c16a901e85cb0bac17282d3239d19be35c866ead6f0c64a5456b58bda0bac010815aa95f007ca57804a906b01bc4028834ad6717940ad56b18322056a099c57702655abe3e69646ad5b0f149b7450992561422b22cf03113a19fca9781252c895aae33282912abd5aa644b847eaa33031c07d9519011e5a9e085812a8acf132c2b3445f8a7e44942ff80bb01e6117c33d4c2f895e30bab52d6a505be0b4c8e256a5a0320b1c80650ef8326068c8775021a0425a947ee82cf21155a9617282cd20194086856902105a64742b51cf630892487a187c2bb061e029407a56a1871e5942a57d4af02815a7e0f381df2d3b00cc0c555d1aba20a341498c8aad37) (ReplayFast.packedGroup 6 0x3d4c6638045262242348bb8c8523d6065487e8e531ea14c463a296c3073a4e0c3df85b507a619f434b839f26210bce1978b0f12120c3c3e390890c7a0a8c9c4853d19ca0bccb4f85b529860e741ec954a85e71c940a882f3193d43c629784ea865f42243a2830f0f8e5a248ac85f30a9624243ec8c8b13ae27542cd9671239a3d4c642882905fa327cb3b86970e3a4f1c65d832f195e032c19294e5007e59fa197c2f502d60cbc154958b21e14f1e17e8c8b061e1f1c2da8caf2b1605ac197828d21c54da63a296c1278e1efa484c7d912120c3c3e389d513ae422434c91cd8e8a5b748ac49098fb2422448494c1174124263e3869907b649e49b487c0861f1f1c48496030e8a0c3c1ac932727de422434c95dd24f24f6cb0a839f0f021e249f187d907162e8407f94c113ae27544148caf05fa0cacb04839d057a327c48382a920fe47241ad819523994f8e3a2927927c633ba9f7d3272c061d143e3830f06b232ec3ec8cbc8a5743947d3823922510c3eb0195a7061e0d1cb5f93ef061e0d1cb5f87c72c061f64b7294c2861f0c3c2a5852b2d7f2c4c3ec8b0e8a57242417e830f0a7a151c295851527de1f646638ce50b0a04d45d08f4d00fa33740228cd32617104c985430fac0624243e3958b061e5c7aac5c59b294256ac7bdc56f27050c3eb01874512120bf419587c71ef60e7c187932107a619f4844828d0d2e4c443ec93e382722e92988ccaf174233740b580c32b16093c420883d102a1fd442e8127060e3a562ac96e2861f580c3a2859b12120bf43e390891d2a1f646598cbd02d64c4434b869106960e749f1830f19454c463ec96032d7e1e24988543782762c4a988ccbd19660e749f1931119453a5617e8caf19de32ec0b5838b1d2a4e0c3c4839d193e4c4615e93109d2b1d1434b869119de32ec1c58caf0b360d2c1ce8c9f061f3a5415490f301d60c3a7bdd60312120bf43e38d951ef61f64b958cba9ef73654a1b839d1ef6328ab95c3a31b2a32bc677816b07160e74883572989c2136c2b89130ae4f09cca50572186225282b01c7c711ce52e2453c0c7114d4da62bb9368ab1701a40358cdd0d2e562c46f85732c0503be07780e90a514736435885d060124269938908992b0e549f18c94a2731cfc06183ab070e1e1c42dc2a910b524261a4908912125c9c5805089a11233bc3ed8cf2a1131f5c84449098f8e52e48e683450e8a4d7ca1b839d06925b0434c971f12123dec3ec8395161e32bc89c8ce507521cbc9084f7b996632f41d493e31ef52426a5c91cd0f8e5b0434c971f0e8a1efc3c4935f06920d1429e96430e725c843ec89dd13b62422b90c349161e44e467751cd86925ca499391cd27df04ec67751cd86565c841a28349264e52e4b9487c70fae1f646768c9f195e4734b2185150a7a3394057872f02b204d445d8ba110ae30ac4598cbaa39b44e41e994c2a2731c9464f8395068a32bc4ea89d706560e7465d82a92272339405793ef02b144e61a282210e721cdc48482bd27064734b3e9139047608a487981bd22dd52e6a5c87d90f9a33c2b94c7c716261f644738b0ea5fb5ca425892fcae53331c2568cc0ae4f04ec64f5725826a2c42b90d71f06921f1cb928b132e4233dc3e988e719dd5c963e387d90f9a239c6788b0f07b6530ab91d46f0cf15c861ed813517495c7e64787d919155c76014844900965004314571b86be0af2b8cc239005a4af40368805105507b632681ec988b31143ec8c40ae2f2c9c3358b30906b1b2c22581b30c5107d60338241091220d40fa571384ba526a8cec609033e18948ce92bc900f1ae4305848900de1a244388806809300a400f85e7088a0124b5d422b833e08aab48c8c90c4d08ae3048449003e179cb4885a30cd246da011c0230455493e0ca8609005a493a158c25d030d027e04f82b0ae23182423956cb8b9e17e41ce873b0b1a042443156958a461dd2a41c7750e921d0c15f5479839202ca9a0d63b0c51283e02e8a0e952f2a6454b93411c264ee62a1890526594d069a08a99152e267a9abc6672ac14d0609d8b62a5bb01d400c4db38196520a1aec38906b9355699b841c99f3151c3a483452771285e6d9930c8fd31d242a592b10fd21de2507c54b28f1023e0478dbf049628945109384941b4b7427549e39afe1f346be46378d0a4d02125cdbf0c6e33e41258a112709092e67c8a0f233636fc12589e32709092e67c8a0f26324b649ab8a171b7e02ec0638f4d00d24bfc1cf899f14364aec5048a0d0692268c125945d095a284a67cca0f06a7031ca6b424b91b221f4466885910760a340b58333080e092c1a98300941f283c6df8a2f145a4e12507ca170c6e283c25484ad1aaa284ca79899e943b155cb714a0f8fa6285c31b8dbf016e031c7a6806925fe2874a2e88cd2a5e1a1450789e313ca55e467d4a1d9b7e02ec50e8a1b2709283e3e9945d119a3c0c1cf9533079e33e4b4a92fb141d5a562be852d0f4e5b2c9c587871419285e6df8dc1142d18de6df8dc10c6e285e50c8a17270951e61a480fa8c6f18dc9abc7d926ad4ab63a292aca6af282c06394d71b7e28a49c24a0b8fb21f4c6c24637818e3d340348dbf01764d5ca3688cd113a545c78192ff073e1674b4a8637145e28ac9c094e7141518de2998dbf01764d5ca3680c71e9a01a4466889d2a2e12c4a3c85572d2a))))) (q (q (q (ReplayFast.packedGroup 6 0x62c547939f08ee109c255841311425aa444f848d0482091c86f48a1882614c450b939101ba2282267c4cf27b129ce45987c714e61f6409a88e7131d29ce09a8996916725544598a7307162a8c55581350276263c4dc8993130a161c9b44aab826a266a551c5d511660d342e887932d1e162c5518955116617541a685d114e61e4cb47858d0b1654342bd838b0f0a0e9c09d8aaf151e13649b48abb15562914069969f0a8e29e421384ab18723d340348636955716445558427273f29e49b6c4d327b129ce459834d0ba2175409a89970f265a3c2c58a72a6c712340699362987304ec4fd953314892aae060939f25f52a9e97d8aa1148d2a8e09d8ac295431e1c33f87ae953b2b0c52880d3130d22ce09a88b30276569c4c74a3d82765382515c745147922cead388b314561e1409d8a87144928f63ee92789457569c53948b3947a239c4598a2a947b22cc3ef8a2b82762aba459c53d147a2a743ef834d002e17543a2853d2d360b0c2cd840b081e137405581052a1616342bc87250eca1e043db88b314560cec52682a9074246f254ec59b0e8a14f4b4d8a3d015614f4205840f09ba4ea4082950b0b1a15e43928781116629ce09d8abe916722cc09d8a4491670e2c09d83350742289445982a9109e214c433891b18720d6a51ec40b29d525564aa8aab2b4e2a8250cc78d139f165c2c5810927a125564aa8aa6930f1d24b634955954229cc4aa89cf122a3c0c9bf8a3d0e92150c4c349cf94320e5c4e74a1994322a742c296af1542150c9b6961b15454db633389ce950f14c41ca95d894331e0c550936d0816541c3928a19072a59cc3d08587150d59ce550853914e6255448a8f0326fe28f43a48987ad36261a550ca7315422552a6bc53d0e9255629b6ca7312aa4db4550c13b15414db62c595a715561f449598aa2930f04d44c34a73ace62aacb72898729ae2a84205971f147a4eccb6c91250f8e12a454e934909aa29cc5438aa308262a9c619866526da249ab95c10907c15c7ea6b8aa10b2e539ab72d4d7154215142cb80c72ab25b943a48a3cadcb535c55085970a8a031caac840b2dca2a74a83875528955b96b398aab075a535c5508545018e165c55387cd2ab21cf499d892711b65b943978a18adcb1614b398aab1ede2862b39d4d72db62a82a6bd6731556535c06396e4ace72a9c2a59673147a1d24b4d96e4ace71e0c2059125153a15f429683ad2ce659eab72c139130d5b8e2ce810d27a15406a27950105920b4c84d56c78b2e150caac56bf88164492b4fc7492d355376205858d29b95a6e2ce80d32ab159fe0558824ace712a4a7994f4ac1715bc2b58528ac07194ca43557f9a6a0e8c6ed54e58be62192403c647100d4c16170960a804717842248022a53b4a742a493049223109c2098910a9871804b3354b9839e241a844c5812d364f2a462c59108ee23148445437920e1dd2446c427082611dc228888d09194fbe39793e0a7c71cbc17852978b2212ac21384d90b06104c45f8897252d050e0a1860b0fe14f6e2558d24a78f3c540cc9042a2fb51dc80a4cf7818e283a679c787070e23024cfc3b9133d33be151863d0e29267e39f899f25f533a61e1959099c3092c5804cd79256228c9c84cbd87560ecc65a4cb3832245f25d2d02119312c4e3a4863d068a1df24cfc85f0f3111fe4cf847f19dd267e4cf94368f330304154879893bb130c5bd882488a715f429984b72afe114a4edc73f17ad267e23f8cef13b6277409c899f174911fe653854313ba276c02289b919e6335c25c858b265a59cc2658cf719c24f1c33f928d08ee4dbc44f88a31966225c49587af0a9e1e1c65e8881174a11fc674813528c62c4a9e3d3c7074e32f29e3c39f1b4233dc1d983ad174a220465953bd8a7a30c2653d349194d4da625786650f065abc33f96f112294a2e063812d025645ee03d83de9997031c9454ca7994e4ecc3f18cc919965b6c66687832db212a402284cb1982330c2c3866508ee19fcb789089912a120a653d349194e26e46644ca7a69233049a4859f008a332c332917b1732159c66184af194e322c341829121121b7447e88ff113a3c0c46d92c92a26141465b96c728260f4c6664ca7a69245ec5cc8ccb263a54cc65b8ca72a262454781937f199a4c6e1ed93faa2f74d2409a8b06a1e3020c98d5089895e0114034807b2abe322a807c66524e13d2639f83c3268901169938044910f221cb3f491392261174a834ca38e865a22647c58521e1011602294b892131d1c316877c866f1c549de8712865f030419b430f90b24a2202cd2bb00b2031400c4045808a1f1c1978745061e42247a98ccb13b6277448496f72dba18f464286970d320bf46518ce1191e0a3419c84b122f52426022832f0f8e1d141879159286d1fbe2f99368865f011467742f3803e403a022c7d90089035e009801701ae5562022c30f0f8e0bcc05980450c7a4222022d08905fa0c3c3e382f30fde151c05987450e6a0cbc4848c8b13ae2754b6e86972dee1bbc3718cdd051a2c3c66382fd008a33947a4846519a64bf459d4f499e921e547a253898a7a1df2988c7450a8e18bc3be42f393ae27543a2830f0f8e0bcc2de85c90e7614f43be882921110bce1798907262143fe87f81a521c54c4617e832f161e327c19e89091916275c4ea8745061e1f1c844828d072a) (ReplayFast.packedGroup 6 0x12b42bf85910cfe142c29a80c10b1e248c46685550e9e109c98e898a8a172a044b590250a66109c256857f0b22163c49188cd11a2155444e95170a1601a405f951b26aa0f3c49f50259e16332c4af936d12993c2e49f89ff1e1627ba6dcc96b11024c744f44a81873e25ac256857f263a504c96a893f00d214d42c788cd113a54bca8b867f13174a6c4f7496b895a15fc34287ab0f062544ac88db9073e0f0ca0980692a5e233454093c50a8e14d4b4f92d5128d2546256857f0a0214142c793772591133e23e895514b225ac440931d147248fc4f88a990d0a0f0c39f898b099e1ec4495892d114623542c784ff0a6a12444a880692a35262e3e58a9492d7255425a94f526da2a42267c59f0a9e1604812445388a604e44c9847d12fe26144aa898b12d6266c3a284cf2cb61a0c4b9496ba73e264a267c98b002e004c93c954112aa2614256899308fa25fc2cf85d10b96170c3a2965b0ce24fcc4b9818b24c6447c26b813b02d624d4267896a931717542ec85c30b3e17442e5899329c625544c284ad081619f44cb813b126a44944c5896f28ba43dcb2b52798ba2172c4c98955130a11f44bf93d10d4e166c93c53d1abe64f4293cd4e7027624d2229c47d26da53d493c8139130a25fca1c899b26da260c00b801308a6550439f85330afe1f4c1d689230f06265a229d36d1306102c09d87d3126a0d1c8928453131549e69b689550cfa04e44c289830afe4e4444e88cd24f251b2a1cc7450fba4c823d5c57f08ee5194b7887ab119a14042c753f3930a19944cb53d193364e7e9cf8996a7472a649bf8a38a73f15fc23b878328cd4d8e3a287dd06b14d86afd893aa5d30eb4a1c529ba6da27fa940c74506b149e63ec8996a47f1d148bd94411891483e3e987d9159d45ee3a287dd26c141f646793c4a04b2afc54a93bf159d3bde8a6912d041e4172679c13b12a12ace06392ba92af1f444ab4ab1826a256a555c13b12bd2a9e4ec91b4954701ecb824a41a2aa464c10392348b6704e44c2435d87460d72099c3d90b66034c0994a158fba5772450c52d2535227ea80944f05960b54b41485791424a02409c587157d202e08b90228af7470c2bd907d2df515ee8e182dd2df5044e089880a899f018c32094fa891b19fc488447d913e12344b184cf091a11f42cb94e71499133e246847d1546215c07f83a5113e255417a8963099e2a5423b859108164ecc89296db0fc62acc5558acf2b662a9a267c89f08fa1234b868962891b11f42a185971546215c1d2889f12aa15ec246894701ae1d144b387cd269226e44a6895126de257a246c951074a03fc246838b0ba2170c23b85871372257c33893692a2619944b389150fbe3bdc9d1448d930e02fc3e387d70f9a257c4b384cf2bba25444a6893f08ee109c255806b091a204c093457b88fa165c4aa94e70af628543eb89b9148d28561c5859729ce102c9d991252db61f8c5208a4714a216149b48a388af711f4551885712aa15ec07f83a527661f1cb6d8a9919e628522bdc78501fe164423b85870af6136402893a3124e24549bf9513276616263ef87e3159515ee1c5840b0af64ecc3ef87e3224a161c55b9369156115ee3e387d70af626e4558457b8b124ba223ecaa310ae15ec44f89550b22102c4ad902508ee2afc9078abb1e1629e4255917b08fa4494557447d8b0e1364209852f27462254458847d0f2a139a8bdc58701fe102c892917b155d483e2c3840b2a26245489293a309b22aba8bdd3f3144940962bd8a8e954715ec44f8aa3204a2a3c812859d29ce0d4c5228a25070e102c8928aaf1586160c55f90df8e5e245a812c34d154130e64dc8a9095571e1c3c28ace95470d344ad8aa18a86167426e858b020a4ea43ef926092ef0ccc14c840691671f443eb8ace90af15ec4c7889f126a587400b80130b2e539caa083a1069a54fc1c596bf1316004c00b953f0b0a264caa0859712aa102c2e884dd0b96162cb6d899b0d4e0f84930867f122e48fc90784e5022640922bdc9550af6215c4598139132d255e1d38aa0916716043ec840b027244944c588b3123e2354a36945d1872260a459c40b224a262c9e5897690af15ec44f8139126915ee44f8955154615ec1a9896306a6167442b894701a65a7ca6b854712ae253425890891285215e2c0835310ae255c45988cf11b64f2c4a148b3a8da51744a684a9096a4f644af4857881614f4a85858d0e4a13dc4a180ab1efa23cc42b89208af72a8c44f834d12aa17442ea857b0f0a16043c988b312ce0e9c082968f0b1a255c4a8852d095a11dc9df93c52cf6248c49f88cd128e14141ea889d26c522ce063859d29ce0d34459457b9546167444f834d0ba2175456789630f26539c52692fb125a2354555857b2d1d2aae4aa946d15022aac61cc4a929e52aae205945d224a2aca551c7d9113e2a8c1a9896295471f4c2ce889f069a259ca738a73818e22ce97f88a1a2f63d3244fc13b0baa17642e188b30ba2172c4aa8a73264e538c3e3840b1576227c55f8aaf0f9a1e141c5853d2a161634561969f0e4a13dc512874524f2544452280ab06760aa447989fb0182213c42c8867113a0c14180835b06ae141411c85590476124a44fc8b3264e2afc2ea85d90b8622cc2e885cb12aa29cc99394e315761f1c1a6840b00261f342c28ac30e8a49e40fd931913f6)) (q (ReplayFast.packedGroup 6 0x29b42228885115612fa49fc0d7153213344f885d10baa172c2e18a01153229245038a9d13f61f4c06b85990f064f644f7946b119a3c0c09c937f12e627a406994e729ae24fc4f28a8713ed27c654e89fb1532035c207840d094201f44b986b3026e3c2c25b89f0953b035c54c84c989924d2a54cca9d2b4e2a6254eca4d153327ec06b813b027224fc6e08972952b11247bb4a919af6054c63b4a858a4e5ae24bfc02512fd2a06196913894fb1d44b7f4a6d8bce5aea534c7d127a922862bf88a094071384501495f840e257a532c1a72609204e2bf881294c309ccb90409f85ae027a52cc3092e3529560e294bc936b03544da4a51a9fe035a526d50301ad126e2b6849a94934f3406b4a39a9e2035a519c2670fda171ca43417faae205fa31ac4d30c6928be3eb95fa94331d44b1b4a038a36553a4ffcec7030527b62c19342939f16149e549cb80c2508a4ddc055258126d602d9534934b4e2439d49978b0e26e46c186652db24d2425484cb1aba35c423b842708be262e6bc852f08264d0c22780ab0c424e1c62749858b1a23724bfc5ef276a05024b5c0332e25259ea6a9433275d258e13a916a92bf089c03394a492ab0b4c16b90d892a301ec0fc419792aa2544b428197033a41d24aac95521fe06840d490ea92ab410481e81af209125460c781951965252e2ce85790a3604b2468c6530e6122ce2e785bf0e751696869903705a6477a2c8c5e924e916268b8907705a63fea291c26f0d5d13463eb83b126b5133e291915c88fb1374930445388a60fbc1ff919888a745fc1f891f485871a141d887b0849731242938c2a81af114c23e80d712fe092c2a189551372264c161899b0cfe1f444e78781132e4cb4254898512de5bc448a93f081af092c2cb847d01ae539c26884cf0496165c06b94e70b121acc16185a48b13165ca7385890b6a1692268c1351295133e267824b0b2e035ca7381351372257a267c24b01ae165ca7385910496150c4aa80d70b2e539c1d9932d09521f4433f87830f5e24ac48095fb026a24ea06bc24b08fa255400b801301ae28cc4dc9575058629441d9867f0fa229343c187af124e236c4df93f114710b0e12585d10b961d143ef932114921aaa06bc24b08a611f44aa82c301ae29a453683ab0a861f342c585a9256613445328a5526de296206bc5430b2e1d143ef93b301ad0b0e161824b099e0f446d047cb8cfe1f443d844cf899e16441258acf12aa273c9d996d90f021f1c3f184a91c862b1c495867f120211fcaf38a948b2304d44b144cf8756092c26785910b4b04d44b34591939e1e0420593b3224a1f1c2c48ab7145e16143978395065a1e84490887d080e0a5c4f044cf8756175400b84cf057e4dfc49388db0ba2172c125858b25661a9c2e185d50816449439d89cf0f061f344aa94fd13b2164433f950527e230e22c8c5c302c249248ed926f219e0d8c16a9231072e26ea267d37f125624043e6824b0a8625542c58135256616a44af84a90cfe4d82161c2c3099e281c2c88135127d1646501840b224a27dc4f2850b8b0a142a267c47d13da286412542c38026172c0c58453010a0eac12585430b2e11f44aa85d10baa005c03584cf05860f740fd8fad1f363e8c17b816b04763ebc4d28fc306921ac43a280d6899f255403583ab0496286400985cb0316114c042824b0ba21ac41f28fc31f3608ec4e78f191f45092e229824b08fa25542e5801314c2133c561859107a20f344fd80850316263c522806b0f1a166c20784dd021215e42c68aaf157e17542e1813512b6289439d832d0e5e3e747d9816b069226b22c8c24b08fa29842678ac30e8a25546ca93990f8e1f7433e8abb157e1e342cd840f09ba04242bc8a8f13ae16342578aaf2bce23fc46d95092add133e1258453131e11f453089550b222afc51283b30816133c55791251561133e3c187cd0b0a1cbc5438f6f12b624542678f0328f627ea2c8c98f0816291409a895b224a15565578a8f1026289455f850b872a437a267c7490792539c6d983471db226b419c8a2488a7092c4aa8453099e142c2a189b92d3e2a844e79349265a4ea498e878113b212a43e385552de223f42c88a4713fe50bc53e4591aa62579c14889b68aab19fc7a1450b92aa11f41258453099e1e9c2e885cb14c2220498e8a4513f61ac439f83ad0d0a1e9c2e885c3157e1f343c1934514f24db455d86710fca403a267ca8f0f4e150c4dc969f15222a5445993a3125624042c5867f0b5212a4afd89ca88a7114c54c847d0b222962229c24b08fa114c2c88aa114c1114e125847d12aa17442e585c300262b0c5368a9d13720bd456586a7263a062c25788b3159e19c45038f2b0cca0a441d4927124c6557c88f92490b4a08e4b71837322c9092e22984cf0a1615543e5917b26da2a14299857f081604ec4b3912504962adc9079715159d1f2e2aa85910aaa25542e885cb15961a9c98e8f2b140e17542ec85c30b3e17442e594e30b3a004c4408a51031604ec4b3854b018e33dcaac89b5066605ac881875d2245164698e923e8aab11f453683530276252a285c95508a6133c23e850b0aaa1a144f6807b02764dec4a545558aaa12b42bf847728ca25443d88bd7075a27b4a998a328aab1f2c534450b88a6133c4aa850b0f4e483a285c4ad0afe11dc5408db90e7e563c39f8a8112d6) (q (ReplayFast.packedGroup 6 0x3ada0c8c00725ea3982012cea30ae215bc26f84e1004a0dfc1c082bf06120ab40c88e98859f146c28680fa804b3a8c1568e99004a0f9c753402589be138416082cf1d3a3a8c0038e610a32146c0128e3f05a23a7c19282c508de0ba60dd92ea85a3001c73082ab1d620bd41568e9905ee0c447578e8d03621b342ef802f005618248db932a859f137c27082c11d3a3a8c26d82e9058a0b3c1688e9f08ca3962174c4df09c20b0474e8025000e398475182e91d3e11bc17bc1d125d50ba60128e3f000e39841568e99035a0ba497582f885d33a8c1568e99004a001c73082ab1d62084c23781bb1d1a0bdc174446f9c7e0ab474c80071cc20aac75882131d5e00bc64b83f789b6145c286937d08dd00961568e991d46001c73082ab0b6e00940c8c3f71d3d00967588ea3000e398426d81cf297200940b18eb71cb23aac3cd81908b6f001c73082c505a2073c74f44e589b6138428d850d01f602f2232c34901790be67578043000e398428b850d02c63aac237844918950ba61628c9285a3001c73082d1120e3ada156c0071cc20bec0038e610a32143415681c9039a1dea156c00702be398212fc6010ef5090e37e867082e71824b4341578bca06543048624828f1afc312409f8276013a026c22f2c5100be26d804c804b136c27080ed0179001e012809f005e001c74f876f1d5e055c0b98eb104863ab4365825f08fe1e6c0a3425f804a001c74f802f0ede3abc0b982431d5a3ac43658157013e2a740a3cea3028e06ac0498e3e828f17b40a34243812e00ba0a3d4d1028d05ce017960d0049055e30486071d1a3acc0de86f32c0d051eb5a8bd6804b027c0178eb902ae05cc0a380251d621e5404b8ead0d9e168471a41478e4a143428c8eb90eea4b6c37d86331d621e54377865f2cbe2af2012c025028e3a8c75c802f0a321434a3781ed1d66097c04c80911c7e3934121809f0bda00bc0038e9f09be29641228e9d1d1a0b540c982e884bf3acc01780071d3e027c392850d0a323ae40ab81730eea075c152856d0a2e3ab424f86c3239e1224726825f04870fd47534173813e001c74f856f0a321efc3de802f04c21c942868173054a075c3ba4173805e027c2b785190f7a1c9428686ef0ee9055e2b0850d0b55051e1fe8eb8813f3adc4f48eb7013e001c74f8a9d1d461da40178147022e59dc3b285ff1d72024c7558eaf1cb2145c28d850d1c7e03d423780dd08922d543ec8b50828f158428687650b55027e75b8007013e3a7a017c0071d3e3a640178eb713d23ac4108809f808a1d9475c402f9d32001c74f815704223ac404f818d034a063c0d18eaf1d1a38fc0a586132952394c0178147062209fa04fc173013e0bac5eb409f804a17b40b980071d3e137c0ad88191096045c1ce8e59069a027c74e83f114b23a9a0c8c4e51aed055e74c8173000e3a7c0228eb90bda137c270876f1d5e069417e8345057e0e7474e834d05aa055c40c884b013e2f5a0b9c3fb1d45051e26f84dd0be24eea012c4db004a53547554007800e0fe475140f78a2e1434032809508d1013621d8449083a3aaa010c0290095001e08b8e5901be045c19580f7000e3a340108e3f022e39640a384db165605cc0df8aed03523abc2328eab09ca013475b4173828e001c74680211c7e3a640d08aed038e05cc4f48eb104222c02010c1171cb2051c19584db0a36143402181a701c203e459580211d6e5ad427288211d561ff40b984db1e7610ec027417386561464286877a8043051c08b8e5901c2069c01080071d1a27a4758963310421ff40b98e4d0052011a0b9c14b09ba138401c801882df04ec09c8ce11725051e16c82df17ae3a8a026c5f32ced001e195816902e6001c16c82c7055a280c751835f1d39001e26d82f9000e0bdc74e84df05ea2ac2003c243009a3aac01288210ffa20644258c9d0322001c71f802b02da05bc726822d1d32025c0a3416f9c7e3aac045814780961114756400781263a64003822d1595001e0b7816d0b6e001c01681471c9a3a740a7802e809b208c46488210ffa064426d86271d5a30dc75784651e7638fc21d801d0056038c026462789b61174757841d0c1210ec3134c3789b6535475886090d96188a5ebc1171cb1090e0c884db048617742f696771d6d05ce26d817305f317bc2f48eab29aa3ac20b9c173104e206c28c832b0a3605a419382ad0322136c121d6b102ae00940108eab1cb2535454e81171d4505ce28c832b0a3605a419382ad1d4e0be40c884db0486212c40c8bd7265605cc75785b12d62009400e8eab08ca38fa5ebc19109b6000401596b12d6638fc2f78eaf08ca3aaa156c2c727a63a72121cea705f20644156816f2926090c71f8acb810e3932156cea705f206442db8acb1d3a051c1568007074605b2565c5190656146c0b4832727a52ac627082be805f1374270802e95432a7473f820d1cc12a7610a82091d612a6628695969493064c4fd4a07822e006408a80a8910b11ec44249fb8c1631644fbd62d0d1127c62dc804693df122462c882b100a01ba4f4c5f92ced279629783952c2125ce26d958691db0b741af889e862b14bc61b430386260c54b0542dd91da0b741818fd305c2407a2bdc57b2df6470a2bdd6fd0af50b76476830305b20b747ed496b88764eba1b9c7490e8a0f921b8c37306e122ae0df896a910b) (ReplayFast.packedGroup 6 0x158c23a8575025e13dc55e8a2114862b04546850b0b0e2ab448b8725126f045c61844f7812605240a584f728320d2c31d8197027624da27bc67d09ee284a51ac63d03bd13de0088065073e13da509c13b12c913de2e2841f0ba6045c33c84f719de1f1c5098e8714fe29d4508850b1469284e0088a93237e284c2858a369d0f14cc2bf84b728923ca4467873f2d5228fa742c07d099a128c46f857526a539ae03e80191c9254b4a0740f19dee03c41048eb881e33b1c85140eb81e203aa624cc49238a422c17091e29cd30bac8b94e559caa39a416b8e849caf39ac72b82d71d0d32f665e90529f3b017c2a493292be255a2624cc49213a0b549024cbd99660b2465e4f9b803a3dde015860928093d0e79e82091e5d3cae2f084729e17454c11a8fa09db3007cb8e4db3881e36ca763cef7040a41ca75cd14d0406462275bd5891d6e575c8c94eb7a472081483d4eb3881a103c24f80d69d634fa47588eb3040a084c8304eb3a0ee08348284eb1a7d24fac10a8fa49d5f1444b4a43158b060c52667cccf211a44fc1019176999f333c893820f20a9333e104820520d5330e97e8cdd199e12dc66141f58c9607d26d9c40d1cc2035a347c69b01ae1a3a1ddcdb307762ec41de8c18997b32b465e8e599cb23f32756c22d21b93aae10191809d4f44d410891689d47419c746907a9cc313342504cb39cc232ca6d9c3bb17c532ce659906a99c333846d94e9f8972104c24047cf8f9e511a74ec1b902bd13d617d84f49d330bec0594e8d8406081c8694db39b6641ba730d4f920aa081c84b4e59995a081c7ec4e4dab3245f24f2d6a513ca3f7271fc0630c82079a6dcd1f10af136ce8cc820b225532f60f48203197936861758ff304063f9a6c6d6791b1a0b841718fdc9b1b4064175909c9b1747dc80882eb211d35e615491d699c33384858820322ad3386103940c90973384425900499c30b1c1648fd4997f45d48a38203040e42741559202997b32cc16f8fe3196b082c7fd4cb3a9ee449a656cfeb1fc608447e54ca5840e0aac81b49ed88ee27b264bd44b276602f261dc5c50bae1cea5c0c7450f7d05ce5c081731875324e2a185a889f7107c27d4c8f8a924c8a643c3ad2cf5313e06380f498971e341c14c43852e0a4c6214c49858e0b2c86c479b8f363132623c5470e8a1f7498f4c3986720a342034c3786963d4a2dcc0470b7252725ebce130f9a3842576d6770ee9257e4af8d310fae34ca4afc7d90fb634da00dc02b0b46112c00d861a8d17081c113868b12bd2b2e2ac855b1b16120a4cbc7d5132d2ac69f48044953b1e243c586a3284d280eaa88a4293cb4274164908a932f12ecb7393f8889f113c79349878a7a261c39c8774930f17d42f984f4910f5544525484b85be4202311c5df0c8e188ca5886869033132c4434473805a18241168472901317cc3be479b98a20aa462b44658b365544a738464889f113c886465fa57203d2313c2af2229183e1d283ab1b19143611c8241222113962fe942a89bb219c439446f868e2022232c7890f1615bc2cd80cb068e152c9589311239a1e9430787e888bf3cf40cf918a889f06ac82142f989c25c1a058d6db09ca0be405889b9194e11fcb6c93b30952132c3b0876508be113c23782fb0a19113e23f846509b90be627282f9197e4c745d3847f13723364ad180b10e4a011465a8cbd089e4ecc4cb8ca5065a5582227c9b919ea02c4142955d0692017417d81e70ec24eca17cc0b11372293417c847f0cee1c94022834d0716507448f88b9089e0a143138cd919ea568caae834919ee58bc1f084528c4f329c4dc80b10e4a11fc48b865f09ca291c656955d05f6512c1a487610a19113e058872508fe0e2c02289b9149a0be4a0e892110fa2474480891f1172329c22783a7122e101c313865f195a339c668866509721b84b178c868cbf323c18a80ab104a32a2313c32b194e26e4058847f05f6512c33d87610952132c28682fd0c4e0ce4650450d80ba0a740f3444f871601141a6867719b233d433284b90a1a188417e839d053a463217cc47f0b0a161c4e4946319a102c6b6c84a90a7e26e4b6d82f905fa329c23f84cb0162336467a8ce319d619942c38621084e11dc2978413089d02c6b6c84cb137212a429f80b105f2329c23f846f808a0eb49c0892f10fa24ac48082fd0666197caae846e8cbf011420383951942189e02286210dbe1b8433f85ed8cca333a2dbd3012701143633295212a2502c623f80b12db6329c23284e5868e032c4c3955111dd02c605884dd88fe5b6c4dc96d9104a329c65a8a47195a132c654848d195511be673850b19410be61a4937105f2152c526805d26f2518402e80fb01920a740b081dd02964ca2232c0ab008a32d43c180bb195a279464943f7865a0e2c15491ba85f31f8c9d842d199ce336c33f8cea855b09ac0fc429b8e1e1f920c8c26703f105ce62383c516f903e611a829a81c3066c0b9402f89be13749e140258c2e09cc0c540238372394a003c0071cc2008ca5980071cc2008c17d85190a1a057c0e7877a8047001c73080e11d3e0bdc75782ad1d3238fc0d880071cc200940708e9f005e057c155811702c20bec95181b71d6239642ee8eb71d563a3436680230c1258ec31240e19c7e001c730851b0a1a0cac2728e5901f203840c88eaf07ee00bc17d8b2505c6)))) (q (q (ReplayFast.packedGroup 6 0x216a981c5c92dd50ed61da96e0a5fb1f5cb554807805a201a956c7cd26d123063ee92ac87730ee446046558ac6195268bcd172afd4bce0339718a49f17949274e9784823a5a7bac0431ee94b5629895d8a5830dd42384ddf826a307a68ccd191a720e8c6ef49fb8912091c4fd4cd78d0a335c16152b5a626197a3a9c5990ea658d288ed11d253311dc94c465f818e197a54ec40d081e154a34fca9d0d3d3f0e1d487cd1f864dfa5edc061250d2ede19d8d4097572eac5ed8bb6a54f035c2668eb2a5372f641968bc8a53312ac9a751db8fa61f6460f4e87a3b63a1a8bec63b22f949e61f08d8f2425334666896ef08fd48e691c965d0f9a38aa937c69729b5498630a85289a330ec468c52498e9214f41a294b4a47f1a1466b947aa4735974716520fa41e1f6c3ec8e14a41f383c3eb8e108a6f14dc71487d71c5548165238d3102d631da8fbcd251b3e05ac63544a18942035a8edc335067e31428ebc6651bfd473e3eb8d7ca39b375c3eb8dd8a38b218c339488d8a5e12ac44651c39e064cea8dfc0d7284946f6209921ea36f5a9c09751818826461a8bec05f09a645728bac7cd182d45ce1b08365064545c68078326a2d70ec41d98bb097570ec45d55139875a0ecc5ea48f391e6314419c8d40a24f281449f8018a24718a4a00804ea23f36f463d816b1a69446e91090a3032a442a881c5150a4e1dd287fc34503cd43ae1a293b09a2f0ec41d38d16943b0ec434282c3143a51ea874d0e90f9a1f4c6dd50e99b861f646de50e396f21f645b950df99e241be1498c7aa0a301f4a8d480d880e20341614ebb9d7656ac871504987621f4414892a7204b0cb49804bdb875e0ea45ed4bab875a0ecc5d5501f8e925bb280cd00f06494046064805301f50a563108294a01f14a47f1c2312dbd34661d38d189f970f54b624fc3901a30e27d9c14b02920772506c87310ea21643158a0c89d73bb42754e4ba92e392c3ec87cd1c6d3ebe31f95f69f5b155c1ad488f884e12ac4474b5ba4260fb48f944b389662d6a7d2cfa7253244a2086c3d3021a0e0a7d1c2fd008a11d277bc46d0871137e1a380d70a961f743a2859b0c761da441492ad09be0aec763c00f018a4eaa75ccb2d065a2ce2743cb3906662be22e7c5c90b9d1a8e35280d70d45119623293829d0b4adc9c148f386660cb4626484f855223cc178884f061f140c280830e9cd75a646a04e6197ce0e845ec44dd865a13723f7c59b25625544a7383d70fde2fea2e7c5cf0d55382e30a86170a521dc41934e099c163822706c7db0fb22dd2705c7db0fb2306a704cc170fae30526eec7db0fb23772703ca470fb61f5c6dd46df852212ec36f4dff89761b726f1c57327053726352965a8b4732742d1448f8dba23f447f889d11b64ad4247479d8cd61e726cec54900be57aa6b0c16b2235348e266958299d319a423f4cd1adde19a47174c698e8a51bca6c4c438e7e33a226ec3a1070e0aa420384dd06b52fee1a387492d112ade55b8ab500312d6e0359330951719f45174a89841646d2491c2891885097e2fb825e8aa7129c06b45378fb259821e3cc691c1a0f1c6b08bfb18d2383429b8e070fa6367439f8e0b0b0204ec5ad92ff073e031c6348e0d0aa637243c385371c0e2a2c5448e6b2af255dc70489228aa735845fd8c691c1a4c7469185531c1531a66348d6117f531a629b8e07263236745458a8902762d6c063937b0a9633dc8cd9579270a3914abb8c691d6a348c6f180f51bfe05ac14684b1011a43a229bd5a71c163834668853716b533462c585430b5233447308bfa9cd72a2c54485330a6a378cabc8b5a9c13584c6f14c8f80be323a6b0ccd10272381a668ccd113723822668ccd12b4e3832668c3c71b3a04d45ad8e0b2db24dfc25484cb125637fc480867f145e33421e3ce0b1ac20f1c6914d619ac22d6c3e6953317f604e470389b92db258bc9a48e090952132c6348de31bfe0a64310867f2c8a4bca6b0c1352a662fea29bc58b0a864acc2d48e09099637fc33f8537026a2fea1e3cd6116b6154c5fd8139078e381a6b0c1350aa62fea1e3c7cd0f0626e470482910d0235845fd96d9269212a42658de31bfe109c1e34d619ac23a1a2a9c5370cfa1a043428e091d0a37fa29bc5371cd6381a29bca8b151214dc9d38b5a8a6f159c6ff93491bc6109c75c892b11461f343c185370aa612a49974eb98f9a1e0c9bf87af1b3a0e7cb684e6b8f9a1e0c5458a890b0204ec5ad80c71cd655e4abb87af1bc637fcb07892c8aa7122c248855300d24dac7a680d31b393a1e3e687831cd61ebc497930306565b642a28a8b15125462735c39f074e4b546e44e618a8a2a2c5448e449ac30e546b04e41abc60dc23cec7830e7e030c1e28e43124e24a446d885d0f3a1e8cb249408878f0f1c0358636989f19fc3c185870cca11dcb788895122a576a47bc8f71c4e1a0c69c48f78d02528a349c36d06d6578c2bc45758a8a313a219c693086511d67b190ad035648ba097c4cd00fa11d4abb85251cc215cc6d98e6b0aea39040698e850d361a5c1ef812e88eb01f42668db311ee11d47354aef86760cb45774a93875a0cb453ad011211e0b4c8de48f78d2e3a1227bc3390666282223ac07d099a3a1423a809b05461bbc3798f4d0a2a149c06980c711ed11d6742838500fa13342b395770a2a149406980c71cc2) (ReplayFast.packedGroup 6 0x69c983846108ae44548f995470c262a143af8848804f17a47b1801d0b22208441187fd1192111c2de85f5245e112c36588550c4a20d402591150c0e47cc013923703aa0ac2223cf63083e10ec025802901123efa0aed0ad0bd23d8c00e8eef1de2111423d8a6d12fe111c0c684750326069c4788821222a47cc337815d0c2648dc54286ef04ba52ec0c3830b007e53944ce43bb9192524491b4373889611149179307243d06063af839a827b11ec90f40638bbe4672012c8e700c60604012931d021204f45d880c72b7504f64408e86804b060403192a1054655341a48881263a350c3dd82a3232601d409e83f1242600944ff927906e60eea012d193099a01f4992802513f10eee94a8289195d0dce39f80c106e634944fc8d291a3a4c5c18e8d2e86e70a246698cdd19ae331a0c0c063254206049e782a123260dcc1e4921316b60d141dd83b321bd0eee5c4829317410dce0c083730775108675c8335176d0dce2108373279e04d45b98b3916ba2cb45b894c10b0e1e72210d3cf2baa484c7438109117a10844d68c6b135631d49e5841d102d108608488bd0542464c1499331222a09c4977841d124a487a1ddc2a123264f3c3598c1917420a4c5c4863d245e2e245ea8bc50e7e44e45fe898d131e0eec98b8c1700ee05dc2c3884d1f7e4454396847287772f145ea8c0d0a16305a1b9c05d06924de49c7431d8a5e4a5a0c0c181077617ac1b9831d19f22c4c875938f0a7a10843574925998e334c2098ce4863b0c748c9954d279a0d1ca67431d9dde3bc453e91f31ea624946428f790b1a14f407e877d0dde5c2c18e900e9ef304d47bc4c8598820cfc58e49259ea6152c06592b12aa2209426192f10a52249480c87070dde028c046931f087129f61a3813529822be49b58b2c8bd70eec0c083e50bd60a8cb38919329820a2453e45eb8f1a56c4a1c9727222a47dc2f58bb1aba2464a2f5ca39190a1bd43749227246a11ec90f81630126232c85696cd1f450eee5fe85eb07762e845c4936b178917ae5d881810bd60a8c8c98289174129f609a954d06922c7240bd1bd18c11abe90f81350f3518de44890188bd72e245d88eef1de20f945ea816b222a5c9cad585132641060690981811a2216d48b54181976245ac1d485b517a9018e9b88c2d00c5050664e85ea80c70604082937100ea018c98d82a100f63f2c42b8db3019a0064a6581492755018e0c080630282464caa683452ba1050606993d480c706049b8807514fa28e49d380630112464caa6834b027a05048aa86270c6d050635793d0827b4fb47d780610c7e510c98b94d480c70604082812101b222f409e881725a64f648c9954d2ba20634031805d083a3d8c90f93a327761124144922f0282074485653d9818e4f5608295baa74f28e403a937b2d023a1c15194192326009431bc9f9262e107431b4e879d0e4e9a31bd3bb243d03462828636804b3efc0128f4c80c710ec0c680d900c64e8c7b1402581a208d41169237004a44529e8d67d29b54eee6928d1d082634ba9dad6a3245d4e9e1a591f29c0351d46f584b91c014e8eaf4813ca4f3256c4ac93171ef310743cd921e93ff2b0c4ff4a7d87be345c90941d5831a075c0ea81c9037a48bc7b190ad222a179493a941702ad27fe5608e13262e10749dd921e830306049b8479b96ba58c45a843bb99f20d1458993b117e214f421093b4830326e40c083bb24f20a848c9879b13fe571c90981352a9a0d149e68af893ff464caa683f1068a484c9e68b888f370d1caa641819ef229f4b2c85650aee047c150919323e20604a608eb7055629020c0d5dd2cb21e24a2d91d10e8a3bbc77896710a9602dc3cd9331222a0e6c0c089fe94fb3de47778ef1274e4e8c53e95c2a79b0c44998911494fb29f48aa81352b0a53029d1c7452ce2152c5fd80cb068e20943f390189ef34e8caee96590f123de29d1cbe3274e2ec49d18ba0a797134c7ce53c3806601929ddce2d082637da998c19b031e0664917933121594ed68de8c0ca7573adc4ea46278446089c1148626a74f2eb41ee9212a74729f4ac04f79978a2f8c5ea82bd1ef14e7e56e8ae108262b6a9c4cbf5082630429bbc5872c8d4dc647392a18cee33a491a4e59acd24a82674ce591c6a33a47085369826a2daa72cd36919da199466943bb87c60eec9094cb58cb61e4a656ce59195a080c65a536b82a6057c85653698cce19ac70751c5ac2e47129b0c78325a94d6e0cc904ea6ab21149c0535387864e029a7d34f16ea19ac5af534f8cce19a45b051cba14e0b1c8e553458cd227b29a1c56309454cee39783149a0b4cec682867f19fd4cee34086851ad90ef61de923e989f12bc62751c38a02470c48a5331a9663d8a8b5d5cf22d63062313d2370c4e3efa995cc1d052e2e9a528cf3d231211148c3480d851220323ddc0d700fa36cc528464b8c9600ac305823b02e258b434341318b3a103420780d72ab201f425387bb0261050e0a1882c94d30a4453483b126014bf625792fc8f5712b43d54807848e201a956c5872559325664a847e8cab182cb7943b98f0e0ee22b6c56d0ca94c7e75995229f5f0a8c7d74885803e221274bc6bf1d2d4c462b09728950b146c5424855833e5a4a156c2ad10a904363c6810c94db007c5364c918072324224dc56909354c162c196a8a5d31f44974485b876e)) (q (ReplayFast.packedGroup 6 0x3af48c786b90c8e27ec7d3815501fa162c1f9c5a119d1075601282b108b60114015871107e6105c026882b0ffa1644108864703aa428c4fd848708e63e3a2c8d223214e007402584bf88761114983921888e701344168871045e182c01280451562084432390a30d0e05543d38d271a3e4d24725446788f6461a22dc02505621c4455880450342116c021809a88b7235c0c885b50072099c4408e4b0b5a021220bd231042242a2158c2b10056009455880451d961014836918d1d7a463c00e86b70c8e182c0458fa718b2091c524882b105a121c3fe88712bc61a1c3d49185008e03747fa81110232100e1b88db882ab182c110826b293a0554a2a43bb8c1627dca4e4373829a1e3c8f841d5842242a432381d485630094158804506e60eec8c6918f0d6e100c63643bb804a0fcc1b98025008a06841588c6d0776429c201c66b18f90dce0128045034207141ba8373080242320d0c1a120850fce36886c524610ac60128ab1008a0ac483690a72152410c31e8a331f1e08d41f986132976061c61f800f0cd626ca158c025008a3b2c55881a10c7a0eec158826507ea5152158cebd297607e4201917701fa295415843bb804a0114558837307760fce13283f328a90eee78c94bb14aa07e4185841a86eb100c8bb4373808a084420091ec85e73e9c1088fba83434394108910e82e300a4037414783b2184c1288e528003238c4728c9d110605c40008416828b17c40a6886f006652a40a28341001205fa0a2c1c72d7903e60cd8472804f4d041794025804a009c0a2809301f10516155919301f242b404a9227010e3efc0a2843b00c2051c61a922f0db206941ba8eb705f9051e03080871f7e489c8569193246e4a4c3638489028e48bc38981a518e1051e7598057215a464c7778ef108b6119c0a381a1031e47cc88a96b72dea052c0678528828b03e40438fbf012a489c8569193275e487c1b98c35245e1b640d2844306ea455475b822702890dd643787170442493c88a437386e61c4c33b43739d6642b48c98147031a06840c791f3222a052c01994a90032019494f830b01da55520a3d227232648dc36380871f7e08048c991551d6e4f7a0a2c1451036211a07cc2ab01f23d8c856801d06e6489c1ba922f08ea112c2f280891f7e00a402587f90ffe220c46483bb243e17ec0f692370c0e051a1ddc44b250a18a21bac83101f10dce07c87010ced0c6687b944681f30aac07c4167803e178c087c0212802524207cd1931ec63bbc77890ad003a068c1dd922701f248bc36c844b0bca3ddc88a814b021e11b420594d50bf6259c4c28525085e10c41ba929f262a320443180a90e3a176a087c0f9245e3d8c856801d0776489c22591930346179436c8f77222a4ebc2c883731f7e580c75b40f9877642b48c98f630be212fc07c85f1244e0c6433a810f0ca248dc9cb86c702cd12fe2f883bb1ec603e41b9d22706e6167c4e389c519864c9409c8b9887773d8c8c990ad034600740458fbf097e48bc2f285910bf64ebc21d84d30042043c1dd87fe8b2342b42f28f630052464c0d1801d243e5a8c01094af0fee1ffc75b8c9d11920384a4891150e2e48da25fd0ad232617c437c845d0cea043c90f8653246e17bc8aa8eb70cda521218cc1a30c7e0bf207cd2c71d6d009e013809301f104f618c852881f3009c07c8591232648d404a92270da652cc9178715097e01840b1813d18d912fe38c921f08f63c8a07cd193004e48d47778ef1215a084407c818d034206940c791f3245e4454a2f803329525adc90f830b062e0254913847b201601940768ba481f348d48c990ad0422009c012809505fa489c03086d301f21c5466484b719a903e60ed954c804f009c07c84bf0b2306340af44bfa9de05247b19235097e025c236840b26fa14ecac69316897f025c04492271f7e00a425f40f9804e3d8c012919301f206340d892eb245d03e67b1923501f2290497a922f0bbe164421d9193013e48dc465826d07e2484a04fd49111d61ff404f4591a46a48bc2ef91930d9a29047b18719243e5a8c00f8f77222a1c5c3868de70cd637e225fc71906e6487c00f947f14d903e68c98f63246a4bd491786cd01f2489c38a84bf08da4df429d88e102cf33542568cde81f348d491785df23261b342c8843b01163efca40868b222a455438b92372922059c07c4591a32648d491786cd0e325a8c0458fbf29021a2c88a91550e2e1c3466444bf8e320dcc90f847b19811186015861b00990756026962d0ca9009e7b19235004a42b4013919303aa08440d1859110421ff421d809e83ab3d8c01381d4888f038c02741d5804a42b48c981a3246a08442c888210ffa07548c982110346164441087fd003a00940458fbf005204ec02341d5a44e0dcc04f4027a15a3d8c91a8eef1de2009c105915503aa063423a8193034e44548f9861304a229540fc80fd030a0ac618592c483ab48d48568027041645547b182b103aa10ec1059155273a48dc2f4801d095202247df92930052122402587f70ffe327445788c918b212fc0ae91150cd648bc0e08c72856307549ce9237029a48d425486b906e63acc158921f083e107498385bf0e1607f463189bb262d0ac61b99237246a1ae423d8c5b0546379a013c02703ab025c913415d8d6a523a013d0ad1ec63bc4254815d243e009c0c684750326) (q (ReplayFast.packedGroup 6 0x31bc31184af18d51f069ce82531c961f0445491f0918f04cc0128155008a15cc2f48093124a16844638611260e1a5c22786d50c45231e2228de518c211ec46b485bad8220d23c5d3591a25009e22480268deb42a410591528d13090461e46118c22486226bc4d7242e112c7ac44d7888611147ae41338266135c34481c90ca91a260af81328cdb15cc34b86f510aa19b43c54133804a135c09986888f873ee40ca8f8e82670a8c09946f58bbe1794853469790b648a2336c57310aa411c47182390bca3cc40d4c44b1f3504ce9ce86f50cda1a6434b87c312c6528409981a9188a01142f488550b422e3a0d4c7c30cda1a643488187001e52843a888ab0dde06a453087bf0aca15dc3a8859b2562231c89847c3812619b434c939d0dde1bd42278c45011201142f4857310aa168411c8c7918d619ac8a8466da73a1bbc37a85ad106a2694455825d0c2e52840d48821030e1d2418b8a61061600fc1bc915d0cda1dd429e87c3008919b63b593330cda4824a4a900e934b20d4377897f8126113a41ac8350fb21f3463d49259e2a3d7c1058f3091e3239483f82c91fa5239616382df2005238e82b904304723e3a2f4c5e9244506a60d490a51e2a06cc84641a991c6069c0d48f5c91c747ac0d58f5091c348ac8a782411f71235e0c990a690e3452484f820b2419205e0c285bd02c91a2634484d729de21c2227c817089d231e26d853d013a1df2441d4d303091a2601284d70d1221c604b870a8ae715cc887485ba14a082c8a747c3883a1f0a40bc817032a067c78a4855908e3eea3e1c5ad0f8648a47af921908921a1ea4f86870f9a37da3e1c6110cd61f0a423cf8f04163e8241acc790fa631fa416cf311ec2090478048219d2234cc3e98d38902f42947ae819322191f0e3d486868a273dec2cd94df0f86144cad547a9882648e2344c04505421c1c75980890d121ea4918922322a23eec2d082411a6627e43e696dd1a691ea675985e90b4218ec983861108f616b454696dc8d13022404982a10e0e3acc0a681fd2cd607e478c862f0b7e128c084863b2dba4c1c2d68689243248c49118fbb1ebe11142d084891bd51a26b3584a3008a1a24335847b24363ed42d086ed89123882344d66b029a01147598ee312e6237490a863b2dba16b43359389247204e42098df48a1b143488890dd04823e62286c6890a1a08ec7de4689a2a6091c7d04611a142082c8a545e9a29a082c8514573a086082c86e44d791ce0552233c7d10ae50dd666883c683ab3cf476c8fa682ab17a4012815503aa119c725874506ea135c8c6918b0d9250dc2a3853d02c6461c9078cd108261a2226bc375004a05540ea92eb08cd0dd6012815503aa119c2f4918d06ea462c36482fb09ad0dd60e883748bd317a4012815503aa119c308815e8d0f527c6fa46118c22119a32ac2fb276118460c6871523161acc7d7809501161c6479e8fa71db2461a2f4c1d502aa009432a846788ce1a1c72544679562184413490e504de3e9c0168221231a41b42f486b30dda119c8c546eda8ae5c42233c6990dda18ec8c485ad260e119a3cec1931e791e2e01697108da302540f046af8e6e1cd2345c68b031e066c852468ba0860694886460d8b921832344cdf90fb237ca343cab10cb2232c94081f28cdf4534111910a8c97151c325466d9dce3b8423d8ede8c97241c96d462f9c923d32308c8cb156117be2f78fa104463e622f7c2271d59127e224802082ab00940aa81d50cda239c24f45738f9a2dd224fd18d231e1adc72593830cde17bc24f890709af392c3a291910eea1e542a58e3502762dd224fc573029217dc31792b70e3218448c384d7093e022c25344d789ae46246f6847b1c1d188e63b87d918f917be3c4878b0f1a1e9c0a4818d0f4a462c3038623044217bc0e781b71e7a4394325967d225119be56387d9157519b60aa870d0cab18f497546298186216a305d3830bdf1d143c4877d016614f4b2a45eb87ae537a2d6cbd70fb21f4c70c4591a706392a2a9c0b327061d143c489a488b7191c4fd42f38362066488641af835e3d740d691ea835f06c40d78f508303184c3b9818084533c2c11482271f790ac68a78229245505560aa82b105e600920aac02505622ac483681551e7a064c87281ab2316069c8bb845b230a0fd401243f3a14e0fcc851449d842248a2158c2b105260552239c4731e2a06c48524473834a068c7ae445b84ca295220bd3c70346063c7934155804a05540ea8f3d05e7463404a8711231216842d78ce8856301140124235845e522a0eac40500490686303860b22190646206855282ab010c0128ab102aa01140ea8eb3250608d48c4906d231a463c8c5844b003a17a40ae88eb0ffa3ddc02581a1005206447d34235a5063acc02184170562429c85290a30c8e177c303844b2922238c64e88c7009a06840c88f8f046a12243444191829a28cc0c8948711ae00e40f380090cb60c2c188837c8563010c00e8211244648a422585e529223ddc47581a10ffa008415882f283ab1014836918d231e462c00e85e901163e9c01481d511ca23ac40d87fd2d66012c023843b089203748c38ff526661074276919101720b54a41916e83ab181c0ae849d087611240ea9190856328cc87f88d682cf11240b341d5a666461a0aac02515620ac4388845b008a3b2c0ea9189231a) (ReplayFast.packedGroup 6 0x162c99c85a88353129425185110ac616a20c8c5251fc5051601481f4804b0094099c13301120512099c317035205141578963007209c4727813308e60f740c84133835205141578963007209c47278eb50266144c188860a82670bcc09981a9028a580c157803904e2393c3f68963104220d432581af0d0e32447998163056217ba179c2af0352051401c82711c9e258c0c88e4b035e32442894271835205141578963026609c4a2682f30bd6216c72584730c761a1c37c93af080a2942179c133055e51340d4814504e200e40a59619295616f42e584730d3e20d2158c1b105610abe0a28087055d07560ea85ac855f06a40a282f30c7a105c1a282af07b9105e179863d08be079a1f9c4d70f7d0c5e043814485e70bcc0d48145007204cc18b8345031616f430c86d4862f392c3a281330a1a5362179c145010e06a40a2831705e50f760458712862f06a40a2827500fe035c1338039029604cc0e281b709ca022c3899317008a5354078846d0f850bce138954a845316f4345413d862e04f20eac7a90d0d05160a2841702661ba40d482f303aa08a42899439270615dc32783dd06220fca1eec18307ba00f4add4229828a105c09986e905e6024c0ea883110de513441088350cde18e20eac145054218c40d4414582660bcca2684170d460514437822903aa1c4c04a84731889075617981450352105c09986f90c261b0a0a2c6a3082e36cc359813305e651340d4814b028a4f3cb6e83410e26134c04a93af08e607520a2c6a3082e04cc179944d028a1c4c04a8473106907560ea8044828b1a8c20b8db302660bcc0d4814b0c761b3c0be866d028a09fc032831111dd1b3e37c94a901351a8e20b813305e606a430b86e70d461b0e729809a8d4706a420b869902661b8c32682f3289a20d42398033295a52243a497228d17171c33c466f91c206ac4164639a1523e3c120905685e71a8c0d4814b0266105c3598db305e619bc0e2871309a64ebc31c886f068205dc9e785ad0d0e1a2c98b87a88c7301140e181b7038a06340eacf4f03aa18e2345c405230d075620281d48cdf0bcc20b81a90cde071c361466f8266554c20b81330cdb1be404d4639a14218e48c342f3882e06a409986e705e604cc32683f38a1a19e2179c1c3013506a636783f3082e1a6409986e30dd21f040d4944d10de021c345852b1882101433641a98f821b3c1f984170d3204cc37386e30dd21acc179944d10de311433780451e9e1684ae890e520da3cf42f281a88f831b3c1f984170d3204cc37386e90d6621bc3e0808700c214ac22f804501e21684afa93db1a391f0637186e90f811f0e6f68df31c1e12ac70f466f8cde462215dc0a505751f0615581e08f7f48847ad844924291e766f08e0087d719341f546cf9c961b3c0438133055604cc1f986e90dc60bcc0f088348d9f04cc155813307e61b9c37186e90d161acc32685ad0cf217ec2fc89190d0e542c3d4918722121b3c90b478b820a5caa367cfb51e56487231cc20322951286206840f09410fce31c813307e61d1499083408c73392c1f981330c721b262fe92c68c731b3c31c813307e6194c36486788c7318e4367868b10691b3e09983f30d7b194c15081fc8d6f18f4a26463987e6080409944e589ca18e222fc2ab02650bce22f82f321c918e68c786bd2315139636286d724550bce22f82f31e4d0fce09982ab02660fcc35b86cf0c72021c0f081dd09ca1d7c36ad4d91c951b3e31e86d10e251b2627285f10d87025438946b787e61a8e09982a30ced14362fc96c8882f19dc09943f387e6064428683f30c72021c20b46398a5609f44af43f38a1a18e41f98c45080a1a8a1f9c6390a1a04cc20b868b0be21be475983f3010e14aa351d0e5225208ec8c743f3904218b41f996dc8c73143413e8639254e022c38988352dba26c43ec89aa8d171a2c8729457231518e62868417010e09f220bc639082e4392286c0890a1a1adc4af8c4502661c0437d86a322361b0c24487c31f311b0e09986fb0e02446c41085a11a52378c25146b7854206444bf82a1153a04cc2f885911c9619cc2e38e848d4744449158195215106fe0df94ba845308a47d241af835e462c8bb81b31e7911ce239906d1e7a06ac8c545efa30e11248c541bf8c26393c01f81be806300c401a452b8bde14aa22fc45f033606647ae466d812a16848c44639882e1e7483646238c0202ca308c745270609843df45918d861ada0c8c1910c450fce2eb85d314021f644fc41bf807a21920c8c7d70fb631e20aac5d5081e1a8c0c84133826605540af94ef03923a62099c155012e009409983f302aa18e4152818d038206f40df878b0d9202cc9998089008a164442a86110d2e3b644924639804a04cc1f981550c63097412c96c11c9510b689f91ed041642321f9c155012e055409983f3054a0634012842d0d92022404980450c6216469ce8f190b2118c633685e8885b055409983f3054a00940ec86310c8218e49838045085a4e742f489250c2216842228df50fae37ca361c7d70fb62af2216c133004a392c759842d0d850fce1f9809702a90fce0aa829d07e51b2636792230d924882367c6cf0daa48a2361ce850d6f2b143ec8ab8885b10b491286b7244510b636186cf24610fce0aa802502661f0446380450ae617a404989250b42392c1f9842d0326)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x192e20985830c9519be25c8b3a8c731f2431c44839136120a1eec52f07b919b62858a468c63161c31841238246239a325c427121d18c6209852f0e5e3bb427346198fae2de2138c58504e1184e333866b17fd048e2c58123012a324a305c117104917be9bf8289260117ae1998406877b1e1c1de45958e5e41e21a8c09706a1097e12f81608abb136c8e2451384960f4c08684d79d36504a22fc1350b2a2fa2179cb032a662bfa091d34905e6048c2c5845f0fc61f7c5268d83145a324c6ae84a9099635a46b885870cca11dc21384d7166604d44828bca89af144c4c542f3873a162c09184d705e6159c06b87df0fc6117c6498a970cca4c7433b8117012e24140a78149140a0a442c445578e5e056418a8b568a9b225c46d95f885e7135c091845f0f8e0e1417996db2db2144c2549349099615345d38c0318262fdc2ae96528a9b130c2a685570c3233642d6cce300d64bf22abc72f2ca6245448f889d1172155c1968da5062a36622abc667052e55841d581251b4a366494c8dae8a9b0f1c6db966519d63874196829708ee101c43a88971a151396397956085e74d2426b81230b16117c3ef8c93095213945b1866516ae2d8c179863116d9139626b81230fc6162c22f87df192619dc09a8ba72656199c04b81171e8a03747fd44d78246117c3f184d72db6144c71896db1c2e1cbcb6c84a92db64d242658dfb1c4a14bc20993a489af135c09187e30fbe159c06b858b159213aa005c0031e0a0b4c00544d782461f8c3ef8b77056304d460e412388be1f8c3e383850a860e7499684cb0952048c15884e5052e135c04784c30aae17ac9bf89270c96236c31c8d5e89cb326c9568c9889af135c98e88810bd64dfc493892b11b6240431c8a2f0d0233f226bc2970aae04d43258b2885631e0c6508d6527e22454781937f148e220426184d682471f8c22f839d0a864cb425484cb269204243e383850246130c28982b109ca16b430c44e58f060a5c2a6861315461394956860b27e115762f7891e89cb2f443258d9a85631e0c523937f0a16249c1588ce68247117c2a1932d0952132c1ce87c7070a048c2ae84e5263a15344db85ada09232a49568caa8a9b1e0c14b86130a9a4ab49f88d0f122a3c0c268454d852e366c686867f09a24b8475244e588be150c99684cb070a139422f8543265a12a426587c7070a0a5c2a6861315ae192c59b455d8246117c3f18543265a132c1ce87830f8e0e14523937f075a184c49388db0aba4c742d68ca719be335491f8c8c8b5b0a249f88d268abb117c3f18123148e4dfc49388db0f061f1c336866f27e22d7a091c7e308be0e742a18677265a12a426587c7070a2204091855d09cb139409a8b0b255a2c222aec88126921e0c1c282970cce15342d683b30c962d645a693f1122a2474781890109a21ebc3708b1b0cfa187c31083c9232e0a7457a454d852e4d243c18385150e04d42a692ad05e630122a6c78317f22fac33f84271d4a23f42a688fe89cb2e6c9568b9c82470e7444087e308be150c33b932d09964d243c185930f8e0e14336866f15ca4d3c5b38b5f16a60ecc9bb858708ee139448a891f07922274779929902461572337c7c70fc6117c9a48783150e04d41798c0e8cdb5c945d1454d913a236c2a696408c9719fcb2288fd1d4918e633293768c631cbc44c4619816226da309d37f075a4092305c91f1b4e36442f7c8b9267517ae69e92ad1a7d16b656f92ad15b916565ef92ad17b915d69568b3e8aaf2f049568bbe8a2714fc05d93ac89cb2d4c5af8b67247e2c7a26bcb2f026a2f1a23ec3d11895117e23e845f022e15d222fc47d0fc6130cb6c84a92db61f1c1c2845f09ae2b345678c1f1b0a370c1d5832d08fe0a5c20388752692132ca318e191bfa389c71984772609135e26196d909520e1423f84e5065603cc05580bb25364d242658513065a135a289cdb51b46365c9a28dac89cb144c14b96d90952101c9a484cb266e1392289c3ad07662f62272c87310ea17bc781867f1b5a38146f78e1b1c8e155c98244d79ade359cb568d5a88bf5b6425496db158a2b1c60d8e3b148e1654061873f2692518c2658e151bf238bc7118477084e1364297845e88fb13943f184d708fa144c3ef88810b5a11fc2c587e30f8e0e1464984a9149a4d242b3931d11ee17ac14b85ef080e0eb41d88d148bdf21cc43c889d1e062404af38e051bd2368c21392e88b5b0cec19a8d448a271f1c3ef8e3b1102291c39f93490ace4c746fc8e231a6e335c70a447d89ae139428987df020a162c3f187c70b2e324c23e85ad0bd72b3448245ada692159c2f585ef070a16b4439840706760cd40718d6f0ace162c649867f0c161ab47a38f6d01224d9c1ef460baa6635122f5c29708fd16b678185eb1ba64f0497d85ac8bdf0e7c9fd8d188bd7227478189571b8e4a346e745ad9a5a54cc6d6451389ae162c3f18ac5158e13ae4828c9289af1f7c27284eb1bbe11fc14b858b0f8e04d4649934909962fd46008c0b0cd2135a275c7e3026a306a272c7e30f8e1f7c5bc8b7508fe0a5c2a18b61269e4d2499684cb16aa2da426bd28d111254c224dc13517b9117e98288be882f04143c683d30496252c24d968087bb160c98543178b261cfc9ae937e85e7045ca6342b1878e236c9f842af8b0e245a138c587078d07d62c284ea835f) (ReplayFast.packedGroup 6 0xd462b3807b01ae06bc31784d506a10cc62c592b317450c1614780b7060a2c544dc8cf50162322cb6c854313be278423f8e45099633642d68ba6860b02dc147854313be27849968135120a2e9a17ec08f17250a3ead380b7851e2e8405b94c0851f327c05b8b0f13aa275c022828f110232ec23f885f073a13ac168428f816e2c3c64f8caf0662030403a89d513ae0114a0d839f00320a3c678847f0e7e4e0449389290c5621740ac830505a20a9c05c9312851f27544eb828f1e9a01ec645957719ba01a4a0d839f016e2c3c64f8caf066201146158cbb070e0d643ee82fd10e6101c1e1839d0c4d0f0e7a68951008a0e748aa42fd85520cc442c8867113a1e6418083570a0a08ec17e4359993e0e1c1548c8b016e2c3c198804519da574c341840710e62164433889d0f32141417ec4930ab23eb2147c9d513ae392205bc9d513ae02dcabc938526f6031ca318cd3198e01a403e82d119ba131444640b787860a3c6578ba1193e27544eb946308fe0b441d5832d0a161cbc6788745016e4d8c1ac83d119d219dc925876523e902de05b847f13aa275ca3182d1193e0a3c657850b19e21cbc1968ba107560e140228c8b08a20bf4b388ce92ba65582228cc9f13aa275ca3182d1016e11fc3978271051e32bc1968ba10756334c2288385008a05ac1468c392ac221d45068ce90c5602ac18a92ed22fa331a228c05f198e2754af882d10a5e0174021828f195e327c6698413078611fc285872f19e20c543c688b71126240422889d10c410f0e1ce80b6851f182c05bcba1078602ec16880b7193e27544eb92b9098632bc1478cf105b7142c23f428f878602dc4ea89d72572130c65780190192283c17e88ef0b361d1414780771d6a02246448c8b2ba205ac747428f8e8a166c4eb89d5078602dc95c84c3195e0eac00c80c9141e23bc0af854b01760b4414784df086a1a9416d44df941e0bf419589d513ae4ae464f804509be33b4aae847f19d20e5427244dfa6c60a8464a84df08e50a3e4eb89d5008a334c05b92b9098632bc1d580190192283c17e854b191605ac5348cdd00d60a3c67687dd2b163e7a534c0c9141e57443a2859b0a96334c05d82d11b3a10d46638d552c1614a4209926f054a3b121e1c9d513ae152c9cd89d513ae011466988ef0656209465793872be20b4464f804300be4ae404380950126331c6aa81072aaa104c1ee811f054e33742b184a308fe0f0c1ca8cf1230e1a94ae849d381fe56e24e8d26f19b9188617e804519da33a4aae862109721b822c7c47f0f9219fc48882d08a9f21cc43d886711aa163c2a8854f06b513ae03a931685a329f45348ce508fe162c2758b9f2566324c6538ceb07661e0c02284cb078e336c168933f272113ae5348ce50b16274c4e884ea94fb29a4ad38ce494d329a409d8b0c94d304e45cf937b00d2274c4e880452af201f466283c7138a447466d4a49850a292435d446394820814109916888b31164231852894ab5b3c52a90d3041a419a52ac209042a45a2528c0bb280d04f601f813c8583220416042bd857a46948d686b9235d0af615e86cb0d7e46c215ec2bd234d1aee35d86c70da649a2524c6c10db2498a34fc20d1f1515de502827e8abb166c2ae96170aee1a7c33944f5a54613d2519c1852201281603f91be93ff2d940358b1c85b74bdc25342c581ae131c759417ba00205ec16d82c51f9d23a618a8d9286ff04241bf4845908a23a24fbc7852d4127a631c91c3132d229645288bc938f39640fd48f78d96462a234c40d081611a202dc05b2b19210e0598907032d0a3e9fe8843051d190e47b864281f7144429280fa938b15fc2be83c6914b02ec452438f85520e3c8e8485f8f0a217a452d53d253d217e1c792d48e8f20cc91746298f0e1cfc31443c590fe03b417242ff878a0bfc877935a8b930614a5d95ab0b7a1d1c57643c585fe3c840c78f2c85ff3d2c877907a830706140c185c905fd0f061e08d608787030c1e288a518650cbe19783c310be4e023a6c2b50e9913a615f857a82ab035c03f85c302a9105620a84e8936f22240c349b3a7fe233232fc3cb2c49042e085865e91ef1d6c987471f8eba1dbc29484191e4a421481f819f1e210af635a91a88217031c2ce810b262604ac15e807d0b921c7c47b49ad8c7657da4d2c52d27c503364d280cd025d269603e91b6850f0a1cb45498b87a6135a4bfc16b0786439a26bc24b09ae34aa0c0c1c50301255e3e88a6891cb128494747c3869238fa325c4ab0c950b663ce87c282f70b6447241678362059a0aec5df02b9035606a817a8adb15a42b64743868e407a357c7430d5d252e2908a849217048c4854919812a021c250862e89bf18b426f490f8e8e382a427c387109d05fe54e817e8dbf1f6c36f48f789c23b1a471c19f1eed2386a798f9c91af154456548c785c2368245fc2471491226e4f496ca8fd30d1c3f448898e8e4c0a432c3951f851f263e48c4e8037067c00d40838106035c9c5485b8f224eda42ac7d523ad04ce099919290671f1c09945eb852617aa416d3e51a46588403f869b00ba4b3c20c827c8fc704d45fe47a982721ea23e0c3c326a91efe09c94c4849b1a14126947a86bb15442a7835c8f5304ec56c46d58a9620ca367c4db0a7a403a361c53d0ee91ab609d8ae68d473084585469f8c9a59d2345c0af1fed)) (q (ReplayFast.packedGroup 6 0x17542e185d129c602dc61488d910fa0a441c2894301ae04e449a957700fa5a04069839f2daa251a05bc3510b9617642ea85c30ba2538c06b840f016e511c29a813908a2253205bc8d3120202dc09d894c816f035c2a384c7058a11a433e861f0dbd005e041893f0522172c2ec85d506a2170c2e894e30026035c547895b144a0cec05b964f155e005c0578a791ffe3fcc2a384c70ede11a205bd4dd05b5005e512895b0816593c55784130d15004e041893f06a2004c06b840b224a367405b8abb14f22a3c5578291002e19ba05bc15506a6004c168815506a6035c20591251b3a1664a738083127e0d442e885d50bb2172c2e194e30522005c759843f016e12ec25e8a6e816f04e48ca83a912f5005e041893f0522172c2ec85d506a2170c2e894e302aa0d4c00b80d70b32539c15f818b092e10fc05b810903fa312a21fc7450026170c3dc94d9154d062e0458a9c82ab035c2cc94e7010624fc16d80130ba2172c35487bb07ca05540c583b105a20a44a1d42d18272264a0aac38506a2004c55d8ac3144a4124522408386a2035c2cc840f002e1764206935102aa281425384a10cfa12a423180d929ce4cdc041843f05a22b0a21fc35108fe204c0c587d3027210fc4bd85330e7e0eb4794447f86a216cc547441786a2105a231c5d902aa0d4400985d10b8619c44ec87e51c9601148da829707850b6e16d801329f911466108934887f035c4c18dc112990f9e21f83fb07fe47b216dc3510026035c20785d1002e176420682db03fa055450284a713b21f94725826d236a48d41f3924c85b701142e182da887f46341fc917e882f33cc54743c386a2004c5558aba877332b482982d722650d4600980d7099629343ef85ae8027035c264840d01ae588451c87bb26da004c53c81391305004e20680d72c4228e43dd80131586062e09c899a80270ee420680d72c4224fc1d880130316103406b962114721eec2d9418b8772103406b9621127e0ec400987d30a664a9c33e8a390f76166440984b702723ca449a873f29ce25ea098c5332889004e2c9840d01ae588449f92a70cfa28e43dd84cd0b32102c00b85cb0026256c4c794e7224a0d44522813103160f945578a8f01861ecc26c84130a5e24b488b923b118605ac21f94b71ec90ee620680d72c4228e43dd8a3c86a31e0c55f42f388863da2178c21520f50b6e0b08eb085a31554522428fa0d241e416b8fcc83f7118c5209135041a46d20b7c3fd1065020e00b85d901064dea098ca450e7e2b0a05bc5cb0026062c49f85d103f62eb489590e704723ea2058c12525e501160228131224a102c06c858d016e02c409c828f073a518c4ef841712d904c605887bf008a02dc058813b05b62c5449d8939073a0f4ca0d4045816211fc2c0816f008a0b44296872f027604e41ca835105e604c4569931916060bc40558b0907720e7458294072112158c25686a2877302c402283d30496504c33e806900fa2c2c4d993c485e305bc19680b1027204ec569852d109e0bc458282a70a2504c6179847f01621604168816f0e5e04c409c852d008a2e6c1dc80ab27c23674315907d17390ee605881390b0205bc397813112da25bcab541318a9202c409d813906a205bc06392d9263204c49558ab32af202ac19589c1109e26f2179c2d108fe05bc39780b1027604e41a8859f008a0ee45cc8b0726f64b6403e82f3196d0ee6168847f02de1cbc058813b008a2284584804508fe05bc168872f0162228409d813906a205bc058859f008a2e6c9bd92d900fa0bcc65c4351816e02c402289e113be2c545d3957919b22284666416f82de02c2147c2db051d0cc62c6881f18610c16269963e85fb0becab642db820a1634528811f127624e405c92dc851f25b4af840b7816e0b44058813b02720bf414782da85fb02dc16882fd127624e45698881073a13aa17ec0b705a2449420582fd12da518a17ec0b705a21634440839d14a10b6e58189bd137e518a147c0b705a21634058847f0b024dfc49388db051e24ec49c8ad3160201d47b787250a7a4c5427c428f8162160405b82d10a7e1c947b782fc816f02c41478305016e220409d8b0305b62c0205bc305016e5314058430588fe0c1405b8b93060a02dc3c180b1008a0e5428596512cfe2e52182c28f02124be41cf8ccb110211fc3c183050a16023a182d37b00fa02c40228c8319564efc65442f399864222147c0b70f4e02c409d828f172e270c4e08b0514e64e14412428f874e1e1c058813b016e01141478ad3160211fc28589cf16060bcc48a80d31e0655dca3d8b0a851f1e1c05880b7008a0a3c5c98305172a209405596a108fd0c161c383a70f0e02dc3d3804505ea391c39f832d05520ee41f08927125224ac49783b50ab221a442e88a310fa2e441ab92890602101c0f4850702d20a1413c827b00d201fc33e849317390a3e0478387020a1e1c058852d0f4e011423f96110156209494540b7827202c6182828f016e11fc2a189b9265a329c25484cb0662322c058813516222c2c2c78b0886630ecc3c180452e021ebc49588a312020cc466a939119bd0cc60228291096617b436e428f816e0c141478ca70b160cc42a185a909962e6c2c78b9c851f02dc653847f060a1e0c147835119160ec43dd8567277201144e4923f13990d4605b828f06a10d66a0580832d01) (q (ReplayFast.packedGroup 6 0x141619080c7069a554442b44f9873e0e841d183a709f24bfc4b244f9892625148cd89e687ef0bb4190c5050182129c27c814b029e0c841cf83a112f21d440658328864326544c8834d2e1225d40728015029e004428395512a820c841ce83f68643004400a95512a821d941a4853f12d226244bb8321139d141e4ba80e5132a0d3400a814f00225544aa0839d071d13e61a680e50182167c00a814f00221f9427c850512ea04ec49995512a820f846bc45058272030227cc3a5074e266227bc33b129255441968a3089bf052c0a7894501a630ba26ec34d02762594aa88a72894f04ec49940e5880a039406087d30fb2167c56685911456129a072c0c10fb2175c2e985cd0b8a280407284a781821f641214451827225d21c8c13912f9090e09c899481cb03043e987d9027e299c06082430722124c07280c10fb20aa4525439181ca03043ec87d3027e28b453582a9149e554450940e581821f643e980e515990e0e09d894881cb124c07280c10fb2167c2c88a4b02d626c4b3882ff82762582176c0c10487023c09d8940844729ac2498a30827f05340a7810d1599039e0a6814f027d03960a7814b029a436c06087d30fb60394073813f9592043453140e7818205340a7814b21b6052481f90e10b4243d438090f904160112072c1eb008903060a6814f01ce114451082ff0706263408684c508a2053c0a680e714420e0c4c6810d14be124c52182a9029603040728ab90fba28ac89e90fb044627e2072c291263627e2060c451029e05340738a21070626340868a5f157a124c52183a105521e1417f8243126204fc26e84070aa221cc43a887710b2219c42888db101e0c041ab89cf1efa1e8c55687250e521cb4324858d0a7a14fc27c89592c8602ac060879915720bb42808741072203943f88193104649d21c1cabd05fe090c0a6814f094e297c084878d07060f441e6839f13f2290c022828909be101c43988751076236c27b87dd15725814b298725155a04d429f895889ef011455e85d3029217140a784f7157219ccb02866723be0b5486944f78e8a1ef433e89f9024200449378a9f010a01ac7d58287054626aa26fc4a714be1e340a6814f02120e0c3a283d113f201141e68a43024205240a580110f8e16449378a9f010a01ac09a8959271e26ac0b581531f11129e55e82ff069a129c262c39d1065129e1d280ff0f0a0bfc1218011026a256450182a909ba0d6c435886710a6217448a8301139e2ab4aa2853f270e1c944d5818f05dd124e3a8814b029e0f64069832888c71e34ad843138292053c1894451ab4e039a189c46320010abe0448097035d039e15780e70a86025c99642af9582131415742ff872a2af2157cac101ce0a145108243157a0e543e68783080e21cc44e8f031c8e290c5018959026a2634a9980d31e9a27e4abb8069143a2a7a121c32d08a2290a073c0e704862b0425384c5157a1e0c3e68a21151a0bfc28582af155a1c949de42ff94422af41ca85d70292052c2e2814f1486124c1a287490e7659dc3b287690ed626ac2c694e9107e0bfc62a933506261162262c3b3075a0e9c4c68a431102297a253c5d3029a05242e281170cf211fa250c955233e3f7224bc14d0292053c1dc44939406256496a93bd155911a6810876505c9090e0a68149024611fc2c585430485065e2e985c50ce9039e0a68149032e048c2348197024605240a6847f01ce052c0a784931412162cad282438ba617142d482430b55124e0cb81230292053423f814f0af6118c088849288c705240a7817b82f623c2228c33b2aa225621eac33902a60a4c835419795822af43e68a2101ce290c2eb81490b8a053c0cb8c4913ca1cec05d895906760c7c0a6814b228e44148c1822313f204d41ea898c832f05340a4814b029e11443f281970dee1d8421f847e81cf011424b81231582039c1968abd26fe24bc43e87cd070a118c1cf814d029e32fc2f58450892f05240a680e7065a11a2157c395055d124e2c585d3002a171408f8c971876090c33d447f9d620112073c46305ea05240a58a21145a1e2c091847f066a13dc4a089a3011e15149d988bd12161f0c7d981df12ea0f843e38a1b142228a4073875b2b621364297960b084a4e8223fc123029a0524234cccf0089118e2318a210246552a231c149029e552c0918ac1022e2a4a228c149029626ac51a87e4881f05340a5840e887f045c44f44178b8a174c33c440d8ba605340a485c50819103ea94807f04f1103633c8eb085b7004c2068bc7144e0b6c6bd812309d6004c16d8d7b081a2f1c1e180ab0816360c5138d750c5e4d242b3807b1ab235946b68d05142d1036009840b1b060b6c6bd8a270b1604d459796d927661f1c7b995f1099635646ba8d811ada14bc26c842727422774523440b85b6569c6bd43c38b16048ca0343518b7a50fa16dc35105b50d4e009941a86a3023c09c8bc68633004c6d542db82762cba168c13b15a90b168c19147040e480a041c01300a64a7c041418b802623ba0aac8332425035e514808f1792035c6c081391afa5b649d996db2692132caf88d670f8e36146ad8d6f1aee0ecc33f936f142e59fc6a240d7811e2f24b0e81391af902de0f292f503b9020eaaa8018802f0c6442a4013881e103406b945900260f0c0098083127e0b6c00b841702760d4440985cb0bb2) (ReplayFast.packedGroup 6 0x42642d087950dd906fe0098f8d1cde39b40a581bf04b20974a14908f2b92426409286b909123022228c08925d63e340498f132122221484c86ef2c0d0fde02280890126241c1fb8f131cda39bc7c685f308a2424444290990dde09740df44518112241c7c680931e264a940798fd101ba4d3c38286ef213a572484c85a109122d92207c01316de04d43178c1487ef025c23685ff07ee103c82a825103fa171c0c3843122b9103e04b846d0bfe0fdc022820d211a02247c68f13253a045c1ce8fd1069a567406e81450a764d3c84c8471054210c4a4d43f7836a0592031d09720aa410484a8f1300c63e321e5d40b06be4c4a1c7c013002223ba1c1c0131cfa19cc2e9864d1d09039630980e4862753bc059430f861e0c4c8e082d724010c4e18782e305924772187d03520120b2c80a42ff8c1202c2176cbbf026e2c9a166ca470cd2199c6d142c785c644ca111c2e105d640520cad13b1b9a199c6e7414f829e0b4c16f9477041644da0a7ce4d04163f9c1638fe4827f1da471e412f9cf239ec2bc40e78af22a6428c88092ced039660d86691801034644d873081833fa41058fd68023004408b8194802306540608139002204ec07380d101ca05240a5812f133224cc9c387dd2aa225a44bc839d26c625c41118044825f06540a6814f025e04341ce412f8182004409d8dbf12c9005639788a08023030409d8139032a0044aa8893311020e72008c0c1025e16040ca838501ce0394008832d075a245c9bf8725124e24bc46d887d2c8e101c3308285092e0112008c0c1027604e400a80112a8236fc4a2412f859a25840ca82ed14ce01141c280e701a2039406085d70ba600542e685c50272265409f92ff1102332c097839f14962804552832d0e7e2032176c34d073a0656176830f14ce039c06880e50182065444382fe832b0e1c0a4814b029e0cb415491d121e641fc8dd87dd0ede2b348e4899f032a25841a489b0861f0c4c05582ed01ce034407280c1002a04e4187838301760e3c52e852d27de04bc3158a5b20fa295a1c7c0c101ca034407382ed062604e41878383029e05242e285d701761cec4ce92ff073e036405580150f0a5a84097951f15360f1c1c793bf0fba2ad21c1c0c101ca034407382ed062604e418783950b02174c00a85c507061e1409d812f008a19e44a789530cd612b41e2cee511ae2312187c97d061e129a189c0e701ca05240a7846906250c3e3c280ab01765a844c442ed81ce039406081092b6215943c082ed027204ec08f8995126602ac1ca9651117a2622176c0c101ca039cad887810aca04242eb81490b8a053c08f80ab05da22f439d899d0af61dbc1a483c5072a594418743c5829e05242bd80c7029626c4add83c485db030409d9625079e197c07280e705da034400a893d128a04bc4a98c43129d0c3eb1283cf0cbe030407280e705da04242eb81490b8a053c45e873b13ea28fc2bd8865069226a2176d5b10f0215942318109002a004456683950276047c4b280ab0176594455b42cd82760302121c2031fb9088e0b58153209d039e06082ed08a1034606880c108a20bb4068c0c10486160406880e5072a0c3c0738a6309ee27ac1c88291027225f411183a9080e21d443d862b11aa30a4529813b12924aac05580bb27de2972073c0c10272030407280d104860c3c1ca859f029a053c1e5899113fa043407387e5059a0ec444080450bde291a1e5c0c101ca090c1878109072a053400a814f002204ec1e5810d189625c4499839f079a0a4402295410cce0cb4ab087250e5e14fc4c443cb818204ec0728243061e0e542c0859f002a00443f283cb13322594893937b20a20a440348aa9096a1a0c0228667091d0f2e060813b01ca090c18783950b020b341c889711102279c28589170e4a0e3a1c8c29107624c04268430f81820344187813b1292547c1c8430f81820f2c084830f02724c744cc43cb8182167c084830f0fca090c0728139263a0e542c0801500220f2c1e495410276142c48b89332a7226221e5c99102120c3c2e981490b8a103c0228673053a199c4b4832182a6434a166c0e50182175c0a485c5029e0cac19d832d1892279439d84f30272449426f89328487034407280c11452299c1668242861f05340a7847c859b2b142cf85d70ba605340a485cd0b8a053c086813f0fca4c7450086a907621a048f090d724a20b341e590491495034607280c10bae174c2e685c5064203445628a29020a0c3c500813b15462582187c2ff110e4dec03480c705220e8c1c3832d0552101c439885910ce2274abb830106ae2a9411d84b5092213fc2a740d18642039406083f702760344249931b061e279c5238945018e4decabb806914764bf451b430f871613e498d832d061e13744ae8291080e21d446d9513129d137624984dd0e8a152c06382a90b3a05240a585cd029e33dcabb89af2d1a05ac74990fb01d61c7a26ec2a9065a1e141c585810522101c439887510b2236c18089cf0f4205ac392853f19ee26a2187c2a909f224f44fe80c719ee55dc4d089f312ee12d4439830f0a9d0e3e49e853f13e9034619080c101ca0fdc1c585810b3e05240a787e501a20aa41c784dd2116245c17581172019034619080c101ca04ec27c8785071614144ae8965128a034c26f95331e9a55dc195893d00d2254c4ab84b501a1)))) (q (q (ReplayFast.packedGroup 6 0xd5c08d813516de4e1c1529727240a43b21abce35072e20cc2cc8ab9022e0d5c1528089270e103a1abc2db042e1f1c72585b5148e0cb471a839710665b0c9c18d9506be33a433b81092ba62ae4764858922fe54740af8349081d0aa66988a4707520aa210bc2db1bae0e2469883a32ba60e7410b8833080e0cb41ab8a4686bb07e489443579bae574c69883931c6a0e743c28833042e101c61c832b067631dc5b793dd104a4b2c6f980ab116a38a210bc393073a20cc6eb8e351a6207acae9887310ea219c41b88db06ba0d5c96682d5042d0aa61548a46898b38dc71a8e4b0b6d0aa619695d31a620e4c55c82a9081638d420388731e064d4c71b83d306a50aa619695d31a620e4c6eb81eb05520d5c4348875098a101a205c7c71a86392a1d8c5b51c950bbe16d8011051a1f1c2f782ef148e0dd626184f910490c062c2872f07661e0cb3642efadb65b64177839300890bbe06184a905de38ec717873f2692132c70a8df9063a388a177c2ef1c621cbc9a48e171bf6568c44c42ef8756142c9c0892711b60f1c1ba9376851b031c4c883190762031c5c587c72db6306c146869d182a26443a282ef2be2303a177cc1b08160e5452383330e5e14b43518be52af60e844e789151236248442c885310fa0c04177818f080d1a8e60d8dc91812011435188cf11b603943cf46a3a78a2ffa34ed6db182a16041eb92e3104a11bc5c5840b015602ec1538339072a2694607428d8762031c60d96db182a1d142a587c7051a032c4128347081602ac05d8c0f13ee2f941e695f32a864044a4d8326851b0ec40638bb32db6305460d89910f8e291c1d4869d270e2e2c146833303161d9429f840b181e0e5461c872f0a5a21d443d95610c562354b1e946908f62ffa34ecbb307525b6c60a80ab0176102c6078395065a4fbc45d887d0d17101c2acc2890089031e2a580c682171564085466da3563fe41759072818f4dec0638c230022144a1d8c3b10d1630721d8c7a707621f92228c743293241aa1d8c3b108a24dec1e18081002213ca228c2db132217bc607866d075a291c1a384508bdf048c29f91250bde4cca336c69d0cda306a34ec7c7104a306c05583b58f060e54b3743b18f8e1a745d983b1076a0b6c60d8347104a1e0c1ca92cb015659bc60743b58d3a1e9c5238bb30f8e0b6c1da81090fca306c091850b117a303a1daca4705b60cb439f8be52af61eb41c383b48d3b1e9c345c0110a260f0c3f24681826a2fca33fc0070cfe08141018e708cff3af41048e648ceb441c7ab9207241608ac9064673841a44aa337c6730cde46b2339c2050426458a337c20d225d197e41992348c930464acf462fa446428c108918885db12ec17646278cd62f22310c749019e0c9a009c0132ad50cc600983308c27004c96e44eb802613aa2f7c0131149016600980588bdb004c95a410b8026042a2edc01327950dce00983728bb3004c31745d780261cca2eac013140d1746009941e866f004c19b45cd80265c3a2e5c0132719170e0098c528b67004c72445ad802658222c8c0131181163e00996f68ab3004cabc45558026309a2a8c013284101e600980788a9f004ca95454980264dca2a0c0132629033e00980ce8a67004c3d2400980260022297c013262d146600989048a27004c9c2450780261a72282c013265113e60098b7a89ef004c95c44f3802623d226fc013103d13760098828894f004c3a5449d80264a7a24bc0130f1d124e009890c8923004c2ed40198026006223ec8971d3d11a60458f4c88c70d841af8cbc88a3004c2a2932d2022025499444238846431c104916288470854106905e87fb0ff4852849d23150ff61fe820f042a46b21fed0c7042641d21fbc2051e19096e85590d1042641e212cc1230fc908f619c8aee83df004c7a041bf8bf2599a0c8c54b0ef50436a058881057e04320b8cecd04063a220a3c23d1d523bd47284063854239bc7368093012e022478990931f1a018c9ce814703fa426484b80fd0b7e22144c29090828f1c0437f8423212642747c687c700c64e7484c84510492423c25481470e1607bc1fe908c828f018c9ce909908a2091c82082a3028e3c4c0df825a80c7011415182a120aa05c484e8063048207ac11c909920821bbc37494a11156425484b8f13041a0644225908d024616846e285b50d0d018e0b8909d00d21684031909909120962031d055008a0a8c15086b30dde1ba484a9097041a024c8468f130246112c03181911a3909660b8909d0b424154359909904b21bec84a929111f222b4260843b08864ebc8484259a13205c482a806705460a8425490970e16201c04990411e2606fc12c4171a0aa019c37983f7213223e42448241012620140b88f1288a301a402282a1095259ac9ce909909461224228909d0dfe425c690866b1a5911469ce909909120a84b3584a900d2128c3e38c2d0b4234a21fbc7050de6425474b909884b70a8c150825b1f1a096673786fb0dde52ec7279097213200f444290911e761d2436741bf812e424c0c887050df615040df90968323025c049846d02c60fdc0448097012642547368e6f21263e342a384712646064420c825904ba54cc8479099024a122435f8c0887ef025c049846d02c639bc73682a10a8e06460c88470837f0fdc04492eb1f1a426c22885f5037e1c14377909d2b92) (ReplayFast.packedGroup 6 0x6340b582a51d763b2404e90ec850f1e3400b8123032e2f141d5804507522cb4a1c967124de19f46268d6b00d60a1a127c01702460ea45968197178a160c16d82b12ce231341ce804511f61e34a1c936305263504937867d1a22340c0618d6b1cd601ac1278841107a20543fa885d024e3a54968402face21d142cd854b00221fbc23280cb068e4ac45fd868d2be200bc31b4583802e048c8e7429f8246005c022829705260a2416d8c4d1a060d1414f43a9802e048c0cb824d826a2f12125c0170246065c5e283b3075e0e946bf8d032bbe353a0cbc017032e0ac40cb87c71a860e720cbc0110bb2011400b8123049603346b5808f070a01a403d8d03051209346a081970752101c439889d1e0628746bf927f22f6353a126c017024601ec681828900d2092c0668d6b11024c646a794511a2e35fc3c3824c84970b6c0918017011e0e146be839d11024c740cb8d030722092c6bf454d822e3ffa29ac117206d092e154824a89cb0a849f28d2300a656d4412882c866719540af4313920e0c4a054c0a900310a7eab2863d053d005e00b833300220d4c1e9839c86670ccc1ce44c5811e120a199c08f0906282c04783330b02011409d88810989005e09c801689af14b429a8b2a85530f4c15444c5811e0e14590937f124e236cb8b9646890704ec5984451811e0cce09d8b3285a30f4c3a2939926be1f74154d3fb28263a6c1544017802e0b441a3838e85a3048c1688bc4802f005c0918bc50fb22f2200bc333002e2f2a199cbc9008a2ee49bf8783124e236c9f88bbe802f01145df80170c4e114200bcbb905b61d140918bc509761f6c14b8011070a2f241ce8333002e2f046e48ba9075204ec2038ad510f657c446a945d1785005e0918bc509761f6c14b838508d22ea4b2d867d002e28bc27f937511f911a614b83a90d06101cab18a2e86670044199833516fe0c6456a4451ad862efc5dc87dd170249bcb2c94db073e2f045d4867d05122f242288333066a2dfcb388ad488a3048c5e287d9070a5584203872510e6311c44e9391177910ae2158451233208148ab4451842619ca215d20d2292081c8c24429827602fa154c07d055110569518bdb02bd0af615e8a490d9a1aea207c63d0e1d0f7e2fb870e87b71bec37f80b2878b20cc77743b18bc6112447142ef822e004430983cb07390ac609189e2832f048c210410d90fa17ac02240bf808a02fc5bb819715ca4c6c05f8b77032e2b94158839d07a6041412594131d3601f4625952502190ac605f8b77032e2b9417783d3168a0f6c58f81eb056219dc9a781f922a10bbe158819715ca02fc5bb931909ae291c5a28677269e0e8490642b1808a0e5c5ba4197820202fcad38b768257239c32f40bf8f4e02fc081c59f015902fe05f8ae5020304e408d40bf8f4e02b405f8b450fa62204523931d075a2c7c5ba9353125e21f416d832d072a1a2a05fc1010fa60414081812b017e034c523873f25f624a442e928905b5040e5af81010fa60e9c3c3807d16ce4efc03d8b1e82031e9c0564081820a4be49bd940707be020427940ad82364c9c028c11b05de150c99684cb0952048c0288b7716ea2d7c5b387830b0e19dc0228397269e0f12028c543265a01445648519056101462a1932d026a01445628519183501462a1932d0f06132c2548097008a065c28c8c0917fe54dc2c393f108ee120a006c4770a6213642c3838b0f06164c9bf8917062e249c3958727085210ac31588db00a24ddc08081030cc60034056841485df046c17793b2832f048c0a4814d032e3ac21add3a90b5e1454234433b90661f049bb42a98b9e043210bc83322a9042e289810a8237011408d8217098a57042078e3707660cec1d882a9070a085c08d80cb09ca589c548840710e6219c3a4834709f2375c3c380ff06b60a9c0af845089f30f243f291f889cb139410b433b85b6085c19d833916de31dc272c0cb141d103e16d821702361394207833b067255cc5b744e5842e046c262d5331829103e15496c3042e046c09a8b6f01964b8c1a396271522057c50c906a87630aa410b839d06af1f1c1d842a985b60aa460a95c10726085c55c8319068e31dc548815f06724232154c2172a66046a10bc217182a046c154931d1bad0aa61548217182a291c08d8ab9071220cc98d8e3709d64bec7078e29124e160c46d8e3519d2591a154c39d042e305498e811a842f570455c82db042e57c47144217948e2ae418c8c770666589c1d58393042e38d467484e4842f0e4c55c831918ee0cccb1383ab10661f1c08d839d2502131208dcab92ba6085c71a82db1c1e19dc674811b1c3e0aa460a83570f8e392c3c68745270619f42e7813516de57c42a58e290c1a1cbc32586ab1be616fcb7c873b054a46ca1abcd3105b638d41548c150236387c0358ce91c1e0e5cae98357148e570455c95f1098638a4021805f111a37ca1abc3af065a558409a87250e5e2dbc29f8e2885530b6c10b88810551046e6748e0f05b638d41cb82172ba634c455c811b06ae57c45b7833b081e5584203872510ea236c29e950b26ee30c42088e370172153409a84a9182a172c1e988e4881f2ae41cf83af06a630521abc11b1c1e0b6c71a8e290e5e55bc48f88b9062a05646f98d9d16dd046e67486771c6a0e5c10b95d30f8e20cc2058e4b1b2a5b0c60a85b52706)) (q (ReplayFast.packedGroup 6 0x4e40919369008a0c1c0908221002e048c09a8b710e9205c408981ef2be6372408d867d16ca594c48e8901145e12bc5ae41718b0a005c3978123070a0ecc3cb884d123e140445c8b5d09ce19ac3cd817115f20ce4af6417182ea0a741a286412b5d048604c81232b8a04d409181210236011414b8171079a005c1c28b6b163a2dc41d786670e5e558433b924b10160b2416f91d3298642c20b8c1230236005c089813516d62c745b88045108a594a090c8fb02260484091916b002e0e1409a8b6b163a2dc439785850f061e5c4268915123e24842808f03117221f461284e718722d9457c93470f35049e07381230272049c18e817107660ebc09a81ef96e6577c58e417181ce0c740938139024604d40228b7111f62dcc3c181ef0272049c091831d002e2dc447d8b7302e21e0c1c287af0cfa086458e8c2518722d9457c8599099a492431e82a301a21c3a10cc12316e2011400b8011070a0f241508b5d0cd64fc448e88390722572c13f8af903d2054c14982188723042403b8a050a82033cb1c417182462dc43c1804502e221d218ec139060f026409195c4824f04e404c81232b8a048c09c811b09b60044022858d026a2dc4333853d09ea0c1c2cd95f3079a157409387370e72170c2838b1d13fe03f41d78fc101123382183c0450b1a048c09c81350a7a13d408d8b710cce005c5b987e507660c1c39292490cee0c8457c43078e9214f414b80170022048c1c2960502d2245419583391e061abc3be8af909a214cc58e81f707920a748ad42b190c617ec33c40e78246030e09c95c28133011409c80990246030c073813516e64dfc3e6878303df249c0b8c8db27e22d72073c1ef01860e7408482f50022048c2cd96c30fba092ca1c926f06c21a343488117023a0a7c32b85791532155428b80072c8617fc30080e706960a8c4e58171026a10143cd8ec4853f14f426f8c3083df030c04c8017065a0eac091838502360a5c0b481350e4a1cbc5b581278a7a24da061c099075600440618319002257c400b832d02460e140418c7502a60a4c093811b0a6e199c4bb8875106e087a093c01702460e7400895f118ea054cb61859b0a960bd43ee965904961724697835f02d61644483829f2079020eb61854b073a005c0088123070a1cbc09395d102d2046c125835f022e07bc04180f4853f004408b829581260a1e0f780f482d31f5c9ab4127873a048c1c2928126c61f1c08d962726ad030e2a58099002e0cb41d581230186142c397814720de31ec0a98127050e0a840af816920f10a1e09183850236392c9ab41699cce048c70980d10cd641da093c017024631ec0a982f502420f9469a911f024e241c40b83c0824f39d473b95ab2089030e04c80112be20eac0918385247238b4619892f10fa17ac18c8c748133049c0618017065a0eac0918e39073a5b0c1e8816902360a5c12786a51c2219dc6748e21095e47d48cc92430c221dbc14e825d0132491c63c9119033e3daa127c745273105a609380c3024638e4b619658824f030c0918e392d86049c0b4824b8fba2e02093c12702d3030c0918d330512005c71c859b065a58040918d3305ea152c0a38c790cee33a4158414780220c62093c0c3024638e43a2839d06be34cc14480172d860bd400887dd24de3884035813516e2152c9c7859118f2562c483815302d63e24044903c8227048cadf40c38246048417a8017065a0e1406187a707ca04d439f83ab1a662dc42a590490512046c08982a318f24b4442c887318721f1c09394a11106172475a8146824f05ac00b815302be4112089c54b1a660bd48bc8ec11d860d24ad5897f18f1030e09a873f0186048c093811b02d21a6c5b88e210022048c70885db022637d20b4c123024e046c09a873f002e0cb41c2862901860bd40b4801102462dc4af88e2b1c22176c18e8df482d30a84008812302d22dc471083192c42106403f819682d300440918b4309ca3742093c73f002e0cb41c287a701860eac17a8121052e1f44203887310f2204442c8f0312020c1c72187cb0f6205a42ad867d024e01a4125829d032e0f84140424b8246388463c95c91c2237d425c8294832f09f41b082808227004409195f1063a38aa00bc1130656005c09183a9071e2cb2089c113073900be3ee802e8227093c00b8123032e2f141c280451afa044c14f824b1a060ebc203887511b60a1c16d88fb1afe1e0c9f88d62850f005c0918197178a092c68183af02260a7c1d48b2d068e35f4022824f0a960e1433383912ac235fc39283cd2be62ba461a91f48497005c09183a9165a044c0658749068e0a7c6be8045032e2f141e48743064e0da412582db0cce0a1c1d98d7f28a619dc8bf42878496005c09183a9165a044c1e4874306d20d1c0658749064e0a7c127917928a613e2125c01702460ea45968113068e0f2414f824b054245e2089c123002e35f4022824f07522cb40cb8bc500220e146a083ab02260a1c16d93631afe4dfc497887d0bd60c6462642878226005c0918197178a35041d58d7d008a093c1c28297080e21cc43c8f03120230cc6bf87451b92596c6b5867d1d4a12bc6b14113802e048c0cb8bc51a820eac6be8045049e0ea4596854b00220e146818289080e21cc41d8f03186635fc2cd878d050e0b6c33386770562313450793870a360324ada81128563) (q (ReplayFast.packedGroup 6 0x7ae262800c81a73f2c1fd406985120e240f5835c801b00bc00689b91afd003612680d7002e023c98880cd002213ac082859d1372353c50f8a23165a35cc6b18d6b074e1e1c23b8d7d001a35043a480d31f963d341fd8069077a1a14a3d8d571256151c45196630a51093601787c7185a278a06bc02f1372035c50589e281af023c98e83fb11020334017824d0276035a126c9b9002e023c98e83fb1102033400884eb005e35fc5968d731ac635ac6a08d7d0f061364298832f062e3d2462684251aae151c4e540d796662c9c59489db164100be06b802f137235f2017c0d70022120c19584dd049a18f462688f3067e00bc596424d802e120c008832b09ba1f743a280d722b22cb42108a1511f60fec6a7838b074605541ec824c89bb1f743a2858b0a86169c2c7877c8907035c3ee84dd005e23ec50a83fb1372005c2e48d4f07b20e2c24144dd8c025b6c06b96710fba1d1400b816f09ba365499093632e4e0fec73585ee89bb005cb6d816f011e035cb388c4d0a961f743a280112c2a353c2b287890716173426e943708e918063ee80d7002e1f84596816f026a2f1498d917b07f6353c1c591f306960a8c2ac81328b9309345964567872e0e246a844838746055206bc01701ae023c241898b0276167c06b808f002e004427586010b92135c0668b2316524f1446788db0acd180606b85ad811e04ec59340d78b5a035c09c8bbe8b5b4c6c09c8bbf002e167c98d816f0272004409d8ad52be22f0c34c85db177a228439285ac81af167c008813902762b54af880d71785172600b816e8acf55f402240d781ae005c09c816f011e166c1fd80171792152c01787dd2ce22ee42e48b7f02d617ba06bc0d70a5a0b6c3ea944711a6240433288cf08fa12ec04783fb05221b7437086830c3e04e45de8c8f17810fee1fd8b17011e2ea42b381391a05159e1fd8b17002257c4680961d2db25b6c9a482db19fa132c6848cfb1a0e33fc682891087f704ec681801700224d2467d8cfd0c0213ac15785670a32340420e8cff08264f2425583fb2341180609a8ba88b1321bc0fe80fd0b7e16240b08e648bdf172c88a45cf8c1e398218fc31f0c4113ee29e84fa8763007c1d84599895627b22aec7210b310df60a5855c856b0f24b12849706fa216c15a84908b9b014c24e84f3023d144e28988a68b970e5c02245c39e863c3a2dbc041003110b621685b720aa08548a145b78412083484b459986ee32d22c9c5891cca39fc1098e708b13162410782151d91162677382111d79161e55080071dce082c73845838b06469a2b6c5870b1215b478745898422084c78a45879e8a3c741078f5e8b070854839456d842a3cf21efc16105560f7a0d7caeb027604d462081af16f9157601c80188ab71c542b6870c83231d240c84495892a195a024c0e3009115061b691f0887f10fc2bd4537909629d2299c4492245141e1e584e289f30d240c844e7802e0e1462f8c6518ce4d8457840658672005a01ac06528e200d2272c1e110fe20d2232c13b08ca2d2c2588b5888cb12dc2568b4c851f0a3c2328ff105aa3ff2232c2d31cd10f0623283c089a3433481982eb24d912be8338fef05d645b2160ca5928160b0415f41838616060a253d07b1ffe0bac8dc44a189e65c0c2e642f982460be2170c2e11fae430c171909285c3128481682e12025128616f82eb23f9026604c827e891f232495f416982d23822237c31106950c76250908b063a478a232c46521660b5c840446585d60b4c8ea43c1a00a3f5416a90268753494c85a82eb20510e4618c90c321060b5c7eb431986324764169902c864b431493382eb205d0c76175900c86330b541759006860f129cb2d4301824601645c442f980b23822164c12300b2301a12cc12300b22ff212ac36525cd092e02c8baa84330a8c10c81130089049e0918059049604ec093424b982a19a45fe4219802202242ec41ef84aa094cb404171a09a3f2416b903e82d3046c09b80be824f2b743348ae482432b8409d8c0c8227016407240e78f522f8a02cd27f00b1030e37b825881330c4413e405980b2182c0614083ac9a0c9202cc0c301ce02640918045027236ec02c87c721d2381c9e796711a22048c4798099002257c40418db080b302640618139024636ec0898045002e00441c280591b7a5754af88db1060216140558f6f270e24844798c5110fa57ba089c01702461c94397853f1b6101660738099024604e402280c30f1a1d140898dc924de344409195d3023636ec00b8011070a57c46d88d9f0e5e594c0b4891f065622e402c88e882271d14073878d0132048c09c8dbb008a030c00883851b52044c1cf824b0f8a046c33e82970cce57c46d88585024a123c2578d9e8227026409181391b76011406180990022048caf883191b6223cc04140e7827202640918d890186005c1c28dd901ce376c3e68347104a4b2c05583011ba9039e09180c3013236241a392cb0246030c0738121013236241a3854b0ea2166c06584c3104a044c3f383251112550c72941138132048c6c480c3068e152c0658bfb0322283c8088e4f02260c92090c123018602646c487510b364b8c1eb87ef08de044e17c83470a96032c26188250fce56b40c885c10c85039e09180991b1200bc061c12301ce030c3e3812302720c1c2da81130f9a5802073c0e7024e) (ReplayFast.packedGroup 6 0x20c09183850f8e144caf88c0d182616043c180450c162f4c1d68e47122e24bc392887d012217ac5c34411a7c258f405584112b6d03a60749411254a20722dbc54b0a2506461a381908b5b39fc1038e648b473a6c387458380ba057a27cc0412a924bb421a8196846f4c4c309409180ba160c27c401ba09608dc863854f00360bfc0488f92880f087caf084068aef3f1417f912085af0b5c2bb91dd05a640d22bbc2eb05aa402216bd0d11fb20b5c84343678056112400f83b100960a2c2d187f686033d547c082e31e0d006e78e90c12096006c7ec425f82a6076618080592999020e3b092f5022e020c00b876f113d030e02c8ae281070114061876f0eb61db43b0839d06ca0d7c1278c3504be030c1ce835f0fba093c3b7875b01060aa40ec4083ad86146c9e9808314320b1e0e082a483b31d843b780c30fba0e74091835f049e30d408e82850cfa1f1c00b83850c3e0b1c15281d90226045c07982c90db623fc41b821f0446480416f9034858f030c1ce835f06ce0e743da824e8187048c2bb80c30ec2048c1ce8365008a1f943b786330c7a0594163425f84be0b1a2d3c00f202e07ca2bbc7050fc90b1e00b8117058d15c683890bb040e416a163c2c7196515be0658c2e858f0b1c6564545a36a464c83d821500890b6e00682da898b02ec6df437d84da232a1b1c01702461f94725831c866f226c9a643298af212b41758e5a859302fc09d811a84ff033c19441978246065a119c0b5045212a4155811704660a840088017137601dc04d88610066014c37186e504f20cdc1e4834b11d908ce03f9435022e0aac08e81090542004400c84e104fe004403f9435022e02d4114850f0a42147c2ea82330dca51bc347427f802e03442bc836906c60a3c1f883c084670da4084811d15320d7c1b282a1263a0044091827b04fe13142bb8177010e138428285790a3a272c0cbc05908ca2fc45fe84ab059101fe15080110d36588403f8525086a065c05a85d5046658aa18fc6770dfa1b9437b839d06d20474084801105660064574831f007e2a641be84a52869131613d827f0aee58640529638886f048c068859b106910b600b88d106820d9444f4355a12e10dc216939d23fe02247d8809706aa12240498f5523da3b7476d9097098a07e40fe80fd054a16fc2e386450b1a0464359817b077a22fc9eb8a32898b10b412983e90ae110de00b81530022045c04480932b2603cc2ec805915a1106e0a98062859f193c3c941478292053423f40edabca15e2040c123071e162c21b838f068e0204b6d80ed07c2363c1a496d902460d0420d804481db0e3c00893b30eba03b40a396d90b16165c167808b098a09940fb835d2b420dc2262c38f0b16048c21bd2b32db20d240af8677012e11fa167d6db0a8a5b640a3838f068e4ecc3ae81091216162c091808b01d200449598597059d106e04b815f28a902061c783470022051cb6d858b02461dfc04042cf89e60b3c2b793d308350b3e2948435007e10dc95480970501051e0a3804481db15142c581230b2e03b4262811e828f162c95993b3024619dca9d8583059e0d24152815f1246051a167c0110a8a165c07982cf0941160e3ae9378841f18bc2c18213041e430219dc90909210c5e18b857b041a0854831417b82f60032141c30906160a0a104c925067608541048f38833b0674b8844e988a213a40064589878a3a2410a8ef8845720cc11541fb8b12153c0fd833a845748d43a3921f222a08ac7b1458f872600322c4c2150412054412681ab1e7107ee0cf81fa8af71bd418b4571a3ca47d410a908e8a9f412c863819f1e3914c62f185e10bbe49621dbc1c903ae1812166d34f026a03920cac195059a0edc0724517812e16ba0bdc17b200113761c58d4689b30e541c38dc689af1964326847e898b15c4018849c895b3a247458578890739bc736857888a30ef405184258af60032210c46d29aa259c218852e8787170c10783c287f7430c336820322c10fde172800c87b33f6c06e8f1e87870fdc787430d9ffa080c7f642bb8ee614a418682ba877b0b7400643a3a28a3aac84d413781ca4d3c09b8ce8871342fc10a925e86bb146c28b84e10b6d0d568f491fb042a424a0f5c1eb10e10cbe1aa8847042a0cba19fc5e9067e083410a905c867f457c10490c081830304815433b9e1a083478e432f8d3e0d5218bd1652462082486742898a9e0f0a126c4230d2d07ee106903a805f00bc75b41eb83d6083410490b083d7416410a915681af50b46a7402f855607ea006c0d7001a00bc4dc95bc81af00bc06b414788fe3b2c2c440d3abc650d423f400d801a034a017c017002257c4b0e814703d631346b98d631afa00bc2ed841d008a355c1498397230100beb0e802f03d635fc6be87830f9a005c6b180112be235cc150804507f60e5c33593f10676247c6a088b901960d1c41292bb01564c346ab41eb82720044af8961d001a00bc5e58bc517862efc0f585db177907ae3e98131267a23340558f03104a2ee49bf8bc881af003409d813915a9034e4dc8bc4811f04e46a7400d805e005c008808f020a13ac06680d7001a135c4e284510fa607ac3c1824d1a92352c25687ab190e1a140698d3a849b00bc066800d08a207ac3c187d3002e004427589c5011e135c08283a70b5a04ec59484ad277e321c1fd8fcb1641))))) (q (q (q (ReplayFast.packedGroup 6 0xaf416441e78cb219740a6855103b6047c38781e6840b196432e865b0016024c2c98ecb012a0814184821f8c92002c3b2876f05ca0af416d4205829a24641f04071a59e36e2002c071000a01ca0f3c58b012a018410784a305b1078e2d1809a833b081479c4197832219bc109820d0d9644b20c8c1910da623da0c8d2210d9a46220c1d18d24521b0491840c3805a0672060c6cb0db24632041cf3f023e028c8984013802656a203fc78d23e1004e12d821504224642005c04500260bbc005801582460164097400b802a02d415580c30016020c03f87650bf2592c0f3806101d101fe1778013002a19dc08b86e503061f743e3801704b20efc48e88390dfa198408e839d0186002c1c284fd29aa4fb40f18345018207a412a886f043a0c6403f81968183047427e8017077e247c45c82ab07f608cc1f28225018206442ab41e3802a19dc37e82290556045c1ce80c30016020c00b81df03ce23b444f831f085a0b84119969c802b004c177812304b2045c1ce80c30016054402c812f0cd6060c0f18765002e005416b41e3802e118c22941838e4a05ce9de814e82a3045c09182fd029e0bec9518259002e0164090812f0cd640d48d99259015e0a5c9cf93ed0591053e00b812300b20484397812f8d5a305a063c4970c2a582a061c11701864ef400982ef03b20114005815f018e005c0a9812300b20a4c2ca8120818f005c0a9812300b20a4c0908ae7015e3f32061c01305de076400580170eca241c1ea8044818301645d7401b8246030a005c045022e04740c1808300260bbc1ce814f00361bfc384815100161f743b1875503c622cc150815f0022005c060806308360d5410581fd000e3a848a08173019e45c2060c1830106004c177839d029e006c37f86f30e12054400587dd0ec61d540f188b30542057c0848017047a1d34063873b0b7a17fc10f8327064626dc3f68e5306d200fc252846d08f2065c09782df0181087e0098151002e08f400880ce83c71ce40f140c7818e45ca0f1c58d09b60a840af81090022005c04980e922ba4b04292851d2c7203f411e806308360d5410581732281060e0a7801b05421c240a8800b0106004c0af839d022e005c44f82e101121bcc17787dd030608f420d81731b15060e0088ae90566151c1c7400b82a2057c3e3808300260bbc00d82a10dfe1bcc384815106961d943ee87710015031e28d852101f9002e1ce81090022005c1c281170112024c06793bd2c724c7c96081970722002c1b281831eea030427380dd018d0546151801b829e0e741428013002e048c1c287c70fca093c33e8263054a19dc08b80970126086400d815105f6072420a821f2b260c0441b80bf11fe1b6c36e844b169612ec5a8401b84c60a9414c81170432024c044811d02461f941ce814f0212312c0c6824f0cee020c00b81e3003606f414f822321620fbc84b422384460b7c900429fa06a088c7ec401b853e006c1758fe11fd640c481182ff1f0d006e858801b20c10a7e925926b0aee459a0f1c1230fca166c1ce81090022020c3b281e30c2e0a7cb338351061e003c15985ba861f004403c84e28533048c1ce87e5029e4e74127426382461f941ce814f049e1d143c694530212004408e826301260d743da414f873a048c0a787e507a20a620a7c39d06be045cb06830f05de004c00880170e120a8c0448093029e227c1c8834b08de033c27c85d4829f045c009839d06be583418782ef06c20a8c049810901121c2418a80110106005c3b2814f1c06018c11e8763019e58e4960838fa63e065a187c01702be0bec0e48219061d0a66b068117073a0d7c00b82a504320a6417d81c9061d0a6608b82192c1a0e741af801705321d94acd425984b2016409d8adc862b048c3dc86f30fc90a6600b811704320b5a086c3cb0c2503a608b841f29d9031e57d8af715e618c457e40918cd62ff200ac3652265004e02c808302461f1c04880c7002a1f941468745022e004c60b857d270e20945c680e928ba30a425a8bf5191e302a074c29900b22f640918c17070a2364469887d120225dc1cf85cf008a4e6433e8c0101ca37fa009c11700b2004c00b872f0a9603a402f92ed0822457431584a9119e5172074c52d0b0a005c08688cf11b603a2086cc29288e2faa009c0170e5e045c02c8123021a247c45c801317e20c5412c40138022004a098c3d7136d043600b80e9aca6011200ac091018e1f1c3ee80e9022e016400b8123070a4e1c41280150322305c5fa8b8d17b230041d68131021a236200acc19183e2fdc00a8c028323005c02c83850a162f3c3188bd081d3020c08b89028123152c008851300b2170c14681230fca004404180170f8e0e3caf88c0d097a0244392876501d22fbca3588cf11b6581402240e980be4e4c07492ba8123020c02c80112be2048c60684bd002e152c2e485810e8a1f1c0c8809117a62e1c14c8469185251a45f783c70bbd11a602c801711b2234c43e89012dae0e7c1d08be1008a2a2c9cc43c780b2005c27f84692dae0e7c1d08be1008a4e64333867d0dba23f444e92c9078d11a6280850300b2005c1c2887310f22164480928917c2011451784690cfa596c5d744bd897a12d45f785df991e30122e4c339065a2e1caa18bd2871f01641c745c380b2170c063838f982214fc3b2838e8b871f742a580590022) (ReplayFast.packedGroup 6 0x147c7a980e88407076c064800b008a072c15582c5008a0aac0e582fb0406005c1718233040a072c005854c8467005c02282ab03960bec10182e3001614d2102c017008a0aac0e582fb04060b8c064800b040e045c7f74151913617e40a8833684070324005916d24e6081c8dc41ef812603d6064800b1d4603d475341dbabfa045c064800b002e076c04981ef1dae01140688ea320a60b4c65641ef83b61c7452c80932bfa01140f780c900163b3c89a80d101e907be064800b07e2456a0edc0450016005c08b95fd019212bc0048095010e024c19284a7040643647cb81ef0696070c0ed904f09a2178436c80f883df005c00584a7063a0c241f883a882a30544b33412780120d2a07ac0c900163a8c7468a888193011409380c90ca60e7407a86bd2699044e00580171dfe12b41758e5c81930e7407a82fb00160e741b081270192095c45482a10246392c0f78009002a0b24333829d0225032617d966b073a0db41b580c912e60812064c39d06c20db41b281270192081645981fc8193147c2ce800900161ce408b80c9054603a40318c36815f005c0918009247202bc0f3d0e30f9a1f4c5b84127824e03d41ce4127822e0e74102823305f60d841b285410016005c0918127116604740fe817f01923b5c0f390f10d25081611988b30e62002c1ce8361046600241b282fb040a1c3438a8e9b0e2e504c11c875904761b441a5423b86c20d94008827e8473002400581df10860762102c2fb002e17cc3b4820507ea14da119c23300161ce446889ad01d108ce08b82fb0a8200441ce812706ca0d841a980c980162e04064421f82a60cf424141518022002c357853d067504b61a2806281eb03d41b0800b06ca005c08b83c107ea0c7207ad2f5001603d4881836b06c204b207ac36506da1c8c07a80110016194c2fe944d25be21bc35b8eaf043d03d6022815f0016002407a8150844b16fc0fe421f8d1e175c30e8490840b002c00b89e52cce36320fbc51d0c2a137a0f3c00b002e3b5474482d31cb5075631c882f0f9d07362cb8f73103216a20b8c5c50ba619c40a3408f811e2eea0b5c71d0ed205ea093c5f924f903d60e69478800742dc001409d873a018e0048063013a03d2089c00b002e097c86940f5808a048c1ab88810016005c0af81d9024e0c8204ec0630ced0236005801703b2053c0a990d880c7002c3a48009011a0c4c03186fb07b61df428780d080c70114440800b0b6a005c12f8063013a019609180651069023602288810e920024005801703b2054c0af808d1d16027437d80d10d86053c86c409d8016005402280c521a502360af8017008a002444081d902a6005404683610d7a096433583f52161023609182a1001616d4410815f002e0114004888103b2054c04e86fb0dd21c0404680f51cc63a0c11f823b1cee11bc72f408d8012048c2a3853d0ed61a1c0a7906521964354861844b04823c7c0468f9481eb002c3a480d10ee9027609182a1001616d4410815f002e0114004888103b2054c00a8749013a03163358258813b0a848308e811cfe03143b986ef013a433c11d904a818b39fc740800903b203143b5809d2096153c11c808d1f250316004800b0d86053c86840098012002c0628891002257c2062c16b03ee0024b4b800b06be3654089854b2d2e01142718907018a003c1af83651da61c7400895f12cce592c07a85bd0312024c0438ce104f2092a089c16b0012044cb4b8ed30a0d044e004800b098a2242064c00b002e048c0898e4b0b490026004839d0a96004408b810901ea55540648018801300441ce80530012045c0f34007802e001c08b8cad05a616b20b5c1f702be045c022854b0022002c00b81d50bda05ac2c88c6902260b5a0b5c54b03aa011400b889f00160c745fd81f702460d8c41a81531cae395410282a1013a20840b58170840b075400b800b063a101414741d58a96002c0fb839d008a0d7c6ca92ff040a0d9429f8bfb043e005c091883502a618d420e81d507ea42ba10fc0110016005c1d4821f016a0afc00785050126088e1f884a6843f005c00584af00223a3414a84a6840b002c00b81231c9619dc08990d324e60bac81b416b82d643a20fbc117270d079eaaa801882ff05e4725405980b2476c8ba8c1882f31f1c0f380452b4e20cc2c795a702fe046c3e38d9505b605e441982f925fe04ec706417f8fb605fc3e381e79b2a0e720bfd5a70f8e365441991cf02f30e1c6ee91cc818f031c7b3923b08924902063c0c71eca112c91e40c7888a0bca018d5fd012605340058ecb0b26031c3ae87650ee21dbc30280310a5e10740308459019e0d2a063c00b0126164c76581f3021207f4043814d018e033c1e4817f121e0ad2063c1e703fa07cc98e800b0126164c765809503ee042498e8095010e024c0a6800b0eba1dc43b78031265a0064063811f02f209b496282b9014a49842484179860e0a6a063c109029a046432493e706e215540638179069507de084800b0b263b2c2b180d3023e4f9c3ae87710ede37242d485290fca126438741e783ee197432d800b0126164c7658095010e19240f3834a83ef08140fb86590016024c2c98ecb012a57cc07e858b0fca1dbc38742058cb2197432d85c70016024c2c98ecb012a021c0fc82050502070ca53830b043d081632c8093012a08143ee95a70ede)) (q (ReplayFast.packedGroup 6 0x556c0fe82211376006404e80872bfa3a74000921523ce3ed488486d90185027600382210136521c13583f10ce9000600381610bba17040af818d25ea0bec15595fd1d3a0f9c003819105b60274057844308f60002057c00707fe47a204ec007222643f416582e321e63f7c046c2b324ed000630480010c4900d60038095012602343888045296611fca188ecb0b26051c31d8cef001218cc3b487670eae1a3c0c5803502d502360228761001101c63b783e680cb001c29780b92acd018e0038efa80b3001c2124041800e07ec126401b800e047a005c63b0c6613ec0054013821207e2004c00b00121174a8540098036001c31e80090ede1dcc00584db0c5a244c02c92eb0c6629541b9806300824e74009800d05ce41ec10990d280c7001c52a867d0e220a840fc966b00c60854745810912e5016600392eb0d66197c419922714aa42b4778821102660a843778093011207f491b8f631f7e191424488bf222a220c09e96e88017001c004876f0c76002c3778707012602249a580590cbe20cc7b18fbf246e489c4428f3b243d0166004876f0c7a4bac00586ef0c761c1c04980890036010402c8063a1a649cc173800c80b3085479090c51f2e221479d90bc8083435c10a927080374d2c00bc00702dd00560b78a548017001c31e92eb00160fdc23f862d0b263b2c004876f0ebe18ec00a81ff0e22133415d85a70871005631e92eb001600243b7800708fe0fdc1b79455001a26e41c983f10265002e003863d25d611fc316863306e6164c765814700121d7c08881190c9203f4038865d056a0d2c07784f3086a11e2004c0070c7a004497583bd08a200243ad876d0e0a3b2c2c9800b000e044408c84a12261002e31d93072a150026003863d25d6002439a86af0e9213a2004c63d25d600240038451077a13a465180bc8013001c1de845117f602f2003c00700c6048c1ce840b05f1001e00382ab0012001c00a800b05ee1c3438a84cd0116001c0b085c10b7e16f40af81b72bfa0bdc00482fb00c60324008800b22063abc02085d514b209e40bc86b0802b002c19980068013001c0058009073a005415180650625005603181231c9500261ce800b0b6a002400381c9024d002600394ef0016188c0b0800780b203240228009013a045c003808d2265001e0648117008a0024656811d000e0054031800b0246392c05789ad0ed64cd2004c12300c6001c004811d008a027408b80c9002e20d400d84fd018a02bc0a7830c803719dc05a811d022e0054068964b0ed614744e59334802f011400d8015002e054c062813f01a103160918063000e00240f3811d013a045c00d84fd029e0f6204ec117000e005400882370c2616cc16083cb056e215a02cc015000e018c091809d1c95006e0088919000e018c0918058800f045c031817925ca032400d80c5022a04740228cad0016005403196c3270600242cd8011002e048c1dc90530ed61da400382d30af2156c32b84950d4a1a84198959d073a257c90785711a864abc1458168818b0e742cd80d100161d14b619383186a04243ba811d153219dc93786568037006c00a809d873a019609682a3024d006e00596c327060e7415482f900c50056022839d0012005403180c9002e048c00d8cb3022e118c65680df02f2079a00dc0630016005c0918109023a006c287859b0a3e15a42b58e4b03ce1df43bc821f0c7a10da00dc117002a047403180c90016005c00d80d109fa0e8c463808d1fa2350c057401b822e006c06880630016005c09188ed276205fa00dc0630016005c03285b5047900561778009013a045c0318017002a025c04982590cd6564ca3985a100350276031800b02460274725850d07050276151800b0a1a027400b86770df61ba420d85530189027600b8009013a08f2062c063024620d2046c725001205ca031c39d022e02340318045021203240058fef1cb639747ee820b206e047443186790016018c02280c91fde02347ee811d041640dc00480170b8217e4aca9039063a3634160814e811b0234031800b022e057c1558219206d023608b808d00c60114064800b1fde32947ff408d80c60114064800b022e3fbc1218ffe80c701140ec808d1166018c17d873101e9018e0ec808d0156002402280c90016005c062890700c6049c11e89e5213a451c0df820b06a903160ec808d1166002407480110016048c151934d2b3a025c044821924ca4a1c2ec8f8324b6096416480dd09761e6a046c0ab002204340058045011a07640048015029e0314939408d823a07640558009008a0424008800b002e0aaca6a831d02a236341b480dd0226194405a86770452124416086b30be2053c04684d124ba063429941d981564ef4055804505f60024008800b002e53b40ed835f06a607bc00a93332586096431d81d90cd619dc19041ef8022076c1af835329da163426d8009021203a40f782b1275e19dc28e84d312cd07be02282fb0b1a04241a680e90192004400580f5002a025c044933304b2457433581f71f0645a49328fc7028a49c20edd4ed0a7a011417d858d09b6042407480110016005c4f28ed70ed20ac407a9333025a025c093805b22ba14942ea41138016005c089857906523bf20a8c0e90016005c7908f0905d63e12074c045040607bc10181db0016005c08b8d8d13ca17e40a896670cee) (q (ReplayFast.packedGroup 6 0x9040fe91508043001c0198f5f007a486404f9223088a00fc00f803100020a140618fbb0042393c039871104d2029a010c0071ebe00a414292192446111400f922908da1c3c0d8949b0042088413982690d321fdc906915118ce200403383b300d901ce00380290d661bac72792310442122408680210fee1ffc40088af00e604e426040c3800e0a1404f80310002258c38796bd014f4bac23f409f800e00f490c80331ebe000426a84d301ea197c91487090de211242f1918d246206c404f8c60807f001c01e921900663d7c01880391f7600fc26a80f50cbe48a438486f1018a463201fc031007200cc04d800700663d7c01e92192446111401880391f7600fc00082850542011405387c70e0a1bcc914846d2462237c2448c5d1a3606ac0d98249080d029e00380de807b001c0198f5f00021acc0889229007a058c0448097214e3eec911801d03561794014844b00961ffc46486250c0e48c4379800a807b001c088922900663d7c018814b000246340d880a7007a030c3878963293652b453082690d320c2c906849306f20d3c5c140c3800e00f4018814b09a614bc20e403d800e029c01981110062000401f803d0186134c38c847f022f107c2df81fd1aaa05f41a540c3800e3d7c77580c2814f001c0198f5f022200c40008ee71dd6029c01f803d022e030e08e90a7018611fa08ec71926fa133c4244117800e47b42549526814f029ca5681890e1e16f4269841e814f001c0a581630032033c22892a5266656740bd84d30a7613bc053870f0462137a088c63b260d043600381ad034647b417b90a68067024c04a8033006a1c3a019c007006200cc000949b04d2057c23f4031800e000488780311ebe044490c945f021a463404a870f02c604561f8847f02270df4906410d800e04348874111800e443c0188f5f0222024c003922900623d7c8c68113010e3eea089c5e30d6603e2088c007221e00c401a8f5e821b00c40498f5e8063001c01881990326067c8c690a729de48a2018c00700560004359810d006210ec08892190e32429c98392290896179491184d50cbe1c24378918d246208bcb884111800e1acc1d88445245203d4911410d800e007c00e810c8063001c01580010d66012c3ff88c9006248a41d88157021b48640b190a68063001c06f80070dd61c1491884612319000600380010c7a48a2000c2a30002187c086809500ba1c543878045000e135c23f87170062077a086c0070c3e04347dd82a3000211fc853918d028e3d7c0f080c30e2e134c91881672432107ca0a85bf0a5e05dc0fe410d800e0a8c000847f010e022c0f140f5800e1354381865e80030004022404d800e0132000c007054600047af804d839e0f9a000c007009a000490c404d800e0134151814726fa1c64269853b00b614ba000c007009a48a4151918d00021354045865f1f761bc40624001800e0a8c000918c81df001c91483b101d34a8c90c404d800e0a8c8c6818d0c7e52cc0dd81d1260e3d7c88791ed243200ac00f8401246a1bac381923124460134222861a81bf30b432f40d1800e10ec224841f243103160b392308187001c00e92230d6648a4387844b0bca238c38b910e817304d460440b3800e0bec2fc88d11ce619fc33c864f0ca21922009c007008a07b40498089012e004433b88310cf2003415086ff0842194c3288c2d083e128c1c98833042e3efc91b83f3244e09042448d1a8017001c04b82a1008a00540b08c2d001a03a42c48a5500c601240fe80132cd63c644b9870b0c9222cc0054015800e30b40068045002216fc05982a103fa0a8c0af8015000e024c044809705460a842df81fd185a011437486fb0bf610841c98833042e3efc91b83f308ea1a22059c0b9018a001c2df804503e607f40618c2d001a17e42f880df0dce022c074899d06de0a04003800d133a1704059830b24ee0342074c00701d1037e0038045185a003406f80e9872620ca06fc0070022003406185bf008a07cc0fe93cf021217e42f885c10e263a6c34d809b286a1a544ce855d12e6037c08c85cd0105037e2df81fd0be21c4c06185f9001a09b4068c2230751031606287150e2200d4064ce9b0135031606185bf008a07cc0fe93cf012a18cc0038c2d0e1a09b438b945509ca0fc42a240c3800e01142df81fd044230b400685fd0bee180c38a870d012a1c5c1c9822a8173001c6168045005e20cc2c78044813b001c0439343023d012600388cb14a9009e00382ab02be4bd49519229242e009c0e481cb000e47ac0248f5c811b007c536947d291901260038089012e3ee40249220804f001c97a918b0002001c97a918b000e05842df92f5055648a4103914f03fa556c2ee82fb245a057c0458fb9000e4a8c90b9229040e453c204818d07fe47ac0db910d07e2482c1b7826d239248ac38d864702863162000c00702c217042df92a325ea057c17d82ab029200049169229040e06448a782db2ab607f44dd809d003257f48f582cb05c64724046901a8003001c951815f0556000405c802724461b6422180c31ebe57f41f340c3800e4a8c05c818d06ce443c0db91ed01c6448a013c00705564a8c05c815f031a4bd40cb8207229a11ec06180271e61030e00381610bba021c74e8fa101f2437205cc0072432081c8a54001800e05842ee85bf25464bd40af82ab0292) (ReplayFast.packedGroup 6 0x3ada026c0071d6e00549634047800e569c3ee80248067001ca2b918b031e4292018c0070ae500b627995548047020405f402182324c4a002c12906e2271a000c007004600cc7dd8093012e3d7c91180290002001ca77922908960bec951816102be14c490c83b7031a06d400f91ed291a443c3ff86092d21000600380331f76008c0498f5f0052429c00e800523da069ca4687f9103629949198021005a472c16f801100021c7480e80fb24ee028c06a8018805b001c0108023000a47b40498f5f214e00740198fbb0052069ca4687f910361fdc64e96b302b648a42d881c1221e316495e9231273a4542000c0070002008c0498f5f000a47b407180bf214e007404b922300663eec01481a7291a1fe440d8011005a5acc91485d9009e0bb45929349165900b600380110002008c0498f5f000a47b407180bf0042429c00e8097244600cc7dd8029034e52343fc881b14ca48cc8e582df0e3a407493b8119014600644da808300f219ec3ce4021805a001c011800523da024c7af90a7003a025c91180331f7600a40d3948d0fee2004110802122a2019c037806d091204949188261241900860038023000a47b40498f5f214e00740198fbb0052069ca4687f7193a4e74128923118b2443a002c0070046429c04b922300663eec010803104420134028910f008e45449ce8253246248342448c59024a20ac4028004808f001c01180931ebe00840268051221e08840198fbb0052025c9118067008e483413089ef2461011e033801d0052049403688030fd61fec0b6804705ea03641a54051800e008c0198fbb01263d7c04b92230002052c128824504ba45449069231024a12240a2834f050610642528359170901360038023012e488c0498f5f00663eec0008ee71dd6064c0d5910f24520944122825d22a248c40a2834f05060602018c007214e0084016c02300020a92010c0070046024c7af801d00663eec01480972446063414e81d7004206f44659229221e4544304844b0c364af2011c007006646340119231009a00c4016805103c2077403f80070d8a1dbc91a4051800e01340119231231a014405c402d800e01340c68031005a443a018c007009a02c400380731ebe01340c6803100663eec8c680232462429c23f801d013e48a40b385e52432043c21d8225083d027e04f8073009a00cc03f409f800e01340118183038a0f9a039c007009a008c0e38183017101463638095244501360038031231a000449180448063001c8c6803108fe01440038031214e008c918918d009a1b1c91180951ebe00743629235030601cc071809e809b00c401980a70172013403fc09b000e429c05c8f5f003a11fc8c68023246200047738eeb07fe47b40e2910f00e604ec06e811b015a407426580d300fd01360038031014e02e423f918d009a078205cc007004648c40a380331f76000402e80950ba202fc911951509120b240d480b8814f001c01890a7004648c48c680331f7600040539229034a0304911848918e2572425284a318c614442b18c6d096e16a408d40c1800e429c2f2918d034a008c918847f00663eec0008ee51dd23b9c77584a9012a3d7c014801d02ce0ffc90c91ed18da120444a810f0876113422080d1083a16f42df80c1008e037406d901d0e9e13c4276873d01f2261c88781f3129607341cd95f30fc903062f281a5091e1ffa053c007231a0ffc8f680070ede04aa028d10f009b09940284031800e4634018910f005a06640cd8f5f296648a2016c00700663eec016918d004648c462c882b0ffa0134363818325d6001c91181d103a647b47af845d2432007ca46404d82be001c02680a705ee0f9a053c00701de3d7a04fc76f23d900c6003918d00620a4c0224031800e008c1748183245200cc7dd918d246200c404f8f5f02ce1c6490c409f800e000404a81b92446318c0b18443243100c6003802305d2060c9149231231a00cc7dd80012b9200c40b18c71243212240b39223012a3d7a018c0070876008c0c19229000201840db81751ebe47b452383352245008e0038031221e027c17480072452001c04f8031221e185c8c680a70182008a053c0070062443c8c680a7018309cc02840a7800e00048c6809f0062443c38b91511ebe00cc04d80a706a20594058c1b707cd029e00381b100663eec0148067044e121c263806f0e32200c90c87fb003e127a04fc0070062443c38b847e80ff01fc3244031800e00c48c692f5022901461f8920c809f001c25f4031800e00cc7dd918d045a00b491480e11056201404f915100ce01bc243819b0c124bcc23f87fd104e10f400080b1241a00c404a8f5f01de1b5c91a87b900a207c409a8645009e1a9c2de80d080a3001c04a8f5f231a48a40cd836701d100c6003918d0002488c01886d90f8e00fc3dc8050813f001c8c683f1022500ce045803280e70664015822f0b7101c633d841c8067001c9118089006603049148031000e01c201ed349007900fe09c813b051a02fa019c031000200cc01ec11b059204e4146403380621f1c000859f2b4e0142018c0070b5e197a010c0072462063491192292506112c30385e511c6189488788eb037a1ff422391ec8003001c010918d0112001c0188001007e00848c682a1293648c40c385c7007a00cc04f96e908da3d7c90c9223088a3eec21984891a36)))) (q (q (ReplayFast.packedGroup 6 0x199c1cb81370001032e00880cb01fe02ec07d813b035602fc5a78b250a5a0e540ea8b4a81771acc07d80cd017626e40ec801105b605640658b350a1606ac5a740cb819a02ec08480fb02fe032a07dc17d03b903363e680170fa226e46fc40bb8176162c64981f1019a150c0ae961f01f505760408023167a2d2c1c592ad0996057207dc1350349033606680bb0b16324c07d809702e107c605d817d810229fc5aa813501f62fd205dc0ff03ea02ec26c84dc817703343d387e5017603fc066813b16aa05f405f83a713d22d2a05dc7a7017607c40aa878b07c205fc06581f2819b26e406680112be206aa066c9b901fe03340fac13917ea07ce08280ff0f4e04ec5aa80bb251503364dc80ff0d6604ec0658b4f019a0b6a0f8c3ad074e361a0d5c0ff027604e40d98ada819b26e407f813b027205f45aa8adb019a119484440bb904a02ec07f8139019606aa011c9b90045073e265932e835700442a5851317e9032e2a5801101fe04e43d381f10a26032c0d581cf2a8606943f285610ea61fa20f8c0110a96144c5de8bef0a162f3a0eec0ff027204ec5fa8b5514fe16da0ecc0ff03b25b4c0ee813917e90776b6981390355076607f813b02a6220456d4159827603fa0a9c13901ff07746fb815317e203fc6c9815916a213146f881d91aad05666fa8159072a355a0acca7703ba054c5f881b31be203fc6c983351bee1cfc0f88d1d12ae046c0f988b11bea05646ab41f383ba37dc07f8d930e7e07c468e815317e21a1c78182c3019a057207fc1dd01fe37140a9888117e107c607f8dc503ba054c98e8bf082630e5c333813083bb011c08d8df51aae0e546f28665026319dc00040ff9bea355c1c581ad03e22fc407f83a503ba37dc53b813516a2152caf88df10b0a1cbc4e9886d1b260a9c1a395430e8615bc808813083e307746fb8047023607c4148931b1a3907c60ee8df71aae37d40f88d93008e046c1d0838b035a5b5c43a88db27f237920f8c1dd263237da0eecdf51aae077453b81f117e206cc6f883a7076a142c42f80ab1b262d441a386d483e3588c53b8d5715020dd46c941dd835a0e1c6ab4153ac461a1c6fb83b314ee355c0ee80450316379408d839306560d2414b866918c2054c20341dd9bee29dc09a8b512be2062c6f8800d068e364c0ecc50b1be9073e0e484c283571f644c095f1008e2fbc5de882517ee14b41ca872f015607d20d2c15d034a2fc4ad389b917ee2fac5f985cb255906964c0815d034a2fbcaf8819c834b2fac29687d9278a233c46d81a50e5e2ef20d2d56f0089067609d8ada833704ec5ab417d9b8a04ec59e416d8cd600020aec15d1bd629c40b680fb17d905b60ae8deb010204d45a6415d82722fb4538813b0b6e2d320a7c6f70df204ca086c0f901be11140b44033806604340d2817c826f1bf433b40f181e2063c22581dd000d04ce0b6807f088a027a026c017009902a624e80a8824b00bc364804c824704649fa4047808a163c0234117872a57fa07dc519265d03ce008854b050d029e06f8111024a048c0008147024e03ec0d5801d03c61334269808b0de2029c0a7802901da066c224940302b903b620e9333083e06242c685bf01fa07ccae681091c8203b4140800d06ee045c21f4079833a072c24481ce80cb14ec032406381e6046428b813303620764031814d01fa0a840c580788267145c00b40f3812603cc00580798112145c00b81b1029a00942ec813707f2480a036c04d026601b403c813c80db01b42424133826601b48da4007800e0fca0c8c007032107be003840c82e3001c0b841ed800e10820f5c0070af5079e0038746828f001c0a341dd800e0f0a0edc0070b250766003858881db001c07641d3800e161a0e8c007041101a60038068839f001c18b40d3800e034a0e6c0070ad9072e003833e8393001c2e641c7800e07aa017c007005d071600383c4837f001c9da41bd800e083a0dcc007085506d600383fc82ab001c0aa41b3800e13aa0d8c00714a904ce0038132835b001c41941ab800e11ca0d0c007034103c600380f08353001c29541a7800e0b920d1c00705b9067e0039624833b001c197419b800e468a0ccc0072261065e003950e8327001c765418f800e3d3a0c4c0070a5d060e0038ed08303001c962417f800e22f20bec007208505ee003910c82f3001c9084177800e48720bac0071f6905ce00391e682df001c903416d800e487a0b5c007229505a6003918682cf001c8844165800e48520adc0071f6d055e003921a82a3001c912414f800e463a0a5c0071ec10516003922a8287001c7de413f800e47ba09ec007215904b600390a88257001c8504129800e3c52093c00708fd04960038ebc8247001c75f411f800e461208ac0071de1044e00391c68223001c8c5410f800e47aa086c00721c903ee003906c81f3001c8c440f5800e442a077c0071eb503a60038f2681c3001c8f440df800e3cf206ec0071f1d036e003838081af001c1bc40d5800e4532068c0071f410316003914e8187001c79840c1800e3c0205cc0071ea102c600391e4814f001c7d3409f800e489a041c007222901fe0038f6280f30844000407381ae0e641c68dd880df01bc0ce8f4480df08341098f2e80db084c1784067800e05ec059805880a3001c1bf4041800e01042274025800e0092027c0070402) (ReplayFast.packedGroup 6 0x43410882070186009c028816502ae04ac32382f7037605cc0b3822f07760fb44fd84ab096205bc0ba826b1a49014622281bd05ee02ba013c21125ea04a2010c069005a063400080510042084403b81b7004e0ffc05c402780d2009c22483ff02e500de674813b269d0086359805b0e121bc404584d3005a01a40f08719004200dc0d0807f00f6037c3f980c080ff1c2401684d50dfa00040a38519028e00ec03ec549141d014606f8051022101ee015807b02220ec40b4407b845e050411a405b80f600b40f080070e324df429d805b2886062200ec01d00d230b40d681e700fe112c04f401d8876001c35982a3185a058c0d681e7027a01fc04185e5003a238a03dc2a3005901be074814b01de116c06040678fc62d72029c139299d00d60b5888501a100b602b8067005a024c3848705000e355400888e0805b00340a3806700ae00042ed80452be201a420e806f006a025427b80530e1e0064083802d040e030c46581ff0572160c347818b0eca1812037c067001a051caf880570bb61074034806f0e06057c0228001014e084403bc1cd036a1124095406f80ee001a033c05700ce4d2c0374077808a015c00680010e0a00d4975810d039a01d60de8211088a04aa037c005008a003401d800080cf00140228057001a000426a803a80af00340008045000a0b340408ce902720392028c44902d1003633b87c70dee1bf4006808700a24ebc00881ec80a3013c066400d8dee1bf437f809b001a014c37e86e50022062c0e484f3093a08a43ae855f0ac20274075400d808a5134006404d82e60384221810e803303e4088844302d1003620b800d275e535402b8188801b02540498033000a0064984800d007100ce2d7804c80334f0c33b8093010e025437280330ca621bc1a08679050217e41b783c906960162006c0b5082e19dc0028093010e025433083972612015c00b806d093a062400c80f70dca09c4ae48051286a046405180b3001a019c0c1834b0c92011c3c082cf0f46247441c806f03d2100c10d821d07e2044c16a817880df026401994bf01ad0146a2680b5001a592c0d381a306960acc1858341006709f40d4818f006606ba027c14f015900e60978135007100ee01d813502760244097403b807219ac0548b5c8073034c5b840378296055c2248144804303a40b3844902f5003e0a480450116021c007807703124df401b827725ea11b401040378292003c03b818926fa281408380870116001402280370a2a149429380cf01420294996846b003606042b280390076148c0af82ad1b1e103c00b82d90fca491201dc27b037202ec34c82d9032a065a01cc27504ce1f1405d40378292003c03b818926fa28140838087011600dc00d816125ea00e42de8ef68073157c0a4800f00ee06249be808701164bd4236804f00d20fa406340378292003c03b818926fa2814043808b008a046405184f325ea01d406b826f03c60af464982c8801f021c0458005008a021401d8037001e00e42b58f1925464bd4236804f00d201bc337844b032e083479b404f823a001e236800700d100e6951816125ea16fc23681fd00d20144027400f800a021401c808700f60f8c1f28109001e006c2b2815f02c24bd42df81e503fa0c2406d400f800a01ec1f1810907ca021401c803b001e021c045811900fa0f8c3c8811902120f940af816125ea02dc2de830306861ac40cc83df057a14e4164407d80fa49ec23c407d9532057c27a9543017901ee0028085001e01ec3c68109079a01f2069c139025d02a609c8adc80fb05842df85c103fa0afc06d407b808a021c04592a325ea01d62368069009f001c017c3930acd001603a802f00220d4c2ec807b0c26022403e89190a3206240228005055621bca6a80f101fe02a40274005800a4df40b092f50b7a16fc23686b1004301a415e800707260b6a002c4e10b3a034c093800503f20dbc010402f802200bc3e380a986b6005a017c61309c21764044807d123214642d9835300ea062498d82d103f204149b2859d005e1edc07f81611e6a16fc09180a881ff011409386770dee5354078402f8bb20224022931b05a207e401740c5879e0a22061c16b01aa111422180c3018a52cc37b8093024d00263b4800880bf017c03440fb8b32285c35a888e81e303c4066c46d00d102ee6c783e1037102b60df86fd000d01a60568047015a569c07f8069085201a40668bf301f629ec05d854b021503ee05680cd00d24c645f940cd80d203340a980bf810204d405f40cd9372054a056c0cd01fe02b403489b91bf5033609c80ad17ee066c0568a830b6d02ee05680cd01fe03ec5418139027602ec5fb40fb808e03ea098c677072e05b207dc069015a37ec07d82d117e503ee0a980cd937201a40568dfb2db602fc6588680817716dc5ab4069808a02ec03481370d6604c45fa4069819a01a435992ff07a604c46e340bb81760334034815905a22cf205dc0cd2b4e03fc09b819c80d3033407d813700d22fd409b806902760e2c56d80bb0a5a265c5f54069802201a40acc1592b4e0332034c0cd26360d340ae80ff2db601a458c415d836616dc5a58b4f16aa14b41c5899680d30abc0348044826f04e406680fbab4e03fa066c045015a37f4065c6b3026102ee4c095f117dd02b6065858b0a8616ac05d87a71926167c07d80ad008a)) (q (ReplayFast.packedGroup 6 0xc3e38033002d000e0088003000a001c022801b072e02540078051007600040068029003a01544b5801907fe0134afe81c305b600c400f8765287a00540054007808a001401c82db0726003c00340158e5e104c0bb400d800651340068020801f01740168003001e025400a40238d66009a00ac023002900ce6168014804300cc00a400980420022007c00f002900c60928014805f0d34017402b8d660392014c63d0029009e00a84670c3100963e388e7002d008e02e94b30e2a5134007401f8eda1dc40ef94888007000c00a4009805600140048027003e569c0028009004600940e78005001200c401494c88063001424d8008805326e400a8395255900964dc8015039e569c6a68d491a9635443e48d52803f26e400a81cf2b4e002400f8005005200940184029937200540e795a71a92352c6a8848d1aa5007e014801f0027162c009403180120014013c13517cd008e09a8be8801300240138023168e2c8c01595a7072a2d240e78575168100ae00f8029801200aa012c39508bd00464dc801480130204002802500122f342618025000a02040048bcd002257c45f0801f002e017c5ee967f26790096040802480130024002802517cd00260028009003e0e54014402b800a1ea2004c0050011009609c801e8013009400895f1001100960028025065a023a014c1391775009600f8025000a04e45f34027800a0022012c01f000a0bd40138139005200ac0128d8e8057007c09c80b102aa1d945dd872f02f100a600f813905ea0f84012c0470049009e00f800502722f8200fc029000a002462b854b004e36241a393952596017c6a78dd50672372c00f8413022e05ca013c00517c60eac17a8c57004e000c02383e1008a01cc149811e804f01140138dca805301140028073000e0174004402782623762012c025000a01140988bdc804b00145f34021818a0f3c0cf4015800a005200fc43b083900760308068802b005405f8101002b005400e811a802b569c00a401d807e167c0128c1b072a0b6a00ac1030029006e1cb8006802b040416d87e518360e5401240139ee601a2007c01700d9002e090813926d1000e00587090e0a1bcc37f82a1008a0a8c044802d001e000c00a814d00264b5a00ac08900161bcc02282a10dfe1c1438482a3012600b40018163002a01a4ae484cf00f2074c00d88dd0a7611c4292851d0862403c02089a70311006e00586ff008a0a8c15086f30e0a1c24044802d0006058c03c8093002a01a4ae4800f000a16f42e285ff003601045c2934911c2014a00dc18506220c6c02c40158876107c2df81fd03a2072c22584228007024c23680690006057c00a40038126057c23680690712006c10a800280372a5492a4015802a112c2218f17042a3dc200ac015042a42e48648f1b110a3e4200acf7f088a495a007c00f00160a8c1f4802c801f0a8c022809300161c2438286ff0542003c0b181c7029a07e4009c1fd0b7e042420f88dd130a019400d400f818e0332005c00b002a004a004c0e70f52570a003c00f00120074a778006801300740078009003e001c12e86ef058d007e0078009273a00dc37783eb0092003c004939d006e1bbc1f581d1003a0004010801f006200ac2228a6d11161ffc254804b031a00f2010c12b041605aa004c037001e009c01087050012018a013c00f0112025c013803d031a0a740e0886f000200a4037814b0d7203ba014c027001e025c01e829d03fa1914437800103820634044801d005200d40b2817502ce1ae44fd4035803e0004044809703ae0704031803501ea056c0158247009d00d62f3847b0d7200fc1bd4029801e022404b801d02ae05440a18029007a063414e81d710de04fc0468000804f009c01a404f81ea0384a4580e313e100f602b85af004900d601e800f03d6025c000820b001e00740e880d5011200d201ec01d001e04a4095812d004e00f4024c097039500f600088850112037201bc01d001e001e04b8006804f19dc010c01d001e1c0437d8006803b0074007802105420a8c0b18027035a025c01681c5022a01240d8870b0bea261407e4027801e008426a82a3005a4fdc03840218042107400e8001001e00449a4809711c200da010c01d000200440d995f105990076007801d0cee1c0437d8966803b4ebc0078431085e115c22a867705421bfc00e82a3030d003e007802729aa136c9d7867703de00f402789670dee18fc9a492eb0041013e007802709a64eba01ec5fb130a1474218849d0561009e0078677001e009c26a8c2d0dee001a013c00f035a013c1828068804306b4036400f801e009c010871925ea001a007c00f00b600f4013800100b600b4320819080b74d24012400f804e003c02d87110e1e18fc016405b80b6049c01380c880b7003c01392a3000e4fb4975400f804e01a40108719001e04cc61681ac804301a40e681bd0042112c98381b4804f051c045802709a6135426681ad00b6076c0c9812700da1c0c37880ed001d016e01384d30e324bd401384d5035a134c034800f037d0146033813b0151009e0a38519004e0b340004027804e00b40a3807c804f02040124021839a000403a810c801f01a401680010d66008426a84c9000e04343758211004e0144095800f0135009e0c68001025206ec007806e80431acc034802d031a000401087030dd6) (q (ReplayFast.packedGroup 4 0xaa000c135008a007c0078001005e001c0048045001a00a2003c00701b2008a003c007006e0124af8804100160074023400d801e007c1c980008017004c01080ab00a2010c0794007800a04e40034003800a000c0138003000f00c4026801700260044467804b000e57c4019801b001e0112001c0030016073c016400b804a1564009800d0029000e0408013001a04d41d781cf007a0064005806b2b4e228c0018509007d005602784270016122c44e88fd002a0112011c005000d004e022800f003e00041c98005002600d409c8028804300840114007800e00e200dc01b004501461ee8022802b0054011404f88ee008a026c57f0045012e00389948093001c55e400f801e008a006c00d0045011e0038e208083001c715403f800e2de201ec00716d100ee0038b30806f001c5b84035800e35f2019c007182100c60038c16805b001c605402b800e2ed2014c0071791007600380050052011400f801d00020e4c5e44029839e009e09c80450046001c00f800f00020e4c6be4023800a001c6008023000e04d4708800701022d82011c00702723002003c0070089000e0118002804303ec001401f8eee000a00ec02b0005006e23e8002803312cc0014015aaae000a008cc290005003e3348002801b12e4001400b8d06000a003c0cb0007) (ReplayFast.packedGroup 0 0xe0204022800d0076000409a8003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35924 : (runProg 6 (evenMask 217) (s35924,get4 s35924 0) p35924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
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
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h32 h70 h72 h78 h90 h96 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35924 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3382,Z7238,(R u1 Z3 1)⟩,⟨(R Z1094 u69 69),(R Z4414 u126 126),Z7764,(R Z1094 u69 69)⟩,⟨(R u32 Z1643 32),(R (R Z5290 u102 102) u126 126),(R u32 Z1643 32),(R u32 Z1643 32)⟩,⟨(R u113 Z2557 113),(R Z5818 u102 102),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z343,Z3632,Z7436,Z343⟩,⟨Z1199,(R Z4616 u126 126),Z1199,Z1199⟩,⟨(R Z1966 u6 6),(R (R Z5418 u86 86) u90 90),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2796,Z6336,Z2796,Z2796⟩⟩,⟨⟨(R u45 Z637 45),Z3829,Z7527,(R u45 Z637 45)⟩,⟨Z1381,(R (R Z4953 u86 86) u90 90),Z1381,Z1381⟩,⟨(R u43 Z2213 43),(R Z5515 u90 90),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2882,Z6739,Z2882,Z2882⟩⟩,⟨⟨Z981,Z4218,Z7650,Z981⟩,⟨Z1517,Z5196,Z1517,Z1517⟩,⟨(R u45 Z2332 45),(R (R Z5648 u90 90) u126 126),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3105,Z6879,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,Z7264,(R u1 Z43 1)⟩,⟨Z1148,(R Z4450 u90 90),Z7782,Z1148⟩,⟨(R Z1781 u66 66),(R Z5313 u86 86),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨Z2647,(R Z5845 u126 126),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z434 65),Z3683,Z7454,(R u65 Z434 65)⟩,⟨(R u72 Z1237 72),Z4656,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2044,(R (R Z5439 u86 86) u90 90),Z2044,Z2044⟩,⟨Z2830,Z6412,Z2830,Z2830⟩⟩,⟨⟨Z724,Z3879,Z7562,Z724⟩,⟨Z1408,(R Z4979 u90 90),Z1408,Z1408⟩,⟨(R u107 Z2237 107),(R Z5559 u102 102),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2937 113),Z6792,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z1000,Z4258,Z7667,Z1000⟩,⟨(R u32 Z1573 32),(R Z5217 u86 86),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u16 Z2455 16),(R Z5683 u102 102),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3181,Z7098,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z139,Z3542,Z7401,Z139⟩,⟨Z1164,Z4492,Z7803,Z1164⟩,⟨Z1847,Z5335,Z1847,Z1847⟩,⟨(R u124 Z2674 124),Z5984,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u43 Z522 43),Z3719,Z7475,(R u43 Z522 43)⟩,⟨(R Z1305 u90 90),Z4706,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2074 u8 8),(R (R Z5473 u86 86) u102 102),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2847,Z6462,Z2847,Z2847⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4070 u90 90),Z7589,(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1437 u60 60),Z5005,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u107 Z2273 107),(R Z5593 u90 90),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3019 43),Z6823,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z1022,(R Z4326 u86 86),Z7693,Z1022⟩,⟨Z1589,(R Z5240 u90 90),Z1589,Z1589⟩,⟨(R u113 Z2508 113),Z5704,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3261,Z7148,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3581,Z7419,(R u72 Z186 72)⟩,⟨Z1183,Z4536,Z7834,Z1183⟩,⟨Z1877,Z5385,Z1877,Z1877⟩,⟨Z2734,Z6298,Z2734,Z2734⟩⟩,⟨⟨Z579,Z3774,Z7501,Z579⟩,⟨Z1322,Z4931,Z1322,Z1322⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5492 u86 86) u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2866,Z6578,Z2866,Z2866⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z4114 u126 126),Z7621,(R (R Z931 u86 86) u90 90)⟩,⟨Z1494,(R (R Z5034 u102 102) u126 126),Z1494,Z1494⟩,⟨(R u109 Z2314 109),(R (R Z5626 u90 90) u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3089 124),Z6853,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z1038,(R Z4368 u86 86),Z7731,Z1038⟩,⟨(R Z1621 u96 96),Z5262,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u49 Z2524 49),(R Z5789 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3298,Z7211,Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3412,Z7244,(R u1 Z12 1)⟩,⟨Z1100,(R Z4422 u90 90),Z7770,Z1100⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5294,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2579 49),(R Z5824 u102 102),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 (R u70 Z382 70) 72),Z3639,Z7442,(R u72 (R u70 Z382 70) 72)⟩,⟨(R u32 Z1203 32),(R Z4626 u102 102),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2006,(R Z5424 u86 86),Z2006,Z2006⟩,⟨Z2810,Z6346,Z2810,Z2810⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3843,Z7532,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1387,(R (R Z4958 u86 86) u102 102),Z1387,Z1387⟩,⟨(R u43 Z2224 43),(R Z5520 u90 90),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2886,Z6763,Z2886,Z2886⟩⟩,⟨⟨Z986,Z4230,Z7654,Z986⟩,⟨(R u32 Z1521 32),Z5203,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u109 Z2356 109),Z5658,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3143 109),Z7068,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3501,Z7271,(R u1 Z89 1)⟩,⟨Z1152,(R (R Z4462 u90 90) u126 126),Z7787,Z1152⟩,⟨(R u43 Z1801 43),(R Z5318 u86 86),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R Z2653 u60 60),Z5853,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z455,Z3690,Z7458,Z455⟩,⟨Z1255,Z4670,Z1255,Z1255⟩,⟨Z2049,(R (R Z5446 u86 86) u102 102),Z2049,Z2049⟩,⟨Z2835,Z6420,Z2835,Z2835⟩⟩,⟨⟨Z764,Z3883,Z7569,Z764⟩,⟨Z1412,(R Z4984 u90 90),Z1412,Z1412⟩,⟨(R u107 Z2241 107),Z5567,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2953,Z6800,Z2953,Z2953⟩⟩,⟨⟨Z1004,Z4290,Z7675,Z1004⟩,⟨(R u32 Z1577 32),(R Z5222 u90 90),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2483 u80 80),Z5688,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3220,Z7110,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3547,Z7406,(R Z163 u8 8)⟩,⟨Z1168,Z4500,Z7812,Z1168⟩,⟨Z1853,(R Z5341 u90 90),Z1853,Z1853⟩,⟨(R u49 Z2688 49),Z6008,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z547 107),Z3739,Z7480,(R u107 Z547 107)⟩,⟨Z1310,Z4718,Z1310,Z1310⟩,⟨Z2083,(R Z5477 u86 86),Z2083,Z2083⟩,⟨Z2851,Z6478,Z2851,Z2851⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4078,Z7597,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u124 Z1459 124),Z5011,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u107 Z2277 107),(R (R Z5600 u90 90) u102 102),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z6827,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z1026,(R (R Z4338 u86 86) u102 102),Z7700,Z1026⟩,⟨Z1609,(R (R Z5245 u90 90) u126 126),Z1609,Z1609⟩,⟨(R u113 Z2512 113),(R Z5726 u102 102),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3266,Z7188,Z3266,Z3266⟩⟩⟩,⟨⟨⟨Z300,Z3591,Z7423,Z300⟩,⟨Z1187,(R Z4548 u126 126),Z7843,Z1187⟩,⟨Z1884,(R Z5391 u102 102),Z1884,Z1884⟩,⟨Z2750,Z6306,Z2750,Z2750⟩⟩,⟨⟨Z594,Z3797,Z7506,Z594⟩,⟨Z1326,(R Z4937 u86 86),Z1326,Z1326⟩,⟨Z2177,(R (R Z5497 u86 86) u126 126),Z2177,Z2177⟩,⟨Z2870,Z6587,Z2870,Z2870⟩⟩,⟨⟨Z936,Z4190,Z7629,Z936⟩,⟨Z1499,(R Z5040 u126 126),Z1499,Z1499⟩,⟨(R u109 Z2319 109),(R (R Z5631 u90 90) u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3093 124),Z6858,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z1042,Z4376,Z7735,Z1042⟩,⟨(R u32 (R u16 Z1628 16) 32),Z5267,(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u49 Z2529 49),(R (R Z5794 u102 102) u126 126),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3320,Z7221,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3460,Z7249,(R u65 Z26 65)⟩,⟨Z1108,(R Z4434 u90 90),Z7774,Z1108⟩,⟨Z1731,(R Z5301 u126 126),Z1731,Z1731⟩,⟨(R u113 Z2604 113),(R (R Z5830 u102 102) u126 126),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z389 72),Z3654,Z7446,(R u72 Z389 72)⟩,⟨(R u32 Z1210 32),(R Z4636 u102 102),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2021,(R Z5430 u86 86),Z2021,Z2021⟩,⟨Z2818,Z6356,Z2818,Z2818⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3866,Z7536,(R u78 (R u70 Z702 70) 78)⟩,⟨Z1391,(R Z4962 u86 86),Z1391,Z1391⟩,⟨(R u107 Z2228 107),Z5527,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2890,Z6782,Z2890,Z2890⟩⟩,⟨⟨Z991,Z4238,Z7658,Z991⟩,⟨Z1528,(R Z5208 u86 86),Z1528,Z1528⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5673,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3151 109),Z7077,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3519,Z7283,(R u65 Z116 65)⟩,⟨Z1156,Z4470,Z7791,Z1156⟩,⟨(R u107 Z1819 107),(R Z5322 u86 86),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u124 Z2663 124),Z5859,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z480 u14 14),Z3707,Z7464,(R Z480 u14 14)⟩,⟨Z1279,Z4680,Z1279,Z1279⟩,⟨Z2054,(R Z5450 u86 86),Z2054,Z2054⟩,⟨Z2839,Z6434,Z2839,Z2839⟩⟩,⟨⟨(R Z775 u80 80),Z3955,Z7574,(R Z775 u80 80)⟩,⟨Z1416,(R (R Z4989 u90 90) u126 126),Z1416,Z1416⟩,⟨(R u43 Z2246 43),Z5577,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2968 u60 60),Z6809,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z1008,(R Z4306 u126 126),Z7682,Z1008⟩,⟨(R u32 Z1581 32),Z5230,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u49 Z2490 49),Z5693,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3236,Z7133,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3564,Z7411,(R Z167 u8 8)⟩,⟨Z1175,Z4512,Z7816,Z1175⟩,⟨Z1859,Z5358,Z1859,Z1859⟩,⟨(R u113 Z2713 113),Z6140,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3760,Z7484,(R u107 Z556 107)⟩,⟨Z1314,Z4921,Z1314,Z1314⟩,⟨(R u72 Z2093 72),(R (R Z5482 u86 86) u102 102),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2855,Z6500,Z2855,Z2855⟩⟩,⟨⟨Z883,(R Z4092 u102 102),Z7601,Z883⟩,⟨Z1468,Z5024,Z1468,Z1468⟩,⟨(R u45 Z2301 45),(R (R Z5606 u90 90) u126 126),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3044 107),Z6839,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z1030,(R Z4346 u86 86),Z7704,Z1030⟩,⟨Z1613,(R Z5250 u102 102),Z1613,Z1613⟩,⟨(R u113 Z2516 113),Z5733,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u32 Z3273 32),Z7192,(R u32 Z3273 32),(R u32 Z3273 32)⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3613,Z7427,(R Z324 u8 8)⟩,⟨Z1191,Z4594,Z7850,Z1191⟩,⟨Z1888,Z5399,Z1888,Z1888⟩,⟨(R (R Z2781 u102 102) u126 126),Z6314,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z611,Z3816,Z7512,Z611⟩,⟨Z1330,Z4943,Z1330,Z1330⟩,⟨Z2199,(R Z5502 u86 86),Z2199,Z2199⟩,⟨Z2874,Z6600,Z2874,Z2874⟩⟩,⟨⟨Z959,Z4198,Z7639,Z959⟩,⟨Z1506,(R Z5049 u126 126),Z1506,Z1506⟩,⟨(R u109 Z2324 109),(R Z5637 u90 90),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3097 124),Z6865,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z1065,(R Z4392 u102 102),Z7739,Z1065⟩,⟨(R u32 (R u16 Z1633 16) 32),Z5280,(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨(R u113 Z2549 113),Z5802,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3328,Z7227,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3488,Z7256,(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1117,(R Z4444 u90 90),Z7778,Z1117⟩,⟨Z1755,Z5306,Z1755,Z1755⟩,⟨(R u113 Z2616 113),(R (R Z5837 u102 102) u126 126),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z398 72),Z3675,Z7450,(R u72 Z398 72)⟩,⟨(R u32 Z1219 32),(R Z4648 u102 102),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2034,(R (R (R Z5435 u86 86) u90 90) u102 102),Z2034,Z2034⟩,⟨Z2822,Z6402,Z2822,Z2822⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z3875,Z7542,(R u78 (R u70 Z715 70) 78)⟩,⟨Z1395,Z4970,Z1395,Z1395⟩,⟨(R u107 Z2233 107),(R Z5540 u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u49 Z2898 49),Z6787,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z995,Z4250,Z7663,Z995⟩,⟨Z1537,(R Z5213 u86 86),Z1537,Z1537⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5679,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3173,Z7086,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3531,Z7292,(R u65 Z126 65)⟩,⟨Z1160,(R Z4484 u102 102),Z7796,Z1160⟩,⟨Z1833,(R Z5327 u90 90),Z1833,Z1833⟩,⟨(R u124 Z2669 124),(R Z5868 u126 126),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u78 Z492 78),Z3713,Z7469,(R u78 Z492 78)⟩,⟨Z1299,Z4694,Z1299,Z1299⟩,⟨Z2061,(R (R Z5456 u86 86) u102 102),Z2061,Z2061⟩,⟨Z2843,Z6446,Z2843,Z2843⟩⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(R Z4062 u86 86),Z7579,(R u32 (R u16 Z787 16) 32)⟩,⟨(R u32 Z1424 32),Z4997,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u107 Z2269 107),(R Z5586 u126 126),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z2986 124),Z6814,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z1018,(R Z4316 u86 86),Z7687,Z1018⟩,⟨Z1585,(R Z5235 u90 90),Z1585,Z1585⟩,⟨(R u49 Z2499 49),Z5698,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3246,Z7140,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z176,Z3572,Z7415,Z176⟩,⟨Z1179,(R Z4524 u102 102),Z7828,Z1179⟩,⟨Z1867,Z5372,Z1867,Z1867⟩,⟨(R u113 Z2720 113),Z6182,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z565,Z3764,Z7488,Z565⟩,⟨Z1318,Z4926,Z1318,Z1318⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5487 u86 86) u102 102),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2859,Z6540,Z2859,Z2859⟩⟩,⟨⟨Z906,Z4102,Z7610,Z906⟩,⟨Z1488,(R Z5029 u102 102),Z1488,Z1488⟩,⟨(R u45 Z2310 45),(R Z5621 u90 90),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3082 124),Z6849,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z1034,(R Z4356 u86 86),Z7721,Z1034⟩,⟨Z1617,(R Z5256 u126 126),Z1617,Z1617⟩,⟨(R u113 Z2520 113),(R Z5745 u126 126),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u32 Z3280 32),Z7198,(R u32 Z3280 32),(R u32 Z3280 32)⟩⟩⟩,⟨⟨⟨(R u72 Z333 72),Z3617,Z7432,(R u72 Z333 72)⟩,⟨Z1195,Z4604,Z1195,Z1195⟩,⟨(R (R Z1939 u69 69) u102 102),(R Z5410 u126 126),(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),Z6326,(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩⟩,⟨⟨Z615,Z3824,Z7518,Z615⟩,⟨Z1365,Z4947,Z1365,Z1365⟩,⟨Z2204,(R Z5509 u90 90),Z2204,Z2204⟩,⟨Z2878,Z6698,Z2878,Z2878⟩⟩,⟨⟨Z969,Z4206,Z7644,Z969⟩,⟨Z1513,(R Z5056 u126 126),Z1513,Z1513⟩,⟨(R u109 Z2328 109),(R Z5642 u90 90),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3101 124),Z6871,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R (R Z1089 u69 69) u86 86),Z4402,Z7747,(R (R Z1089 u69 69) u86 86)⟩,⟨(R u32 (R u16 Z1637 16) 32),(R Z5285 u102 102),(R u32 (R u16 Z1637 16) 32),(R u32 (R u16 Z1637 16) 32)⟩,⟨(R u113 Z2553 113),(R Z5812 u126 126),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3352,Z7232,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3385,Z7239,(R u1 Z4 1)⟩,⟨Z1096,(R Z4416 u126 126),Z7765,Z1096⟩,⟨(R u32 (R u16 Z1644 16) 32),(R Z5291 u102 102),(R u32 (R u16 Z1644 16) 32),(R u32 (R u16 Z1644 16) 32)⟩,⟨(R u113 Z2558 113),(R Z5819 u102 102),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z346,Z3633,Z7438,Z346⟩,⟨Z1200,Z4618,Z1200,Z1200⟩,⟨(R Z1967 u6 6),(R Z5419 u86 86),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2797,Z6340,Z2797,Z2797⟩⟩,⟨⟨(R u45 Z638 45),Z3830,Z7528,(R u45 Z638 45)⟩,⟨Z1382,(R Z4954 u86 86),Z1382,Z1382⟩,⟨(R u43 Z2214 43),(R Z5516 u90 90),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2883,Z6742,Z2883,Z2883⟩⟩,⟨⟨Z983,Z4220,Z7651,Z983⟩,⟨Z1518,Z5197,Z1518,Z1518⟩,⟨(R u45 Z2334 45),(R Z5649 u90 90),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3108 45),Z6880,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3496,Z7268,(R u1 Z44 1)⟩,⟨Z1149,(R Z4451 u90 90),Z7783,Z1149⟩,⟨(R (R Z1782 u66 66) u102 102),(R (R Z5314 u86 86) u90 90),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨(R Z2650 u60 60),(R Z5848 u126 126),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z3684,Z7455,(R u65 Z440 65)⟩,⟨(R u72 Z1246 72),Z4660,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2046,(R (R (R Z5441 u86 86) u90 90) u126 126),Z2046,Z2046⟩,⟨Z2831,Z6414,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z726 16),Z3880,Z7565,(R u16 Z726 16)⟩,⟨Z1409,(R Z4980 u90 90),Z1409,Z1409⟩,⟨(R u107 Z2238 107),(R Z5560 u102 102),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2942,Z6794,Z2942,Z2942⟩⟩,⟨⟨Z1001,(R Z4262 u90 90),Z7669,Z1001⟩,⟨(R u32 Z1574 32),(R Z5218 u86 86),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2456,(R (R Z5685 u102 102) u126 126),Z2456,Z2456⟩,⟨Z3182,Z7099,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z141,Z3543,Z7402,Z141⟩,⟨Z1165,Z4494,Z7804,Z1165⟩,⟨Z1849,Z5336,Z1849,Z1849⟩,⟨Z2677,Z6005,Z2677,Z2677⟩⟩,⟨⟨(R u43 Z531 43),Z3722,Z7477,(R u43 Z531 43)⟩,⟨Z1306,Z4708,Z1306,Z1306⟩,⟨(R Z2075 u8 8),(R Z5474 u86 86),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2848,Z6464,Z2848,Z2848⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4072 u90 90),Z7593,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1447,Z5007,Z1447,Z1447⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z5594 u90 90),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z6824,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z1023,(R Z4328 u86 86),Z7695,Z1023⟩,⟨Z1590,(R Z5241 u90 90),Z1590,Z1590⟩,⟨(R u113 Z2509 113),(R Z5707 u126 126),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3262,Z7149,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z187,Z3582,Z7420,Z187⟩,⟨Z1184,Z4538,Z7837,Z1184⟩,⟨Z1878,Z5386,Z1878,Z1878⟩,⟨Z2742,Z6300,Z2742,Z2742⟩⟩,⟨⟨(R u16 Z582 16),Z3793,Z7502,(R u16 Z582 16)⟩,⟨Z1323,Z4932,Z1323,Z1323⟩,⟨Z2155,(R Z5493 u86 86),Z2155,Z2155⟩,⟨Z2867,Z6580,Z2867,Z2867⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),(R Z4116 u126 126),Z7623,(R (R Z932 u66 66) u86 86)⟩,⟨Z1496,(R Z5035 u102 102),Z1496,Z1496⟩,⟨(R u109 Z2315 109),(R (R Z5627 u90 90) u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3090 124),Z6855,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z1039,(R Z4370 u90 90),Z7732,Z1039⟩,⟨(R Z1622 u96 96),Z5263,(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u49 Z2525 49),(R Z5790 u102 102),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u124 Z3307 124),Z7215,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3413,Z7246,(R u1 Z14 1)⟩,⟨Z1102,(R Z4424 u90 90),Z7771,Z1102⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5296 u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2588 49),(R (R Z5826 u102 102) u126 126),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),Z3641,Z7443,(R u72 (R u70 Z383 70) 72)⟩,⟨Z1205,(R Z4628 u102 102),Z1205,Z1205⟩,⟨Z2017,(R Z5426 u86 86),Z2017,Z2017⟩,⟨Z2813,Z6348,Z2813,Z2813⟩⟩,⟨⟨(R u109 Z657 109),Z3847,Z7533,(R u109 Z657 109)⟩,⟨Z1388,(R Z4959 u86 86),Z1388,Z1388⟩,⟨(R u43 Z2225 43),Z5521,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2887,Z6779,Z2887,Z2887⟩⟩,⟨⟨Z988,Z4232,Z7655,Z988⟩,⟨(R u32 Z1523 32),Z5204,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5659,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u109 Z3145 109),Z7069,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,Z7279,(R u1 Z91 1)⟩,⟨Z1153,(R (R Z4464 u90 90) u126 126),Z7788,Z1153⟩,⟨(R u43 Z1802 43),(R (R Z5319 u86 86) u102 102),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R Z2654 u60 60),(R Z5855 u126 126),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z459,Z3691,Z7459,Z459⟩,⟨Z1261,Z4672,Z1261,Z1261⟩,⟨Z2050,(R Z5447 u86 86),Z2050,Z2050⟩,⟨Z2836,Z6422,Z2836,Z2836⟩⟩,⟨⟨(R Z772 u80 80),Z3884,Z7570,(R Z772 u80 80)⟩,⟨Z1413,(R Z4985 u90 90),Z1413,Z1413⟩,⟨Z2242,Z5568,Z2242,Z2242⟩,⟨Z2963,Z6801,Z2963,Z2963⟩⟩,⟨⟨Z1005,Z4294,Z7676,Z1005⟩,⟨(R u32 Z1578 32),Z5223,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2484 u80 80),Z5689,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3232,Z7117,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3553,Z7407,(R Z164 u8 8)⟩,⟨Z1169,(R Z4506 u126 126),Z7813,Z1169⟩,⟨Z1856,(R Z5343 u90 90),Z1856,Z1856⟩,⟨(R u49 Z2694 49),Z6012,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3756,Z7481,(R u107 Z548 107)⟩,⟨Z1311,Z4720,Z1311,Z1311⟩,⟨(R u72 Z2084 72),(R (R Z5479 u86 86) u126 126),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2852,Z6480,Z2852,Z2852⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4080,Z7598,(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1460 u90 90) u96 96),(R Z5021 u102 102),(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z5601 u90 90),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u107 Z3037 107),Z6828,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z1027,(R (R Z4340 u86 86) u102 102),Z7701,Z1027⟩,⟨Z1610,(R Z5246 u90 90),Z1610,Z1610⟩,⟨(R u113 Z2513 113),(R Z5727 u102 102),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3267,Z7189,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z320,Z3593,Z7424,Z320⟩,⟨Z1188,Z4550,Z7844,Z1188⟩,⟨Z1885,(R Z5392 u102 102),Z1885,Z1885⟩,⟨Z2754,Z6308,Z2754,Z2754⟩⟩,⟨⟨Z599,Z3799,Z7507,Z599⟩,⟨Z1327,Z4938,Z1327,Z1327⟩,⟨Z2178,(R Z5498 u86 86),Z2178,Z2178⟩,⟨Z2871,Z6588,Z2871,Z2871⟩⟩,⟨⟨Z941,Z4192,Z7630,Z941⟩,⟨Z1500,Z5042,Z1500,Z1500⟩,⟨(R u109 Z2320 109),(R Z5633 u90 90),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3094 124),Z6859,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z1044,Z4378,Z7736,Z1044⟩,⟨(R u32 Z1629 32),(R Z5277 u102 102),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u49 Z2530 49),Z5797,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3322,Z7223,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3464,Z7251,(R u65 Z27 65)⟩,⟨Z1110,(R (R Z4438 u90 90) u102 102),Z7775,Z1110⟩,⟨Z1742,Z5302,Z1742,Z1742⟩,⟨(R u113 Z2605 113),(R Z5831 u102 102),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),Z3656,Z7447,(R u72 (R u70 Z391 70) 72)⟩,⟨(R u32 Z1212 32),(R (R Z4642 u102 102) u126 126),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2022,(R (R Z5431 u86 86) u90 90),Z2022,Z2022⟩,⟨Z2819,Z6358,Z2819,Z2819⟩⟩,⟨⟨(R u78 Z703 78),Z3868,Z7537,(R u78 Z703 78)⟩,⟨Z1392,(R (R Z4964 u86 86) u126 126),Z1392,Z1392⟩,⟨(R u107 Z2229 107),Z5528,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2891,Z6783,Z2891,Z2891⟩⟩,⟨⟨Z992,Z4240,Z7659,Z992⟩,⟨(R u32 Z1530 32),(R (R Z5209 u86 86) u90 90),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5675,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3153 u126 126),Z7078,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3521,Z7286,(R u65 Z117 65)⟩,⟨Z1157,Z4472,Z7792,Z1157⟩,⟨(R u107 Z1827 107),(R Z5323 u86 86),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u124 Z2665 124),(R Z5862 u126 126),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z483,Z3708,Z7466,Z483⟩,⟨Z1292,(R Z4688 u126 126),Z1292,Z1292⟩,⟨Z2055,(R (R Z5452 u86 86) u126 126),Z2055,Z2055⟩,⟨Z2840,Z6438,Z2840,Z2840⟩⟩,⟨⟨Z776,Z4054,Z7576,Z776⟩,⟨(R u32 Z1418 32),(R Z4990 u90 90),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u43 Z2247 43),(R Z5579 u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2970 u60 60),Z6810,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z1009,(R Z4308 u126 126),Z7683,Z1009⟩,⟨(R u32 Z1582 32),Z5231,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u49 Z2491 49),Z5694,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3237,Z7135,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3566,Z7412,(R u72 Z172 72)⟩,⟨Z1176,Z4518,Z7817,Z1176⟩,⟨Z1863,Z5359,Z1863,Z1863⟩,⟨(R u113 Z2714 113),Z6160,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3761,Z7485,(R u107 Z557 107)⟩,⟨Z1315,(R Z4922 u86 86),Z1315,Z1315⟩,⟨(R u72 Z2094 72),(R (R Z5483 u86 86) u102 102),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2856,Z6528,Z2856,Z2856⟩⟩,⟨⟨Z894,Z4094,Z7602,Z894⟩,⟨Z1471,Z5025,Z1471,Z1471⟩,⟨(R u45 Z2306 45),(R Z5607 u90 90),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3045 107),Z6842,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1031,(R Z4348 u86 86),Z7708,Z1031⟩,⟨Z1614,Z5252,Z1614,Z1614⟩,⟨(R u113 Z2517 113),(R Z5736 u126 126),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u32 Z3274 32),Z7193,(R u32 Z3274 32),(R u32 Z3274 32)⟩⟩⟩,⟨⟨⟨(R Z325 u8 8),Z3614,Z7428,(R Z325 u8 8)⟩,⟨Z1192,Z4596,Z7851,Z1192⟩,⟨Z1889,(R Z5401 u126 126),Z1889,Z1889⟩,⟨(R (R Z2782 u86 86) u126 126),Z6316,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R Z612 u80 80),Z3818,Z7513,(R Z612 u80 80)⟩,⟨Z1333,(R Z4944 u102 102),Z1333,Z1333⟩,⟨Z2201,(R (R Z5504 u86 86) u126 126),Z2201,Z2201⟩,⟨Z2875,Z6613,Z2875,Z2875⟩⟩,⟨⟨Z960,Z4200,Z7641,Z960⟩,⟨Z1507,Z5050,Z1507,Z1507⟩,⟨(R u109 Z2325 109),(R Z5638 u90 90),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3098 124),Z6866,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z1067,Z4394,Z7740,Z1067⟩,⟨(R u32 Z1634 32),Z5281,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u113 Z2550 113),Z5807,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3333,Z7228,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3489,Z7260,(R u1 Z37 1)⟩,⟨(R Z1119 u6 6),(R Z4446 u90 90),Z7779,(R Z1119 u6 6)⟩,⟨Z1756,(R Z5308 u126 126),Z1756,Z1756⟩,⟨(R u113 Z2617 113),(R Z5841 u126 126),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3677,Z7451,(R (R u72 Z404 72) u80 80)⟩,⟨(R Z1224 u8 8),Z4650,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2038,(R (R Z5436 u86 86) u90 90),Z2038,Z2038⟩,⟨Z2823,Z6404,Z2823,Z2823⟩⟩,⟨⟨(R u78 Z716 78),Z3876,Z7544,(R u78 Z716 78)⟩,⟨Z1397,Z4972,Z1397,Z1397⟩,⟨(R u107 Z2234 107),Z5552,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u49 Z2902 49),Z6788,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z996,Z4252,Z7664,Z996⟩,⟨(R Z1544 u14 14),(R (R Z5214 u86 86) u102 102),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5680 u102 102),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3176,Z7087,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3536,Z7398,(R u65 Z127 65)⟩,⟨Z1161,Z4486,Z7797,Z1161⟩,⟨Z1837,Z5328,Z1837,Z1837⟩,⟨(R u124 Z2671 124),(R Z5871 u126 126),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u78 Z498 78),Z3715,Z7470,(R u78 Z498 78)⟩,⟨(R Z1301 u90 90),Z4696,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2063,(R Z5459 u86 86),Z2063,Z2063⟩,⟨Z2844,Z6454,Z2844,Z2844⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),(R Z4064 u86 86),Z7584,(R u32 (R u16 Z796 16) 32)⟩,⟨(R u32 Z1425 32),Z4998,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u107 Z2270 107),(R Z5587 u90 90),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z6815,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z1019,(R (R Z4320 u86 86) u90 90),Z7688,Z1019⟩,⟨Z1586,(R Z5236 u90 90),Z1586,Z1586⟩,⟨(R u49 Z2505 49),(R Z5700 u126 126),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3255,Z7141,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z177,Z3574,Z7416,Z177⟩,⟨Z1180,Z4526,Z7829,Z1180⟩,⟨Z1873,(R Z5382 u102 102),Z1873,Z1873⟩,⟨(R u113 Z2725 113),Z6230,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u16 Z570 16),Z3765,Z7490,(R u16 Z570 16)⟩,⟨Z1319,Z4928,Z1319,Z1319⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5488 u86 86),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2862,Z6554,Z2862,Z2862⟩⟩,⟨⟨Z907,Z4104,Z7611,Z907⟩,⟨Z1489,(R Z5030 u102 102),Z1489,Z1489⟩,⟨(R u45 Z2311 45),(R (R Z5623 u90 90) u126 126),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 Z3083 124),Z6850,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z1035,(R (R Z4362 u86 86) u126 126),Z7727,Z1035⟩,⟨Z1618,Z5257,Z1618,Z1618⟩,⟨(R u113 Z2521 113),Z5746,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u32 Z3284 32),Z7200,(R u32 Z3284 32),(R u32 Z3284 32)⟩⟩⟩,⟨⟨⟨(R u72 Z334 72),Z3618,Z7433,(R u72 Z334 72)⟩,⟨Z1196,Z4606,Z1196,Z1196⟩,⟨Z1955,Z5411,Z1955,Z1955⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),Z6328,(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R Z616 u80 80),Z3825,Z7521,(R Z616 u80 80)⟩,⟨Z1368,(R Z4950 u126 126),Z1368,Z1368⟩,⟨Z2205,(R Z5512 u90 90),Z2205,Z2205⟩,⟨Z2879,Z6700,Z2879,Z2879⟩⟩,⟨⟨Z970,Z4208,Z7646,Z970⟩,⟨Z1514,(R Z5193 u86 86),Z1514,Z1514⟩,⟨Z2329,(R Z5643 u90 90),Z2329,Z2329⟩,⟨(R u124 Z3102 124),Z6872,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z1090 u86 86),Z4404,Z7755,(R Z1090 u86 86)⟩,⟨(R u32 (R u16 Z1639 16) 32),(R Z5286 u102 102),(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨(R u113 Z2554 113),Z5813,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3353,Z7234,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3388,Z7240,(R u1 Z8 1)⟩,⟨Z1097,Z4418,Z7768,Z1097⟩,⟨(R u32 (R u16 Z1645 16) 32),Z5292,(R u32 (R u16 Z1645 16) 32),(R u32 (R u16 Z1645 16) 32)⟩,⟨Z2574,(R (R Z5821 u102 102) u126 126),Z2574,Z2574⟩⟩,⟨⟨(R Z352 u69 69),Z3635,Z7439,(R Z352 u69 69)⟩,⟨Z1201,Z4620,Z1201,Z1201⟩,⟨(R Z1969 u6 6),(R Z5422 u86 86),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2807,Z6342,Z2807,Z2807⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3831,Z7530,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1383,(R Z4955 u86 86),Z1383,Z1383⟩,⟨(R u43 Z2222 43),(R Z5517 u90 90),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2884,Z6758,Z2884,Z2884⟩⟩,⟨⟨Z984,(R Z4224 u102 102),Z7652,Z984⟩,⟨Z1519,Z5201,Z1519,Z1519⟩,⟨(R u45 Z2335 45),(R (R Z5652 u90 90) u126 126),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3115 45),Z6883,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3498,Z7269,(R u1 Z45 1)⟩,⟨Z1150,(R Z4452 u90 90),Z7784,Z1150⟩,⟨Z1784,(R Z5315 u86 86),Z1784,Z1784⟩,⟨Z2651,Z5849,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z446 65),Z3686,Z7456,(R u65 Z446 65)⟩,⟨(R (R Z1249 u86 86) u96 96),(R Z4666 u126 126),(R (R Z1249 u86 86) u96 96),(R (R Z1249 u86 86) u96 96)⟩,⟨Z2047,(R (R Z5442 u86 86) u90 90),Z2047,Z2047⟩,⟨Z2833,Z6416,Z2833,Z2833⟩⟩,⟨⟨(R u16 Z732 16),Z3881,Z7567,(R u16 Z732 16)⟩,⟨Z1410,(R Z4982 u90 90),Z1410,Z1410⟩,⟨(R u107 Z2239 107),(R Z5561 u102 102),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2946,Z6795,Z2946,Z2946⟩⟩,⟨⟨Z1002,Z4272,Z7673,Z1002⟩,⟨(R u32 Z1575 32),(R (R Z5220 u86 86) u126 126),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2475,(R Z5686 u102 102),Z2475,Z2475⟩,⟨Z3184,Z7103,Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z161,Z3545,Z7403,Z161⟩,⟨Z1166,Z4496,Z7807,Z1166⟩,⟨Z1850,(R Z5338 u126 126),Z1850,Z1850⟩,⟨Z2681,Z6006,Z2681,Z2681⟩⟩,⟨⟨(R u107 Z542 107),Z3733,Z7478,(R u107 Z542 107)⟩,⟨Z1308,(R Z4714 u126 126),Z1308,Z1308⟩,⟨Z2080,(R Z5475 u86 86),Z2080,Z2080⟩,⟨Z2849,Z6466,Z2849,Z2849⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4074,Z7595,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u124 Z1448 124),Z5008,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2275 107),(R (R Z5596 u90 90) u126 126),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z6825,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z1024,(R Z4334 u86 86),Z7696,Z1024⟩,⟨Z1591,(R Z5242 u90 90),Z1591,Z1591⟩,⟨(R u113 Z2510 113),Z5720,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3263,Z7168,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3585,Z7421,(R Z191 u66 66)⟩,⟨Z1185,Z4540,Z7839,Z1185⟩,⟨Z1879,(R Z5388 u126 126),Z1879,Z1879⟩,⟨Z2748,Z6302,Z2748,Z2748⟩⟩,⟨⟨Z589,Z3794,Z7503,Z589⟩,⟨Z1324,Z4933,Z1324,Z1324⟩,⟨Z2175,(R Z5494 u86 86),Z2175,Z2175⟩,⟨Z2868,Z6585,Z2868,Z2868⟩⟩,⟨⟨(R (R Z933 u66 66) u90 90),Z4118,Z7627,(R (R Z933 u66 66) u90 90)⟩,⟨Z1497,Z5037,Z1497,Z1497⟩,⟨(R u109 Z2316 109),(R (R Z5628 u90 90) u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3091 124),Z6856,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z1040,(R Z4372 u90 90),Z7733,Z1040⟩,⟨(R Z1623 u96 96),Z5264,(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u49 Z2526 49),(R Z5791 u102 102),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R Z3314 u96 96) u126 126),Z7216,(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3417,Z7247,(R u1 Z18 1)⟩,⟨Z1104,(R Z4426 u90 90),Z7772,Z1104⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5298,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2602 113),(R Z5827 u102 102),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z385 72),Z3652,Z7444,(R u72 Z385 72)⟩,⟨(R u32 Z1206 32),(R Z4630 u102 102),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2018,(R Z5427 u86 86),Z2018,Z2018⟩,⟨Z2815,Z6350,Z2815,Z2815⟩⟩,⟨⟨(R u109 Z660 109),Z3854,Z7534,(R u109 Z660 109)⟩,⟨Z1389,(R Z4960 u86 86),Z1389,Z1389⟩,⟨(R u107 Z2226 107),(R Z5524 u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2888,Z6780,Z2888,Z2888⟩⟩,⟨⟨Z989,Z4234,Z7656,Z989⟩,⟨Z1524,(R Z5206 u126 126),Z1524,Z1524⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5661 u126 126),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u109 Z3147 109),Z7072,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3506,Z7281,(R u1 Z100 1)⟩,⟨Z1154,(R Z4466 u90 90),Z7789,Z1154⟩,⟨(R u107 Z1815 107),(R Z5320 u86 86),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u124 Z2659 124),Z5856,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z474,Z3694,Z7460,Z474⟩,⟨Z1276,Z4674,Z1276,Z1276⟩,⟨Z2051,(R Z5448 u86 86),Z2051,Z2051⟩,⟨Z2837,Z6426,Z2837,Z2837⟩⟩,⟨⟨(R Z773 u80 80),Z3885,Z7572,(R Z773 u80 80)⟩,⟨(R u32 Z1414 32),(R Z4986 u90 90),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u43 Z2243 43),(R Z5570 u126 126),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2964,Z6805,Z2964,Z2964⟩⟩,⟨⟨Z1006,Z4296,Z7678,Z1006⟩,⟨(R u32 Z1579 32),Z5224,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2485 u80 80),(R Z5691 u126 126),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3234,Z7120,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z165,Z3555,Z7409,Z165⟩,⟨Z1172,(R Z4508 u126 126),Z7814,Z1172⟩,⟨Z1857,(R Z5347 u90 90),Z1857,Z1857⟩,⟨(R u113 Z2708 113),Z6118,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3758,Z7482,(R u107 Z551 107)⟩,⟨Z1312,(R Z4730 u126 126),Z1312,Z1312⟩,⟨(R u72 Z2085 72),(R Z5480 u86 86),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2853,Z6490,Z2853,Z2853⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4088,Z7599,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1466,Z5022,Z1466,Z1466⟩,⟨(R u45 Z2299 45),(R Z5602 u90 90),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3041 107),Z6833,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1028,(R Z4342 u86 86),Z7702,Z1028⟩,⟨Z1611,Z5247,Z1611,Z1611⟩,⟨(R u113 Z2514 113),(R Z5728 u102 102),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u32 Z3268 32),Z7190,(R u32 Z3268 32),(R u32 Z3268 32)⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3596,Z7425,(R Z321 u8 8)⟩,⟨Z1189,Z4552,Z7848,Z1189⟩,⟨Z1886,(R Z5393 u102 102),Z1886,Z1886⟩,⟨Z2756,Z6310,Z2756,Z2756⟩⟩,⟨⟨Z605,Z3800,Z7508,Z605⟩,⟨Z1328,(R Z4939 u90 90),Z1328,Z1328⟩,⟨Z2196,(R Z5499 u86 86),Z2196,Z2196⟩,⟨Z2872,Z6596,Z2872,Z2872⟩⟩,⟨⟨Z957,(R Z4194 u86 86),Z7632,Z957⟩,⟨Z1501,Z5046,Z1501,Z1501⟩,⟨(R u109 Z2322 109),(R Z5634 u90 90),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3095 124),Z6860,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z1063,Z4380,Z7737,Z1063⟩,⟨(R u32 Z1630 32),Z5278,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u49 Z2531 49),Z5798,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3324,Z7225,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3465,Z7253,(R u65 Z31 65)⟩,⟨Z1113,(R (R Z4440 u90 90) u102 102),Z7776,Z1113⟩,⟨Z1749,Z5303,Z1749,Z1749⟩,⟨(R u113 Z2613 113),(R (R Z5833 u102 102) u126 126),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),Z3671,Z7448,(R u72 (R u70 Z392 70) 72)⟩,⟨Z1214,(R (R Z4644 u102 102) u126 126),Z1214,Z1214⟩,⟨Z2025,(R (R Z5432 u86 86) u90 90),Z2025,Z2025⟩,⟨Z2820,Z6366,Z2820,Z2820⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z3873,Z7538,(R u78 (R u70 Z705 70) 78)⟩,⟨Z1393,(R Z4965 u86 86),Z1393,Z1393⟩,⟨(R u107 Z2230 107),(R Z5530 u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2892,Z6784,Z2892,Z2892⟩⟩,⟨⟨Z993,(R Z4246 u126 126),Z7661,Z993⟩,⟨(R u32 Z1532 32),(R Z5210 u86 86),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5676,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3169,Z7080,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3524,Z7288,(R u65 Z118 65)⟩,⟨Z1158,Z4478,Z7793,Z1158⟩,⟨(R u107 Z1828 107),(R (R Z5325 u86 86) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2666,(R Z5864 u126 126),Z2666,Z2666⟩⟩,⟨⟨(R Z484 u14 14),Z3710,Z7467,(R Z484 u14 14)⟩,⟨Z1293,Z4690,Z1293,Z1293⟩,⟨Z2057,(R Z5453 u86 86),Z2057,Z2057⟩,⟨Z2841,Z6440,Z2841,Z2841⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),Z4056,Z7577,(R u32 (R u16 Z783 16) 32)⟩,⟨(R u32 Z1419 32),Z4993,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u43 Z2249 43),Z5580,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2972 u60 60),Z6811,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z1016,Z4312,Z7684,Z1016⟩,⟨Z1583,(R Z5233 u126 126),Z1583,Z1583⟩,⟨(R u49 Z2495 49),(R Z5696 u126 126),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3239,Z7138,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3569,Z7413,(R u72 Z173 72)⟩,⟨Z1177,Z4520,Z7819,Z1177⟩,⟨Z1864,Z5362,Z1864,Z1864⟩,⟨(R u113 Z2718 113),Z6174,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3762,Z7486,(R u107 Z558 107)⟩,⟨Z1316,(R Z4924 u90 90),Z1316,Z1316⟩,⟨(R u72 Z2095 72),(R (R Z5484 u86 86) u102 102),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2857,Z6530,Z2857,Z2857⟩⟩,⟨⟨Z904,Z4096,Z7604,Z904⟩,⟨Z1477,(R Z5027 u126 126),Z1477,Z1477⟩,⟨(R u45 Z2307 45),(R (R Z5617 u90 90) u102 102),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 Z3079 124),Z6844,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z1032,(R Z4350 u86 86),Z7710,Z1032⟩,⟨Z1615,Z5253,Z1615,Z1615⟩,⟨(R u113 Z2518 113),Z5738,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3278,Z7194,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u72 Z331 72),Z3615,Z7429,(R u72 Z331 72)⟩,⟨Z1193,Z4598,Z1193,Z1193⟩,⟨Z1890,Z5403,Z1890,Z1890⟩,⟨(R (R Z2783 u86 86) u102 102),Z6318,(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨(R Z613 u80 80),Z3821,Z7516,(R Z613 u80 80)⟩,⟨Z1360,Z4945,Z1360,Z1360⟩,⟨Z2202,(R Z5505 u86 86),Z2202,Z2202⟩,⟨Z2876,Z6620,Z2876,Z2876⟩⟩,⟨⟨Z967,(R Z4202 u90 90),Z7642,Z967⟩,⟨Z1509,(R Z5052 u126 126),Z1509,Z1509⟩,⟨(R u109 Z2326 109),(R Z5639 u90 90),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3099 124),Z6869,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z1068,Z4398,Z7744,Z1068⟩,⟨(R u32 (R u16 Z1635 16) 32),(R Z5283 u126 126),(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨(R u113 Z2551 113),(R Z5809 u126 126),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3337,Z7229,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3491,Z7261,(R u1 Z38 1)⟩,⟨(R Z1120 u6 6),(R Z4448 u90 90),Z7780,(R Z1120 u6 6)⟩,⟨(R (R Z1779 u66 66) u102 102),Z5309,(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨Z2626,Z5842,Z2626,Z2626⟩⟩,⟨⟨Z406,Z3680,Z7452,Z406⟩,⟨(R u72 Z1233 72),Z4652,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2041,(R (R Z5437 u86 86) u90 90),Z2041,Z2041⟩,⟨Z2827,Z6406,Z2827,Z2827⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z3877,Z7552,(R u78 (R u70 Z717 70) 78)⟩,⟨Z1403,Z4974,Z1403,Z1403⟩,⟨(R u107 Z2235 107),Z5554,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2928 113),Z6789,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z998,(R Z4254 u86 86),Z7665,Z998⟩,⟨(R (R (R (R Z1567 u86 86) u90 90) u96 96) u126 126),(R Z5215 u86 86),(R (R (R (R Z1567 u86 86) u90 90) u96 96) u126 126),(R (R (R (R Z1567 u86 86) u90 90) u96 96) u126 126)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5681 u102 102),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3179,Z7093,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3539,Z7399,(R u65 Z128 65)⟩,⟨Z1162,Z4488,Z7798,Z1162⟩,⟨Z1840,Z5331,Z1840,Z1840⟩,⟨(R u124 Z2672 124),Z5972,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z3716,Z7473,(R (R Z509 u66 66) u90 90)⟩,⟨(R Z1302 u90 90),(R Z4702 u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2066,(R (R Z5462 u86 86) u126 126),Z2066,Z2066⟩,⟨Z2845,Z6458,Z2845,Z2845⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z4066,Z7587,(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1427,Z5003,Z1427,Z1427⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z5590 u90 90) u102 102),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z2999,Z6820,Z2999,Z2999⟩⟩,⟨⟨Z1020,(R Z4322 u86 86),Z7689,Z1020⟩,⟨Z1587,(R Z5238 u90 90),Z1587,Z1587⟩,⟨(R u113 Z2506 113),Z5701,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3258,Z7142,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3575,Z7417,(R u72 Z184 72)⟩,⟨Z1181,Z4530,Z7832,Z1181⟩,⟨Z1875,Z5383,Z1875,Z1875⟩,⟨(R u113 Z2726 113),Z6232,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3767,Z7492,(R u16 Z576 16)⟩,⟨Z1320,(R Z4929 u102 102),Z1320,Z1320⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5489 u86 86),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2864,Z6556,Z2864,Z2864⟩⟩,⟨⟨Z908,Z4106,Z7612,Z908⟩,⟨Z1490,(R Z5031 u102 102),Z1490,Z1490⟩,⟨(R u45 Z2312 45),(R Z5624 u90 90),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3085 124),Z6851,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z1036,(R (R Z4364 u86 86) u126 126),Z7728,Z1036⟩,⟨(R Z1619 u96 96),(R Z5260 u102 102),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨Z2522,(R Z5748 u126 126),Z2522,Z2522⟩,⟨(R u124 Z3295 124),Z7201,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u72 Z335 72),Z3619,Z7434,(R u72 Z335 72)⟩,⟨Z1197,Z4608,Z1197,Z1197⟩,⟨Z1964,(R Z5413 u126 126),Z1964,Z1964⟩,⟨Z2787,Z6332,Z2787,Z2787⟩⟩,⟨⟨(R Z617 u80 80),Z3826,Z7522,(R Z617 u80 80)⟩,⟨Z1369,Z4951,Z1369,Z1369⟩,⟨Z2206,(R (R Z5513 u90 90) u102 102),Z2206,Z2206⟩,⟨Z2880,Z6710,Z2880,Z2880⟩⟩,⟨⟨Z979,Z4210,Z7647,Z979⟩,⟨Z1515,Z5194,Z1515,Z1515⟩,⟨(R u45 Z2330 45),(R (R Z5645 u90 90) u126 126),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3103 124),Z6873,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R (R Z1091 u69 69) u86 86),Z4406,Z7757,(R (R Z1091 u69 69) u86 86)⟩,⟨(R u32 (R u16 Z1641 16) 32),(R Z5287 u102 102),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨(R u113 Z2555 113),(R Z5816 u126 126),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3357,Z7236,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3390,Z7242,(R u1 Z9 1)⟩,⟨Z1099,Z4420,Z7769,Z1099⟩,⟨(R u32 Z1647 32),Z5293,(R u32 Z1647 32),(R u32 Z1647 32)⟩,⟨(R u49 Z2576 49),(R Z5823 u102 102),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),Z3637,Z7440,(R u72 (R u70 Z380 70) 72)⟩,⟨Z1202,(R Z4624 u102 102),Z1202,Z1202⟩,⟨Z1996,(R (R Z5423 u86 86) u102 102),Z1996,Z1996⟩,⟨Z2809,Z6344,Z2809,Z2809⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3842,Z7531,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1385,(R Z4957 u86 86),Z1385,Z1385⟩,⟨(R u43 Z2223 43),(R (R Z5519 u90 90) u126 126),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2885,Z6760,Z2885,Z2885⟩⟩,⟨⟨Z985,Z4228,Z7653,Z985⟩,⟨(R u32 Z1520 32),Z5202,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u45 Z2337 45),Z5654,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 Z3121 45),Z7049,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z88,Z3500,Z7270,Z88⟩,⟨Z1151,(R Z4454 u90 90),Z7786,Z1151⟩,⟨(R u43 Z1789 43),(R Z5316 u86 86),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2652 u60 60),(R Z5852 u126 126),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z449 65),Z3688,Z7457,(R u65 Z449 65)⟩,⟨Z1254,(R Z4668 u126 126),Z1254,Z1254⟩,⟨Z2048,(R Z5445 u86 86),Z2048,Z2048⟩,⟨Z2834,Z6418,Z2834,Z2834⟩⟩,⟨⟨Z750,Z3882,Z7568,Z750⟩,⟨Z1411,(R (R Z4983 u90 90) u102 102),Z1411,Z1411⟩,⟨(R u107 Z2240 107),(R Z5562 u102 102),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2952,Z6797,Z2952,Z2952⟩⟩,⟨⟨Z1003,Z4286,Z7674,Z1003⟩,⟨(R u32 Z1576 32),(R Z5221 u86 86),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2482,Z5687,Z2482,Z2482⟩,⟨Z3211,Z7109,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3546,Z7405,(R Z162 u8 8)⟩,⟨Z1167,Z4498,Z7808,Z1167⟩,⟨Z1851,Z5339,Z1851,Z1851⟩,⟨(R u49 Z2682 49),Z6007,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3735,Z7479,(R u107 Z545 107)⟩,⟨Z1309,(R Z4716 u126 126),Z1309,Z1309⟩,⟨(R u72 Z2082 72),(R Z5476 u86 86),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2850,Z6476,Z2850,Z2850⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4076,Z7596,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u124 Z1449 124),(R Z5010 u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z5599 u90 90),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z6826,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z1025,(R Z4336 u86 86),Z7697,Z1025⟩,⟨Z1592,(R Z5243 u90 90),Z1592,Z1592⟩,⟨(R u113 Z2511 113),(R Z5723 u126 126),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3264,Z7169,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3589,Z7422,(R u1 Z206 1)⟩,⟨Z1186,(R Z4546 u126 126),Z7842,Z1186⟩,⟨Z1883,Z5389,Z1883,Z1883⟩,⟨Z2749,Z6304,Z2749,Z2749⟩⟩,⟨⟨Z593,Z3795,Z7504,Z593⟩,⟨Z1325,(R Z4935 u126 126),Z1325,Z1325⟩,⟨Z2176,(R Z5495 u86 86),Z2176,Z2176⟩,⟨Z2869,Z6586,Z2869,Z2869⟩⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),Z4120,Z7628,(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨Z1498,Z5038,Z1498,Z1498⟩,⟨(R u109 Z2317 109),(R (R (R Z5630 u90 90) u102 102) u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3092 124),Z6857,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z1041,Z4374,Z7734,Z1041⟩,⟨(R u32 Z1627 32),(R Z5266 u126 126),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u49 Z2528 49),(R Z5792 u102 102),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3318,Z7217,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,Z7248,(R u65 Z25 65)⟩,⟨Z1106,(R Z4428 u90 90),Z7773,Z1106⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5299,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2603 113),(R Z5828 u102 102),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3653,Z7445,(R u72 Z386 72)⟩,⟨Z1208,(R Z4632 u102 102),Z1208,Z1208⟩,⟨Z2020,(R (R Z5429 u86 86) u126 126),Z2020,Z2020⟩,⟨Z2817,Z6354,Z2817,Z2817⟩⟩,⟨⟨(R u109 Z663 109),Z3861,Z7535,(R u109 Z663 109)⟩,⟨Z1390,(R Z4961 u86 86),Z1390,Z1390⟩,⟨(R u107 Z2227 107),Z5525,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2889,Z6781,Z2889,Z2889⟩⟩,⟨⟨Z990,Z4236,Z7657,Z990⟩,⟨Z1526,Z5207,Z1526,Z1526⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5662,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3150 109),Z7073,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3517,Z7282,(R u65 Z115 65)⟩,⟨Z1155,(R Z4468 u90 90),Z7790,Z1155⟩,⟨(R u107 Z1818 107),(R Z5321 u86 86),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u124 Z2662 124),(R Z5858 u126 126),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z475,Z3696,Z7461,Z475⟩,⟨Z1278,Z4676,Z1278,Z1278⟩,⟨Z2052,(R Z5449 u86 86),Z2052,Z2052⟩,⟨Z2838,Z6430,Z2838,Z2838⟩⟩,⟨⟨(R Z774 u80 80),Z3886,Z7573,(R Z774 u80 80)⟩,⟨Z1415,(R Z4987 u90 90),Z1415,Z1415⟩,⟨(R u43 Z2244 43),Z5572,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2965,Z6806,Z2965,Z2965⟩⟩,⟨⟨Z1007,Z4298,Z7679,Z1007⟩,⟨(R u32 Z1580 32),Z5229,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2486 u80 80),Z5692,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3235,Z7129,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3563,Z7410,(R Z166 u8 8)⟩,⟨Z1173,Z4510,Z7815,Z1173⟩,⟨Z1858,(R Z5351 u90 90),Z1858,Z1858⟩,⟨(R u113 Z2712 113),Z6120,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3759,Z7483,(R u107 Z554 107)⟩,⟨Z1313,(R Z4732 u126 126),Z1313,Z1313⟩,⟨Z2092,(R (R Z5481 u86 86) u102 102),Z2092,Z2092⟩,⟨Z2854,Z6492,Z2854,Z2854⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4090 u102 102),Z7600,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1467,Z5023,Z1467,Z1467⟩,⟨(R u45 Z2300 45),(R Z5603 u90 90),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3042 107),Z6834,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1029,(R Z4344 u86 86),Z7703,Z1029⟩,⟨Z1612,Z5249,Z1612,Z1612⟩,⟨(R u113 Z2515 113),(R (R Z5730 u102 102) u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3272,Z7191,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3601,Z7426,(R Z323 u8 8)⟩,⟨Z1190,(R Z4592 u102 102),Z7849,Z1190⟩,⟨Z1887,Z5398,Z1887,Z1887⟩,⟨Z2757,Z6312,Z2757,Z2757⟩⟩,⟨⟨Z607,Z3813,Z7511,Z607⟩,⟨Z1329,Z4940,Z1329,Z1329⟩,⟨Z2198,(R (R Z5501 u86 86) u126 126),Z2198,Z2198⟩,⟨Z2873,Z6598,Z2873,Z2873⟩⟩,⟨⟨Z958,(R Z4196 u86 86),Z7634,Z958⟩,⟨Z1503,Z5047,Z1503,Z1503⟩,⟨(R u109 Z2323 109),(R (R Z5636 u90 90) u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3096 124),Z6863,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z1064,Z4388,Z7738,Z1064⟩,⟨(R u32 (R u16 Z1631 16) 32),Z5279,(R u32 (R u16 Z1631 16) 32),(R u32 (R u16 Z1631 16) 32)⟩,⟨(R u49 Z2532 49),(R Z5800 u126 126),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3325,Z7226,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3471,Z7255,(R u65 Z32 65)⟩,⟨(R Z1116 u6 6),(R Z4442 u90 90),Z7777,(R Z1116 u6 6)⟩,⟨Z1754,(R Z5305 u126 126),Z1754,Z1754⟩,⟨(R u113 Z2614 113),(R Z5834 u102 102),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),Z3672,Z7449,(R u72 (R u70 Z395 70) 72)⟩,⟨(R u32 Z1216 32),(R Z4646 u102 102),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2032,(R (R Z5434 u86 86) u90 90),Z2032,Z2032⟩,⟨Z2821,Z6384,Z2821,Z2821⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z3874,Z7539,(R u78 (R u70 Z714 70) 78)⟩,⟨Z1394,(R Z4966 u90 90),Z1394,Z1394⟩,⟨(R u107 Z2232 107),Z5537,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2893,Z6786,Z2893,Z2893⟩⟩,⟨⟨Z994,(R Z4248 u126 126),Z7662,Z994⟩,⟨(R u32 Z1534 32),(R Z5211 u86 86),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5678 u126 126),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3171,Z7081,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3528,Z7289,(R u65 Z125 65)⟩,⟨Z1159,(R Z4482 u102 102),Z7795,Z1159⟩,⟨(R u107 Z1830 107),(R Z5326 u86 86),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u124 Z2668 124),Z5865,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u78 Z486 78),Z3712,Z7468,(R u78 Z486 78)⟩,⟨Z1296,Z4692,Z1296,Z1296⟩,⟨Z2060,(R Z5455 u86 86),Z2060,Z2060⟩,⟨Z2842,Z6442,Z2842,Z2842⟩⟩,⟨⟨(R u16 Z784 16),Z4058,Z7578,(R u16 Z784 16)⟩,⟨Z1421,Z4995,Z1421,Z1421⟩,⟨(R u43 Z2251 43),(R Z5582 u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z2975 124),Z6812,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z1017,(R Z4314 u86 86),Z7685,Z1017⟩,⟨Z1584,Z5234,Z1584,Z1584⟩,⟨(R u49 Z2496 49),Z5697,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3241,Z7139,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3570,Z7414,(R u72 Z174 72)⟩,⟨Z1178,(R Z4522 u102 102),Z7823,Z1178⟩,⟨Z1866,Z5368,Z1866,Z1866⟩,⟨(R u113 Z2719 113),Z6176,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z559,Z3763,Z7487,Z559⟩,⟨Z1317,Z4925,Z1317,Z1317⟩,⟨(R Z2096 u102 102),(R (R (R Z5486 u86 86) u102 102) u126 126),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2858,Z6532,Z2858,Z2858⟩⟩,⟨⟨Z905,Z4100,Z7608,Z905⟩,⟨Z1487,Z5028,Z1487,Z1487⟩,⟨(R u45 Z2309 45),(R Z5620 u90 90),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3080 124),Z6848,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z1033,(R Z4352 u86 86),Z7711,Z1033⟩,⟨Z1616,Z5254,Z1616,Z1616⟩,⟨(R u113 Z2519 113),Z5743,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u32 Z3279 32),Z7196,(R u32 Z3279 32),(R u32 Z3279 32)⟩⟩⟩,⟨⟨⟨(R u72 Z332 72),Z3616,Z7430,(R u72 Z332 72)⟩,⟨Z1194,Z4602,Z1194,Z1194⟩,⟨(R u45 Z1892 45),Z5408,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),Z6320,(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R Z614 u80 80),Z3823,Z7517,(R Z614 u80 80)⟩,⟨Z1362,Z4946,Z1362,Z1362⟩,⟨Z2203,(R (R Z5508 u86 86) u126 126),Z2203,Z2203⟩,⟨Z2877,Z6697,Z2877,Z2877⟩⟩,⟨⟨Z968,(R Z4204 u90 90),Z7643,Z968⟩,⟨Z1510,Z5053,Z1510,Z1510⟩,⟨(R u109 Z2327 109),(R (R Z5641 u90 90) u126 126),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 Z3100 124),Z6870,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z1083,Z4400,Z7746,Z1083⟩,⟨(R u32 Z1636 32),Z5284,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2552 113),Z5810,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3351,Z7231,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3493,Z7263,(R u1 Z39 1)⟩,⟨(R Z1121 u6 6),(R Z4449 u90 90),Z7781,(R Z1121 u6 6)⟩,⟨(R (R Z1780 u66 66) u102 102),(R Z5312 u126 126),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨Z2628,Z5843,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z414 1),Z3682,Z7453,(R u1 Z414 1)⟩,⟨Z1234,Z4654,Z1234,Z1234⟩,⟨Z2043,(R (R Z5438 u86 86) u90 90),Z2043,Z2043⟩,⟨Z2828,Z6410,Z2828,Z2828⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z3878,Z7561,(R (R u78 Z720 78) u80 80)⟩,⟨Z1407,Z4975,Z1407,Z1407⟩,⟨(R u107 Z2236 107),Z5555,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2934 113),Z6791,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z999,(R Z4256 u86 86),Z7666,Z999⟩,⟨Z1572,(R Z5216 u86 86),Z1572,Z1572⟩,⟨Z2435,(R Z5682 u102 102),Z2435,Z2435⟩,⟨Z3180,Z7094,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3540,Z7400,(R u65 Z130 65)⟩,⟨Z1163,Z4490,Z7800,Z1163⟩,⟨Z1844,(R Z5332 u102 102),Z1844,Z1844⟩,⟨Z2673,Z5978,Z2673,Z2673⟩⟩,⟨⟨Z512,Z3718,Z7474,Z512⟩,⟨(R Z1304 u90 90),(R Z4704 u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2072 u8 8),(R Z5463 u86 86),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2846,Z6460,Z2846,Z2846⟩⟩,⟨⟨Z830,Z4068,Z7588,Z830⟩,⟨(R u32 Z1430 32),(R Z5004 u102 102),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u107 Z2272 107),(R Z5591 u90 90),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u43 Z3018 43),Z6821,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z1021,(R Z4324 u86 86),Z7691,Z1021⟩,⟨Z1588,(R (R Z5239 u90 90) u102 102),Z1588,Z1588⟩,⟨(R u113 Z2507 113),(R Z5703 u126 126),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3260,Z7144,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3579,Z7418,(R u72 Z185 72)⟩,⟨Z1182,Z4534,Z7833,Z1182⟩,⟨Z1876,Z5384,Z1876,Z1876⟩,⟨Z2731,Z6296,Z2731,Z2731⟩⟩,⟨⟨(R u16 Z577 16),Z3773,Z7494,(R u16 Z577 16)⟩,⟨Z1321,Z4930,Z1321,Z1321⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5490 u86 86),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2865,Z6574,Z2865,Z2865⟩⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),Z4108,Z7619,(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨Z1493,(R Z5032 u102 102),Z1493,Z1493⟩,⟨(R u109 Z2313 109),(R (R Z5625 u90 90) u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3087 124),Z6852,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z1037,(R Z4366 u86 86),Z7729,Z1037⟩,⟨(R Z1620 u96 96),Z5261,(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u49 Z2523 49),(R Z5752 u126 126),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u124 Z3296 124),Z7206,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u72 Z336 72),Z3620,Z7435,(R u72 Z336 72)⟩,⟨Z1198,(R Z4614 u126 126),Z1198,Z1198⟩,⟨(R Z1965 u6 6),(R Z5417 u126 126),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2795,Z6334,Z2795,Z2795⟩⟩,⟨⟨(R u45 Z634 45),Z3827,Z7526,(R u45 Z634 45)⟩,⟨Z1371,(R Z4952 u86 86),Z1371,Z1371⟩,⟨(R u43 Z2212 43),(R Z5514 u90 90),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2881,Z6712,Z2881,Z2881⟩⟩,⟨⟨Z980,Z4212,Z7648,Z980⟩,⟨Z1516,(R Z5195 u90 90),Z1516,Z1516⟩,⟨(R u45 Z2331 45),(R Z5646 u90 90),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3104 124),Z6874,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R (R Z1093 u69 69) u86 86),Z4408,Z7763,(R (R Z1093 u69 69) u86 86)⟩,⟨(R u32 (R u16 Z1642 16) 32),(R Z5288 u102 102),(R u32 (R u16 Z1642 16) 32),(R u32 (R u16 Z1642 16) 32)⟩,⟨(R u113 Z2556 113),(R Z5817 u102 102),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3359,Z7237,Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35924 ok35924)
