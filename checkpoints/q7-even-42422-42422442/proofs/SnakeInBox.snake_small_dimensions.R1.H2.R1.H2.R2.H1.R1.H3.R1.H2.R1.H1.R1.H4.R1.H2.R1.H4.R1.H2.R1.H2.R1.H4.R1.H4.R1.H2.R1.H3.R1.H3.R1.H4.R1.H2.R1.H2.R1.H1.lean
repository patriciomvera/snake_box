import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s35618 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3547567) (lf 1098981670956531724) (lf 90119)) (node (lf 7315267597) (lf 927820693310210064) (lf 9445588753031174275132) (lf 7315267597)) (node (lf 61028331806735) (lf 113254932594716) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091627) (lf 9371954898024021098554) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476787339) (lf 3375485) (lf 9002812830075578630164) (lf 11476787339)) (node (lf 11216124826914795094032) (lf 918813493921497104) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1745107) (lf 1134993975837884446) (lf 1745107) (lf 1745107)) (node (lf 132507192107185) (lf 122608163454988) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 936845489248256136) (lf 13086670876) (lf 8781496945983028166692) (lf 936845489248256136)) (node (lf 4094074909) (lf 1080950779503951896) (lf 4094074909) (lf 4094074909)) (node (lf 1810635) (lf 1008918473160097832) (lf 1810635) (lf 1810635)) (node (lf 2072701) (lf 792708304429219848) (lf 2072701) (lf 2072701))) (node (node (lf 6509813785) (lf 123158389325876) (lf 7231970447087142141994) (lf 6509813785)) (node (lf 15503794375) (lf 954876376337989656) (lf 15503794375) (lf 15503794375)) (node (lf 1597603) (lf 123151745204276) (lf 1597603) (lf 1597603)) (node (lf 17249050849) (lf 8781713103371979554824) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 7010429358823966933006) (lf 7158066364012550996100)) (node (lf 61026184060943) (lf 1008885487810871312) (lf 9445795918614033694780) (lf 61026184060943)) (node (lf 53331750412365) (lf 954873077803057180) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574799) (lf 9372081006510169096264) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43433863667727) (lf 89619861569552) (lf 9445615752638705991700) (lf 43433863667727)) (node (lf 29140480991253) (lf 7822320286348798918672) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 7822320294045380313118) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846332147) (lf 950356289404665892) (lf 16846332147) (lf 16846332147))) (node (node (lf 116558232961156) (lf 139651063988252) (lf 9445831934216913190948) (lf 116558232961156)) (node (lf 69823216607263) (lf 900815587817930776) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510321693) (lf 900815587817979950) (lf 6510321693) (lf 6510321693)) (node (lf 141304224653533) (lf 7674512142180183867400) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88255274414891845003001860) (lf 138551552344118) (lf 9445804915917683802154) (lf 88255274414891845003001860)) (node (lf 114912455614601) (lf 783713199668314140) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676933) (lf 1080977167783411764) (lf 15906676933) (lf 15906676933)) (node (lf 3244301) (lf 765702099425329164) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3391835) (lf 8781505941087655018510) (lf 1105927)) (node (lf 105015240155303) (lf 783705503087001616) (lf 9445831973799331790956) (lf 105015240155303)) (node (lf 53331750363153) (lf 1008922871206674460) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773452463) (lf 9298113889528636407886) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 113811198828687) (lf 107212987154456) (lf 9002758795676143108132) (lf 113811198828687)) (node (lf 34638710399027) (lf 9298113855443775946768) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728663) (lf 8855446048566051340318) (lf 1728663) (lf 1728663)) (node (lf 139104664461525) (lf 1004399485067329574) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3959660571) (lf 1144021518340046878) (lf 7010564480006927826982) (lf 3959660571)) (node (lf 2105535) (lf 138546787024920) (lf 2105535) (lf 2105535)) (node (lf 1040479) (lf 8264979110216524578862) (lf 1040479) (lf 1040479)) (node (lf 115457138711701987074490430) (lf 7674593206973476683784) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 26940786663433) (lf 1135017070347386952) (lf 8707718983484380266544) (lf 26940786663433)) (node (lf 5302231115) (lf 109955994943516) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266164902) (lf 1080973869248479286) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178789) (lf 1153012772662198284) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40134926016521) (lf 3309929) (lf 9002758786880050085908) (lf 40134926016521)) (node (lf 7010555477762724118670) (lf 8264925050528321617936) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132506252353741) (lf 1080950779504033822) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856716849) (lf 9372081019704308629600) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1140957193) (lf 123156241842200) (lf 7674638258362913259556) (lf 1140957193)) (node (lf 105015911211163) (lf 113254932381720) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368585) (lf 123151745187880) (lf 14564368585) (lf 14564368585)) (node (lf 2105561) (lf 1153044111965552688) (lf 2105561) (lf 2105561))) (node (node (lf 1302559) (lf 878304193596047406) (lf 8781695105466144456742) (lf 1302559)) (node (lf 97926681115943859833552900) (lf 1080966172666970136) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 7822347324439237607470) (lf 843877) (lf 843877)) (node (lf 70926889525345) (lf 7674647250169005228040) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 8633913991695749628042) (lf 1080987068958376032) (lf 8781496953679609561138) (lf 8633913991695749628042)) (node (lf 100344827939107644646129676) (lf 1080959575597105180) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449976939) (lf 1135039055815114806) (lf 7449976939) (lf 7449976939)) (node (lf 3424565) (lf 936845484885409804) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 1153025966801928204) (lf 1204357)) (node (lf 7315365901) (lf 1134986279256260624) (lf 9002893916859104002108) (lf 7315365901)) (node (lf 100949364644900102929432590) (lf 138546787041308) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823949) (lf 9298077857433082495048) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 909820593553129611) (lf 3473789) (lf 8560136008302017871892) (lf 909820593553129611)) (node (lf 16174686353) (lf 1080943082922754064) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 954849988058726430) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 129757338238988) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10134659219) (lf 112163272884252) (lf 8781505953182282924068) (lf 10134659219)) (node (lf 16980091067) (lf 3489988632) (lf 16980091067) (lf 16980091067)) (node (lf 2056415) (lf 1008919572671741992) (lf 2056415) (lf 2056415)) (node (lf 114852675792889672658419804) (lf 936823494652559368) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6509797393) (lf 139648916504628) (lf 8781496949281563050026) (lf 6509797393)) (node (lf 8486430125394151096454) (lf 1144027563506122776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852597349) (lf 1080966172666970164) (lf 7852597349) (lf 7852597349)) (node (lf 17248952545) (lf 846754799297871884) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 8707601871202370748430) (lf 4630585349)) (node (lf 61027123585067) (lf 711647908646338576) (lf 8707800055974254477374) (lf 61027123585067)) (node (lf 62127843434569) (lf 1144024264971190300) (lf 62127843434569) (lf 62127843434569)) (node (lf 110621361578709332567834670) (lf 8265096220299510841420) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 87420906365067) (lf 878297594512916496) (lf 9445795896623801139220) (lf 87420906365067)) (node (lf 64325524299813) (lf 9371846788543219826704) (lf 64325524299813) (lf 64325524299813)) (node (lf 974931) (lf 7822338308443889827870) (lf 974931) (lf 974931)) (node (lf 9224480056519836713138) (lf 846766895469658148) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14228299908) (lf 107212987334686) (lf 7010528451209908797478) (lf 14228299908)) (node (lf 17114325179) (lf 1008901980485435416) (lf 17114325179) (lf 17114325179)) (node (lf 8389369933) (lf 837765192095285294) (lf 8389369933) (lf 8389369933)) (node (lf 139104127525053) (lf 6493992579054663139336) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 125355399856260) (lf 918841538850160698) (lf 8707664940288851722288) (lf 125355399856260)) (node (lf 128107668906181) (lf 900806791724777500) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 1080980466318344244) (lf 15369543845) (lf 15369543845)) (node (lf 3375385) (lf 855774093314916364) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 6272631656766815633428) (lf 9597689991)) (node (lf 131404458762415) (lf 927820693310341136) (lf 131404458762415) (lf 131404458762415)) (node (lf 123709085573325) (lf 1080987063388209180) (lf 123709085573325) (lf 123709085573325)) (node (lf 8855513644349823500462) (lf 9371954909019137376334) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7600842271574581174406) (lf 107214061027352) (lf 6936741473815424745508) (lf 7600842271574581174406)) (node (lf 94902964506261946789871642) (lf 9371954874934276915216) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2023623) (lf 9372026940224896368670) (lf 2023623) (lf 2023623)) (node (lf 2089207) (lf 950362886877184042) (lf 2089207) (lf 2089207))) (node (node (lf 12550660251) (lf 10939187240) (lf 7231970444888118886438) (lf 12550660251)) (node (lf 17248526513) (lf 112155286749208) (lf 17248526513) (lf 17248526513)) (node (lf 2089183) (lf 7527172397661583638574) (lf 2089183) (lf 2089183)) (node (lf 141304358887615) (lf 6494019600652427411464) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 57727649128485) (lf 954875284275494988) (lf 8707746005082144538672) (lf 57727649128485)) (node (lf 15772278987) (lf 123151745089564) (lf 15772278987) (lf 15772278987)) (node (lf 13282160193960349040680) (lf 1008918473160097846) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227943) (lf 855777391849848844) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79791760605864921497911300) (lf 3260783) (lf 7010528441314304147476) (lf 79791760605864921497911300)) (node (lf 8781505959233624260750) (lf 79168461504528) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085524113) (lf 783713200205316126) (lf 123709085524113) (lf 123709085524113)) (node (lf 70926084186193) (lf 1004399483054063624) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 5435957261) (lf 138551552344088) (lf 9002803831672416895012) (lf 5435957261)) (node (lf 9224227824150620029098) (lf 138546786828312) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777865) (lf 102258474139688) (lf 1777865) (lf 1777865)) (node (lf 8523849851) (lf 1062972120223285308) (lf 8523849851) (lf 8523849851))) (node (node (lf 87421577519247) (lf 1008901984982138926) (lf 6936768498711723900970) (lf 87421577519247)) (node (lf 125908377215173) (lf 927851479636181016) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 9371873826633658515502) (lf 1990885) (lf 1990885)) (node (lf 17249067261) (lf 8707709954294892953608) (lf 17249067261) (lf 17249067261))) (node (node (lf 7315267627) (lf 1135039060579942512) (lf 8560145031993947045938) (lf 7315267627)) (node (lf 130305886871749) (lf 102258474123292) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 9371846811632964010042) (lf 15906726059) (lf 15906726059)) (node (lf 3408183) (lf 1098975073886666764) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204359) (lf 3424585) (lf 1062963868517138444) (lf 1204359)) (node (lf 1433647) (lf 783705503086903312) (lf 8781587031169715273788) (lf 1433647)) (node (lf 131405532684431) (lf 927843783054671900) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135039063399416036) (lf 8855392028460266979400) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5167620109) (lf 3383707) (lf 7231979442191768993812) (lf 5167620109)) (node (lf 102266595197074) (lf 7527109330774125920272) (lf 102266595197074) (lf 102266595197074)) (node (lf 102762974726248130400632852) (lf 1144001175226859550) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057660081) (lf 1004392886789505044) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013756563) (lf 116553870237724) (lf 9445669804630327558180) (lf 12013756563)) (node (lf 34638576148511) (lf 116553870016536) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056395) (lf 1080987063388209192) (lf 2056395) (lf 2056395)) (node (lf 114852565098911132447113276) (lf 1098953083653816328) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 352291) (lf 112163272884278) (lf 8707718980185845383210) (lf 352291)) (node (lf 44535120437257) (lf 1144030862041055256) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 1080973869248479284) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 792714901499052044) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3490133) (lf 6936741461720796839950) (lf 4630683653)) (node (lf 61026049777679) (lf 6862900443329807499280) (lf 8781713133058793504830) (lf 61026049777679)) (node (lf 62127843434513) (lf 1080976068271767580) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192058063) (lf 8855446073854818779212) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 96216999387271) (lf 1008895936393117712) (lf 6494001601647080685604) (lf 96216999387271)) (node (lf 11363716799950764785684) (lf 8855355968876922372112) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 103367511432038938879508502) (lf 9371864810638310735902) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 64328208916533) (lf 1004407181514620964) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 3691241495) (lf 900827138461597726) (lf 6936768496512700645414) (lf 3691241495)) (node (lf 105015911243935) (lf 3624304664) (lf 105015911243935) (lf 105015911243935)) (node (lf 15101305037) (lf 954858784151748654) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513899808129212) (lf 8707601867903835865096) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 95668720124038) (lf 1080971125435793466) (lf 7010609521500759752752) (lf 95668720124038)) (node (lf 128107668906121) (lf 1008893184392282140) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927719) (lf 1144037459110920244) (lf 7449927719) (lf 7449927719)) (node (lf 3522841) (lf 1071946878649925644) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10134610055) (lf 3473761) (lf 7010501419716539875348) (lf 10134610055)) (node (lf 131403384971431) (lf 1134986279256391696) (lf 131403384971431) (lf 131403384971431)) (node (lf 132505178595529) (lf 1144046255204073500) (lf 132505178595529) (lf 132505178595529)) (node (lf 1974385) (lf 8855446078252865290324) (lf 1974385) (lf 1974385))) (node (node (lf 1140973581) (lf 13086670872) (lf 8707628904894762926116) (lf 1140973581)) (node (lf 94905178115550791936065562) (lf 86863432089624) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1777753) (lf 900815587817930792) (lf 1777753) (lf 1777753)) (node (lf 16577896681) (lf 1062965521945559082) (lf 16577896681) (lf 16577896681))) (node (node (lf 1946378253) (lf 113262784528424) (lf 8781496947082539794470) (lf 1946378253)) (node (lf 1614019) (lf 131948911968280) (lf 1614019) (lf 1614019)) (node (lf 8657838161) (lf 9298059828740921819182) (lf 8657838161) (lf 8657838161)) (node (lf 9445881521099733975230) (lf 8707628889501600137224) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3959808043) (lf 954876383787122766) (lf 8781713125362212110384) (lf 3959808043)) (node (lf 59928820162629) (lf 95661001654300) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145191) (lf 1080977167783411766) (lf 16175145191) (lf 16175145191)) (node (lf 3440941) (lf 1062942977795899404) (lf 3440941) (lf 3440941)))) (node (node (node (lf 900799099506311300) (lf 3441009) (lf 6567833605142233874452) (lf 900799099506311300)) (node (lf 7583703087) (lf 927820693310439440) (lf 7583703087) (lf 7583703087)) (node (lf 8265082710607389065360) (lf 9297942726354516951070) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 70926083956785) (lf 122605478772748) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 44533509398537) (lf 107212987154460) (lf 7231925407792333471780) (lf 44533509398537)) (node (lf 9224227823600260169882) (lf 86864908501016) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 680011) (lf 1080966172666970152) (lf 680011) (lf 680011)) (node (lf 16980599027) (lf 1153044112770859068) (lf 16980599027) (lf 16980599027))) (node (node (lf 999903581552459926) (lf 1135014320159031342) (lf 8707655929791062081578) (lf 999903581552459926)) (node (lf 8412670172896167502018) (lf 1135017065582231576) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 9371900848231422787630) (lf 1990887) (lf 1990887)) (node (lf 141304358904033) (lf 7231979435594699227144) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 4093992973) (lf 711647907975200784) (lf 9445669812326908952626) (lf 4093992973)) (node (lf 130306960629957) (lf 116553870114844) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846250155) (lf 9298077849736501100602) (lf 16846250155) (lf 16846250155)) (node (lf 3359035) (lf 1062947375842476044) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335435) (lf 3440973) (lf 1099008059235991564) (lf 1335435)) (node (lf 61026184060971) (lf 900799095143366672) (lf 9003056046445689634876) (lf 61026184060971)) (node (lf 8781650092566125265038) (lf 1135009369000722460) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135039063399366860) (lf 9298167929425630068808) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 43432789811215) (lf 3506559) (lf 9002866873271107174420) (lf 43432789811215)) (node (lf 1089973376418857106) (lf 8855274904083629555728) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9003002018649834406084) (lf 8264979101420431556638) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445818464107209818288) (lf 1153037513016737812) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 46732801155093) (lf 131948911812636) (lf 9445777891021384646692) (lf 46732801155093)) (node (lf 69823216705567) (lf 139646432772120) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810525) (lf 1144046255204073512) (lf 1810525) (lf 1810525)) (node (lf 139105067245757) (lf 8707502788712033533960) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1466531) (lf 123156241842230) (lf 8707908131370195288106) (lf 1466531)) (node (lf 99135164195684672269221896) (lf 1135039055815114776) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 1080976068271767604) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 1062930883167813644) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3424599) (lf 8560136005003482988558) (lf 11074183301)) (node (lf 97318524510375) (lf 8264852992934283558928) (lf 9445795923012080205892) (lf 97318524510375)) (node (lf 62128917192781) (lf 1008919572671741980) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507191861423) (lf 9372026965513663807564) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 113811198713999) (lf 1144021517400522768) (lf 7674593222366639472676) (lf 113811198713999)) (node (lf 11437512784544503578662) (lf 8855364976076177129488) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2023641) (lf 8265096195010743402526) (lf 2023641) (lf 2023641)) (node (lf 139104664576213) (lf 1098994318561935396) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1677893641) (lf 1008913529518686238) (lf 8707655927592038826022) (lf 1677893641)) (node (lf 1564861) (lf 113254932578328) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 7379535394676855488558) (lf 16980353229) (lf 16980353229)) (node (lf 70927023726655) (lf 6272640657369000624136) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 1035923583015338118) (lf 918844288233209928) (lf 8707709976285125509168) (lf 1035923583015338118)) (node (lf 8560262138234951729288) (lf 95660598951964) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 1008908577555300406) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 792724797103849484) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3309923) (lf 9445471637450629873684) (lf 13356032135)) (node (lf 105015105872015) (lf 6862972500923845558288) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178595473) (lf 86865042800670) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856913489) (lf 9372026969911710318676) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 26939175854089) (lf 112163272884248) (lf 6567833613938326896676) (lf 26939175854089)) (node (lf 103916399648923) (lf 3624108056) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510288969) (lf 1080959575597105192) (lf 6510288969) (lf 6510288969)) (node (lf 16443580633) (lf 1004406082808283184) (lf 16443580633) (lf 16443580633))) (node (node (lf 4093878293) (lf 138551552344104) (lf 9002866883166711824422) (lf 4093878293)) (node (lf 46734412161093) (lf 918836583665713176) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764496) (lf 8265060175009817395246) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 2105473) (lf 8560081958509419560968) (lf 2105473) (lf 2105473))) (node (node (lf 837765199679471754) (lf 1008922877850550356) (lf 9445831940813982957616) (lf 837765199679471754)) (node (lf 100344827939109294114947140) (lf 918829986595848220) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638241481) (lf 1144030862041055286) (lf 15638241481) (lf 15638241481)) (node (lf 3178801) (lf 801737494051029004) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1138699) (lf 3252619) (lf 9002803822876323872788) (lf 1138699)) (node (lf 3288670225) (lf 1134986279256490000) (lf 3288670225) (lf 3288670225)) (node (lf 8855446076609772716176) (lf 918821190502875166) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 111225898279994892218925104) (lf 122606955347980) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 114910844559503) (lf 107214061027356) (lf 7010609514903689986084) (lf 114910844559503)) (node (lf 68723570860085) (lf 918821190502694936) (lf 68723570860085) (lf 68723570860085)) (node (lf 1007643) (lf 954873077803057192) (lf 1007643) (lf 1007643)) (node (lf 17114816747) (lf 666607512983797768) (lf 17114816747) (lf 17114816747))) (node (node (lf 2080612377) (lf 107214866432052) (lf 7010564482205951082538) (lf 2080612377)) (node (lf 8412670172895966150788) (lf 1008918473160097816) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 9298239972726016966702) (lf 1925315) (lf 1925315)) (node (lf 17249050849) (lf 8707800026287440527368) (lf 17249050849) (lf 17249050849))) (node (node (lf 3288637453) (lf 79168461275152) (lf 8560145037491505184828) (lf 3288637453)) (node (lf 1062970472298815690) (lf 139646432870428) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 8389533805) (lf 9298113878533520130106) (lf 8389533805) (lf 8389533805)) (node (lf 3506491) (lf 936852081955274764) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 1153024867290284044) (lf 77978150488493595035746308)) (node (lf 4093943821) (lf 954842291477086224) (lf 7674728343549600366652) (lf 4093943821)) (node (lf 100949364644900102929465414) (lf 116553870131228) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873101) (lf 9298239979323086733370) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624270987) (lf 3391869) (lf 9445534687845413175316) (lf 13624270987)) (node (lf 11879702673) (lf 927820693310455824) (lf 11879702673) (lf 11879702673)) (node (lf 1728707) (lf 1144001175226843166) (lf 1728707) (lf 1728707)) (node (lf 132507192074449) (lf 116011227922444) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114361021636750) (lf 102265520603164) (lf 9002857874867945439268) (lf 114361021636750)) (node (lf 8389107765) (lf 1134993975837704216) (lf 8389107765) (lf 8389107765)) (node (lf 2056413) (lf 1080976068271767592) (lf 2056413) (lf 2056413)) (node (lf 70926889607285) (lf 846751500762972168) (lf 70926889607285) (lf 70926889607285))) (node (node (lf 6509813777) (lf 131952334995508) (lf 7674692304856976687146) (lf 6509813777)) (node (lf 15503843527) (lf 1008919572671741976) (lf 15503843527) (lf 15503843527)) (node (lf 8929278100447367282850) (lf 900822184887795764) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952545) (lf 9445795890026731372552) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1089541) (lf 3408207) (lf 6125057700878335901710) (lf 1089541)) (node (lf 34637770743847) (lf 1080943082922541072) (lf 9445804925813288452156) (lf 34637770743847)) (node (lf 62127843434573) (lf 1008916274136809500) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574767) (lf 8265069198701746569292) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 81604190059559036492267526) (lf 107212047613968) (lf 9445669795834234535956) (lf 81604190059559036492267526)) (node (lf 64324987412517) (lf 8265042144118633463824) (lf 64324987412517) (lf 64324987412517)) (node (lf 729159) (lf 8855337962174994251806) (lf 729159) (lf 729159)) (node (lf 16443662515) (lf 1004399484933111844) (lf 16443662515) (lf 16443662515))) (node (node (lf 14228299922) (lf 783715955963707422) (lf 6494019617145101828134) (lf 14228299922)) (node (lf 11732696719070564040734) (lf 918829986595848216) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6241820749) (lf 918829986595897390) (lf 6241820749) (lf 6241820749)) (node (lf 139104664527069) (lf 8707529810309797806088) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 11074289796) (lf 139648916504630) (lf 6936777509209513541680) (lf 11074289796)) (node (lf 128106595147913) (lf 86864908501020) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676901) (lf 1135020364117164084) (lf 15906676901) (lf 15906676901)) (node (lf 3162383) (lf 792723697592205324) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1006706695) (lf 3440987) (lf 8707800029585975410702) (lf 1006706695)) (node (lf 97318524477583) (lf 79168327188496) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843385361) (lf 1080980466318344220) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203773255855) (lf 9371900865823608832078) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 6420178585566483398790) (lf 10939072536) (lf 9445480653445977653284) (lf 6420178585566483398790)) (node (lf 34638710399019) (lf 9371900831738748370960) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827015) (lf 9298167906335885885470) (lf 1827015) (lf 1827015)) (node (lf 1135041812513980628) (lf 1044957720237375526) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3959676955) (lf 95668450738216) (lf 8781451911086266007590) (lf 3959676955)) (node (lf 17248542897) (lf 139646432870424) (lf 17248542897) (lf 17248542897)) (node (lf 778271) (lf 8855274920576303972398) (lf 778271) (lf 778271)) (node (lf 115457101795695841518534718) (lf 8560036922513145774088) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 57727649128487) (lf 1144024269602144328) (lf 8781505959779352690736) (lf 57727649128487)) (node (lf 13893214411) (lf 112155286634524) (lf 13893214411) (lf 13893214411)) (node (lf 1908841) (lf 1135017065582231606) (lf 1908841) (lf 1908841)) (node (lf 3195173) (lf 792726996127137804) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40134926082057) (lf 3342697) (lf 6494019607249497178132) (lf 40134926082057)) (node (lf 8781505959783715651750) (lf 8855220860888101011472) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085556881) (lf 1134993975837786142) (lf 123709085556881) (lf 123709085556881)) (node (lf 70926084186217) (lf 9372081028500401651824) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 26939175837705) (lf 123158389325848) (lf 8560081973902582349860) (lf 26939175837705)) (node (lf 138001528610987) (lf 116553869918232) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777877) (lf 131948911951912) (lf 1777877) (lf 1777877)) (node (lf 1908953) (lf 1153037515030003762) (lf 1908953) (lf 1908953))) (node (node (lf 2080563215) (lf 900827139535339566) (lf 9445795906519405789222) (lf 2080563215)) (node (lf 117111747322053) (lf 1135009369000722456) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 8265069182209072152622) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249067261) (lf 7231970428395444469768) (lf 17249067261) (lf 17249067261))) (node (node (lf 3288686629) (lf 1135030262339436640) (lf 9002857882564526833714) (lf 3288686629)) (node (lf 100344827939109294114897932) (lf 1135002771930857500) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 7822320309438543102010) (lf 16040960235) (lf 16040960235)) (node (lf 3506485) (lf 1044931877552914444) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 936856480001851404) (lf 1335429)) (node (lf 11068532865974057386020) (lf 1143993478645219344) (lf 9445615774628938547260) (lf 11068532865974057386020)) (node (lf 100949364644899552838074382) (lf 139646432886812) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091597) (lf 9371864833728054919240) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1946296333) (lf 3506557) (lf 8707709960891962720276) (lf 1946296333)) (node (lf 131953275027600) (lf 1134986279256506384) (lf 131953275027600) (lf 131953275027600)) (node (lf 64327135043605) (lf 1008893184392478750) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856689) (lf 140751649374220) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10403094675) (lf 113262784528412) (lf 9445588739837034741796) (lf 10403094675)) (node (lf 16912982202) (lf 3624206360) (lf 16912982202) (lf 16912982202)) (node (lf 1728715) (lf 1080977167783411752) (lf 1728715) (lf 1728715)) (node (lf 114852675792889672658419772) (lf 1044909887320064008) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6509764625) (lf 139651063988276) (lf 9002857878166480322602) (lf 6509764625)) (node (lf 1646665) (lf 1008922871206674456) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 1135009369000722484) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 1062927584632881164) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 9445471634152094990350) (lf 2483134469)) (node (lf 61026049810447) (lf 6420178585559972954128) (lf 8781587032269226901566) (lf 61026049810447)) (node (lf 44535523123217) (lf 927853678659469340) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203907735787) (lf 8855392030659290234956) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 96216999387275) (lf 89619861766160) (lf 9445804903823055896596) (lf 96216999387275)) (node (lf 64325524299797) (lf 7600977371862391160848) (lf 64325524299797) (lf 64325524299797)) (node (lf 974919) (lf 8265060166213724373022) (lf 974919) (lf 974919)) (node (lf 2007157) (lf 950362886474530852) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 89620801306654) (lf 8707628905994274553894) (lf 1237015)) (node (lf 12819226783) (lf 1080959575597105176) (lf 12819226783) (lf 12819226783)) (node (lf 6241755165) (lf 900815587817996334) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345131228) (lf 6936714436824497684488) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 125355399856260) (lf 954870335869190202) (lf 8781451916583824146480) (lf 125355399856260)) (node (lf 128106595131529) (lf 918821190502694940) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944167) (lf 1144030862041055284) (lf 7449944167) (lf 7449944167)) (node (lf 3408153) (lf 936838887815544844) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10134560903) (lf 3375457) (lf 6493992585651732906004) (lf 10134560903)) (node (lf 131403519221903) (lf 954842291477217296) (lf 131403519221903) (lf 131403519221903)) (node (lf 132505178595533) (lf 1135030259721961500) (lf 132505178595533) (lf 132505178595533)) (node (lf 9372026984762365821102) (lf 9298239990318203011150) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7600842271574514024582) (lf 10939170840) (lf 7010528450110397169700) (lf 7600842271574514024582)) (node (lf 94905178124558541550665770) (lf 9298239956233342550032) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1630359) (lf 9372080983420424912926) (lf 1630359) (lf 1630359)) (node (lf 2023655) (lf 950363986388828202) (lf 2023655) (lf 2023655))) (node (node (lf 12550627475) (lf 102265520603176) (lf 7674692302657953431590) (lf 12550627475)) (node (lf 2105521) (lf 113254932594712) (lf 2105521) (lf 2105521)) (node (lf 1826975) (lf 7822320302841473335342) (lf 1826975) (lf 1826975)) (node (lf 140204578889967) (lf 6936741458422261956616) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 57727112224777) (lf 1080976073842098252) (lf 8707800048277673082928) (lf 57727112224777)) (node (lf 13893197963) (lf 131948911853596) (lf 13893197963) (lf 13893197963)) (node (lf 108807456308923179341512744) (lf 1080976068271767606) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309863) (lf 882798990016725004) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110510650499205) (lf 3285391) (lf 8707628896098669903892) (lf 110510650499205)) (node (lf 1450033) (lf 837748699420852240) (lf 1450033) (lf 1450033)) (node (lf 132505178546321) (lf 6862972508620426952734) (lf 132505178546321) (lf 132505178546321)) (node (lf 70926084186161) (lf 1004406080123928584) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 44533509398541) (lf 139648916504600) (lf 9445525689442251440164) (lf 44533509398541)) (node (lf 9224227824150620029082) (lf 139646432673816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 761931) (lf 123151745204264) (lf 761931) (lf 761931)) (node (lf 8389615675) (lf 1098994320172548156) (lf 8389615675) (lf 8389615675))) (node (node (lf 105014032031887) (lf 1008913530592428078) (lf 7010555475006696325162) (lf 105014032031887)) (node (lf 125908377247941) (lf 954873077803057176) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 8265096203806836424750) (lf 1876163) (lf 1876163)) (node (lf 17249067249) (lf 8781496930589865377800) (lf 17249067249) (lf 17249067249))) (node (node (lf 4093992997) (lf 1144046259834699888) (lf 8707718984583891894322) (lf 4093992997)) (node (lf 121510062301381) (lf 109955995041820) (lf 121510062301381) (lf 121510062301381)) (node (lf 16846282987) (lf 7822338323837052616762) (lf 16846282987) (lf 16846282987)) (node (lf 3424567) (lf 1153018270220419084) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 1062977062656868364) (lf 1335431)) (node (lf 26941189349415) (lf 79168327090192) (lf 9445669817824467091516) (lf 26941189349415)) (node (lf 8781650092566125297862) (lf 954865381221548060) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080994218402152652) (lf 9298113886230101524552) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 81000833945388945089052676) (lf 3408255) (lf 8560145015501272629268) (lf 81000833945388945089052676)) (node (lf 133053390676130) (lf 7600896307069098344464) (lf 133053390676130) (lf 133053390676130)) (node (lf 102762974726246480931749908) (lf 7379535385880762466334) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132506789224625) (lf 950352989795991572) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1220629) (lf 116561319460892) (lf 8707908128071660404772) (lf 1220629)) (node (lf 69823216705591) (lf 123151745089560) (lf 69823216705591) (lf 69823216705591)) (node (lf 1663131) (lf 1135030259721961512) (lf 1663131) (lf 1663131)) (node (lf 114852675792886373586534460) (lf 1152996279987568648) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1351843) (lf 113262784528438) (lf 8781505956480817807402) (lf 1351843)) (node (lf 57729259970569) (lf 1080987063388209176) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 1135017065582231604) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 846758097832804364) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3539285) (lf 6936768483318561112078) (lf 10000343173)) (node (lf 61027123585039) (lf 7379409277394614468624) (lf 9445795919713545322558) (lf 61027123585039)) (node (lf 53331750395977) (lf 1135019264605519900) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058031) (lf 9298167931624653324364) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 113809185431687) (lf 1008913528579162128) (lf 6567788577942053109796) (lf 113809185431687)) (node (lf 11363716799950764670996) (lf 9298077826646756917264) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1777875) (lf 7822347315643144585246) (lf 1777875) (lf 1777875)) (node (lf 112434676543674628493180980) (lf 1044957720103157796) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10671546515) (lf 918841536971112478) (lf 7010555472807673069606) (lf 10671546515)) (node (lf 140200551866543) (lf 102258474123288) (lf 140200551866543) (lf 140200551866543)) (node (lf 16980386013) (lf 1008901980485500974) (lf 16980386013) (lf 16980386013)) (node (lf 9445872510601273245884) (lf 8781388844198808289288) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 126455515504802) (lf 1135009371618508858) (lf 7231970450385677025328) (lf 126455515504802)) (node (lf 8560262142083443769540) (lf 1080950779503951900) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 1135039055815114804) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 1098968476816801804) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 8560027921910960783380) (lf 11208351879)) (node (lf 105015105904783) (lf 1143993478645350416) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858284177) (lf 1144052852273938460) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856946281) (lf 9298167936022699835476) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 26939175854093) (lf 102265520603160) (lf 8781415881189735350308) (lf 26939175854093)) (node (lf 105016045559987) (lf 2684583960) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510288981) (lf 918829986595848232) (lf 6510288981) (lf 6510288981)) (node (lf 2023669) (lf 1098994318964588586) (lf 2023669) (lf 2023669))) (node (node (lf 15944730714125) (lf 123156241842216) (lf 9002857875967457067046) (lf 15944730714125)) (node (lf 1630403) (lf 138546787041304) (lf 1630403) (lf 1630403)) (node (lf 106390194929471084095537232) (lf 9371846805035894243374) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9445881521099197104318) (lf 6936768480020026228744) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7181131819) (lf 1008919579315667022) (lf 9003074054247129382960) (lf 7181131819)) (node (lf 44535388872717) (lf 95661135872028) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404873) (lf 1008922871206674486) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457325) (lf 1071950177184858124) (lf 3457325) (lf 3457325)))) (node (node (node (lf 109960357789828) (lf 3457393) (lf 6936768486617095995412) (lf 109960357789828)) (node (lf 26941189333009) (lf 954842291477315600) (lf 26941189333009) (lf 26941189333009)) (node (lf 8855378520966094717072) (lf 9371729702649489375262) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 111225344864161882050265136) (lf 116009482878988) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5436219409) (lf 10939072540) (lf 8707664933691781955620) (lf 5436219409)) (node (lf 1548349) (lf 86865042718744) (lf 1548349) (lf 1548349)) (node (lf 1007699) (lf 1135009369000722472) (lf 1007699) (lf 1007699)) (node (lf 16980599019) (lf 1062972120357503038) (lf 16980599019) (lf 16980599019))) (node (node (lf 999903581552459918) (lf 1144021519413788718) (lf 9002803834970951778346) (lf 999903581552459918)) (node (lf 7822338331541218279556) (lf 1144024264971190296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 8855446057362144362542) (lf 1892547) (lf 1892547)) (node (lf 17249067249) (lf 9445588724443871952904) (lf 17249067249) (lf 17249067249))) (node (node (lf 7315365931) (lf 79167521751056) (lf 9445777898717966041138) (lf 7315365931)) (node (lf 8707854109071898132676) (lf 123151745187868) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 7822347331036307374138) (lf 15772246187) (lf 15772246187)) (node (lf 3391803) (lf 1153019369732063244) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597579) (lf 3457357) (lf 1153051255569743884) (lf 1597579)) (node (lf 34637904994343) (lf 918813493921284112) (lf 9445777904215524180028) (lf 34637904994343)) (node (lf 8781650092016033906830) (lf 1144016568389681180) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 9371954905720602493000) (lf 1957999) (lf 1957999))) (node (node (lf 43433863553039) (lf 3539327) (lf 9445588731040941719572) (lf 43433863553039)) (node (lf 33538661834789) (lf 9297996761853464100880) (lf 33538661834789) (lf 33538661834789)) (node (lf 8117540287063797563540) (lf 8855274911780210950174) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445818464106941382832) (lf 1004393987374891044) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 46732801187861) (lf 131952334995484) (lf 8781713118765142343716) (lf 46732801187861)) (node (lf 34638307647519) (lf 95661001654296) (lf 34638307647519) (lf 34638307647519)) (node (lf 6510321749) (lf 1144052852273938472) (lf 6510321749) (lf 6510321749)) (node (lf 139105067180221) (lf 6051198663690790535176) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1351717) (lf 123158389325878) (lf 8781713122063677227050) (lf 1351717)) (node (lf 99135754527527676485877768) (lf 1144046255204073496) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 1135019264605519924) (lf 15638241477) (lf 15638241477)) (node (lf 3326217) (lf 1071938082556772364) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3473751) (lf 8707709957593427836942) (lf 13221666949)) (node (lf 105015240155307) (lf 8855148803294062952464) (lf 9445804936808404729936) (lf 105015240155307)) (node (lf 53331750395921) (lf 1080977167783411740) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773485263) (lf 9372081008709192351820) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 96217938911371) (lf 10938974232) (lf 8560036937906308562980) (lf 96217938911371)) (node (lf 11437512784544503578646) (lf 9298086833846011674640) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777815) (lf 8855392005370522796062) (lf 1777815) (lf 1777815)) (node (lf 16980549861) (lf 1099000915631702052) (lf 16980549861) (lf 16980549861))) (node (node (lf 10330573011789929414664) (lf 1080971123556745246) (lf 8781442903887011250214) (lf 10330573011789929414664)) (node (lf 12819341489) (lf 116553870114840) (lf 12819341489) (lf 12819341489)) (node (lf 1135030266232471756) (lf 7527109347266800336942) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 115457138711704186634747998) (lf 6494001586253917896712) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 26940786663461) (lf 927851487487967304) (lf 8781496952580097933360) (lf 26940786663461)) (node (lf 8560262142083443769480) (lf 3489988636) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 1135009369000722486) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 846767993437601804) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3178857) (lf 6567788569145960087572) (lf 1122313)) (node (lf 131404458746023) (lf 7379481334988652527632) (lf 131404458746023) (lf 131404458746023)) (node (lf 123709085556937) (lf 837756396002148382) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913457) (lf 9372081013107238862932) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 44531361898505) (lf 113262784528408) (lf 6936768495413189017636) (lf 44531361898505)) (node (lf 103916399583387) (lf 102258473926680) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510288921) (lf 1135002771930857512) (lf 6510288921) (lf 6510288921)) (node (lf 2007273) (lf 1044957720908464176) (lf 2007273) (lf 2007273))) (node (node (lf 4093878285) (lf 95668450787374) (lf 9445588740936546369574) (lf 4093878285)) (node (lf 55530505183301) (lf 927843783054671896) (lf 55530505183301) (lf 55530505183301)) (node (lf 1153045214564942040) (lf 8855355985369596788782) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 70927023841393) (lf 8707655911099364409352) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1053944579064422562) (lf 1135023667417153620) (lf 7010609522600271380530) (lf 1053944579064422562)) (node (lf 100344237589254090412032012) (lf 927837185984806940) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175145161) (lf 1080987063388209206) (lf 16175145161) (lf 16175145161)) (node (lf 3244337) (lf 846773490995822604) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1006739467) (lf 3449251) (lf 9445525680646158417940) (lf 1006739467)) (node (lf 7583703081) (lf 1143993478645448720) (lf 7583703081) (lf 7583703081)) (node (lf 696403) (lf 927828389891833886) (lf 696403) (lf 696403)) (node (lf 132507192107241) (lf 116010288283660) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 114910844559497) (lf 10939170844) (lf 7674692301558441803812) (lf 114910844559497)) (node (lf 4094124061) (lf 927828389891653656) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825608356753915930) (lf 1008916274136809512) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816699) (lf 738665108095467528) (lf 17114816699) (lf 17114816699))) (node (node (lf 2080612369) (lf 113262784528436) (lf 8707664936990316838954) (lf 2080612369)) (node (lf 1630279) (lf 1080976068271767576) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 9372026949020989390894) (lf 1925283) (lf 1925283)) (node (lf 2105597) (lf 8781587002582412951560) (lf 2105597) (lf 2105597))) (node (node (lf 7315267621) (lf 837748699420622864) (lf 8707718990081450033212) (lf 7315267621)) (node (lf 1062970472097464516) (lf 102258474139676) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584194637) (lf 9371900854828492554298) (lf 7584194637) (lf 7584194637)) (node (lf 3522875) (lf 1044938474622779404) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 1106053) (lf 3195205) (lf 1062953972912341004) (lf 1106053)) (node (lf 7315365925) (lf 1008885487810838544) (lf 8560172059089269456956) (lf 7315365925)) (node (lf 100948774286038799349235726) (lf 123151745204252) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127639757) (lf 8265060189303468556360) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11476885643) (lf 3416479) (lf 7010609506107596963860) (lf 11476885643)) (node (lf 16174686383) (lf 954842291477331984) (lf 16174686383) (lf 16174686383)) (node (lf 1990867) (lf 837756396002263070) (lf 1990867) (lf 1990867)) (node (lf 141303419363505) (lf 122608297689100) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 114361021636744) (lf 107214866432028) (lf 9445579732637779984420) (lf 114361021636744)) (node (lf 68723570810909) (lf 1144001175226662936) (lf 68723570810909) (lf 68723570810909)) (node (lf 1810587) (lf 1135019264605519912) (lf 1810587) (lf 1810587)) (node (lf 70926889558125) (lf 855758700151930888) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1946361873) (lf 131954482479156) (lf 8560136020396645777450) (lf 1946361873)) (node (lf 13893165191) (lf 1080977167783411736) (lf 13893165191) (lf 13893165191)) (node (lf 1876069) (lf 918836583665713204) (lf 1876069) (lf 1876069)) (node (lf 2105585) (lf 738668406630367244) (lf 2105585) (lf 2105585)))) (node (node (node (lf 872488965) (lf 3440975) (lf 6493992582353198022670) (lf 872488965)) (node (lf 25841409253391) (lf 1134986279256293392) (lf 9445831947411052724284) (lf 25841409253391)) (node (lf 44535523155985) (lf 1080973869248479260) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856700463) (lf 8855365009061525962828) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 81605370651179753903570950) (lf 878288798419763216) (lf 8707908119275567382548) (lf 81605370651179753903570950)) (node (lf 64324987412501) (lf 8855337954478412857360) (lf 64324987412501) (lf 64324987412501)) (node (lf 974937) (lf 9298059819944828796958) (lf 974937) (lf 974937)) (node (lf 16577880243) (lf 950357388916310052) (lf 16577880243) (lf 16577880243))) (node (node (lf 116558232961156) (lf 878297595452440606) (lf 6567806593440074252326) (lf 116558232961156)) (node (lf 12819325103) (lf 927837185984806936) (lf 12819325103) (lf 12819325103)) (node (lf 8389369941) (lf 954858784151732270) (lf 8389369941) (lf 8389369941)) (node (lf 139104664527037) (lf 9002677715489687502856) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15302172834) (lf 139651063988278) (lf 7010564485504485965872) (lf 15302172834)) (node (lf 128107132035269) (lf 86865042718748) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 1144027563506122804) (lf 16443547845) (lf 16443547845)) (node (lf 3293455) (lf 801730896981164044) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 8781587005880947834894) (lf 2617319431)) (node (lf 131403519221927) (lf 900799095143464976) (lf 131403519221927) (lf 131403519221927)) (node (lf 62128917192721) (lf 1135023662652096540) (lf 62128917192721) (lf 62128917192721)) (node (lf 9372026984762366017742) (lf 8855446074954330406990) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7600842263877932630150) (lf 13086556184) (lf 6494019616045590200356) (lf 7600842263877932630150)) (node (lf 33539064487979) (lf 8855446040869469945872) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023647) (lf 9371954882630858309662) (lf 2023647) (lf 2023647)) (node (lf 8523800631) (lf 950356289807319082) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579283) (lf 10939170856) (lf 9445534697741017825318) (lf 10671579283)) (node (lf 1548465) (lf 102258474139672) (lf 1548465) (lf 1548465)) (node (lf 1843423) (lf 9297996778346138517550) (lf 1843423) (lf 1843423)) (node (lf 141304358985967) (lf 8781397851398063046664) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 57727112241161) (lf 927853686511222860) (lf 9002866888664269963312) (lf 57727112241161)) (node (lf 15772262603) (lf 113254932480028) (lf 15772262603) (lf 15772262603)) (node (lf 62129453998121) (lf 1144024264971190326) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162407) (lf 801734195516096524) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79790579942186610048679940) (lf 3244397) (lf 6567806583544469602324) (lf 79790579942186610048679940)) (node (lf 8781505959783715651726) (lf 9297942718657935556624) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178579089) (lf 1144001175226744862) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129722695761) (lf 1004392885984198664) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44531361882121) (lf 131952334995480) (lf 8707655926492527198244) (lf 44531361882121)) (node (lf 138001260109995) (lf 123151744991256) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272265) (lf 138546787024936) (lf 15101272265) (lf 15101272265)) (node (lf 1153056760913527000) (lf 950367286131720252) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 4228112399) (lf 918841538044854318) (lf 9445804913718660546598) (lf 4228112399)) (node (lf 125907840344261) (lf 1144016568389681176) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 8855364992568851546158) (lf 1892581) (lf 1892581)) (node (lf 141304359002353) (lf 7674692286165279014920) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 4094042155) (lf 1135030264486920288) (lf 9445579740334361378866) (lf 4094042155)) (node (lf 114912724082885) (lf 1144009971319816220) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846266603) (lf 8855337977568157040698) (lf 16846266603) (lf 16846266603)) (node (lf 3522869) (lf 1062946276330831884) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597573) (lf 3375433) (lf 1062957271447273484) (lf 1597573)) (node (lf 11068532865974057385996) (lf 711647907975233552) (lf 8560226102284798001212) (lf 11068532865974057385996)) (node (lf 131405666967695) (lf 900822184887795740) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127590605) (lf 8855365006862502707272) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 42333143965709) (lf 3539325) (lf 9002857866071852417044) (lf 42333143965709)) (node (lf 1466419) (lf 1143993478645465104) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 1080950779504148510) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419347153) (lf 140752454680588) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12013707411) (lf 116553869975580) (lf 9445615761434799013924) (lf 12013707411)) (node (lf 1564735) (lf 102258474024984) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 1008922871206674472) (lf 2056403) (lf 2056403)) (node (lf 114852675792889672658288700) (lf 1062924286097981448) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 303139) (lf 102265520603190) (lf 9445579735936314867754) (lf 303139)) (node (lf 40136939708425) (lf 1080980466318344216) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 1144016568389681204) (lf 7047258149) (lf 7047258149)) (node (lf 3252619) (lf 738671705165299724) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 6272640660667535507470) (lf 4630618117)) (node (lf 34637770711055) (lf 711647909451644944) (lf 9003056047545201262654) (lf 34637770711055)) (node (lf 62128917192783) (lf 954875276826345500) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090799) (lf 9298113888429124780108) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 113809185431691) (lf 900827137522073616) (lf 9445831925420820168724) (lf 113809185431691)) (node (lf 64324987297813) (lf 7822338300747308433424) (lf 64324987297813) (lf 64324987297813)) (node (lf 581655) (lf 8855355976573503766558) (lf 581655) (lf 581655)) (node (lf 64329148440629) (lf 846766896274964516) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 2080579607) (lf 107212987351070) (lf 9445498668943998795814) (lf 2080579607)) (node (lf 17114325167) (lf 1135002771930857496) (lf 17114325167) (lf 17114325167)) (node (lf 8389369885) (lf 918829986595913774) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345131196) (lf 7010501413119470108680) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 30239724216359) (lf 1008908582051905594) (lf 9002812845468741419056) (lf 30239724216359)) (node (lf 119311039013001) (lf 927828389891653660) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047274535) (lf 1080987063388209204) (lf 7047274535) (lf 7047274535)) (node (lf 3473689) (lf 1044925280483049484) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 6567779561946705330196) (lf 11208302727)) (node (lf 105015105904807) (lf 1008885487810969616) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858316945) (lf 1144037459110920220) (lf 114912858316945) (lf 114912858316945)) (node (lf 9372026984762097385646) (lf 9372026966613175435342) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1187857) (lf 13086654488) (lf 7674611236765148987428) (lf 1187857)) (node (lf 94905178124558541550665754) (lf 9372026932528314974224) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023575) (lf 95661135872040) (lf 2023575) (lf 2023575)) (node (lf 17114783987) (lf 950367284923760682) (lf 17114783987) (lf 17114783987))) (node (node (lf 12550627467) (lf 107214866432040) (lf 8560136018197622521894) (lf 12550627467)) (node (lf 140750240579760) (lf 116553870131224) (lf 140750240579760) (lf 140750240579760)) (node (lf 1843297) (lf 8265042160611307880494) (lf 1843297) (lf 1843297)) (node (lf 140204578824383) (lf 7010528434717234380808) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 57727649128457) (lf 1135019269370642508) (lf 8707908134668730171440) (lf 57727649128457)) (node (lf 8634004080183119200394) (lf 138546786926620) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282160193960348811304) (lf 1135019264605519926) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3326247) (lf 936842186350477324) (lf 3326247) (lf 3326247)))) (node (node (node (lf 79174032212100) (lf 3375473) (lf 9002776801278559600660) (lf 79174032212100)) (node (lf 3288719401) (lf 900799095143563280) (lf 3288719401) (lf 3288719401)) (node (lf 132506252353681) (lf 8264925058224903012382) (lf 132506252353681) (lf 132506252353681)) (node (lf 70926084153425) (lf 1044957718224109576) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 3288473609) (lf 139651063988248) (lf 6936777502612443775012) (lf 3288473609)) (node (lf 9224227824150619963546) (lf 86864103194648) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1007709) (lf 139646432886824) (lf 1007709) (lf 1007709)) (node (lf 8523833403) (lf 1099000917242314812) (lf 8523833403) (lf 8523833403))) (node (node (lf 105014031999119) (lf 1080971124630487086) (lf 7231916403891613597738) (lf 105014031999119)) (node (lf 117111747289221) (lf 1008916274136809496) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 8855392014166615818286) (lf 1876131) (lf 1876131)) (node (lf 17249067233) (lf 9002857859474782650376) (lf 17249067233) (lf 17249067233))) (node (node (lf 2885984269) (lf 1144052856904466556) (lf 9445588747533616136242) (lf 2885984269)) (node (lf 130306155323589) (lf 112155286732828) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 8265060181606887161914) (lf 16040943819) (lf 16040943819)) (node (lf 3506487) (lf 846774590507466764) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597575) (lf 3375437) (lf 1153049056546455564) (lf 1597575)) (node (lf 34637904994347) (lf 79168461307920) (lf 8707908141265799938108) (lf 34637904994347)) (node (lf 8191291231262545068174) (lf 1008908577555300380) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135039063399416012) (lf 9371900862525073948744) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1171471) (lf 3441023) (lf 8707718968091217477652) (lf 1171471)) (node (lf 133052920774802) (lf 7822257235954015617040) (lf 133052920774802) (lf 133052920774802)) (node (lf 134705007206549) (lf 7527109338470707314718) (lf 134705007206549) (lf 134705007206549)) (node (lf 9445818464107210014928) (lf 950362885400789012) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 29139004497941) (lf 123156241842204) (lf 8781695104366632828964) (lf 29139004497941)) (node (lf 34638576082975) (lf 131948911853592) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056347) (lf 1144037459110920232) (lf 2056347) (lf 2056347)) (node (lf 141304224768237) (lf 6493893499862860808200) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1368227) (lf 116559171977270) (lf 9445588743135569625130) (lf 1368227)) (node (lf 57729796874249) (lf 1135030259721961496) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 1144024264971190324) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 855765297221763084) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 6936777490517815869454) (lf 11074084997)) (node (lf 91277957943850287122169894) (lf 7526983229984559317008) (lf 9445804926912800079934) (lf 91277957943850287122169894)) (node (lf 62127843418185) (lf 1144026463994478620) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735759) (lf 9371954907919625748556) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 96217938927759) (lf 1080971122617221136) (lf 6936723459416915230756) (lf 96217938927759)) (node (lf 34638307680295) (lf 9371864802941729341456) (lf 34638307680295) (lf 34638307680295)) (node (lf 1827033) (lf 9298086841542593069086) (lf 1827033) (lf 1827033)) (node (lf 16980549875) (lf 1062965521542905892) (lf 16980549875) (lf 16980549875))) (node (node (lf 10671546503) (lf 954870333990141982) (lf 7674638259462424887334) (lf 10671546503)) (node (lf 140200551866527) (lf 109955995041816) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832804045) (lf 1135002771930923054) (lf 14832804045) (lf 14832804045)) (node (lf 2089087) (lf 9002749773083725561864) (lf 2089087) (lf 2089087))) (node (node (lf 1035923583015338118) (lf 1135014320964337722) (lf 7674692308155511570480) (lf 1035923583015338118)) (node (lf 7969930299079227113608) (lf 1134993975837704220) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 1144046255204073524) (lf 16577798375) (lf 16577798375)) (node (lf 3440925) (lf 1153011673150554124) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 8707601874500905631764) (lf 13355835527)) (node (lf 131404458746027) (lf 783705503489703952) (lf 131404458746027) (lf 131404458746027)) (node (lf 132506252353743) (lf 783713199668396062) (lf 132506252353743) (lf 132506252353743)) (node (lf 70926084202605) (lf 9371954912317672259668) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 44531361898509) (lf 107214866432024) (lf 9002776810074652622884) (lf 44531361898509)) (node (lf 105016045559979) (lf 95660598853656) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973385289) (lf 927837185984806952) (lf 5973385289) (lf 5973385289)) (node (lf 2023657) (lf 1153037514493132842) (lf 2023657) (lf 2023657))) (node (node (lf 33537051025421) (lf 123158389325864) (lf 9445579733737291612198) (lf 33537051025421)) (node (lf 1663171) (lf 139646432886808) (lf 1663171) (lf 1663171)) (node (lf 123709890961617) (lf 7600977388355065577518) (lf 123709890961617) (lf 123709890961617)) (node (lf 9445881518900173848766) (lf 7010555456314998652936) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 129205167055019) (lf 1135020368882270286) (lf 9445795912016963928112) (lf 129205167055019)) (node (lf 59928820162573) (lf 837765192095219740) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257865) (lf 1080980466318344246) (lf 15638257865) (lf 15638257865)) (node (lf 3506477) (lf 1098971775351734284) (lf 3506477) (lf 3506477)))) (node (node (node (lf 109960827576454) (lf 3482023) (lf 7010555462912068419604) (lf 109960827576454)) (node (lf 62125695688745) (lf 1008885487811067920) (lf 62125695688745) (lf 62125695688745)) (node (lf 8855446076609906966672) (lf 86865042898974) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 111225898279995991998988336) (lf 122606552645644) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 97316511015049) (lf 13086556188) (lf 9002812838871671652388) (lf 97316511015049)) (node (lf 4094124085) (lf 837756396002066456) (lf 4094124085) (lf 4094124085)) (node (lf 1007691) (lf 1144016568389681192) (lf 1007691) (lf 1007691)) (node (lf 16980598971) (lf 1153051255569743955) (lf 16980598971) (lf 16980598971))) (node (node (lf 999903581552427150) (lf 10939187252) (lf 9445525692740786323498) (lf 999903581552427150)) (node (lf 8412634141899923931268) (lf 927853678659469336) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 9298167915131978907694) (lf 1892515) (lf 1892515)) (node (lf 17249067233) (lf 7674728314962298044424) (lf 17249067233) (lf 17249067233))) (node (node (lf 7315218445) (lf 783705503086870544) (lf 9445795913116475555890) (lf 7315218445)) (node (lf 990906280989769924) (lf 131948911951900) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1941613) (lf 8265096210403906191418) (lf 1941613) (lf 1941613)) (node (lf 3440955) (lf 855787287454646284) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335443) (lf 3490125) (lf 1153052355081388044) (lf 1335443)) (node (lf 26941189316623) (lf 927820693310242832) (lf 8781713131959281877052) (lf 26941189316623)) (node (lf 1712209) (lf 918844280247222300) (lf 1712209) (lf 1712209)) (node (lf 62129856929871) (lf 9298239987019668127816) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 43432789794827) (lf 89619861536784) (lf 8707745989688981749780) (lf 43432789794827)) (node (lf 33538661834773) (lf 7527172381168909221904) (lf 33538661834773) (lf 33538661834773)) (node (lf 9003002018649834406036) (lf 9297996769550045495326) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445818463007429755056) (lf 950352990869733412) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 83418980840616371454885892) (lf 131954482479132) (lf 9003074047650059616292) (lf 83418980840616371454885892)) (node (lf 69823216672815) (lf 95661135872024) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321741) (lf 95661135921198) (lf 6510321741) (lf 6510321741)) (node (lf 141304224719085) (lf 6493920521460625080328) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3557105701) (lf 131954482479158) (lf 9003074050948594499626) (lf 3557105701)) (node (lf 99135754527527676485861384) (lf 1144052852273938456) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241445) (lf 1144026463994478644) (lf 15638241445) (lf 15638241445)) (node (lf 3178765) (lf 1153002877057400844) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 8781496933888400261134) (lf 13221798021)) (node (lf 97318524510351) (lf 9297870661063897497616) (lf 9445795942803289505896) (lf 97318524510351)) (node (lf 62127843418129) (lf 1135020364117164060) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203773485231) (lf 8265096221399022469198) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 113811198697611) (lf 13086457880) (lf 8707610890496253411364) (lf 113811198697611)) (node (lf 11437512784544503480342) (lf 9371873810140984098832) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1728711) (lf 9298113863140357341214) (lf 1728711) (lf 1728711)) (node (lf 16980549845) (lf 1153037514090479652) (lf 16980549845) (lf 16980549845))) (node (node (lf 1269787) (lf 1134996726899245086) (lf 9445525690541763067942) (lf 1269787)) (node (lf 17248542909) (lf 123151745187864) (lf 17248542909) (lf 17248542909)) (node (lf 794719) (lf 7600896323561772761134) (lf 794719) (lf 794719)) (node (lf 115457138711704186634616894) (lf 6936723444023752441864) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 22542605918217) (lf 954873085252239432) (lf 9002857881465015205936) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 3624206364) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 1144016568389681206) (lf 16040911015) (lf 16040911015)) (node (lf 3473695) (lf 1044926379994693644) (lf 3473695) (lf 3473695)))) (node (node (node (lf 22541666230281) (lf 3211625) (lf 6936723450620822208532) (lf 22541666230281)) (node (lf 131403384938639) (lf 7527055287578597376016) (lf 131403384938639) (lf 131403384938639)) (node (lf 132505178579145) (lf 900806791724859422) (lf 132505178579145) (lf 132505178579145)) (node (lf 70926084202577) (lf 9298240000213807661152) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 3288473615) (lf 116559171977240) (lf 7010555471708161441828) (lf 3288473615)) (node (lf 138001394393259) (lf 109955994845208) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973286937) (lf 1144009971319816232) (lf 5973286937) (lf 5973286937)) (node (lf 2007257) (lf 1062965522348212272) (lf 2007257) (lf 2007257))) (node (node (lf 33537050976269) (lf 95668450803758) (lf 9445669805729839185958) (lf 33537050976269)) (node (lf 97926681079912863791333380) (lf 954865381221548056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942032) (lf 9298077843139431333934) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023841377) (lf 9002803816279254106120) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1053937981793255562) (lf 1144030866671910996) (lf 8560136024794692288562) (lf 1053937981793255562)) (node (lf 100344827885064449117683724) (lf 954858784151683100) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1080992019110461640) (lf 1135030259721961526) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375413) (lf 855780690384781324) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2885787659) (lf 3187075) (lf 6936777493816350752788) (lf 2885787659)) (node (lf 7583703057) (lf 837748699420868624) (lf 7583703057) (lf 7583703057)) (node (lf 942163) (lf 1008893184392462366) (lf 942163) (lf 942163)) (node (lf 141303419363565) (lf 122607358050316) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 96766755192968) (lf 13086654492) (lf 8560136017098110894116) (lf 96766755192968)) (node (lf 8389107771) (lf 954849988058529816) (lf 8389107771) (lf 8389107771)) (node (lf 1827037) (lf 1135017065582231592) (lf 1827037) (lf 1827037)) (node (lf 16846315707) (lf 747672307484426248) (lf 16846315707) (lf 16846315707))) (node (node (lf 6509813789) (lf 116561319460916) (lf 9002812842170206535722) (lf 6509813789)) (node (lf 5302198343) (lf 1135019264605519896) (lf 5302198343) (lf 5302198343)) (node (lf 1990851) (lf 9372080992216517935150) (lf 1990851) (lf 1990851)) (node (lf 141304224686305) (lf 9002947931467330224136) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 4094042125) (lf 900799095143333904) (lf 8781505966376422457404) (lf 4094042125)) (node (lf 1062970472298815684) (lf 109955995058204) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 8389501005) (lf 8855446063959214129210) (lf 8389501005) (lf 8389501005)) (node (lf 3277119) (lf 1062952873400696844) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 1138821) (lf 3227973) (lf 1071961172301299724) (lf 1138821)) (node (lf 7315169293) (lf 1080943082922508304) (lf 8707746011679214305340) (lf 7315169293)) (node (lf 100949364644900102929465358) (lf 131948911968284) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091621) (lf 8855355999663247949896) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624500363) (lf 3441021) (lf 7231970434992514236436) (lf 13624500363)) (node (lf 132503030849681) (lf 1008885487811084304) (lf 132503030849681) (lf 132503030849681)) (node (lf 1728659) (lf 918821190502891550) (lf 1728659) (lf 1728659)) (node (lf 132507191877809) (lf 129756532932620) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3422724115) (lf 109964249595932) (lf 8707718976887310499876) (lf 3422724115)) (node (lf 8389107741) (lf 95660598951960) (lf 8389107741) (lf 8389107741)) (node (lf 1827019) (lf 1144026463994478632) (lf 1827019) (lf 1827019)) (node (lf 70926889558077) (lf 882780298318807048) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 6509797401) (lf 138549404860468) (lf 8707709972986590625834) (lf 6509797401)) (node (lf 15503777927) (lf 1135020364117164056) (lf 15503777927) (lf 15503777927)) (node (lf 7315726437) (lf 1008908577555300404) (lf 7315726437) (lf 7315726437)) (node (lf 2105569) (lf 792711602964119564) (lf 2105569) (lf 2105569)))) (node (node (node (lf 2483101701) (lf 3457359) (lf 6936714440123032567822) (lf 2483101701)) (node (lf 61026049810471) (lf 1143993478645252112) (lf 8781532989073698357310) (lf 61026049810471)) (node (lf 53331750412361) (lf 1135017065582231580) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438094895) (lf 9371873843126332932172) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 81605370723237347941498886) (lf 107212047712272) (lf 8781713109969049321492) (lf 81605370723237347941498886)) (node (lf 33538661720085) (lf 9298059812248247402512) (lf 33538661720085) (lf 33538661720085)) (node (lf 680007) (lf 9371846796239801221150) (lf 680007) (lf 680007)) (node (lf 16846315699) (lf 1004400584444756004) (lf 16846315699) (lf 16846315699))) (node (node (lf 116558232961156) (lf 89620801290270) (lf 6936741474914936373286) (lf 116558232961156)) (node (lf 12819325087) (lf 954858784151683096) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 1008901980485484590) (lf 6241820701) (lf 6241820701)) (node (lf 139104664395965) (lf 6125057697579801018376) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 125355399856260) (lf 900827140340645946) (lf 8560090987698906873904) (lf 125355399856260)) (node (lf 114912455598217) (lf 837756396002066460) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 1008922871206674484) (lf 16443547813) (lf 16443547813)) (node (lf 3293461) (lf 846766893925957644) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617368583) (lf 3539291) (lf 6125057704176870785044) (lf 2617368583)) (node (lf 105015240155279) (lf 918813493921382416) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912858317001) (lf 1144030862041055260) (lf 114912858317001) (lf 114912858317001)) (node (lf 9372026984762366017710) (lf 9298167932724164952142) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7600842271574581174410) (lf 95668450738200) (lf 6567806592340562624548) (lf 7600842271574581174410)) (node (lf 34638576115755) (lf 9298167898639304491024) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826967) (lf 9298239963929923944478) (lf 1826967) (lf 1826967)) (node (lf 2023667) (lf 1004399485335765034) (lf 2023667) (lf 2023667))) (node (node (lf 10671579275) (lf 13086654504) (lf 7010609516003201613862) (lf 10671579275)) (node (lf 2105533) (lf 109955995058200) (lf 2105533) (lf 2105533)) (node (lf 1827023) (lf 9371783754641110941742) (lf 1827023) (lf 1827023)) (node (lf 141304358985919) (lf 9445480638052814864392) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 26940786647049) (lf 954875282128011340) (lf 9445588746434104508464) (lf 26940786647049)) (node (lf 13758980235) (lf 116553870016540) (lf 13758980235) (lf 13758980235)) (node (lf 13282160193960349040712) (lf 954875276826345526) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3211559) (lf 846770192460890124) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760533807327459983364) (lf 3211631) (lf 6936741465019331723284) (lf 79791760533807327459983364)) (node (lf 8781505959783715618958) (lf 9371729694952907980816) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132506252353737) (lf 783713200071098398) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695729) (lf 950352988990685192) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3288473613) (lf 131954482479128) (lf 8781442902787499622436) (lf 3288473613)) (node (lf 7010609527555859234970) (lf 131948911755288) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843417) (lf 139646432870440) (lf 1843417) (lf 1843417)) (node (lf 2056315) (lf 1004410481660166204) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572064459407374) (lf 954870335063883822) (lf 6567833617236861780010) (lf 86441664369572064459407374)) (node (lf 112713432342661) (lf 918844280247222296) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 9298086850338686091310) (lf 1925349) (lf 1925349)) (node (lf 141304359002337) (lf 8560136001704948105224) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 3288686605) (lf 1144037463741677664) (lf 7674701316454277955634) (lf 3288686605)) (node (lf 130306155323595) (lf 3624304668) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726091) (lf 9298059835337991585850) (lf 15906726091) (lf 15906726091)) (node (lf 3359031) (lf 1071953475719790604) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3408201) (lf 1153029265336860684) (lf 1138823)) (node (lf 11068532865974057336844) (lf 79167521783824) (lf 8707800054874742849596) (lf 11068532865974057336844)) (node (lf 131405532717199) (lf 918836583665713180) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298240007368016167116) (lf 9371873840927309676616) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5167521805) (lf 3359103) (lf 9445579723841686962196) (lf 5167521805)) (node (lf 32439284441139) (lf 7379535378184181071888) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762089264516544363790356) (lf 1134993975837900830) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419347121) (lf 950349691261059092) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12013723795) (lf 116559171977244) (lf 9002947946860493013028) (lf 12013723795)) (node (lf 34638576148527) (lf 113254932480024) (lf 34638576148527) (lf 34638576148527)) (node (lf 1728667) (lf 1080980466318344232) (lf 1728667) (lf 1728667)) (node (lf 114852675792889672121417788) (lf 1071931485486940168) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 319523) (lf 109964249595958) (lf 8560145027595900534826) (lf 319523)) (node (lf 57729796874309) (lf 1135023662652096536) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 1008916274136809524) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 765693303332175884) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3473749) (lf 6936723447322287325198) (lf 2483200005)) (node (lf 61027123585063) (lf 711647909585862672) (lf 9445777905315035807806) (lf 61027123585063)) (node (lf 53331750412305) (lf 1008918473160097820) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203907735783) (lf 9371900864724097204300) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 87420906365063) (lf 918841536031588368) (lf 6272640672762163413028) (lf 87420906365063)) (node (lf 11363464594523139899412) (lf 8265060158517142978576) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 974871) (lf 9298077834343338311710) (lf 974871) (lf 974871)) (node (lf 68727329169461) (lf 1004406082002976804) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3691192343) (lf 878304192522305566) (lf 6567833615037838524454) (lf 3691192343)) (node (lf 17114325151) (lf 1144009971319816216) (lf 17114325151) (lf 17114325151)) (node (lf 15101305045) (lf 927837185984872494) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513900345000124) (lf 8560027915313891016712) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88859811084653856798556166) (lf 1008913531397734458) (lf 9445534703238575964208) (lf 88859811084653856798556166)) (node (lf 128107132035209) (lf 954849988058529820) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927751) (lf 1135030259721961524) (lf 7449927751) (lf 7449927751)) (node (lf 3490073) (lf 1062939679260966924) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355786375) (lf 3440993) (lf 6936714443421567451156) (lf 13355786375)) (node (lf 96218744414351) (lf 1080943082922639376) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709085573321) (lf 1135039055815114780) (lf 123709085573321) (lf 123709085573321)) (node (lf 9372022478413690945710) (lf 9372081009808703979598) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 9346855575561) (lf 10939187224) (lf 8560054952304818077732) (lf 9346855575561)) (node (lf 94905178124558541550600218) (lf 9372080975723843518480) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798002143725928598) (lf 837765192095219752) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114783975) (lf 1044951123436044330) (lf 17114783975) (lf 17114783975))) (node (node (lf 837756402512576650) (lf 109964249595944) (lf 8707709970787567370278) (lf 837756402512576650)) (node (lf 565315) (lf 123151745204248) (lf 565315) (lf 565315)) (node (lf 8657838173) (lf 8855337970971087274030) (lf 8657838173) (lf 8657838173)) (node (lf 9445881521099734106334) (lf 7674611221371986198536) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1400875) (lf 1144026468625399884) (lf 8781695110963702595632) (lf 1400875)) (node (lf 1679437) (lf 139646432772124) (lf 1679437) (lf 1679437)) (node (lf 13282160193960214593576) (lf 1144026463994478646) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3375405) (lf 1044928579017981964) (lf 3375405) (lf 3375405)))) (node (node (node (lf 900799099506311300) (lf 3408241) (lf 9445498659048394145812) (lf 900799099506311300)) (node (lf 3288719377) (lf 918813493921480720) (lf 3288719377) (lf 3288719377)) (node (lf 8855446076609906966728) (lf 8855220868584682405918) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 70926084153393) (lf 116008409006092) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 5435957257) (lf 89620801110044) (lf 7010564478907416199204) (lf 5435957257)) (node (lf 9224218816401005428890) (lf 783713199668314136) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 761883) (lf 1008908577555300392) (lf 761883) (lf 761883)) (node (lf 17114833147) (lf 1153037515701092412) (lf 17114833147) (lf 17114833147))) (node (node (lf 999886538786652302) (lf 1135002774548742190) (lf 8560081977201117233194) (lf 999886538786652302)) (node (lf 125908377182341) (lf 1080973869248479256) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925351) (lf 9298113871936450363438) (lf 1925351) (lf 1925351)) (node (lf 2105599) (lf 9445579717244617195528) (lf 2105599) (lf 2105599))) (node (node (lf 7315218469) (lf 79166716444688) (lf 8560226096787239862322) (lf 7315218469)) (node (lf 130306960662733) (lf 113254932578332) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943787) (lf 8855355991966666555450) (lf 16040943787) (lf 16040943787)) (node (lf 3522871) (lf 855781789896425484) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 1071986461069115404) (lf 1204363)) (node (lf 26941189349391) (lf 837748699420655632) (lf 8781695117560772362300) (lf 26941189349391)) (node (lf 8781650092566125297806) (lf 1080966172666970140) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135037413930598604) (lf 8855446071655795523656) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 25840603766799) (lf 3473791) (lf 8781505944386189901844) (lf 25840603766799)) (node (lf 1089973376418857106) (lf 8264979093723850162192) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134704470204565) (lf 7822257243650597011486) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818464107210014896) (lf 1004406080929234964) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 46731190542357) (lf 123158389325852) (lf 9003056033251550101540) (lf 46731190542357)) (node (lf 69823216705583) (lf 138546786926616) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956932425629850) (lf 1135039055815114792) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139105067245805) (lf 6936615357632695353352) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1400995) (lf 116561319460918) (lf 8707746001783609655338) (lf 1400995)) (node (lf 99135754527527676485877828) (lf 1144037459110920216) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906709733) (lf 1008918473160097844) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 882786895388639244) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3408215) (lf 7674692289463813898254) (lf 13221568645)) (node (lf 91277957943850287122137102) (lf 7822131135164449013776) (lf 8781713136357328388164) (lf 91277957943850287122137102)) (node (lf 44535388905489) (lf 954876376337989660) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735727) (lf 9298239989218691383372) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 113810124972175) (lf 1135014318145765392) (lf 7010510435711887654948) (lf 113810124972175)) (node (lf 11437260579116744491030) (lf 8265069165716397735952) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1777863) (lf 9371873817837565493278) (lf 1777863) (lf 1777863)) (node (lf 16443662549) (lf 1062972118612672548) (lf 16443662549) (lf 16443662549))) (node (node (lf 86871553228934) (lf 1008895937332641822) (lf 8560081975002093977638) (lf 86871553228934)) (node (lf 1144019321196232862) (lf 112155286732824) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 16980353237) (lf 1144009971319881774) (lf 16980353237) (lf 16980353237)) (node (lf 70927023792239) (lf 9445471630853560107016) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 126455045701766) (lf 1144021520219095098) (lf 8560136023695180660784) (lf 126455045701766)) (node (lf 8560226109437932765320) (lf 1144001175226662940) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 1144052852273938484) (lf 15638257863) (lf 15638257863)) (node (lf 3473693) (lf 765703198936973324) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 9002749779680795328532) (lf 11208417415)) (node (lf 131403384971407) (lf 783705503623921680) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709085573265) (lf 86864908582942) (lf 123709085573265) (lf 123709085573265)) (node (lf 70926084202601) (lf 9298239993616737894484) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1140973577) (lf 109964249595928) (lf 9445498667844487168036) (lf 1140973577)) (node (lf 103916399648939) (lf 3489890328) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973385241) (lf 1008901980485435432) (lf 5973385241) (lf 5973385241)) (node (lf 2105589) (lf 950362887279837232) (lf 2105589) (lf 2105589))) (node (node (lf 1946329101) (lf 131954482479144) (lf 8781505954281794551846) (lf 1946329101)) (node (lf 1613893) (lf 900822184887795736) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005191888) (lf 7822338317239982850094) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 9408965512754617893054) (lf 7674638242969750470664) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 129204361715851) (lf 1008922875703066708) (lf 9445804919216218685488) (lf 129204361715851)) (node (lf 59928551661581) (lf 900815587817930780) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145189) (lf 1135023662652096566) (lf 16175145189) (lf 16175145189)) (node (lf 3457327) (lf 1153014971685486604) (lf 3457327) (lf 3457327)))) (node (node (node (lf 109960827576452) (lf 3309941) (lf 8707655917696434176020) (lf 109960827576452)) (node (lf 62125695688721) (lf 1080943082922737680) (lf 62125695688721) (lf 62125695688721)) (node (lf 8855446076609906933904) (lf 837756396002246686) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 111225898279995991730552880) (lf 116009885581324) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 114908697059465) (lf 95668450738204) (lf 9445534696641506197540) (lf 114908697059465)) (node (lf 33539064504349) (lf 900806791724777496) (lf 33539064504349) (lf 33539064504349)) (node (lf 614427) (lf 918844280247222312) (lf 614427) (lf 614427)) (node (lf 17114816755) (lf 639585914816921608) (lf 17114816755) (lf 17114816755))) (node (node (lf 8191210140077751713934) (lf 102265520603188) (lf 6936777505910978658346) (lf 8191210140077751713934)) (node (lf 8412670170696942895236) (lf 954875276826345496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 9371954891426951331886) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 8560226073697495678984) (lf 17249050865) (lf 17249050865))) (node (node (lf 4094042149) (lf 79168327057424) (lf 9445831941913494585394) (lf 4094042149)) (node (lf 1062963875027697860) (lf 138546787024924) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 68727060930637) (lf 8855392020763685584954) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473723) (lf 882808885621522444) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597587) (lf 3539277) (lf 1153055653616320524) (lf 1597587)) (node (lf 61026184060967) (lf 954842291477118992) (lf 9003074060844199149628) (lf 61026184060967)) (node (lf 44535523156041) (lf 927851479636181020) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856897103) (lf 9372026963314640552008) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 43432789794823) (lf 107212047581200) (lf 9002893894868871446548) (lf 43432789794823)) (node (lf 64325524299827) (lf 7600959357463881646096) (lf 64325524299827) (lf 64325524299827)) (node (lf 9002984002601856041108) (lf 9371783745845017919518) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852679219) (lf 1004396186398179364) (lf 7852679219) (lf 7852679219))) (node (node (lf 10000416900) (lf 138551552344092) (lf 9445795905419894161444) (lf 10000416900)) (node (lf 69823216672799) (lf 837765192095219736) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389402717) (lf 837765192095268910) (lf 8389402717) (lf 8389402717)) (node (lf 141304224719037) (lf 6936642379230459625480) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3557072901) (lf 138549404860470) (lf 9445795908718429044778) (lf 3557072901)) (node (lf 128106595147973) (lf 86864103194652) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 1008919572671742004) (lf 16443613413) (lf 16443613413)) (node (lf 3195149) (lf 747687700647411724) (lf 3195149) (lf 3195149)))) (node (node (node (lf 882795696851320965) (lf 3359067) (lf 9445579720543152078862) (lf 882795696851320965)) (node (lf 131403519221931) (lf 9371657637358869921808) (lf 9445804952201567518828) (lf 131403519221931)) (node (lf 62128917192777) (lf 1144027563506122780) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773452495) (lf 8855392031758801862734) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 96217938911367) (lf 89620801110040) (lf 8781397866791225835556) (lf 96217938911367)) (node (lf 1531963) (lf 8265096187314162008080) (lf 1531963) (lf 1531963)) (node (lf 2023635) (lf 9371900839435329765406) (lf 2023635) (lf 2023635)) (node (lf 16443547861) (lf 1153044111160246308) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080612379) (lf 1135014319085289502) (lf 6936777503711955402790) (lf 2080612379)) (node (lf 1564849) (lf 131948911951896) (lf 1564849) (lf 1564849)) (node (lf 778319) (lf 7822257252446690033710) (lf 778319) (lf 778319)) (node (lf 115457138711704186097745982) (lf 7010510420318724866056) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 57727112241189) (lf 1080973874818842696) (lf 9445579739234849751088) (lf 57727112241189)) (node (lf 1663051) (lf 102258474024988) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 918844280247222326) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 1062940778772611084) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40133852274697) (lf 3228009) (lf 8707610881700160389140) (lf 40133852274697)) (node (lf 131404458745999) (lf 7600842263873569800208) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724066449) (lf 1008893184392364062) (lf 114912724066449) (lf 114912724066449)) (node (lf 70926084202545) (lf 9372026976508780085344) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 44533509398543) (lf 116561319460888) (lf 7231916400593078714404) (lf 44533509398543)) (node (lf 105015911276715) (lf 112155286536216) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272277) (lf 3624304680) (lf 15101272277) (lf 15101272277)) (node (lf 2105577) (lf 1062972119417978928) (lf 2105577) (lf 2105577))) (node (node (lf 85837127663780156267462668) (lf 107214061092910) (lf 8707908129171172032550) (lf 85837127663780156267462668)) (node (lf 97926681115941660810297348) (lf 1008908577555300376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564909264) (lf 9371864819434403758126) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 70927023743073) (lf 9445525674049088651272) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1053944578863022218) (lf 1080987066810892384) (lf 8707709977384637136946) (lf 1053944578863022218)) (node (lf 100344827939109294114947084) (lf 1008901980485435420) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1925227) (lf 1144037459110920246) (lf 1925227) (lf 1925227)) (node (lf 3391797) (lf 882802288551657484) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10403045515) (lf 3219847) (lf 7010564470111323176980) (lf 10403045515)) (node (lf 62125695639569) (lf 900799095143579664) (lf 62125695639569) (lf 62125695639569)) (node (lf 679955) (lf 1080950779504132126) (lf 679955) (lf 679955)) (node (lf 132507192107217) (lf 116011093688332) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114358941237384) (lf 10939187228) (lf 8707709969688055742500) (lf 114358941237384)) (node (lf 68723570860061) (lf 1008893184392282136) (lf 68723570860061) (lf 68723570860061)) (node (lf 1810643) (lf 954875276826345512) (lf 1810643) (lf 1810643)) (node (lf 16846250171) (lf 765686706262343688) (lf 16846250171) (lf 16846250171))) (node (node (lf 2080579601) (lf 123156241842228) (lf 7010609518202224869418) (lf 2080579601)) (node (lf 13893181639) (lf 1144026463994478616) (lf 13893181639) (lf 13893181639)) (node (lf 1990819) (lf 102258474139700) (lf 1990819) (lf 1990819)) (node (lf 17249050865) (lf 8781695088973470040072) (lf 17249050865) (lf 17249050865))) (node (node (lf 7315365937) (lf 918813493921251344) (lf 9002866895261339729980) (lf 7315365937)) (node (lf 1695823) (lf 112155286749212) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630988) (lf 9298167921729048674362) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3350935) (lf 1071960072789655564) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p35618 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d7e0318f38a6bb1b9497c92aa893b120424e52ed89024bb2950c481254121ce43a8872a6b714e4305872aa6b3145c395930f0c160f329abc6cb0ba21b928acd14122b20a8c85b53558a721caa24cc36909314d4e2a487630d921d4224ec6bd09394d467aa9133037a4372926c54b24994d3e0d69132a69b453c1ea8fbaa6971ddc96853498a721cc29a3c05b07750af60d682bca68b11441d45343912e1f5e43a87d6a6830f0c28b533f8f722154445533d85f21c3298fc5490ed24c7a99dc5030a0a0baa99cc40d018d4cde2a2878926394cd60a1933385764cc6166932f8fd24cb644287f2a65711ec1ac848ca6531ba496447e791221f9a31ec63d264d20d6448883509614c9e36686cf0b054c962a2846709ca155a991c897104f21d441353218c1611941fc531f8dde1d4298ec46d0ab94c6e8bc834504264692174c28f05d14c662a5833524994c5e299855aa5bb150419092dca62b136421f8552a62716e42ee441988b21062988c5d7261e160a97fc30925fd4c3e30086f30e5506962ce81a4a617152c985530d898a1334985c3272499127629b849ca50f120494353098a62118c2ac53078a2a1cba982c2a921ed4c0e15d87eb90f61faa980c6cb0d8e160a97fc6f50e5d4bf62a4832f0ea214540b852fb8df21bdc2c152f9890a1bdc35452f7845646ea97ac5490df60cd43ab52f3816e1052978c4810a6a1272977c48109394bb61b18498a5d7165c30852e989021262429c85510a54b9e2f1867b253901de086829080eb01d40028076a5cb14cc39752ab8bae4aaa93cc5b30b2e49e2971c63d0c82160a970c31105260be414791daa5bf18ac3178582a5bb188c39f52db8f0e116a3f7c8010fdd4b662f481dca5af224444752d58bb61a72969c6f525a314e43058730a59f0c9c966c1490a964934175813305294b2e36b834ca5931504362831f0e794b1e0ea8582a57b1514271852f25794b1618791eca55f151495752c386fe0eea441c88511054b0644392b7092120b6416870d10f6221a95fc28f05614af63c3855aa5770e74415c82b2573221440752b790f620b295ac8832567221444947ab905622143d552b18df61b242a4876f06521d42957c4e725494ab62d9874ea5571b242a485d10b061be4315874ea553120435f85cf0b054a9e35a86bb0b051efe42a87bea54b14cc3bc855aa5471ba438652a18a6a0d8c24d529f879649523e2c0690f8a21f43ca45c98bde191a2dfc5890b9101660ca85bf00b121e636588788f5f21543d7529d8b2e184a94dc0d101254a6639c86570c514a5e392859f0c2d4a560428516a52708ec2f481daa523167c39743fd8b7a17bc1fe528f96260624569528d941e061c526528b949e29343b08a50a51316cc32352878a5e1272941c0812505216e0cc885aa50b06643538294901321244045283847a07723e0cf570f814a060cc8569052949fe5d18ad724fb06045f9527b8076125c09352798cf6177202cc059036d21e62df84ce90bf21e442f52778bc618420a5c14d029600823cfc87f0f3d491629c872e9eeb15dc3234f4f849e014c7a748778b461842432c87910c906ae0c981aa8f633dd41404793832649121f4c3f107d2145a3c8c7930f611ace28883f8823b1acc08e879110ed06a60c985a303511cce3bd872d8e5a140c399437986a20de293ac059099d49ce2d985dca4e3014c0da526f836206cc007856f03c13df60c981a49ef300440934619832618627abc87d0f891e2e3c58f57032606942d18f7904023c227bdc1930b4e069242dc6a305291f2642d87c48f1b1e343e4441186a6015420885bb07113dde2f285e70a2d3dd63e2887d0fb13d860c985a70d4606ac0048294834f064c11c8f61034e15942b383fc9ec300140038f4f836a15bc0ee4f418d1e1842790c351007a16a41ba47a786a200f42d483768f231e443d348578bd2184a1fec1b5001e07721fbc3fd0a020fda401c7a110f2201a14bc6a3052d1e2e0c9926d1eea068c0d280391e423c240118009000e0d3c0c985670ad216142ce85a30b4e3ddc7bc8f7d07ae122c1b088030f16215c7a081f51e9d3d060ee823f04723dec7a085e10b56063c2b1869f052a3d820d1c193034549b60c9803d0b52069a935c5f3010e077a42dc78b10b6172230cc291052600242b481aa8c2b18542b38618832306440238225035d49a62d0872a8193144c1fa40c7818e003c0644f3f808a16b40d74f399e7e3ce47a4821b1e993cfe9348f3f042a3cea934c22304263d52933c5830c62184a03fc4b5096601fc0418516902721d440952658a8a139423485589e5f070c0dd8f2e9e4b151427387830ab53c6e78d8f2505423cd278dc2a505463c6a1d4c54724ad0e7e1d4839f099d3a162f786489d073a0c74284cea4c717c40ee52618b9e191292fc6ff0dfa160a1dec14700410ede1de84b7076d173e2f685eb0a2d1736442882a8ac3173c2b085cc8f6b20b443d87b4a4bb0f041ed525b8796106a92cc54706fe0f0c2238414a4af0dfc20c525586fe15142278414a4a71bec3a9445b8a8a116c2988556a4a31bec35382968c9b17bc0f0464b8c9a15bc32542e982820bdc16642e785b602140ef425d85d2145417341b984ba06e2927c6050c1a160a926c14902e1492e14782baa49304bc08c813aa48f15ec2b39245807206aa921c10d0529) (ReplayFast.packedGroup 6 0x50f61ac9202a8770cb43218754a87316cc97d5437899a05da9eec31727b950d62cf94338bc6160aa18c32d0ea14cf6375933c8ac7158c404835c8c7718fc31d8582a85f16841ba542d8712133aa15c11b211d50a624693b707c5509e291925d276e1232a12c81d1131508e375883ea8431abc08d83052119507e0989329283b1b1441c8894a83716941b85419859a505e3fd888ca82b182c3038374a8270dfc209541189ea0f7a9c1c6072705503e1e0883ea81b1b1c354540b8c16119434e54098a260fe2a03c5a506ed50161be939ca76b146c269843306b24ed205dc0bb017e00820dcc0530371500e3b186ef28031b243a753ff8d8a4ec22d4c5a906f14ff64138850a7f70dfc23a53f9a5ae208437486210e7612ac20353f78bc6184a9fac827112e1d0295dc3590a464aec24753f3825e04ea9f8c541025e1b1441e88990e754fbe20193230e754fb62668170a7d7149408c86af09214fa628883faa7cf17d434b53e5866a4f829f1c011023d4f8637d87508f7b209c3de53dfa6e6145a9eec6230e7d4f6e01b83f6a7b313d439d4f3f89be3cfa1f0c4f707c14f5e37f9282a7ab05240bb53d3802e047a415c82b0919173e2568398881f173c20783cca7a30dfc20a53cfa6ae4f369b9872ea7970df420253c9806e0dca9e3c59f0c214f161e28516a787139c9e0c7830abd4efe27393088ef3139c3bc8556a77b1c6c28b53bba646100a9dcc359091e0f649dbc81b105d4ed624785cd109a154a9bbc52306b24ddc24752b9872e4ae41ec53b3826600829d8c6e90e794ebe2fb8674a75b0f0420253ab90560e629d4c83510514e9e2de81b48007000c2b153a58ca6100a9d1c52d0dd60bfc38653a18bde077a9cfc6ef0e9d4e761e08402a73713d43875399878610529cbc623063a1d02988c3e70a2d4b863108402a5571ba496e52a990d61a6a94cc37f07654a4e039926f806600dc24d404f809e133a933c36b25d149262cf85a10dca3d3e26483b29e7f14bc2ab4f2f8072127a448c4230bee22161ec840310ff208440a487d8ba24c4243dc6b7255121d615f92e090d7178c93342bd8d8a0af2431c76b255521662d5929890ab135c92444198a8e1062424c19724dd211e0cb8f4e908b065c94943fd832e0ff2400c1c11e5d1d0e0e28f3e837306540dc41af831e06ba1aec34f06b90d7e1a7835e86c30d3c1b044058a7e1012248c47b0921123623d848c892711ec24945538a7a154a39ec5410e79059e2a181668e7f150439f473b8a821cea205c5410e85102629f840a880f14fc20444038a7e100a0d0c53f080d06360c681a08ff720043fd47e590021f92420c855108120f642a883c8f7321543dc480590fe20123e1c87f0f85206e43a881a8fa721d43e9483990f620e23f0c87b0fc120ee442883a902f221440b47df910a1f7a41fc891107d1fc644887f08fff1ffc431480b8ffe202a3d2c8490f491e6642487988ffb21ac3fe47a390fa1e8a2b1c8590ac513ee42384fa9087210c27d4841908a13ea41fc83f09f520ee42084fa896320ec2584839907212c241ec83d096120de41b84b0a62b14f498a539585be076c2bb81d92727005c14c410f8d46043c14a52ed89c214d497647418a821d0224cc53709314ab62a492aca6131514984531d8efa4c7203bc19900ed4a962a292a4a507065c9415271832a49c214bc199052d498e0cb9262a4a71524929525b8a8e496a928c19924a119360cb864c86e30d441b8437786a20dda354c4850d510b9e0cb82e6836f06540db41d9832e07622aec5450ab915662a285588aaf15142ab41b5832a06d20d9c195036506c60ca81b089431204250449b8902126a24fc481093d0f361aa83cc86e70d441b9437586a20dd220ac5470829157e2a2855e87130d4c1c441e1832e07820edc19703b5077e0cb81de83bb065c0ee44178a8e105a209c5470825106e2a3841a8eaf15243ab474f8a921d3a3a9c5490ea50a660cc8298852b066414a429183320a42149c1990525490e0cc924282eb152c0ba416f8a9605ba0b8c54b02e11d462a487508eab15243aa52db89ca4b6a9a9c6ef26a54be636692f8a4d7065c935445b89ca116a2adc54509ca156a9c8c54509ce156a0bbc54b02ed4e3e2fb83c107b14e3627487772717176c3725389816a4e1e0a4833102e7152c0b9538588be0ed224cc4810d821262956c6cf25594e0e3009326a6eb151c1bf84ce87470e8c26752c18d5e4b02432c54509d21e0c9ba480790ca201a9c0c88b103b215440e52c188f614b418292c0a6ff20c4445537d86fa49741cc92b9a572205a9bdc59d0bb94b06386811b25814de60d69154a6ef20ac1cb537588ce157a057c0a9015e00820d2c19303494dce37986f10b05204643d8810a6e3160c95386c70dc94db6303936ca6df06ec15747bb90021eea9b0c53326c14c76299931ca6db18042c1536b8a8a14cc3be855a911f22442a0888f0e794c5e2a29316a6d30a3c8d152b38dda150418986c50e791fce95987f2a6cf1bb418982e8a63b151498e52f38a960dfc22992f2a6cb208440652578a96030492b448f88f6123a3c7c5450ab50e6e1be839a893b138c24e4003800621243c753638b2e160a7a2c14d078e145a3d6c8130f5920c642a88309e673dfc79981bf1e8920864488820a5b3065c96c53618efa4c9215ec31d0579)) (q (ReplayFast.packedGroup 6 0x1b92acac4d9084e154aac9c4d92b23147c2a953dd8dda4f72ac7c42d0c42563439d84a50956154c9fe8402ab1b225c44c882710a6100c2518552a7eb188497086c527e9562e26c843f111d56267ed90db040e46e2ac3c0370b360eac1ba55858bd2168c3095481a902397aac1cbb72b03061c582557f830e2c02aa5c23f03b944be453895503162312892c87310a13cee0cb8195033244bc8bc91250436459a2d2c5a10b4a1cb2793cf3b0392070c0e68f269e77552c0e581bf1e75552eaa58f28aafb43ac1018feaaaf743a41018fe8aaf355e487e8ffb03f246daabcd5791fc607dc7d65579840607f48715577806601ca7f6d5771fda45dc1018fc49fdb07ac0f68fecaaef431c87681f11f49460e8c190fb03da3fe28c1c1f103d63eaa7e6d1831f9a080c8665567aaee559c7e381ef1f4d559e0fa9566aaef3ff487f81ed230d55d6aba81f104064342abacfd103d63ebaab9cc9b02f22d82ab8c289069955be0df81c321b555b6ab6956f232207c4802556f83e608247e4556da3f645fc0fa8ff4aad72c540c08c60a36345ac86e81eb236155a601a81a8a3f306fc0e190dca31f463c16382c12309463e8fc82c5231d2a46ab4809101162a42ab4ca17011e303aab3c207219155961638ff4aac706b418781d1225155861009190aabf0c441878c66a4d314dc360926925d155760be8c74aab720cc3f282b2a23b3ecc88e820121d142b615190acaab343ac7da8201223d555e11f954eaaab49ac2f782e70a2d554e8ca91c703ce4022aa8cc07030e2d42aa7c5ef03b555360bd8c7c946305f40c48a30aa9707148585549833a09b4858512faa920854111912eaa9346941099140aa8f2f4c0c38b1caa8b55147d281e31fb155160f681e721b1550e7e2916703f2431aaa0c5a31ef954fe295809102bd06e62de81b8aa7b14bc26f878eaa77061c48053d782920bac12e93d702e554e608f802106a2126aa9bc18915ad54d63a987550d9e4beaa99c18b142554c628e8552aa5f0cbc057552d8a3a10e42a9552b8d564bb2a94c69d081a1a5aa93c0390941549601c803d0935548e2b985790c9154862fc85fb1b35547e0cc819704ba25daa8ec1750a26132c20d5425878218841ef94250e755466974951925dd1a9e14986a70d4a1d42a8dd2ef25d20434a8cc03b023d545e281850505d94a8627092a0aa2b189c6cf551383ba17bc2f48698aa230c749ddc62706fa0f049dd840a815f53cc057550fa76605ba057c0af077b53cc0ba8173026a0ef2a86c6272469542e9938754aa1302ac0588020aa0f4bec31ec7510c7a1d4aa82c5690525540e216888eaa030c9c1a654ff816a02a432654fd829205caa7dc31d1a4d0e1625d84cb077102ce1c280b3082953e60fd90caa9ef061c5f354f5830627baa79c145026605c215dc29f057553c60f191a2a8db04cc98552bf892251b495f54ef83f2081c83b54ed96a60a3c5b154eb8b9601a4a74c79910c1539e37d930d0ea153969b387f32565538e2068474a9c30f040d054df852a0baaa6ec185030e2a1aa6dc1871699536608d908ca7731bd417553b3826a4eca970c43507820df497053a5886a0f049d293b8a9af02d40b954c18a6253029f6c77527d94c7e377931ea9ab04bc0968ba4a9a7390ca68c6251ae1533e19580b502e94fb69f6878f25fb12e425d92fca7db1414281832f27da53361978750a997150429f8abca99305e465e546b8a6251aaa63c4e508d2157aa62c8130961530e53b84631b314c7e3978339263d5306231855ca97f1bac2fb870ea97b1394233855ea97703040b954b986fa4ea2a5bc5770c2552d61e685168f7b1ef40b354b38d5e4262a14c52306b250a2a58c841111552be248946d056152b67f481ed22e552ae2fe870ea95351b4a3454a589761e3aa51d4a3294e52948b482031f85529e0f181f903ee3f1aa52c1eb03da3f6aa51d49d21b63e8c0f890c4a93b52747d081fd219152860f181fb03ee461aa4fc1eb03de46e2a4ec1e703ca3e9aa4dc1e303f23f52a4cc109026d525e8de8fe903e245ca7bcc0051ef1321601c8c6b8b4e06aa634cc6b18d20c8418b8c8498d331a418c8d2898d7327c189831f18d552563119234993f0c6c187831d193d524e00380170249524612a8696a91f00ec1bc548d8a460f049bb86632771522e2db85b5099d522628d8490a57f0bd495f5487886a4aeaa42c4d309ae13545b654838a460f7c9db8490a9032e6c0c08cc8a8af1664a2b547f851e2a1aa37c1eb03ee45d2982d46f28fe4c148f2547f853e0a8c882546fa24251bc912488f911e154aa3ec359091d51ee9bf92a2a8f305fc5595477971e060465e526385d6498c12e5475800e0772a39c8870e2151c622a855ca8df0a6c8fb489b868e1e3a3f7c7ef113551b641887e2a8d711842ae546985f24afaa33c1192101519696b92b2a6074acc189812f051e1b149818894a8c704bc997c28f06261b149b3932f0575518631b8754911f223c42541298a72182c1f9412382520024091545f89d251762ed83b286cb0d9430483f2a8b7001c037545989aa4ee2423c081108d515e2cb872ca8ab0cbc9a954538182106aa28c6e92581513e2f7825103b951362f48876a8971a442ab47bd8f7a101aa24c5010aad511e37683170e7951161aa8516a88718d42095441896e104aa1fc6af2679) (q (ReplayFast.packedGroup 6 0x244c010482b920223fc010439790560e5a991c6210e824c8ca70525b8286508a05ec0bd24b524b6495892d004124f649e893f004152960b981750a0a5292b0cc0b908a64f42b0bc11926ed156622b8559096e12ec20a851302dd51f6291947cac2b15d40ca81970af61914131558f8ebe563aa5fc529297d4c7e3b4931ea90f1354a4353f98eb64fe295dc4d525754dde26a9376a493165c92453978d8a4e5aa73c13302dd529e19a94e6a93f078ca4f549da94e5272955c75b25553a5e28d8e96aa9717bcaa55613806a068a9f5c4d727d50ff612883fc8667137c19947798a661de224cc4e109311b3636786cd25f64b7c3a9440f884e0df420140838a2e020c207488587822212448c3c10a522242b04c1490a961bd429c8516ab430f04ad056038f0254f2a18c4db09ae2762a12d425139a17ec4f4482d8d5e20b42485209a412487c1eb9000a84b17f42fc89caa17f108ca1250bb9126220c9514f7f89be14bc9744f5986aa15e41a9857308ae582420a4f438f0e139c3c785030abe00342bc85730ad600548c190bb298e115c7a194310c8a3d64310960300e617740db81ab1e673dfc79981c5039642fab08c7872c1f139cb06c5310f1d50c62b986c90ede50c2b05c6ed0dd226d2b04c0b90c8e104ab03c6470835581628a8730a86350c43a75603918a05e447a51618c4e25b288ac6250c4225ca7bfcf7f22c206f488a5183a30622f40bf88a2a30705e40bd889ea177239c0bc891c9eb324840bc88ec9e87242c0bc88da90033c9c7ac88012176071c7a14fcda3063f32b00d2af2b4b5694affc1812bfb05f445e412988ca04a2afdc8e32bf3061448b55f78336559c102957485c30b8428b55f58dea1cc2a78d4f121d9271620e945f025226ee4e28421086626ea4e2c9c5084e26e2094c35106aa04a2af7c45928870d541a99442a26f11ac0364f599e4e3d6487181bd226d517e1a8835328bd47768ee95ef0b0557ce271849aabdf1d84af7891f030e23a2af7d5ef26a60cbcaf988f1030222f2af9d353065e05f4af8c187118157be3af946792424ebe0c388eca59f046408a8912a3bb160c4c093af0b064b3c1a2801f053226bc19f800d03561d641a88015036e25544cd828f2bde279c9a986c913ca519c3a882f909c6140c89f90ed25d206fc36d91dcabdf0a3c1a8800d003e1d6c18989e523b643bcace82a7024a41fa967d2b113ce1d6c4f286f506124b3caf6c9392b4b238ca9cc179122d4ebe2c1800d003e005414a8981035625540db899b275e25ac0d68275033a42c29d7c9810eb2003400f801b002a4ebc4f2875b13ce1b24958832d135e1d44147850328ce138ca9c546793ca238c4c0800d003e276436181250d5e519a9d7c8e313020d44006801f2b3a2764092811913860a3c4d78309274b0c941a649c3a0e241340dd905a8797273c4e1835913b902b605683cb08293bb63b594009dcf567c30785e50e9d3b661be852b09ba0d6408b848f26ee20a441093a49d2f134c2a94713887a4eba199c52f09350b2e19993e085930b2c27c82c88bd716cc2f585828e171c2c27687129cd717e433a4dbd810217bcad24d479cd63b6264fc6330c5a160a648ce971dda122c7734c698a92152c6348d471922327c18a8dbc92df25bc4b88582992315242a58d47193e31a464855eb93e2062456854f582fa0604a7a55e983b2076c0038e6c9d67026c65a4e819d663a0473a82051d111d0e3548582831f063c3a14e69809a01b2732ce651cd13ac62b781dc9d07065c0ef8579004139b62b381aa898f3ac426184c5098e12d47368e82abcf16e40d955e59d5e39f474081f71ce93abeaf28ea303fa3abaaf2c1f904063b62af1c59d1dd300d40d54eb39d66081c1018ee89de715bc3094eb39d5e082475b4e6d840e3bca735ce6b038e3aba732ce651cda071c7594e6583923992af0cc0318260c4c62355df82b6056473855dd830e2c0aaedc17d172957662de81b6abaf330caeac17917293b6e5068a21030227ba734cea31cd2072c76d55d38b7206daae8c5b92b9f01340db55cd83022b9a732c1cd1cc9572e3108d66ab93398c3138e4aab8f16f40d955c580a606c2ae1cd7b0eba1d6c6b94d478a92152c6348c731a8e34da761cad503022e82760c04d03613a6e76095c31d36072476155c3838606ec7594ec19d463b6c0df8ec0ab835704632831b19d95706190831d18b11f063e095bc895f093c25755af808a56baad9d5b3145156fe2d585caab7b011c11895ae98ab333462a831f19b9351e1888d46ab770c4c18c8c58ab73092c32555b78b66151c2a485e30cf61912ad7c5b1035d31a62a4854b18d11ffe040864c8f9b172c3ff87cca96756bca598bc8ab6b56cc62f8aed031628a2ad9d5b30302060c4f955b3962605fc52655af82f256baad8c18715d956be0be8b12a96706045694c5b98b605f45df44af8a8e152c040805301950ae608d94b2856f0ae425782b6ab5b13a403955ab8102093c0ee4803805a0d744018092ab5317a494155a7874e3c82ad2c25703b9535e19594d6ab47189c39f55a186fa109c20249c98c4a10b40d049c79392271c01054318af2548ca188644ab3f178c307559d89c614dc35e92e8ab3718c41c1841286d714d41e1844b0c120dac1f953df8a724f7aaccc3ab0b3600dc1bb542989aa50a2acbc5970b3e) (ReplayFast.packedGroup 6 0x214c74b4f73a38e456c0e181c1037648bc7b995e322155cee2ce81aaae7306b4670573781020762b9ac4870902049a9dec72927795cce3518292ae63010c01280cf00d116562c5818f06ba20143e3435f8b2a1f0c402835f03195be600380c4ab135624b7c5437810650dab21c1db2c86077a2f8c5f103bd5bde0c996f703555cbeb00893aae5b0bd4147819d21d9101e41092d7080d5cae3ba953c846f06b411b57298c6a1bbc77657278bd217941765725abe61b0ab91c047043a06baac4d7232b1207dc0fc8ffcab135c8c7f282032b115c8e102820703f63f6ab7cd7232df23e8c1049588adf307fcb7c5723a1ca3ebc0fe90fe90f321e4a1647678dde14cc3b3872ea53317c40ed4447888e4a62b90c5370dde1caa92dd25b16fd5c7e085811eae3b120424286c2880f101c0d084ab27b14f0e3648f252786140c343874e8ab302dc2ac85010a0a1054265816eae371e24a605157863a06b48ab57198df61d3a1afc11906bd5c5e004800705ae077c2bb8298ae2b00942c383d72e270e4c1ae571185be1932b87c11b06023e4ab86c5370d7a4bfab85c46d27855c26273876d0f1d17ce2f981dcae0f17642ea92faaddb147c3b0959aa4cf1afc2719266a49313a492456b186125bb2a44c4d3291151f626a947ca9cf0514a73565b8be6596a9acd44526b15236214948c90fb1ddc43e558b8ebe562a9ddc41f277554463629510a83f1504a0f537d883e4df2966d6b125993b662118ed8ad4f5a9c1fa566b8d921dbcb3557058d7a4bb2b81c6a30d855c063578a70adff17541c083b2adcf5b9c5ce56fd8b4e1b0ab7dc3032dc55be61008fa6adef00342c14cf99496017c67c56f58bd21842b79c59f0d855bc61aa835107f55bbe374870eaddb1bd49a556eb890e121414a4db5add636dc3b08db4add71d7c3ae8db2add35b9c5cd876117395b9e3af875d17315b9692c824b2d055b8e2fc870eadc3138c97856df802a006c1a980c3082902b622980acadbb17f41ef4089878e0222a22c48328895b6e0f89174adb3147c38756d787f60fdc1e18476adab147c95156d3889a5a861e18416ab371bac2fc96a086d712042a383c30896566c1b553418a8e4d02b68c36d09355b3e0508abaad9b201442e56cb84ee1c4ab64c1d104e245d2b41c3c3088e504a1b5c36b2d054c8629c9320859f0b3c44956c78706133ab62c3012a7d0ed601d83b4ac9f1474b2756c3904a20441cc56c1822e1242b5fc00b003a047ab5ed2ef0942138479046cd8d9a1d42167d32d059d0de62d08378ad77043401c8126ad7300e40d156b781fa041404a841d080919de8928676a50f1aac94356b5838256bab59cbf90232311ab58c199032e097220cc0b90c721062b57c5030ea10e661be841f07315ab613182652d57014c0db56a98b42167c97447ad82761eb41cd47bd88520df405087bcad4f16843085399889a4e62b52c56f0c215a8e2f482e68f7b0c5431287bc8e170c0c38556a185fa1c3a416c52510595a7e22f836307e95a762328104ad3704b40988b52ad333114613835918655a5e5608aa706b22aca92ac50124a95a566b3809914c959ee23283f6908321043fc470b8bf21c2ab3bcc21083e30daa08c3d92cee1c22a02d67b0c6a11542808503082613243a7488d8f6e1eec40d888d2821027620f940480070274001569386c60eda433c80510cd5a463f082b0ad1f11ac34e568d8b420dc2b45d1ed21360a8488556898f1a1e82a38c37d26ed1df63be9470ad0f13942278556879b17cc1e65685884a4972b41d25f0a2d480e90183d71ff15a062b28648a50f137c943567f8f3e1e5ab3ec43d011e17ec1ef567b8ee251c2b3cc771264959de1ab86ab1efd20b608c882caceb078c88247c5831e01143e2567388a60ea2b16c423014258b2253c3c1104220fc253939cace3506499e566f90f206dab03c57306a615e41aa9606acdb377c18d8d76acd70cb4a304b119622018450145a9807a16a2b34c3c106fa20e442156678b4a0dc2b32c0390351598e0868298acc315b42bd8612acbf06c40d9805710f10dd61d3926f06e959762fd827d011e3f92b2dc08703c152de2b494b6acb349ac28b43e38bd2077a1eec3dd09d60f8ab2bd65706320c446ef56579c020c7c6dc5655821a0baab29c0631edd5946024806ca4b72e441ac8b72a45312d428b5043a086059491445438a86496ab27c3c10842189cb26d58d0e81592e2f481daac931084a985647ac8e0c641908d40ac8f380418a8d76ac8b46348ba81f721ad590e0408266ac830ca41a653e78b864f9ab1fc32924a558f61c085c0ac770a141a656398bfa023c1ef53fb87724fec1db56378dd2223aa47c5a1291d02b61bf80acac6b105c20d837f08f158ce2198aa4ac630cb49a9562f83a20b3ab16c62529c158ae0028007018550468ef870ea3d721b443792d7102e1cf48efc4ed2821380e2fd85fd1c050b0e872949f22e10b06160919123d60b148fd42c18586461c160917a85870b1c16191de9cdb39b40ef522d86a6120c26751e98bf619d2849d1e921260a949165629ac5207ec0f1919cac53474c0f79172ac4f3fa42458f90ac4b589410081e7232d58968e481f522d9588e7cc8f8d03f63e42ab0c1e72ac158868d991bd091641cab0fc43d0872108c55b561d91264cb4166561b88f6148c41d5423921e)))) (q (q (ReplayFast.packedGroup 6 0x17dc21e83c10c421c4c54280e72fcf20541ef54b1a96252fabf2c0c1270d034e0699322a7b31e1ca6353c188aa4f029d5c39900b64f62805c52709ba4eac6e54f099e124f2480557e38dd24eee362831d27755a0625c874ea4eb178cb4093f690f349d443c439789aa0d6420f837d072d5f8611e9736afbf140428883090e615f769b3811b0fea4adca3e57db875e11e23f9c6c50dda4d9c3f9840aa86b1a74a1a869aafb304bc15e52c7a58e0992922c6f1248a52dab89c0292e2548b600a801f026e48b2a54c6af295150e63648cf928721d42bebc5032e115f563419774afa744c4819822522d14df61ac937cafa31524ae3965f2f9f1434a0057c5835a5f12be6c25b2b8d5f2e19f935286e700ec1b9436b8a6a0daa9e7d59d0d7a14dc2d293ce95831bd4193814906120bb4175930b29fa0d340878ac0a28353cc1489140a74b0c249d25331a6620ada367c1b32b8e1b3c9cf57c982ea05cc266851529995f1e0d995c5036215cc00283bcaf8b0c3c8a053a5850a4e92be1c01b003e053ca2257c1830a280a95dc063022e4aeabdfc17b14055ef6aa08f7b0e595eee09594ceaf732a5430b57b786160d323d5c7ab0275549e7bd952703454cd61479334a9530464a5493eaaf6b1adc96f57b3ab2e185abd8c5970cf61842bd7c2d305255eb62f18681278d5eae2f186810c255ea61d285dca74f09149d347cd8b5a0e4c014858f0b2a063c2fd87cc900f012c03645ff900e17fa94ec68b25395e9e2d681aeaf4b00dca1757a389921b92bd0cab10122288abcec3d301ca2a72bcdd79b011602444ff469f8aee1b0a08ec5770c2d041e2458031020e1a7c152811caf3727bc0478adeaa371aaca8d5759a4da127ab5bc6ab09c64bbaa24c4e5089e5124a09563989c201d2aa8d7a128f9549e01e9526a957061459e53d986fa0f04b5b535d811e17f41ee4de1878258e26edd7591d2d3756364935c9ba314b418394aa881f5654313884b10424b5c9ec840e9b97045c2474dc196a255449578dda980f0c5cb174b5196a2301cbcd85b50a62372c6038b512f3a375408b8de10a5a2a243c394c72eea370420e84571ba20f042fe9458af4320a4410809ca7c31b249f0579da57a5e72bcfc0b5015e49bc07e5381a7021c3abcecc0716a25e6e0c38ddaaf33015c09b56c18a4e5b02544cc0716a2061454457978a6211241fa579589ce1e1c2af579388564f2ab42c52b011a5a12bc8c5370a2d4cfe99f815eaf1f0c5c449932d2c5d5e363218752af1708047b457898b361b92bc3c6492f0b15942d986c30dc9568e28e84212b455e0e8b4834323190d9e1b3971f25410d9e289850508be0d9c1fa5781862e189c376840aaeff1034325577d949e294c3ad875f14a24abc52656af8d925abcb84577b8ebe1d6c6895779845e1ce466e57138b165c4a3e4c1490df60cd417641af8f9206babbbc53506c60fcabbac4e70abd5dce911918d044e4552bb8c75d144d5dbe93585e9252a077abb6c47525da11dabb5c0130032031264dc199032e0bc2646cc7f19360a3c646576981ae034478057678726200a0c6c1bf03195d961eb8802ad4b07d48624f878aca5a9278acf1501c23e1a9c8c2c704460ad469445b58f0e4e421cfc5b529160e7c2718376a93f5d94a50949f22d15d9686d90ff03d24322bb1c75b1ae95b8e636817916512b06ad4834b0e592ab619493528e27188421886e90e2621b4542c82125ae4e74255873a949714b418396e29407292c5014a738bfa422a525ca85143f29cc50f84e70f0e4abc3c78ac10a62280c091811514962ab45398a1f012217f40ce8f992a823e32b1dc5fd1ff92b0e95a94be957f0cacb1d4a958f1251aa542cabf030e287a51bca03146e2a145018a73152a287c0c39463157e4fb4561561d851e5874959562f82820becb175383a7061a049cf57618dd60bf4b17575f8dd60bfc0a082cca38f0ce41a38345238d5d7619f9200ab47189c1e0958d2b454f169e28582aeb7218c37b8eeca8331baca0c870cace31bac14782f92ce15d66203884aaeaf488488281ef231928de51b8179143d5d5630485828ac71ba43ad873a869f0d3c2b1527183ba0c940ef4cf98d921d52588c24f0b7249c2550cb1119f2018c02e8aa096232c445b5575187a20e441ae545b874a0dc28f1c4bb0f81219e433835c8f8301640db8057099d06363e0818ca09b003ca2d429ba09a478cba882a905364202ba9ca1317e6060c5d150f582ae05647d3504da09a43d488182a521d943d614e82ab21e94136826904f053e415aba8d1e320fa0a8c84651e3855a0a9c15091e2aaeb003c003806caacf559caba820903e63e821d8c3b100e9164e2c982ad005e0632ba7c58d031905de28a8176ae9b11a42728556a9770caca5d483b8d8a04c40a182f50dda0a3c99944a99076224c20541558bee0f0429686210dd215041be92e127de208c2548817110620ec1ef81550e1d156622b8558a647108c991574b837a071c89e5749ae824fec23c547f952e51fc53a5747ae8e5d2482c829d21ed5d26153829b21055d1e882908f05424792ba2cf6f0726482aba1c38107715d0627484e708f10f261e4841a8ccf004400b80c48cb7196c333923e8217042c0a754d98d5e5362b9fc17d18b124b6496817d105544fe19c913eae7b24740be893aa45f02040f0510b9116) (ReplayFast.packedGroup 6 0x34de2a68a67280a35ec6a98ead1abe11ec3c397750dd6149421e85f717ca113c0a0808d1ad214fc1e0883f2fcd2a262a7832b065e2a245338be5030a2cba544c0550a9e0cac5318a890a9e0cac3ad8d449a6b4abc69a4a899a9e34a402a854f065634dc5448a5708864abc69a85b517a614c417f8d2d297e17dc1ac808d111620741ee4d3780aa153c1958ef914c734dc5314ef99a524acc6a78ef90a9e0cac6a2d2af1a8a2992788d61117b13be644988830a4a566a6a7d3ab0a9e0cac5018d4f164d35963ad8d5ba55e35ba6a7c18517b934de595818517c134a6193832b0a9e296458f818517a9015602a83270656333c58f854f064e0cac02a8a590e021e24a5e8d3900c254f469f946b1a7634a40978d370f5713543d5947c9a6f045c5ea40558e02015452dc4552f29015638080550a0a16d202ac7010f1252f42a7832b067254f4a35832f00aa05bc25d812b254a048c52d4aa198d61b9252dcaa100ea296c58e8b2f15aa4cbc58d4a5b9a9e135c52d8d4507120be4591c1191e3d199e7a9841181ba3c5a1c4cbd1030a2c6a02ac70100aa05b620e979480ab05b404a87010f1252f42a7832b06720cfca9e946b065e152c5508055071213446b28a5b1ab6061459143898f1252f4a35953d00ea199c550800f254a34dc20883890b6e1a5c590c5650ade185a02ac095018a01545904d65aa7a199c550809500ea134452d8d5b011a3c0c0ac8ef88ccf199c7bc96f902412c86a9e80751ef22a8469b84d114b6356c0c28b2116462c9c52f8b249ab72f5c5ec8bdd14be2f6a69bc78f09fe133c3698d5a954334dc55089f509ae296a6adcd5b1e3a35947b68f5d02ba3c4278ecf1f1e3a056c7884d659aca3d4c0ab8f1181ce28426b2c15d05562f426adcf111e063be4155815917a13556048808f1421297e1be835907820e649b2840494bb0df4a62839894b7295c5338a1113ea280c52d8a5d2996297c09786ed0d8a050423d85272cd1353e69894052a0a2f7269bcd37160e017c6684d4597c606145964d3780ba018459048379a66602c6bb47018e0220dc1958ad50656153c41b818b1421348635794ae96a34f3c1a8959c906f153c1958187031227d2380c32b16520c9c1958d411a66349c19798071aed153e193832b065e153c9b787011a663504c048d768e0320dc380936f06560cbc2ac8d2116a204bcb858d7b1aca150436292bd0f0e35b45f094c7298211ec26b81171a9e356ca5c947c96a35c2c5a84d21906e4dbc193832b065e34846948d370dda1d6c95e8d3117a6347426b92c09a43156441b936f064e0cac197830d1a8a34843ac875b298235a4a02972d1db2357a690cd552e5a4ffc44985cd0f0e34849f5949c9a431e1ca638d20ae5b4f646a94d55825e1374b9681171aaa35a476c87872982357a6aac47b0a821b149ff8893112a173441c947d06fa4efc6aa572da80a4af469f9505a8c63492a02d2bd1ae14eae1a0953c9a8b2f945ea875b280a2f4241bd36f0a9e0cac19788371aee35f42ac92a5263a1e046b484e509be35eca608d531ae2357c76c8be4906f4dbc2a78327065620dc69998091a8112c61be847b06b220d4258880d104e4eaa41bcd450eb215049b7832b0ab254f4a6394c1255e34d46b38d6f1aa2357409786c508f6135c291837d06b220dc2e68dcb17c535162a78327065654146a092af1a8954169b7854f06560c34a828559257a1e1cb8592af1ade2f8ca6394c11ace35e46a88ed91ab9541669994051a4d4dbe2a7832b16524dbc9578b2ca6df0cbc1958b2f064e2c7c2a78b29163a0c34a82936f163554163ad970b16554dbebfd8ad48a9f0c9c195832f061a54142a7936f15aa0cbc19583272a0a0c342a7936f17ca0cbc19583272a0a0c342a7936f17a254142a7875d061a0cbc19583272e5a4dbe0c38b1f165e2c6c3ae97fa8a9f5414193832b065e0c342a78b1f165e2cb458d828f300a4d9c17b97fb0fea1d643af87e10fd62cac19c82891636231c46493cf02462c9c58382b702364dbc839580586562b542a7c32b030e2f44197832b030e2f9419583272a0a153c0c3830d2e5b50145ea454f830e153a9e7c4e3279d153e19c832706560cbc5e88be317ca2f545dc87592f7a0bd40ce854eaa8f2c7c0c38bd4aa0b0cacaa3549daa7a531c6a553958fea4adc2484ead9aee4abc6be4ea9aa0a06aa2a7d8052e1660341959547300a44142a890fb08ca11642a7828921b60c9c1958ead1d52603c5ea8bd117725cb49ca949cb01f061c58f8b2316362c94376884182824d9c1e08840b01b0c9c1958d331a82602e59498099a4e601ea318bdeb00b0cacc0294c1300d6016882832b065e6014c03d807220a1d7c19f90db04f6335ac03cbe11ae6061c59558058ab2192c88092af0c2a43fc32a8d5b0bfa35e2c01cf2b038242d2c00c4d3111d5ffe84781391edd498e93181dd0aee0a52132c54b016a4e24a6b94cf050645142878147097613343e0856f0b7a077c1325145816a4e24a6b828304c2099c0a393a0858b06b41879145225a456c162833922a95ff629c9340aff7050437682f72c395fe626d888eafef18845424ddb885a18846ed57f5864e53f2a02c6c5280a4acabf9c31d2c9d5fc695284bb26155fbe00381aaa80b1fbc92547718ee25012925c12f24955fb631097eb950a2202bf4c6e90a52)) (q (ReplayFast.packedGroup 6 0x4e241aa84832c124184788818711a13c461aa84832c124e2483093af1e2242460c388c89e231b142a687fb063a189c207818711ae0c9c788845f245541862a687fb001a007c00d8015123e271c490882b11f21b14374831d20b75fe445e50578d924104a9192f4a0831b243b593e49e0f189c18e904093031524a2a8980946f062450148a58f1254f4006801b06a2007c00a88a5120e508c4518359083e017c78380d114bd22963c4953d06a2061445288ad146e4fb41ac8ef9022e22e485086270e72015484849e593ca2734ad189ec9ee3463c8f74f1d900244ba4a3c6eb0a7e0f04a5843cba98254f41e548c5928e23124eed18d237e07a491049818dde5f0a4a7c333190a3dfa3dec1430f79251e02f805d129d13ee27d89472bf6251c4c08993831222f24c0c18b128f13ec4a3898111da279c0c389209303264c4c088fc93b3060447849d3801a007c08f89dc9303264c46684fb1326061c4c0499389f6274c3fd82bf001a15f400f8299023e277478e92cf2862264c4cd89d9122e0a3c17b94af20fa0ce4357935313c93c7600f82bf0afa0a64006811f13ba1dbc2bc8581003615cc2b5801511a2237c45e828f0236420c8ee88e72cd60a240f081b5119241c4832821320b5264e00f800d023e277427d89d3259e061c00f82bf0afa0a643b7800d0af2160400d85730ad60054415828f0302420c47891dd065e06dc47a81ab1326270a4eec6c90ede15241a884e30936140ca66922c938f109c216890713aa24724a3c9471ee254ec4ee494793ba3dc478e8947138e0c4c362812f09b61bb427d87910af215f42c085730ad61fec82b90610f0a061c47888f929ae2afc09e82f326660a3c47e5061830e247282bd1dd2a053dc64ee84fb122e266ca31898093bb251c44f88c913ba533c09588bd11a24cbc4664f1d89f656926a7d5fd1181251e39a87910af215cc108864f128e189c10882bf0afa007c2b98015053223440da8f1d1a9e450a78ec1ad1189353e14788cc93bb13ecad288c0928f1e4427d8947025e54ec4cd4947801a007c00d8015128e266c0c3882a928f0c5c3629781112a1fac92582bd128d274e45989d1913e271e0c388a2937b57dcab349b99a9e437486581e71f51265e3b78cf8932715cc00a81b7057e15e400d82890506255c0f0956312d9262e1a8800d003e006c00a89352b3a24f24a8c17d12391fee3fd89170a5a149c4e8492d85fe52fa421c00d003e006c00a892c8ff7147c4c944fb89ce1e44006801f0036005482b878712a226e43fd84fb126a508cbca93ed254a107478e89dd0b6a265c28281851406531ca6b89bd2a22259a27dc9b90a4611ec3c890570ff60f043c384e70a7e003400f801b002a4a94bba84fb11e224f40a081170dd6210c95b818528fa2294234893089f71e4482b87872eea107427392a513721fec0068951003e04841a8801b002a4fb478e84fb10562484189898b2e1635a4451806f120e0d6402f95110a9e3dc24c5c921123e0f3c3c885790ae615ac322860f123a26162fb875b0c4248fa27dc4e7254a4fb478e852308f60f041e787870a7e15e42b58141022e586c27d884311261eec95b947d138e183c4c289e913da268431083130d8a102a4c2c1170a46135c6e5814105fe4fac0af83d72152262c3ad8984938f5c2c6b4818511591fee1e0895109ce14fc46f88bd118211ec291814127da4a9478e88ed11a213ec18987fb05d223324dcc9b92c2223624dcc79120ae25444dc96111212061445749b98f0e139c29f800d003e006c00a92a526125c2ca6389cd1266271c4e589b927da11ec26b837d1322273c3ad89d2a0af35948c14f5d8c4222427a1d70b14053c7637686eb13d93c4620e842d28be239a4c9c5210a36264a77cc35909ae554404e81392d8527163c88427083a2714a2f89c09d5b0a3c83e4d6988ce517a6adc05d1edd2756235945e93a704bca0e92b293a30d444f2959d13b1264e1a8800d003e006c00a94232b3a247a4bdc05f14bd25461a8800d003e047c199490b8dea236e2a5814928891e464c9897b1ab62744006857d003e15cc2b5801511b6049408c84d71216275436186af27d620cc3c88951036e06ac9f99061037a415a485c8db255e242c4e94d65ae163d0a6add2bd13a6236c485c1871215354603581049a9f353c0fc81ed22d5353e7ee81e31f91352e2f495aa9a8b1414b024d378cba197c32a91ca9a6b14dc98792e906a2160a697c53725d134b618486149a5702440458ab49a53059466445578a66155a691cf7725d52a26273876d0dc922461be83591121287e2d397028e03147c885943e8a9f034c38044a98316280a069d611151234a402a854f06560cbc69b86ed01a612a495e87870b6a5dd450f8d6d1a62352c6ab8d6517ba146422786c50bee023485f8d6089534af46ad40d3865e0cac2a780551a522a2469b830d08f6034c69a86c5095220fa531c4e5254912a637685410f0e16d4957977517c614646a88d5d089e05046b38621078212a241fd2af1af1034e23d832b0a9e01542928a63065e0cac2a780551a522a2469b830d0eb6034c6968f112ff6348a069cd290dda2a242a7832b061a20fc2fb875b17a628445eb86c50f0e5dd42278bdb0e26034c85f483f8eb61bb42a0814105fe52fc44092d7107e4acc39f83c11a56186c69787872891) (q (ReplayFast.packedGroup 6 0x8440d997c489570c941edc28306990f2e7c98f9103ee3e320b6c68f0d22157a0b1d2f5099a4c6204fd45927ce4dda02ac351001a15f400f856b013e01540b688f102c62a546b4893312624abc49f92bd126a0d6449481270d861abc08d909e82a7027441188170a560f0429f83592aa2586c0a983da82c705b404f805509f624bc95889410f2215e42b9893b0c8a1884b08893b256225043c385790ad64abc49f860f13a2058a198c8c5114d05b68c18d6500ab015404f95ec8253023c808409f813e1e442bc85730ad604a4273816d27da1e1c95285b50c8a14c43078331115e22e445b898511690cc60b68331123a0614473433182da4fb41988921030a23b2198c7910c42139c952856b0af216d4298860f001a15cc9f68645002a01b4a12901701c23e020b6cd69152a13ec3c8800d003e006c00a9795257a10740b688a3120a242448394232fea135404a897b117905b695e800d152a35a40b084fb0f22007c00a816d1352269c4d584d511aa01bc09088a482db16d428c9795083a4af427392a50f0635a454a87910afa15ac98686c30dca170c0b688d911ae23a446f88cd0d5e0e5a0b6c16d022a045c4be416d830a22bc4569471140504a604f805511c657e4459409f80aa13ec3c885790ae6005404f89af02920c9c95894d713ce266c4b5864f036a189c8ab8954813f139c984809f02524abc2b5857909ce4c24b85860f09f61e441a8857327da1e1c4db864513d627b4a6383cb271244542fb923682534fb44e7409f89ce4c24957970b09f61e442bc85730e6a191404f89cb139a26a44c883270f0e18843ad9389246a0c744b2409fa55e15ac2bc84e726125c2c307809f271226c44da86210661027eb85816d255e15ac2bc84e72612183c04f84ab025226c419889b4895725b44b883318f0e17dc0b1c75b247d04a6957856b0af2139c984970b0c1e4f64094899d134224044c7875b02a904a61a8831d0252544437386e911b614bc19389db06b2489a094c9bf13820c9c2fb9230813f18848b040558252264c04f816300aa0cc40a48791078215342bc857d0b0215cc2b584ab096227ac8ee832729ae05cc4768973012a136c4e493fd2a5912c69c4905689574104a33433189f6003400a89b711aa0cbc3b78cf92f9253fc05a81b9129a2584a9189d50512269c039935e80ab04a44c9809f02c60cc43c884fb09621cd42108351001a15e400f857300aa44bcb05959d0ef626ac4bc84ab134e275448281270c8a411202ac54b090615cc30d86210c4e26c44b08055051202d4a67826709e713348f144b18a9a14fc1a885790afa16042b9856b23ba1d744d889b513aa0a24ace89a7135625e426c84ab0c4e1cdc4b097bb096112aeaa8811b12090cc639a81291326027c0b1879106621d6425584f315822692255c75d0eb2052431394d7095513ce3ae85790ae61d6439a80152712193c0da84ab064e2b048ab895889572b044b84331884214741e088c112161b14b2686c5118212ac210851d0a7e188419884db025e154c447884b09e620d41be938910850cc646084ab12a213641be84210a3a14fc2a9888f1096213c27988212b4220e404a812b27aa0cc4464495191ce275446b490b89564e244af48c1861a12ac210851d271253f4464809509b6154c4258821080e56843108843938e258a255c4210c4e12acb27830d063a53f404a84071096592426d88d08957108428e84a50956154c9fe939c82c713ec3c889a910864e244c8905712ca273c313831d0d8a23040b187411132214c2a984db11b123063ac875d15822732421c791085a26ec4ea89ca82c7153428c84ed0a3e242c4f2409f8252058c421809f02fa242204fc12902c6210c27d88c1231d000e04f8002918304a40b192b11086254442188c102fa2482460c791221658040be891e9087153427d879106a200342bc857d003e16042b9856b126624bc49d91dd256219144a0910b0c4224fc4c5959d0ef623044788121022e42aa0b1d0a10f2213ec094899313aa26ec8f7817d120a05f48a1892113aa05f4483890909b20df40be853f2c024184915884b104256840b1884325ae1b1496484f3106948ae26c95312b2627328f7c9d509f61e4430d91ef2bfe24cc498851d013a208442595950eb215e42b992b10c9e25049d2875d127d47be497918f82fa24128a1c6c90ed65c62897c51d07825634542873b109612942a949d1926617dc49f499393262742885c51d07821ba4ac74129932604a44e849938316264a865c785157d416e8ee891c9e231884362873a825313ec094890509f604a40c388d4938f27544b6439b8b8a0e6a094d2b1025215343c8800d003e006c00a87fb1e22432c4e3892110560c7c362910b0dd2416a885d601123d432e0be8f119e224286af888f0a08b046c85549c586a2003400f811f12df14d4af941298eb225bc09482cb8d920b2a094c57d0b0215ac2a685790ae64774788973d025241849d7875d02fa24fa4b7cf11256215f42c0856b0a9a15e42b991dd0c9e25bc4f58941025205f4830496f8afa16042b5854d0af215cc8ee875d12de04a4b97496f8036005406587910af215f42b9856b127e25bc4f480a10c4e11944e290449e231e441aa8579090615ccb04938920ae193c7889061030e23a43ae88eca0c3247c3ae8920934b26843ae89a49e23) (ReplayFast.packedGroup 6 0x38cc96f82890c121a742cd83f286cb10740c387450e9a1bbc37d904506ca1094563905785125eda822d3ed02f241121b2c98f0dee1bbc288850313c638cc1b28e18a08b1bbc2818cc32cf24cdc652842b14790d961b292dea0231bbc5fb901119024fb45a081871b5d4046377901117ed40d60048070a02305e45a04fef9666061c6c34fe182460a6a0d7c0470b5a08740d74fa199d60a3c6774eb59d6a45327adc11915c93d662968141267e4e8a76ac01f001a0d4408f95f29da7061c5ae4ed183724552767d26d0b4e5c92766c22504564542765d6a70c293b2681a922f22ed3b167a981c5236d3ad60e590b49d3b048ca15425384a65cda749c24f2e6d39de2cd945a9ccf1b6c3974e05832e121424185e926c5378612a82d52a9d096612c95c485530aa474e8f7b1da6378415496b91d3937861548e9d1bc206947674de19d260aa474e926d1d9a122c25e84b31bc2170c1dc8e671d9a0e4c240813916d5378615496131d39372e2d697229b1700dc1bc4b518b2e1a242ee4a89843e5ad24f6c5b315110d7e1c9835e855327b43558b510a1e143428584bf09fe0cfc1a583451d961d44176893b1daa1cbc7648707055232046db83191b1535a627f84b30d1e512a4f6c9ed1da6273476482031ced27b64f68ec9068a2d426b2cbf5022e36a25a8cec503f239da544c4850906165ca194a518d02178c32449cd8e4a27324f6c20503d63b424f2c4b32451276e0f28ffc93ab27544ed8fc303e63f6a4edc20903ea45a24eacfe522e207c48dc49d193a207e410081e721a127464e88faf03c63f424e8c1e903f63e824e7c1f904023ad24e6c59f2e39272e2b285670c8d25c622084451c0d25b600a801b018525ae26a932a92cf259c21e84391545259e54e84451c0925961c8979c85c30b8c1704963804a039403449259ffe4404103921c91f3589c7ef48c99192473c33191d09193195432b91cc91535a5404b96ce86e30dc4a0d97888893015422488a9119225ac22c89ca91932324454896b00aa0d541a98415016e2492454c05514b6112602a89cd139e22a44b284490a621dd42ae48a9939a4abc4b689710bee15ac2bc83cf0c1e273c4e6805506a21db4a9e977512ce115c22788f91152258c04683592019273e4e6899b119322a4464818511f12496492817d11f127364b5909111f1272e454818911f127266d6819d1a211d9634394e28e271d6c38945958eca4e0a1afc0290b2900be017835e90770c4441d498586fa261245cc5291171271e3bb8b5093032ab44c0459188be3542083c591020d0e5e29183968fe70c4c3f949c1865e5f224dfc77f274926ee26b8dca936f163cba8465b8cde196a4dac76d278526c63648a889357178cbd849a98eda5aba4d3c4d72d81269612a971093431decb86477d8a661df24bcc35512f12676b03805493373d6402a4993806a31aa1e6c087079917ce04385f2932314d4933498fa88601524c5d5ef00a91eb626e87ac894f14fc253498589aa52324bec5292db925ee291945892f35b7c02a49738eba5b524b0c525287d257e29a969e92ab00e408f494d8ade06d24a0c45d0f0a4b5249fcb43022e2fe216cd06303da3e4214bcf7b2eb1044616c8111052d216642c818b030a312a45eca0315c606245c548b7916e2b145c98185189122de4598a0703122b9a459c18b117921a66278b99030e3972433cbe31aea061c5964859958e061c51247fd915e27ca31ec63d0c5329d431489f68c7b18f4a558bf28c7b54dc314c18b030e284a2efd1a521de07e47f7434985420a9489043238a6a5b4205fc4732c1a11da011c8d90672236c0ec834503be17bc13385e90bbe15dc2b39145042202fc2f883470692065c0118323127e253431481f91f7d18a60fd894c86470d1c00683390c7a0d1419181bd037618a43fe82071fd51ff631482071e023f747f3807507621ce432a83af0d32157c45985511cbd18a68ea8f5b1fca47448e080750e720ebc34c8d37239603a45664323801a18f410894f302c20c8c0e095590c5209e413d8f31220e446c03a8739075e1a645664629801a18f4335827904023ea47d88efb0e7201d45668865116d0c8e86e90e721ca43ac2d886550e7218a443487fd06460ad414c90d88047008c400803700ea0e2c4aa8959128243748718fa321ce439486f90eb10b2161c1eb886692b306fc0dd91cd040e3f8a4aac93f12a325340e481fb22bd253689c82071f7125060e18fad0402444a49fd0b1217a08047cf40bf832e53cc46d8e8303b2005405f83bc9277152c28b84c102e124d624e830a8d3f159c34f492f9f4a436410090f29253412c7c6820120a9242e15282a1221d23a62108ab891b7065c003801b01020ef246ccf7d0346159c00381de91af5cdc0ec814702e523160c28187155d17fe5a48adf16b253945bf43618b1e17fc1b048c1a35243941509076917b2b140c38a2286930d24957830a917310946f048b7818202d434c86970db6176c185935b08e122ce7f08fab03f640421a4c3492e6e02d445643498672152c0b985050a1e14540a3955503b2099c1418349294a22b645688afa51e06140c58bc8915b4a344f948a582322eea447ca53149a1d74528484f830e2c22421cbf717e61d745fc47ff84ae1ffa41cc33929e51e465dd81ad17cd14be19380b729f913ee26992c08963))))) (q (q (q (ReplayFast.packedGroup 6 0x31f2840c179124d41b684c906d058e4202846c00527c541860bc904582fa05ec5024fef82fa2e2a767c17902f627da764c17902fa2cf275ac2c7231930060c28a2c961b0c3c0d69330859b0bfc0a0828f06220b34b4887f493c7321476749af9d6a3cf24d6c1230d864232477d53d02451d2e00393d2896312c416286fb0e9623bc6fe818716c123be25886fb0e960b149f695728e97140cb84874b058a1bec5af81791932415c45d436589c60d9245dc185152d22ce1a98055131625b431a841a8e970b1437d818902fa061c3a5905713f51d2e37d8af489630b1437d84b10e9631dc9f68fee8e97140cb8482c50df612c40be8d868963140cb8484b1058a05f43a547e5822a423a3a5c4b1058a1bec0bc8b5e8963054c16283050d92194437b86f90dde1bec28a850309625c244d689af19321dbc4e0832f25fa265c5af8db90372061454b952f29ae02dc6a0864919de15942d981ad0dca1b0c937952510020d140ce90b486cb0d9435f86e48963054c162830502a61d8416286fb0312061c57a876f0df60cbc4e0899713f62d1405a81b9163e2c3413a81ad22aa0d1489e444798ee05e459942c58df60b1456d86fb0dee0a4c0a9844705f25f5c16288bb15ca2b6414786c90ede12c4573876123ca1d2c3a688a115aa50ec5708369085a1c04571474b8672265a258c2c5088e5f5c572815315b20a3c37d86f705260be437c966b15aa12c44cb832f15a253d414489e289630b1456c84472cd62b5414786fb0dee0a4c3a6862f09622b4a223cad7058b3b240a986f70df61f94162909f05f20a4c223874d0df21bec281833f06725c245ef8c05051e1d2a223c6fb0dee0a4c76487e5058a427c3b7850319f25c245ef8c05051e571cbe28bc8858b1f943b781530df614541628bd50316060450b8ba717f60cbc82b817319f2305c0dc80b70ec230445df842d035a09d48ae80f922790b161628ec902a60be43f2876f0dee1be437d85150526111c1978cf911660a3c0c58173037248bc4778be120ae2842477c30f23b64c6c8a048b39b82415c0c58a14888f111ca5481811749111e82282f90ede1bdc28685492042274c271818117662e845d28dd5051e1afc96f965f173e265c0d6913e858b1f943b78ec902a61d840c082c50026066400c800b003a23dc477882b065e2282162cec90ede1f940a987610dce0be426d882d030222cc27189d30ca2147c37b86fb073e0a4c35586bf0e1a222c42993150aa654b421682c517522eb45d5970706c6111a162c76f0dee1be437d8515065e05cc67c81b9245e18ec5ed8c01058a2f12459c6f70df62f745d7832f0526300c450c28f25890e7e3b786c90a1a140c2a489d309c64bbc97486e52a3200ecb83836502120e7c2ee47e58a2a1f94a6b90611166062c45048b3a0c214543f294d70df622cc850c18b142d22ce3b786c928760cb467c836920c214543f294d727da59ac76481530dce0be425484db105a1d8445950618fca4fb43b786c928760cb467c966b1d92054c37d86e7122a3054624836905f2310429286af27d64adc44385f90e211f963b786c928760cb467c850320c21f9485083692e123102850d0610a065c2448a47e59d92054c9f588330fca04643579061213e140cb8494691809427e37d85032e123052830c6fb20c206045d35061acd64184848c18117654186764815305f2136c3b786c928760cb467c86e70ec220b48108369208b0604477436989c6190402a86c90dee1454281854925c621ec1b492eea04306045d74ec9afae2fcc3b781531d922e8c1978cf9208a41845fa876120422f44ae3879122b541867648ba32fae2fcca9990578df61dbc19786ef20ad411637d8be920422f441878be6a0435f5c7648ba30a2a4046a6b863c9d935f5c93e4e4782fe28826b3c1811769054e6b386ef02a62ba437d90110dee0a4c37786fb183230241478bcd0ede33e43778c090df6306428a85032e12312c42c8181176a2704a6b81b92f8a2f8a70ccbb502fe28926b3c6ef02a62ba41978bb503025f5c62549e386721d2e8f091a3043208847644599831228f21b2c59b0b324ba20a9c365030e054c1b286ef2fae05e4661415382a61d121b2c1530dde0d945818745865e265a1b2c6ef2fae576a15bc17d1605054e80886ef06ca1bec5b18153172a14543738b53162e05f458182b7061e2cb4a6b842b8312282215bcb6316a653b40be8b0305d21fd43f582b7031206b450494d71659054e28186e70dde186c3a2836527da2c0c0bd855d2a7a156c504841d08c6115c5c78b7116fa054c5c343658dde1bec0c383651bfe4fb40bc8c9c86cb061c3a2874d20221bdc37786fb0a2a0d94beb885902f2330ca6b89c11aea0a4c6ee87ff03720a3c18791792282479c10980f923490da62b2850d0a065464974801102120da4a1643f3830a05e451e436587e60ffc02a8365083a404417b8187022a1d2c3a286f90dde1444281855d1cba278c21484231c3238cc2158e530a4e135cb8384e91bba1b9414786ab295d10aebbb93c725d90fce0c387450dde0fcc72386ef10b205e466180b713810fce20e85030ab90d9620e8187202204543a2874d0dde140c31b863506ca391c6b393ed266e3cfc65a80c71152048c18a902086cb10740c387450a060d94215841f0aba263c3a286f70dde144428189e3158e) (ReplayFast.packedGroup 6 0xb1428a82b1030e05f445f94d703122272158c50305625c2447042b182a612c4b5f82c5070e137c28184e325de1aac3b786e70db61e3c08a819905fe26644ef828f05620d1483e44df8a065c244cc88e12952275a168c76109f50b3616682c505a2232c1cfc92b11964fb484042d1859a5afc0cb856d03320e1c162815309620bfc37b86ef05a20e7c24486af02361b0c4d6833920d90e7e17f839f0eb2137c470972b11b9137e0cc811509be1be44ca953d13311be6147830f228241f226fc96902f24fb4491439f833205042968503073e045426f828f0df2420c3ba896889bf064c0cc899513321dd426f889b2e8d1be6147830f21061d1c83f439f918e233c47088dd061e4a1cb3842d1828214b43738503030e0b4447288c7119e23743b0830f2d6e59c2166c38709620b140a986f70df61b9c7b8839f059a05f4149818705a22bf4a6d8b8d164e0cbc3b0876f11410b460c386af023613eca44876110522cac6e087f11ba90b361cf8f7109620b140a9850305a205e4166970917150b3628182cd0b6a2d3a166c11b0d5e1b9c16642d1873e048c7b887e5070e0b140a984b110c65f5c1688cb92952322a168c1150df61bdc14982ff02821be437785150dce0cbc168828f1ba6135c41694dd0eb205cc97e86c9132e02dcbc342d1a0fe41c443d8dd31a664fac10a88290fe20b4243dc30f295235aa431c6fb0dee0a4cbeb8aff16522d3c5c5832f051e0c3c08d907e873f21ec43189e3073e5cac57f439f93c6218c1c3839f2e562e4a1cfc6fb0dee0a4c4f188631ee21f941c382c502a612c417f81410a5a2c34147831102625d7c3fc87f12e561efc44088e31652059c1cf80a117061aac36486f70dce140ca0c87590e220d9433586550c7646aa586d72b169d278e431887b1ee20e1c162815309620bfc0a0852d073e1aac0be8af316022bbc1478761061e5062431c2c5030e0b147b8887b070e054c25886e70a060e7c3559709022a0bfc0a089e3051e0b3443149e382f2322a43dcf710fca0e1c162815309620bfc0a086f70dde1bec3738503065e4fb443d8293030e2c344cb8ed5073e138c35586db13c6571c1588ceb030a20048228a868563045417f852d051e0ac43f0888727461c443358663234d2c366b98dc1051e2c34688487b8ede4fb47b882c502a612c417f814110f62ca49f686e722ba2d3a43dcf71070e0b140a984b105fe0504373887b0ec22cac6e09099851e2c3458a487b8df61bdc25883871ee20a4c3f286ef0a0621ec58e828f235e0e7c36d89e3160e47cc0e490f690f70cbc1c382c509621bdc37786fb0a2a140c2a48293114223444cb839f09c621ec36d89e3031216f458589f910024116937952e9ee31f9416284b122ae0cbc9f68f710ede265cae39099030e2c6c5989045161142666938d8119c241161878f729ee3455c9f6863d0eb2455c9f6832f0fca0e1c0a986f70df21bbc28a850302e205cc97e84cd016e5f444cb80550c9202bc2d9978524de54944008ce30ec23382764cec921322bc2756cc0115e1348eaaf90f318e91f961a2833f0fc921d68228afe8fcb1bec37c81db070e0a2c7b882c502a612c417f88750fca348c5788b0115de2bb42fc81d1033a461caa090c89a471bec37c81db05fe3ab45958b1b160e17e40ce8d23058243fc92880090345348e5838b1b16561bbc28a850d0a061524aa08d23220643f40be86af0b8a2ca43ba949c9d5b074418a917e8fcb1bec37c81db058a05e41c382c502a612c417f86f70df6140c3f2909f022a0e7c091911505263ab284fcc7f0ec2427a3f2c2ff0dee1bec3b7918d1d6a0744b3187e518cd21d6beb86ef070e1be49e386fb03b63dc425882c502a61bdc14982c10bf2370443a9057830e05e46604875960221d459f4f7186960d1485586fb0dee0a4c09193ed065e0e1c25886f90dde145428192fd02e205cc266922f0eaa5e1432480b7081a22dc31e91450db61b0c4f1959720ae0b0433486631ee1451614d86e50b3a5bda855c345065e0e1c37b86f90dde1bec28a8503073e278c0b9922f278e26f282bd7470c793ad69008eb523c93cee0ca819704c5375618782e898b31bdc37c92df2a150e1e1c393ed065e0b140a984b105fe59ac4cb863518b237540a085150dce05ccbb5828920ae061c79d5057933225a488789529bab0e1c19789970c6a015437d86f72cd60a4c3b986f90dde4b7c82b86810616076c97e8dd50b4e26f282bc387065e1dcc37d86ef2f6d31661c393ed20ae18f2495c18712fd0e1e1628503215659ac162815309620bfc0a086e7070e457c5798aef221e2bb21c3c503228a59ac162815309620bfc0a086e702f20e1c1479709030e218e6368b0d18bd0e1e27185030d921dcc1b285112cd622cc37d86f705261bbc495886325be4bec6ea8997067e31644f197d10b8220041c08387252545168a286fb0dee0a4c162815309620bfc281812322ae458408a907d051e45e60bc9114a2c30bfc8b08afd15e6046c756516185fe457eb3581410dce140c0be9709169e2ca48aed10f1625455e1628503215742ac578817d2e122cf2855c2c502f2140c8554f3b918e233c1478f3aa28b1bbc37d830aa2830ce483f513fa22a061ca548cb92243139c44d5115830e5c24645510f851e2c32879c311062a3472855c187213f5c2463e5099830e)) (q (ReplayFast.packedGroup 6 0x34d698d8339030e2744184909f032e0a243bf92df08ca11ac22c8055265647cc2eb86e30ba21b5413293730e86535469a854d03024aec9428bab1752018c998c1190f554cae36d931b86720c24144877f26361c9498c8696a6370a243bf8339061249ac98c86970c021ca438d83e32c86003c0db93572d46279298cc5ef1b7a077c0039226a5fb0c2446c52f5a4e24bbe007800701024b8e03980fca5bf1a646de8102a5ab0c24afa52bb830e06045cf496b8a4625aa70dd1291a2a39545cb8e35189a4aec70d52cf82f232e2962d64b25321cc235cc5370de21ae439751e386a6478c02a52a9a55255f40fb81fd1f694aa6801910503f246fa270c74b002e001c29b951909421384a174fd582f22cf264fc63900aa327a7a6cf4d2c8e31b418b8cc49f7b11649544f0ba92e3c2c80081e723153c2e0fe81e51fa93bf677e81c303823c2a77ecefd039a3ef28c3cf011f7207147f149db82021ffc34c49d593aa4b148c381e713b5461e962918703fa3f42962c1ff040207a47e35055a0aa412a949c21d224d4a3e5e48b1302f2317a93fcec924fd4a36aa081a51efa1a5ca9485650ace193a944c4812f214a1e86282c721b14a165718baf0302310293ed23724cf32e4928c179171548de0c3923182fa2bf21d9c4c3076548be0d1922b806a03f2894d58302fa44a24a6c7250e362532914d6e317bd489e8f9810301fa11ac039800f009a077c3168266a3e70764b9b91e7820603f4007800708d601ca8f1c4590829471e98e8c1516be05e41328c9890772ec441d8c04824f002c00e8126929b1aa49b644f389e625344e8516b8c46464a4e8c4f313a245ac5fa49d193a209ec5dd49d193a2479c2798ba3063247cc5fa91e3238d47ce279916ba3e64c748b551f389e649fa8f1c75f255e2fca8b5cba3142605fc56b49d194d227445fc515d82f22e5a894c18115d543ce0c28ac8a0d3061c57a4f4dac8e3262749c11b022a2d721dec0bb07793496879915c9a3b10d41ac83dc94d30ce49a949d189e625369578ec8909f14cc4f292a48f23061c5e844f3868a0c243c88023067213ca3c8c7911072479c184833902464abca2a8d1d109e274453490691e9a18f409c8265161209b466f484fa8aa213c68e4791a55e5154184894d0f2234765fc8db1030e2d0a4a6c023009a13cc195894d03b513ce749854b11b605cc0ba81df0a1e15bc279479190724abc8f3830906721e44427c1d11a3a213c1898b3129ee3602427c123109e41d268ec1d10246079c5348f95109f337c132863c8f23048c4e88a6920d218f41328ec12252337c1368791109e338266fcd2517a2045c58d4a698626347466f826504f229a24e8d16b23c618f24cac9d1132947be0ec9737010a05ba167c6ed03a20c5c1679446a3cf0c249578d8717d2061c59951e384ca347241cc5370d7a138c41c9518894314dc25051e1823604545c851db8402459a8e7d06b239b418c1008f8ea39745cc7ea8201233946ae8d581e703ea41da8d5cf9103d23e628d3c1e303d2447a8c7c1e303f23f5a8c1d0eb22ea07b47f54d1f8bc619ec9444995932a347c10396a49a3f3e8c0f78fc29a3b45e468f83131a3945e618b831d1afd45768ae90dca2c3045c59950d59f66079c86a5055a0fe07a482a515f8de24e4c2f8515da38207bc8b551579f6a43ac0f390d6a28b00cc08f514183ce412289fc5670ad24e4c0ef51158ebe2f7a879d0f3220e078c8c850f383d253e2855c1d104e2418a84fc293052215dc00b81de8a1313f4284872aa10307bc83b507fa0d6418c0fd9048a0fb067462f5045875e155a808d00503f63ea27f7c26b2ab207ec0fc901a9f431d2cb8f94b49eeb5a04b2f4c5d80be3172176c14905d93dc63b096e69de7055c80347018ec21c0267ad53d024d33b65e58bcd0eb62f3a674c5711ee9315e12e928505d9290e5218bbb02f6315a667c6c90ea133366748ccd199e0c4c66e4ce999d20c5c1878cec99d333a418e8cf49dab1b240a987509bab22bcbbe4d3f8ec2346a514cd3f14522bb269fcd3f1a8728a44f94d3f82fe34fa62ad5c118a928a6514817f02f2283a514ca29030a2e7a69fc17b15a534f62b2856f2a1534ee29a84e325d12b0e95982ff158534e6a598c5f2b622e7a586d73f1779278e144969c93af144c282844d016e0fd401b80fe935b26b4aa38d40935b15649df8d3d1a764af4bca970b17aa34fc2348b1f1a863b6469c49a5816e040a4cac9d121ca45c40f68fe491cb54940d148cf9f423382463c33b26a505360ee85f303b6053428b48a1ac622ab40ed489b85ce596225fc4bf286d21ee27486c90ed64e2a431c2570092103407b875686bb163c016835c8eaf020406246858eae1a143a847e58aca3bca3e2c1c5044e12c23a3c9cb2f551d0e35a86a8896300943e2439f832e26943a1438789c6133a1b4c17917a10b4629c83f4859b015432495070c890b1627b84f927020f7a158d5190245054e166832d0a2a054c0b982cd065a1dbc4cb86fb0dde092cbdb4153859a0cb4158876f0d9250ec4cb836902465f5c1cf8387058a054c258876f05fe1bdc37d850305261be4168828f210641fc83e8311227e2bfc3b08b0085a31b9c2818dc122f22d341688b4e8df3045408d84df9fde2bf21cfc5032e120b14166851520223b22158c2b111960e7c16242b1859a) (q (ReplayFast.packedGroup 6 0x37ac1938dc7063a48d27e4cfbd19523d0c71592af1c5a4fb4717875b16ee33fe9ee88950fd6371cbec8cfe9f873f0c5014f439f923d0a7decfbd16ed3f265bb8fc3830a30b27dec179185912fe0a4854b066a4f9425f92529f7306140bc8a030ab232fa7d9c179197d3e867d08fb321fa08247d64fb3840a081c7fd4fa1a026444c10192148e130f3417042bb8dd21b14098831f2592224c44a88830fd61c2415d870e9e9f4fbc27893f0950b188437485290bee0f045428815110250421cdc4dd00c60e6a7a6cf491c9e18946be4f498c46572a78dc3cd0a2d3c067be859d1ef61b9275dc19703320c9412e4eb98332064c14d4ea79f26422c0fa90669d4b3dbc88281cb2435316e8019221161b07d48c649d1a54e1cb24a6c459016e0a24081492b9256232a461c18711850bbe28282ee919f233c4a681f703f240024a6d57b2379233e88190e903fa3eca43ed04b055643a23e6c2ad23591be67c6914120951a967478ea5054a3ae21bccea71d220a9475d4263919e316c1478b0c813f5514aa1407f93a21f3404f828900fe1c944ca407f93a21f34184809f05121dfc03f81230a6e4c3c09185372d7e265438d8fc30c0e182cace930100764e34a17407f93a21f34184809f05121dfc352940b132a181c30087290e363f0c19c9353137212741bc930100fe1b9414982910ae2004400481b72b5a098a1bcc00b06f23d3a03fc7cd013e0a244e884f3132a1ca4184871b067226e403f9545058e4d4c7e186010c0e1a9498e877f26021b944a686a9096e21f47dc819d22ae1be42de89ad238e44a439c90e703ce3ec24d6d5c51d8203f237cc6f90b824e447a6867f0aa242e243ec2c704ca5f1c4d68ccd27225522352c9d10f9a0c2404f8289132a1ca438d86891f86041408186d500924e342e8807300160024148894c80ff27443e68309013e0a24780860b0c024a5c394807f05261a941488571002200240db8339263e26e49c68073020a1a24131407f93a20c2478087290e363f0c3e68289013e180430592970c0e0aa4279931d0efe01fc008801d00120ce49a989b929e64c044a686a9271a17449ab80731f7a12d47d08f491e363ee40ce887d21893ee64678c5b2b7644a243ec19d039a433a03fc07f1f72047a03fc9d106123c04394871b1f86180430592970c0e027c15487cd05121dfc19c9353137212747dc83791e9e4c044a686a9271a4d5c43e800f00fe4b8a7e1c0551c36151c05b97c29e9f004c7a786890bb601cc0824f4f832a004c13180732b5a11ac7a7938c84c70414400867f04c6333243ec6070c160a243bf80af26da21f40a793571f7a12d49ac4fb98f9a027c14489d1067226e49a98f010e361ca4300860b252e181c15484f306121dfc003800b001a4c044a686a90ba24d5c7de84b526b2053c13297c7199a067486290cf038642ba7a4d0c722fa0ab48324f018f9a027c14489948f9b2744184809f05121dfc32880cd24da18647bd81a50346550491796b9006a1a5c0dc833926a64a3410884f30f9a3d248e58f011f92459c15290629e033bf47e147cda3563edc87881e91e023ee47ef8fe3230e1f32878d019054a3fc27dbc1e703ea46a415291d29e933edcb12802d1f9245c48b78f492246163c1c98e769f930804ab0919922563d4410d90f09f6f3f0c7e88fcf1dfe3edc7e58fc904361f328cad1ab239d456e0d4912d98d61cb26e5c21d1b9543c60e687b1031d372e3d88dcaa1a35f341a64e77808a16b4a7545898b1206ba4e8c09f05122744a514221a31208848184e1b86aa478a4e8c77f2f7920ee41d918d03fa3f5a41dc1e703ca400a10ac83b22b60854896483b8426086c8ca46f9993e098a2e9d6450ba659d48df45d3a8de0794875441386a60d5420980548587527c16185d303ca07fc86845d3a1ca07cc86242c3a93e528410282c28a131b6c396409f93a20a243bf809f06124c6a04fc9d105121dfc8f9809f0e5a0d3436d9490813f0a2428491f32c622364091931d13a2027c990877f06724b7c27985d304ca10742358697251e170c70d91c7033a20ec37c892893a30a2497a8309067227441f14d3586a60d5402a8459266d270eb2b8c8b19320c4c66246f385ea0c0460a45098d7a1dfc284409f8efe4ccc18486f3013e142629b930f03be1d2c24e409f8efe4ccc18485d302461bcc84f809f1a6a1534144833925fa47cc13289d107c6077c28486970ade4c3c37186d509fe1f040be923724fe2bcc57a8aed02360a3c4e149d1800e020491345d38512174a379d32b2665174eaa782552631147631985d30d35027e69a932105121dfc56f92ef0de618042f7935f0d2e11ac22c85c315ba2b8404f872d0e621aac29b839715c5027e69a92ef0c024d7c3bf82890bde1a5c9908adf0a3a027c29b86bd261d027e1848adb15b22744147909f26422b7c22c8ae1078211ac56e837d0b861074144877f15c639dc04f839706b20ab497e90f0a5df34d456c828911422bac977860725ea26fc18489d1000e2b6c84f828f03560c4c19c85dea5df4d7c235828925de26fe0ee89bf03bd4d7e144877f25bd4c86b58926b26414cde99b8412a67f12dcbd153379b7a18e42f984149a6b34d4999d2f50efe0a2498dd7bd2b114bd63bf8289069a18049388081020611ac97a4d3585120c2498d8d3507c61a2495dc0810205) (ReplayFast.packedGroup 6 0x2ddc0c594fd1406535c05b8bdd2fe630da26fc083188a2b8c62084db084e2ddc65c8c432a5a212c96b84bf0292300c9588c4722164e5c61b94bb17b912fe94280839972020c25f8b8b09be22f49588ef289bf30b45568eec897f137c9188187084e14ec041875919724b3c25f97c119720c9c0a484df01061d64a6b828929fa35ac0918da71ba63434ae28115251a06b40ce904689bf020c3ac8cb909be2b0451b44df89be4ac46f544df9ca639443ad8dc68107020c65c82bf1caa32a45c5842716ee137c71e8b4c89bf395426f4f438d8a5fca769d63508e9395665c8083146e37d63bd8ac0946f48dc9674083884e2ddc65c853b24fa37d45c58b8f169a020c72a8b8c810728dc19381490a962ddca7e81710a5e13045c0910b17221bec04181629cab38bc5c88e3d8d8a38f459397f3170206242978a029c7b0524a6b8a369beb061c6fa4e2f8ee612fa6faccb91716394c6e98df51ad64ac472a831d0d8a489c9d84df5997249f45c5814929ae5f02175c5110a260baa65cccb918822b8c7178e3d188a37d4a2a8c4709531d7c2548c429c7b38bc65c8c4118262b8c3b08c43226a4a12717ccb9182638bc6228df528aa311c8a08bf09c5f32e46208ae309b6304c2138b771bea300c89a8c432a5a431c4259465188d37d69428cb999723b4c65c8df51c5e38f491b9455117a3bb271ecef3218e48da717ccb9246e431c7174df5830e32e65c58df519724b7c9334d5788361404288872e997337d45c58dd31aae1d640bc8cb91b4e518c7a18e549aaf374c7298b8b1aae39440bc8cb922461e147a14d57884e2ddc56191ad1ca9109eb08842698b3034ca5244279aae1d641e7842718822e2c71e8c591ca605e45608cb898b30f3c2138e3d1aae31045c592b11caa1d6c728817919725f046e98327029205cc9588e550eb24e24232828918b202a418e9513251a26e271ec3cf084e2e2c620917d251e45f41e78427188237d45c58d570eb21bac9288cb91e863954be08c59062e58bc3fa87eb1c7a374a928c3cf084e4944620517d879e109c5c58c411ca245f472992cf1bea4b7ea2a8dd31caa518c6d3517d879e109c6208d570eb21d6c8be8e54a51f394c918c07f2f81471e71f8e410eb6390a7f1c1851719355eb088d569b8f4ac472a4d57879e109c62091c71bea2e2c6ab8dc72d62394c8208e550dd2374c3628fe31ad60c7439e9227912a1fac71ed7d91a19355e1e78427171631048e38df51ca2489c1938dd30246369c08a8e3d2562355c72a8e53060a421418e92309c7b374c6d381490612394c29692b11caa1ba4b7d888125ae4e5c7888d6b297638f2918c1851ad64e245015227879e109c6e34fe39fc65f0262ccfe31ad51b3662c86cc9a6334c450151f3997a05e45c74d319a62061457e51c7ac22471a8f1cd3114053f0e0a0852d1f85471e1e78427238d473e94c9400a38f2e2c6209123235b1dbc8bec1791e8632e2891d1231b4d45bebc793dca2832b8c9818c02a2472e2c72a93031ba5371e5c592cf188134c60bf817b15c51ef609887bc946337649ee8d30884f109c518854d250a371c863c32f121d371e5718c471b8e310c3af91231805371e57190c7188a371c89ac7851e86300c623875d22474c0c5f850c789522b8a167c6c5059d42e6281851107e941969b992d0a0430cb44874fe3850a119405a81029fbf0cac1a64fc98dda1bac72d4c2d971a1d845c748bd80fe22f2518c427146230b27e1d59b282e5d82616cfc91f861dbc6164fc99c5e3f0e7e18187171a1d845c79455246d3f0e0c38eec9bd737ac3af875d1cad3bb65c8875f171938be7178eec9f7b0c3cb174a31884e28c451b4ef3971e1d745c84eed830e2e42518c785146230b66168e2f830e38a65a694e5167528c65188785185b061c91b8f43172128c603f875d1c51244e0a98eec921f1dbc76a48df8ebe4e5a301c6032ea9237620d8054880f10b42034427985a2ddc51888dd11be3114609851f121e244c26d854d250a062c0a48327140605cca6b852f015e025461b8427188610b42a9884b27f238ae9588c46884f2f7460184650512278c2c88ec118422f1c21381ad04da44d246fc18711bb048c5bb8a3115c62d745a688dd25622e4246ecb5d11ba2e3439a9237031205241938a0329ae14bc593864b063a188c779909691bb1b1429088df11ba48dc0c48149064e280c05794d7051214bc59385911702103c5b54c2d985a2dda6e3c54d250930b66e38c2d1aaf0c2419386f50a721dec6ab92fe985b30b491b9020985b48c45714a31946230b47158e2f1b8d3d0e1978ed49c5f1d64a538b91030e311a716d61313c538ae3ae8c451c53061c5c74c2d8a7228c43ac9455185a38a46fd4c2d8ebe30b451887590a7212a46fb8e298dea4bfc18483271aaf1ad49664a319462355a6f5ce590ec2396a6abcd572251371e7698c129aaf4ac46098cff992e05e45ae4ca997222ab45ae4a318ebe1d74a3b8ca9146130b65c696b116b928c661696b11462304a654c07f185b32ec0be8c4296ef30b45bb44a980fe12a2616cc2d1952061c7144ca98f0e32a225fc6fb097d32a6bca8fbd19522ddc67f8d570a9e529405a8fc299ff3d0c71592af1c5a3ef465493ed1c5e1d6c5bb8dc72fea33fc6f54dc79e8638ac7de8ca927da38bc3118211255e38b43ad977f1f92)))) (q (q (ReplayFast.packedGroup 6 0x107c41093ac8ceb1714a43461f86fa107c9bb461dafde07722a1c11b19bd137e41d91be895740cc97b916882ef1d543a984cd02ed129e0ab907288ff0d54459447d82362612213d2fb28010e6e282816e86b75ce46c042f989d21b9213bc0b72da5083605b9398834310a41cd40d3872a39da04ec67510da21bc410888327360682041c09105f617ec0e88271041a1f3c3ea87f1103a477c7de4031865a5e32001c42716ee020c04e800300621e244328c2101a65fc4bfa930b188a025425d855f083a11b422a8a03146230da069c09d010600c40698a5b186d034e2138b77013a020c001803110ca30849f68c4718261bb40698bdd2776300a069c09d1826020c001803110ca30843c493ed188e2b8c2138b77065612a4a528c372cee02541e093cb104a1fac60195e117e21b149254031813a020c01892af188900c604e8c430106000c9f68c47084e2ddc3ad80312fea025460186c504ee2f743119397063a225c9918873186e15640694277813a020c00193ed188e00c460186c50292310c2138b770bee1ba43ad8529271252ec5018c37011e42fa018c09d0106000c9f68c4718861d6c2138b77182600c45ee93dd1126220ca5f82f917e1034eb658a0280630274041800327da311c621875b0062020c3c3842716ee02746218a030106000c9f68c470eb612a4bf48c3680630274041800327da311c2138b770ab2535c61b85051806578493293f51841000e04192af013a2ebc001827723c5000e04e8baf23c602740018c13175e020c069828317ba4f6404e8bc70106310c571842716ee308401884352c5a4d941cd40d3813a311404e8c4301064ac4623842716ee034c5ee92ab112e209cb16803081a7109c5bb809d1886020c9588c470eb617dc3c38c43084e12ac69691d504f62f1a001c09d175e478c041970b010602745d793d9013a310c6108c450106000c018cb5d186d000e1be842716ee0f0421a809d15c613742fb81430dd614a40968911121a2f1c031839b0b8a20343d692b91042150c253803106b64f2c23e847f0c3a187c001409d8106109c5bb809d01a61e2426f87bd02920c9cbf897f502e221945c7809509762dac2af841d08da11545018b8114630f049e58823102e22e23dec4df0106034c6168afc89bf5f040698277ae16020a0aac67f1e1d034e0698a031fc6109c5bb80d314060234041809d02aa5fc40a493ed0a5610f426f8b8f0f7a2e445a685f70dd21b1485f8b8129762c9c13b8623063a47ac33a44dfaf82034e04e808302aa109c3c3814929ae4fb42ac864b01a60c9c92684bb2fea5fc45bb855f01f2540469680911586405a0aac083255e0552069c4df01a638fc3118d6082ab0274041842714622bf4bdf8afd02aa2e2c59347bd971e4ac43de4b8b971a2ddc5c792b117224aac44b88272c5a2e045aec4572f2905565c792b10f7a4ac45c88325171e2bf45c68b770c2a05549ec8b6a82ab17dc21a81551702115c05c90429677113c2af4a31af8228c4041817927b23282518c09d146205e465e8cbb0eb64ac465f4ac38bfa17ec72b4a3181061e1c041809d084e2ddc9588179197a32ec65f81551966251e22b977489bf534c72c415588460552254c32b01825292069c6270c4235b204ec09d255e020a04ec083128e12a404e8b8f1bf24fb47e48759084e2ddc2da85052f82375c9f68e5b0ab2531ca6b8e411c264eec6b7409d810612a44a3842716ee027406984df16b9034e041886527da109c5bb86eb14622e445b585b514b614145c08b4d2776034c0b8812b265e2cea518c4df010502769f687bd013a37dc3ad8dfa8f7b2e443ad8b8c813b5f0437593ed0b6a14143ac8559298e535c8e387bd1cb2376470a8d71061e189404e8823265a0ba46d547bd8eb63102254c4a923e512fe364943a8953251c04184a9097e1d6c5188b8c8953020c25484bfae16280c26f87bc895333fc2548947097e34c23dec17b15f912fe3ac8083298e5dd422b84bf15fa2e445c68b6b170226a41968b4d0f7a2c9a25fc7592eea115c375842716ee12fc7d983c10eb25dd420e85b50a0614aca00861b094e205456185f714612b0e3ac9775083a14ac04883de946305e465d4947810628c44a3970b1586020cb8597c11c512b0ebe08b5c928f020c4a38a3127da137c5c84a318106251c9f6842716ee28c45ae8b8f17222e345618b4c9463020c4a393ed084e2ddc3c385b50a0a28c46fc8e571bae396c9598897104e5f049f68e5b0ab2531ca6b8f491c8202747094a318b6a1414bca841d16ee2e2cbe086e90b6a1414bca841d0f0e4fb42ac94c729ae31045188df302aa378a620cdc11c7e38449dd8d6c94630bfc56194bf256a28c25c5d3ed0a5639646fd814105fe1bac7dc94bf030a390c4408a03094e535ca6849478106251c5ae8b8f15fa2e2c5c68c2dae16478a5c5c6eb05fe109c5bb94bf11021fc45a6831105d22cea4a3c08309be5324be0808309ce1e1c254842716ee14acbba845702f2325c65d8c8919660bfc2fb8ac3128e32fc77a8a378d9222f6acb8ee689bf5c2cbe044bf82f232ca254c13f0282325a041ccb90106310457184df155a311c25480831972137c5568c4715c6310445e84be89bf020c6208cb9188a137c3ae8e2a89bf020c213853b15c6310465c84df097e38bc62388bd98061b141938149084e) (ReplayFast.packedGroup 6 0x8545c192bd1d912e0ea36930b09764af46d88daf1b0218f437486c50a5e4e246cf8d270c4e1cec4498883158637443558d9710df14d4a8c44f7998a514466142c5ad522b8a10ac0bb022a13dc10a812317060c241a3818510de05e41628339068a099484d907b106e09b46664b83861602ec10a8123000613dc08a834706720d140c28179170630846618b791989308683d94fd271202a439ec73d1f392e0e42c8ac916f31ba44164215817613dc10a83090a6e138c35e9519067253cc0bc82c5858a331210ac21509c6120405d84f7068e0d1414b8b79211a52640bc8c5f033a43ac75f827b2cde330486181c30382446479b85db2aed2de608a9059169b05e483e48e182f2378a10ac30b064e138c05d84f7068e53f4470938901520d14ae28297169a3fbc96c9157042a2db60ce8cd6969b43ac7f58d312305238618583270176045427b834729fa51b42718345052e0614526819d20b243ac08f8fef22ae00cc6a58f3710630704861481d8c42358a39ec20103ce42a496c906e89ef04542738787255e4af4001812309ee5c2c984861521520d1426844f789ae1e1c08a9611030a3e740488d2b28a22aca268cf9d040241ea252c4f3061502ee05d8d1d16790b1664594e5193102ee05d8d1d184102ee05d8d1d058a13445a784f7000635ac29387850ef62e4c5ca85f9094913de27189a1172a14b425285f90bfa2e4c5bc8b130f0a14d40ce88e52209134605d8d1d058a2d3c1848b950a5a12942fa85f90bfa2e4c5bc82890f0a25042688003290a5142268cb13033a138c14b9558894b1ba438782bb11022bfc96b9389094904762b4811c880b050416740bb9a3a28140bd8d1d167a101468e8aff01762de450282c5172a1ba46e8888111164b5c40e88b9170630840a494bb169e129659484a3863a4ffa05dcd1d140a05ec68e8b3d140a2bfc05d8b95080b1dec03b8309184102ee0458d1d167a0b1429686e90176000c08d94511ada1abc26884a3094a5214440888b1eb2208496b87b910622d7c39d815f09260c9c98594fd0c3613dc1ab84cb169e0254b418b831e2210145c9841d28b902ee0458d1d058a308429a84e30dd214b447088e3064e51b4a7e9519169e025435586c515862204445882125ae1ee439e873b063a186c5948d6f01762e0c191926f1e22044c5c9815f169a13dcbc98b6c9a3b0b149578e290f0e38ac5a086e92c222cdc04885fd1ba2222c767881d257a5c2ca638003167e347459a4e2b8f0e584471592bd2e16000c09186151c36046c8544e2b8f0e4af40018123023638aa714d2af1c5138aebcd8f9c9c534af400181230f0e584471486151c3642a40ab901a9c37386c5cc85fd16f538a6b0887872e165e6c8018f9d0616046c5a08af1166e1ba4bfa8dd1297a296c04a8881166a1ef459c4e1b8bf217ec5be4e1595e251445814e139f5e0a8c7f84e118c26179ca094dfba2023ffc0f691889bf3067487e4df78bfa406a6f9c5fd28510b165a18b97257a000c08d82c49bd7321488242c589ce0b14446d2a517390b1629697952c2210745bf80910bfa2234162953e90df21bc56440779ad6268403b849c872f171435783969bc7061451c4077ab3a1af403b803b0b4a06ac9824dd98d7a048a10ec54b0a9e0cac1a0965f237e455410e8213043e40fc8c687ff244520de41b8d409baf000c0918117211d374e56785592e16531c7278e631db238826d5c42909ba1b146d54a8588462a126e3c0c129f936ae310837d1e9d08de13a82369b4f38046d88d718dd64b026b7c32b29760304a8e4d6d8d5e2b0e29692a292c351444b084a515862202610cb97169e30845af4d6b9d3a000a6b0c31d21764ffa698d2d91a1b081c8ea4cffa4463b4481f4cbfa35e0a848754cbd80aa02dc70d899c9223022c4884cbb8dd2292a203c621080d32e6293852b16ed32ce210912e99131bb4644498f85ca457a14bd6b9052d1d9607c876484cb0cac132459b8b36263a3c1c3530f0512fe3b784be86bb0f5c1ae49bb8a4e26ea4dbc029136d32a6317862b0c6a01542c14ca1a80618ac317972900aa4a9a64bc31126692236294888c99130c4cb0e4c65832a5f1a623d2450e59263e34997a8905b135c416494fa112055c7fd493fa4da253a46ec0b5164e5e7a3c1c56b0afa24fa2cac5950d22263a3b1c35306aa23723a1c3ed24410d963c1953c85a756741a8849d0d7a14dc27186c926a6500c37787632e420d94372872f0bc64ab416987432d7e160a169c2d300ed244e364876b122621ec62097b4988b015422c84129883138c35f85d70dc930de64f92c6985b518c6e04c21a9ca2cf2601c68724252fc624089910a6a497c9e24b4d88ba2d3237fd3410dfe497c98096c697bb0514a8c4bc79aba37340d68d04971f076ca4f4b8d9b8235cc0d68d10971735646e481ad1a012e0620a805496d749b47974b4d8bb65a4a593c195032e098257ec45f2dfd2b8e7bb861094bf135420f8a5e95874b5c9d84a3180aa542229fc53f281d24fe64f835528a60152488c091155d24366ef8d15035a35da459c4d506b2046c92e93b7091d225e90690fb037e452a3bbc7770bb613a49c683bb0d361ad42dd94348a8712242a1486f94ea2a1ca728a9690db046c08b8b3e904f05f44f84825a4aa5a1a3eac11b127d19d66648cb118ca19d465347bd86fa)) (q (ReplayFast.packedGroup 6 0x2f240318ae498f7091c63d846d2ee938a609c908e99574634aa08da72209091e8018247237e32ac0738a209957091c8df8cab2006362e9548201006a06a49104d1d811e30c267fce9d07a648846c5920a9957091c8df8f6f2006038c50d84df2552080491085a32b0a17a430b93611432390c7908e40848f39b468e94bd00ea091a1ddc0d1207d091e8018d1d1cda0dcc7b78cab09ca4d8499284670a0a484c71480e524421a04345922328920edc1dd8a1d0b42132420086172e3240fcb9382471da132ae7b790031a3a39b477392210d223cfc9098cab19fd3b9e7b790031ca20f5c905926d1db3081c8824ed1942228743138a269d3b0f541eb9213074e482a1edc3db200539b668e8c7b86e631ec29986f50e5e400c398859f10ae46340f695412209396e7b791051d4a06f42cb931322a939665078ad300be2f0272bc1bf2435395636a87c09ca72f340308c269ca3286c5e18061183939261eb8a1a9c873cfc65592129c530f5467f4d31a4160f5c0708a1a99ff039450d4cab87aa0f4c6554771ab5240fa1edc0e11edd0dce3b88d3107b65c2ca5e953d06e633fc8df8abf297a38a4bf09003231a2a440e88d5517b138a6a9e903f1c520dce50d89ef1432280c1ac920b27920dca720c6891c5538f619795709c575d1490d4b3b89ca2cea1b9c3732ffd38a606890029ab7375c310862317b50f6e3b88d1d1ab60cac1ed4d5b97be3054602830f1ab537ae21a8aae9bbf377c3259223103b37ac311881c9bd739243128d769bbf391472f864b2446189c6b94c5d9c02377c1878d7695db317457b806115d9317602e8c5c8ee334c43b88e2b2e16219452d8deb050a46fc67f8e289c57313460a8bb1028630146448bf29c5328a403a8a192ca627ba67fc0e720051dc6698966b19fe1dc4b858deb9c7a37aa67fcd312cd633fc60a8bdf062a356e9008c0517be2f240d691552f9a57144249223207e08ac8c64cff9a6259ac6368c8b15fe356c14491bf19fe317c8c681ad1c55356eb358a3918be38a46ad4e3f941e05fc5694e3d818e40fc7198a1d01422842719c09701322f6a717c32d069937ae5d08bad141a031c6f54e2b90924552714cc5f191631b47609378975f2eac5d48359175d37ae04d903e9a6331ec9578d309bc70d646064dd798a22f943128c3e9b8f30d41ac8c289b4f07b48014d319a622b946b6cc4d182a30149818bf29a6331ec9578d3099ff084c10b821919fd352e94a81e09a6331ec624963117be4d4c19f91bf04ea2f2268ecc2f1442023c80148bd8d925d0445e4caba4425a349054c998a525bba63dc6151842488263aca270c462842610cc21186217f46274c218bf217ec6194b8394462b9c5a6c17f1765292e5128bb502fe2ba24eecadf175605fc50d48e18b0e5e9a43ac8e110e91d0e2fc85fd1c71158e0458091156513de2b485770c210cce46d83e28177415483f81e3210101de10a821d09ee01dc05d874b0e8502ee27b8215211e055c801407780ee13dc10e821501760ccc0919003011602442b18a7514de3cfc1f6959c8667375c19989dc80ef13dc10e821500ed1d0e80185632cca441495481ed05062d322b1d2210e5a081c6f542eb878a49ac93882ea89ef1dec10ec215017613dc2b18dd70e864af452591bf043a36b413d8ce0843b13dc10a85630176375c3a192bd09c608747644a4b9b5e36c414182891a4e36b431185f9244648844e592768e871d0c4eeca750116400a3a1cf3f127e4414801808b0122081c0f6874314de48848c68f7f08c223be2f493c6866724fc8828f3f0666400c3a1c08b0122081c3a18a6e8ac7085427b80bb022a423c09188ef0ac6292c2718b8313ba4aa25c1c74b02463bbc77882831706047cb8f81a3021a4414982819d13921afc24a8d130bf22b8c9104b838072400c882820703da48845a6d2d92319292e2b180bb042a13dc08a908f11de048c14484e3043a27745a6910493bb1d2c091926d190a599401c924725d2277408f971f24e2140cb2a8e6c843b0a247779501043a0d322b1c0bb042a13dc08a908f11de048c801808b122226443c99105033a293227bc78709ee36bc6d886e90f0a36b4525888125ae18f476487851b5a099469393971b0113de05d87870ac6000c26b817909ee085405d8787022a158c09180030f0a0d2c8398b8310d209ec6894b838176135c10a94d928a24b2c1938da68ac7158c05d82150f0e1e1463a874b2d7e05e463d86151706330c6558c210e792e0e30a834b170656244ea85670ad600e493880ae98f731d43c2821513220d2c5c14c758f0a02ec08a82150f0e31d430a908b18f3308443485fb1c6531d636b96e0984317e42fe8e30980300cc4f1456381761e1c3c2818511c2216445b8ac90a5a1ba4b7d888125ae30042b186c529b9300630d86230c4229846b78ab697071e4cac496f529451cf60488ffc867b413c84582071f25085610a84f31706000c05d8117042a0cf439e8db102460c2c6c0863d1d920c9c0a494d729f6426a39ec003022e149c091830b0e7a05e4b089795180231d46408c8318f25c2c22b86c50dd202442fe8c7f217e31ea39ed7f52f2a58440c28c21271202a407c873d20f5308653780911f390cf61858215067a1e1c6d88daf0dd21e146d68a4b11024b5c6c086e9272e4ca47888d2718fa371c6cf4b838616) (q (ReplayFast.packedGroup 6 0x482c3e383ed0f3e484c07280928777009406783ba8b970f6c90d8287004e0e84ab48f6f00020f3c936900324165d1403e858b100631ec06680cf242640fc348824305150f6e0d283a1804e0a1c88283a1207e56a42e343a1a20a0f6c90d83a122aa06fc0139223050e00041e795bd0f8e1e7c801807d00564a6a1d0d1050b8e0f6c01382872b5208e481f90031d82486c00083cf1ede3a9406783a1072a5d141f6921287b744142e38001050e009c88283db22aa1a2c91183cf2b5240fc0238231200601f401580d101261e843ce878d0f4656f405381bd07fe10047b7921301f60ebc37180be87b70f6c2e3cda72319009e01396131d39009e91192211d3a009c8c681f52005009e7b79221050e00041e781a722aa069490d8587038a49b40134593847a163e07c828a804f3dbc013920a89935ae484743db8472579a1ddd5bd2d12024a1dbc0351cd10e86012807b2e6259fc049435d8dea399a143ce6d04a7550495442478402400a033c2e104a5009eba297132d9a377a000c001004e55a40338001200601f4882835d2426091c143921b03da4634ad4903f01aa352490585a12f56215c91183a908020a2450e4287a20a019c00082872005091e000802700ce400c12397a51da2482c60e843f071e390c618435da20a00040138067200609ac123854d083a1a4407d865908ea0e8430a835d1446286c0f6918d2b52215c2cf849914063a5c428887323d2186c6ab435d80ce0004882900303da4634ad483ba8087140428892910c25009e7b7802720060d74909804319fe34c21aec00100ce009c80185a32f56488c7b786912b0a1f948c681a524360d741c5926d076e03343e29155035600140db43b780ce000434880270b465eac123854d08ea184c2f3963506ba0e2c30a81a5243656148c6900324463dbc9fd84b9273e0f6c3e28a2322aa090c63a435d80ce009c00085a30d221f940d2921b0c26179cac2918d20065eac9118f6f048e15347778ef11e4211bc23c9745019a03e43e2841b22aa12dc26487c0804f019c00091052006009c143921a804f3dbc013921320060394033800100fa0e54211920b0b42172a143c68b050d009e7b79105004e019c000869120060d741c581ed0b9652dc8c6859f0b2e56a4912921b1d4a40fcb9887970f865d3c2c993052486423a1aec0670002400c34891051cb607b430a918d10ae38ac5e042878b2e215c038c1ed2319019e95495410001010e790920b07a60e4460e4001a442400c73680432426000474e8dbf1a6100060218f6f00e23a74000926d076d00067b780711d3a0e2c021921320064884698859d01ca00942c78c7b136e000440581ab0f3600e4714806680e34884801804324260f547368247050e307421f8c30808739b48019221048e153402180fb1c22486c2c380a5220a00d4ad3920b07ae286c038838b06ba20240fa88611dd246342d381a70e5a455461985ad0bf2171a038c07100920eea052d003040e4882021ce6d200648847b78e9d014a033407c903f00f6010c90d83731a61010e8018e6d014a03e481f807b019a4884021838b074a482c2c79764808739b434980a501f240fc74e90032442091c2a68f2108de482c1ff83d700850b2e1d28f20814b3a748018f6f2442029481f80cf14360f5c69840a59ede39b4165921b014a07148aa876584865712052ce6d048e15343b292230596486c9108587014a0e2c74e90031bbe2174402835d1a6349b490540a59cda400c91082470a9a029423c42cb9ede39b48019221048e1a4c16583a51a613a768018ed9244139b68019221040246fa720c6892fb5384634983af0cb109261248971887625c2474c8e91561377e32995be8b9744147b781ed2f56463491185e92b52215c94e903f0ca2486c752858d0b565cc4a7485ca9b7f07d477495e3231a159c90d9283207e362e03d8d4981aa108a67fc357034a0eda63dc0e507a6200a3b8c5b326f5092612484392c65108e1c784228cb303ec23c442387a6162c40140a58ca23dbc14392130d261a1c052922286e7161c1eb9766814b486c7b780a50b56161c1c99715101221842e3428781ca0f541b98a9d050e33dc6a4820703ea44148c681a722aa06b46df4373872202969058f211db101f603e807b0ee24632021c07b1ede010c066802501261e743d180a502ca5d72165c54d08f2484c07283d504932ac421f8a9c848f31ec61782472006362c1248bc9059646fc1b98c4908d6484c1e9920b2b0e486c0e4926d22090dce13d8bc8859731ec6178d8b2006092474e9221048e03ec07a9213207e0b2c34092230752100461c42cb8492400c63d8c2f048e03ec90983d32416561c90d8d8b1d3a48842d08cff06e6312432c92231342567a124cd8b200631ec617824704920b2c235921307a6482c93692a88597092463d8c2f1cda3122124cd8b18f6091c1b9842308d6114c07c8c49187240fc6ef93871762059490082cb0492313431092229bbf30e45ef8ddf0142529c5d84423a00631ec617921307aa0f4c910920b08461a2c5e4926d1d49108e63d8c2f2006484c1ea922107a6482c2d08d8b1892108c61c97ab1c21362e8018c7b185e091c7208ed1242603ec6c591be9da30f541e992212f4a482a736c5fb09be4aa4ac292209c871a2c90d4e4198f63902715c5a50b2e38aa720cf6f1846) (ReplayFast.packedGroup 6 0x1d36958870913aa4ac42f781e1000e5cea384d49f0bde2e3a317c3e5005a000431786351742288c341c273179518d62d985c913a918be5f08be30eb62f922c5c5b30b910f9601683e501bf037c4ea43e587ca00b4b8595890b1618bc34e968f08ca3c8424289d48c5f0f942c5802d256218ac34185db13aa07844ed85ab801e001c039458b80020f94b858c7504da31ea242c6350d9218ac2a48ed50e9a12142d38c410dca12cc2c544859daa1d340c986350c56152465481ab090a001c2c586b70c5d162eb3d853b079a1c246a543e5805a0f942c58fdf10161a742338075173e275412884230b552e7e71f8b9e90170f940d286cd0059162e01683e50c6e00043e18c7b2b12096c34195e30b590f96016880b0b1618ac9588b8f2b8e0f944d88c6b000e19344ea458b90162a5401695892b8e0f9434e845508ce01d42c58bcd17722f3c5e18bc1178a5f8c5de43e5a4da2a5400086830bb61b6caf18f3f0b5a0f92405c02d0002325c31592b10c6a2e3cae38ed5065e031c69c81a510163b6a64bc7c318ea09cc63dcbcd17921d745e74c7597c62f943ae8bde8b5b1e742d6425fa93e17bc31b825e988b453c1008fba839307240dd81c321f9072685a81c92299300e19487fe84bf59045c7425b869a097c12d880a974319ac33792149647299c532875d14c121ee635887a90c313a4430803d136d2c365058a090eba28124dbc4e92e8600d4430487384ae4ce2430cc6b26ad1b3606f949e8c5f18d402a862f0c564c9c1cf86cc90a3003c0ee480b81ba40e40e1902e842f085c8188213205d20262b2864e842f085c949479d81e2038c7fc40df84aa0d3203cc0791eca037c78b4071a16a409c87e8589220500b6404960f101200b403891b92376000432a958918921e743e38c4e901300b403891b9000246ec32a9589186249b42f0480393263d4a3e2c75d03162e622f0d1b307ae3f6a165c3d707aa46cc16591b4805b01c48dc91bb0bc2000432a95890d2e00b493691b2805b167436d8793237a41cc7ed8705005901ee5d08e33142101c6ac4800100e201ec3e287c7189e1e74b088c488f8f49b429c93e90e611e9e3d383fa8f8b01ecac4819300021a6434b8461089611942ce80550ba25d6c83287c30db61b8c3c992f11086578c37d800301da2c8a3e1ca212ee22892127cacd15961d74562407b800201c4ac4807b0d2e093c61887c31446264c3968c4f0f3a312495e85a90006531c9048c250e0a0d6490347c3800201c403d869704f22f2a098c131192d1e8e1968cf88f43570c6bc479f9ef201b2127c07b0d2e00040389589049e2f2c618879f18924af4a6385a9000603f41a68c2504b20d642118f628f3f0004038879f189e1cb46428c6b007a2fd41b086bd0f362b9a3cfc00100e21e763ae8c5102a650021b9cd1706e63442127c07b0d2e00044ea80711796288c13983bb17c2093c2c546599ffe087c7dd407bab12578cac4800100e201ec618926d2b12167400080710f261b6c371872d2412127c6278c430e0a1964903407b80f656242ce800103261a642358c4508da3c8403f975b0df61e2c3c986db0dc60d8424f88430f370464001478b986630bc3ae8c348df72b94574875d15d519661b0848b24110d868458f9307ae421a03dd58924da27542d580ed069a01ec1b045cb98a231243ae8c4e87cb0f941b0ca0f03823eec8a78e49229100b61eb802d09160d822e3d1532292122c82e43e59ec60f94b4b45b19e063da41eb8f628b5b3c0c075878a8b575e2c781458b88463d9c0e18f3c884707340e0914c882312dc37243f196261d7458c43eb9dd63b942458e9487cb3da43828f6c877703b420843738eba3462170d1ff0e0a47ea110c5b90dc6395210cc2210432085c81e41c7838e3cac0e690fc838f07240e38f66850f0014ae94191b006071c0dd8f3c812716ac2d8914c80f70934af3407981e2036481b4027804e42d2038c66b0cbe4872034c24d0699009e89881fb229d0006143802700f601c4ab485a31ede069490d8001038a06ac8aa8005274d0006143802700f601c40d2921b2ad23dbc00083cf200601f4012865922aa011403c83ed242603941ca80932cfe01a203cc001079e0a1c03d80712ad23dbc0d2921b200601f490597450b1603844014071a20a01c490985c700f6009c14380011dde3bc4ad4823f25b2034c81f900300f214e41f880d51356482c211921a80e301ec013828700023bbc77883ef200601c4069c5e30d0208fcb25814d0dea1bec4e5861080f7000474e8191004e0a1c03d8f6f2442034c801407b80f63a7414392210b96486c80181c522aa069c586407b9d3a000414380272442400c03d8f6f01a6064693683f681a703ec3438b0d047e0a2a03dd2210b96486c8018587004a0eec8aa807b2426199407280d280f7172c90d83bb22aa16b400080272442400c01283cf1dde3bc43cd903f00f6033c1b9809324161e841f283eb0f1a063c0c88211045a463490082e12a9d1e6e0139221200636f4586465980b609142de81b9036a49b481f804124165d14b89802910161e6c03480cd01b6300c14545cb850e009c8019221014a44142ce8b0d047e0f6e2f7861c8777009c14383a1848a571a013c28700020f3c9118027074255a47b783db2436172c8aa81c5200601f401283bb207e56a4bb9835f2b5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa2431e8ca1033a43fc7d390fb07aa0782650c8af111d1a56142869525a24b4c721929924da26f234ac72d050a0a24bde89bd0596065c65086950d0e1a4c492833f0e9a5de439c822f121235546af4695af7a26f439686b51a8a1b6c34a954b2aae005c37a8d489c93291c5e181891a011ace28186b29c87140c9f44e3fab0e2422715c505281138a687a8157037e3eea6efc967269a377c0de90ff07aa3e9a6efcf6907aa3c0a6dfc5fd0e7935e67dd8f3d01ca452a6aec94f038a3c0c6abc1571e3d352e19f8ed486e734f41b94cdb99ae336c3ae8cdc9a930cfca6f4d3f867e08a269ed77b1a7e345267fc245048233e264bc4e900e931c671c8e310eba38da317c6c90c5d31ae0c58b9a972f3dc45ca875b172d310662092150caa485a621c0452f4d310632b866324392ef619f8460935f335c3b08cda8bdb16cc3258647139617b49e8927292cf26bc7b245bb8b761052221c44312cd2e3e4ed865521fe453c0de8f6893b7454488081bd1ed519a6334920f0cc64832334c6690cda48521c8c3912422195490743918cba19a490e438f871e0e424d7d0fb037a452a06acf651e06035478b40df81be452a1c8c3951ec50e3e1c783911ecd251e81c81bf204d24267d381bf1ff521ee6ae8d5f0eba3562401c0d101c23c5a1e9c1b30362159400281aa844f3ffc7dd82271f8d096e12d920f07a63ff23aad127229e07d47dd446788ce26ba1e8c3d1037e485c118903889cb5de439c81bf1afa35dc27290fe8e9f40ec7c48207204d1d3687c91fb0de3081c7fa46cd836206cc0078eb08c5f1d3cb8c92988c57494c94c87528bd7450c8e742cb8596453a2f0c2411a7a06da233c467037e071479545a9915231c22abcaa70eba2a8a272c5fd0eba357a1f8c3f1162d12e67a58f6b04563c5a233d0fd1ece06f48a6438789020e1a114c46704524544111918888cf45fc8fe8227228d1186be785490eaa12e4b2f4229845e08a489343d387a6481a1e8d1010462409a165cfbb040e42d212dd20307aa0f447fb41e18aa22e2a083c10722a2449c115902e820f041c76682272079041e8c482312061037e9088231206d00b612d80df0a661cc401685110e5a562422d83fb007a54f4a03402d800200b40f080df04b6041c29987310de21cb48dc880b2b12169c16591b70cc630c4230974d1e421782230c1e1005a096c06f85330e621cb4ac485a70002202c08391b90dde1bc416591b70cc630c4511846109ca5a1c2ab864b1fb627541eb8257236640ccad385a888c300043318c31184a3c848d983592a7a310a165c5eb12120b2c7ed425b81be583c0f08107184246e2083c0df03c246e408391b70d3a119c230825b13625624790899323663f6c7a983d70726307212dc0df020e1a74230846708da07848dc802d2b123c848d9862b1fb627541eb825704b6286a315c1e101be041c34e846708c200b422a95891e4246cc27391b723723f6c4ea83d70bde3074327839310064d5a1edcbcd128e2f8a083c0df2faa00b206fc1e12372000406f83db236e198c315800103c246e41ed91b70cc6041c06f8c4f0e0a4ac48de8c1717ea5ccc9b48dc087b7041c13f862f005a27542ce83da8c5f041c01692b10e11041e06f81e12372000431780df005a0004083874d07c9041e01685b3020e037c0f091b90002172c33491b50d9a16742ee84e9074a46cc36d8793237a1f1e8398683893e1f1a083c0df03c246e400081070c5f46dc33185cb0c571cb435e800317ea2b9c091811920e5041e31780df83c246e4000802d01be18dc36492b10e1218ac8db815324da571ca6691b3226234e40e28f53006a264c43d80731d5246f484691a30e0a041c839462b805a037c31b862a81bf00b406f868290c31b6c371879324da46f424f907323661f1e24580028d0707848dc880b005a276c396807f07ca17bcac4868318d61f1c9368fdb001a00d48d989d11ea60f5c4308e5093b70784016800118ea31ecae39131035a3024605875d1809251e0d68c088c5700b431585d72b1218744ea491b90c2114432748a3837a3d4a3d3c663236d16a60678f528a13036c819425b81a240ca0f0c1e1255e00042848ba103c21cb4016825b123a1af45fa8c4317960f9413985bd03921f1c2d48c8518620d8408c8ae684b707841f2807f03c21cb435e880b0d7600b435a8c9f04b6142434e82730b7a18c42388861039222bc507447188e214e496987092cb61e9a412caeb00be30a2284c50903c1202e0c98197293d1d3639686b528ae16cc0cb85ef20b609ca341c5b32e76275400682728c6b1ffc1dd43e5af7a527a139c1970bde274212dc8f5114609cc22441e18c6a09fc1f280010d062e84627863504b64ac460b8ae703c2312495e8dc1000652a45fa41e1a5622b9c01689d5123a246c2f781e1000e54bc84846838c6a09fc016874d0c6b0f9400086350d062e846278c510dd23f7c5d9834d1b820c943628bf50262305a341c63504b60f94016800119da1b342ce9273298e09ec2e5463584b60f9401680010c9618d45d089470b9518d61f2862f8c6a00b212dc62f04b609fe1968ed484b718bc1f2802d000233b413f8ba104b6288a13fc00107ca09fc317802d0b6656242ce927313aa17bc12b88250c8909fe3e18c7b04fe172a317c3e5000218bc5d08a230d062f82317c02d0c5e) (ReplayFast.packedGroup 6 0x8c4bd3404f94c21d7c533404b80963fe406790368097039406d8f88804f02f40138e6c805b012c027402986be482a013c0bd094e009c0718028804f009c05e80e30d3a1a5c016807f08ca11641a689d52b12569c2f78255090a00d440481aa805b02f40718697004e00b412d825e805b02f407186970d3a009c253802d2b1227542f7891b00e900b6405802d0c7218b4319805513a21a120d7c2172fa5038e2c9802681b3176c03a4027817a129c3688027005300a4688802d030e2c52014cba10f4e46e2013c6d1094e02f434e80292d1e119407180d9229e3cf48a680271e423eec8a4839307ae33da071c6b31da9036605e84a70da21b64014968f0d3a119406c845904e60fc4ac48f2101c627542f7864f0aca1e4c272813906c1038e2d884e481b31b4405e869d00521194b4780cd094e1b64328821107ca0a043ed885f01b23cf48a680270ac23c841c9914881b3084414087db0f1a06bc0c7921504023fea014c0bd094e1b4436c869d0ca200b406c827f25621c24936802901c6095c8a78f3d229a45241c9856110ba2014b8a8fba84af084c10d85a50c6a1d448bf40e399ae061c58340298ca244c412b802881b302f425386d10db209cc44780d919b6095c07180ed04261a743a68f4a84af3d4c0708fda81b302f425386d10db209cc447865104220f9406c80e39e7a038c7dd40d9842206bc02280d913aa095c81c88e1207506be7b48f670b0e06bc78b825703d23d2a1f2d1b922623d4c8db804511c109ce34e880b0e5a1ad435e86bb07ca327c03f9589225a49b400682730c6226dc2384029a3723d4c8db91b30b0e0e4c0148e768ea30cbc19493390c6a085a3a6c3bb069a21cc19387fe8db31b4425380bd005a1a5c6208d110db2500c6718d1902fa3184a808cf1185a2c5236cc3731a720cbc67c46d1817a0694ac446b3865e34e2342c3f1030a223a2d2ca4d030e27ca253c0bd0b4a129c342914f226219ac36881c913261aca368c0bd0d0a44c48a7866b0b4a1b6c359c72d0d66454a342c4a70b4a02f434286d103862e840e4921513261cb435992188da346e48db86632ade264c39691bd0d671c1443446858b26129a1d1c6d10db20e8a334c6d50dc6201c1d1c3a300e9129e05e802d094e44c479e8191084616743c9866920b916ee76281c303823d9a2d2c0bd005a16ec2d286850d665a3c7dd81570d064172359c685017a1694af180268d0b02f42d291311e7a0644211859d0f26417405e8669005916962dd80bd005a129c2d281c30d0a5a3c341894e8d0b129c2c9d5e30b25169601685a52d1e3f6c0ab90730d074234abb45a5abc65622253c0bd005a13242d280bd094e13222ddc0bd0b763114898466982ae3eea2ddc593017a16ec01a86690386264c936973b00ea01b4902921909d2423434190888cd316ec01a8993237a49b403a806d236613a484687c68b7716ec0e181c11ece167437186db0f2649b47b68f1f0d063d8a2ddcf53038a46dc2ce8860894f129c01645a5838607047818f670b3a1e4c6ab44a79ea63f6c0e291b70b3a1e4c2534593817a5622264c1911146436a05ec0bd200600042c981570991164e05e8e9c8b1742340364479800206f40e29105243616741eac79302ae423a05ecd4b01790f264018f8901ae3c0a165d5750c99096e01a86c9192e2a820f0c6c9067e1d4205ec1e104b602f41e482cb01f60b8645b83d5172d0b2e16582e1172e069462083d50506113432543d590b21d6c3b090f318990b8645b8283089a03e43d083f90c96041a165c33f06e6119c36d82cb08f2162a165c9bd116e21a414182e10f420f5416543c983c202f412d83c90b2603ec70895751882584caa589bc8b270dcc1e485930506162c7be81a5139631022c5c9bd08ce162c5c74593851611e493681a52e9111e64de823f171d0f2663883c91ffa17f443443c98b96024463843a5a22a2f9205ed7bd137a065c6a2825b03c2164c74080bd0a721cc496a96f10a1a144472192c52aae1694141823b124a4f7c3a68739072231041d285b7083611da1c8ce5f18d62b3205ec9bd04b607842c9874f0596351405e828307220cfc3a6817307aa0594636875f18e50e46141874f05960cfc3a6817307aa059463740bd8b260a2c23c8475047e0dfc05e83c91da65f7c0ef425b83c21a141b9839124da0fdc12d8c71034a19a21c8c9bd072208fc19e4391859626f41c885cb0d6638ac19f85bb0e9a0f543d046b3859631c412d80911c7e377a34ac9091f751a16bde833f1a8a07844de82cb0e9a0f542dd833d124a0e44315c7391af516ee3a689bd047e08f449283910e9e05cc39c8d28867b17cc32585c91b7a16ea0f0c33d0d0e0cfc67c833f067a1a4c34381e10d2a0a141fc82290eaa336c63a96b92c26357219ec33f1daa0cf2272c87b178e2e2c3ae8d07035a373a1fccf7d0346159ca3a433d85121a540f0926d04b60fdc3c596b91c922314b0981a5161a35746bc41e18d2a0a1414489bd059607843438693124a0cfc3a6862b07aa5de439c8c751212022c53341e183c20a144de85f305961a5435983f90a6a0cfc3a683d5067a1b24342433d800631d42a1812306790f56117822d124a36f43a741e1859626f434a828503c21a1c34989251f420cfc3a6862b045e13920f0c9bd067e07844cb92b12aad078634a82cb050a)) (q (ReplayFast.packedGroup 6 0x1a04211867f0bc6181c305807f294655e40728197114e291c4e3930114061ddcb338a45071e50f2027c4e30d6e1b92023c35306aa2e02017c047009e00bc01385e92c7e590c19681da808f013c0178cf9047618ba017c0272a8200ba020c5e901d6592a017c0d5004e013c2f4809300ce03540e48071005e009c02781970bd2129c4ab8373044e011c98085830b8203f41c0804080e3019c06a84a7005e009c02785e9149e01c4049c08104e501c62f480e32aea49c413392d8808f55e425385850b3e233c0498071226246ec8198047017901c60fc807081ab00bc033804f004e56a406f8233289a0a0c1b980d5082108ce06f804f004e00bc14192d92c96005c04286f5044e352206ac0d507a20cfc8a6902f228e195c11940df805e0b8402780272b521d8c0178067032e037cac282271ef60f9206fc04f004e56a43b1802f00ce17a40cb822701be01d412b860d249e4c04b1e42578c26041c92440df88ce3752017c0272a82037c013802f00ce1a6c22e84650392182c027888f00ea139206fc289009e009c017860b06ee0a14aba92d881273f6c7dd85891f1100be06f80670ac20724284869b0ca2009c027802f019a11ac63d809104ae01062d5835c805f019c2b081c901be009c02785e90c2e0fc42cf85a10b0a1424328888f011e55e44678fdb1ffe3eec7d38ff704de024cbd385930b7e010403a806d10ba0e2c019802f0795164e7dd8c431e051586013804f0bd2037c30b869124920a2403a8377809e009cad4869100ce119c025888e81bf019c06f81c9004e013c2f4807f06ee55d44df4377804e01fc32884e506ed037e0138691009e019cad4807f050a17cc96c9575082e119c0258a47149a2904524842101bd019e013954100cd03663ad8db080cf03640138597009e17a430986110ac2019c2c395e5032e164c1ae8087010a4f7c2ea85aa8b2715cc02a96830bb9158606c8067004e165c02785e9253a184429c8561050603ec96285f325fe0fd435e95988ac3013c03380d9004e56a43b185970bd218440cb82270b06175403a45099a0e34143ae8d0081b3009c3458689009e036495d835d8bd209ca06cc0d900cd03be82689be80cf013c07781910a12009c1b9856106ba165c2f486132bca14e41f380670b0f3aac76b81f91cfd0d76013837301d2038c04085970bd2184c1f1853906b91586072810501d114260778191004e1a24082804f004e142430584e5111d1426344865101ca0dde12b8a0f0122291a077c0270b2e013c2f481970d1656a494e86110ec614e411385830baa16dc07783e7083611dc14192c505a31b6c97f40ef804e013c2f486110a7203bc14192c50be64b644d082d1000e0dda077d5a901de012c07440eb8dea0532033c34d00ce03f2072c50901ca46d43ce8f6481cb03940758f5289cb13941a645099fb61e7478144e58bd249c404080e2895727a44f0875d13d5129e25384aa89935504013404f804e550402744238b76108c89844aba376195c8db44a78cbe19bc90b44238b76108c79e44859f263fdc2459000888316b47a98fdb01ca46d212bcfdb04ae3eea208c7a108221d7cbb144119aee1d846be43e58c0a18349279301074b10442e041079da6041c28085112521089e35a8c46820f184c2f38ed2809f013ca5140e9949e089c526404f809e03a41448283074a041c07c8dfb1f9a154432e8d10874b335c66c89af0ebe500c66e40e981d20a2c02780e9074909a687e82691ff50eae87c917f03da3fd21d2c7a31ba9089e3af8a5281d3013c0138691050a3f340748cd7074a2902074c2270aa203a452643a5887611042178cd319a25a0c66a404fa946013c1f282831a7e0eac19f899707490eae07d8dfb07563f321d2c9db07563f3407c83a5106e53f491443a587d61d7c1d28187165d0fae595818717c10eae32e85511ae5013e1f2804f01aa1a5445b865721fa09a60f69184809f0f94027833f132e0b82127c0330f3d08a61148b970ec21d7c0c58ace8453093c3e28c6a809f009c2cb83e5009e0cfc36d80750baa0eac1d7959d0826048c0018c9107d618f43348eb9053600249b982912a2e1cba027d40313b60cfc36d863d009e06747d38f2b21f2038439c8ac8809f22dc31e833f045215444b3875f225253cc1348be50312013a134c2690182311cbb682951fc111c65648ac50eb62b1a077c9db12ce19742a88ac5139203bc79543e5a946009c3458691050a0a2444b833f0452154453080e90d2907260e491312ade46da0c8c4c9032244c21ddd2a72799091e2a880e91441090e4a3902e81ab454490b81bf2201009e06a83bb0486009c91081a7048e46fa1ddc0d51d39028e0bc80a28487316c06ac02707760f4c01380d5048601a2143c2872e750eee121958884330ff4b1f8848842f086425541c7838e436c7a981cb236d035612189d480f301e410b8f528097012c06a4233846618aa1dbc5650ace21440da4243804e090c11c86cc8487009c1d08027137a0f4c141824280b7016c1e442438776310401389bd076e0f94145824308e2169c39683c919fe093a238cf7d13790f9601389bd050a0f4a1ddc9bd0b3a009c14381aa86c31a74431869685bf153c515427f8f622a22139d2710699097e16f829081c7038c33342578cb21ec47818a891ffd085e28491b481c70eec06b9032817b) (q (ReplayFast.packedGroup 6 0x400c0f683d52209019602d802f22aa3dbc81f8093244600bc8018479004b00bc013800120060094067807d04620114ad787cb0f321e9405180648127009c2cb805b24f2024c92c97aa812716cc2f18a510c8a58c44d54079805e258c801405b805e094c013404b81e2087c025404d9b7a20ea025c66104fd00be017804d0eca012a026c02f009609641a6404b805e012c0268ec0809700bc01380d5012601e405e804d00b62ef4348804b111e2c8c34586cd07a603a206ac0e300f200bc01380bd009a016c06a84610432085c16f8a61030227d206ac0e3111e2c8c10b80e52bce071a03cc04d035d016e0138093005e065402680bd00f21a2c34086910b2a5ef419f86cd0756016c6328c54812702f4026828b00f300bc02680d480b7012c1348fcd01260eac6fd81cb072a1ce48138aa908024d1455e404d805e037c12281950ec6016c02685e1004e55a41428239048201e405e8269075637ec32b87390721016e06f8285042658c406f8285005e091411c824100f202f40139541012609a41d58dfb0cae1ce402d8acc81bf00bc0139541020101e606f802f032a009c33d87632eb602f4083868b0d12574403c888f2ba600142cb81ab0b0e351c110410781be009c01785970d161804ae98005001e06ac4df94a281bf00bcae880df020e084e0178cff017a0f240754107805e574401780df048a16e401385970bba02f40ca8763044e493c08383a92f7a08e40258fcd1bf619740e4c8e91589037e0178195004e165c2dc95d3002a072421395d1017a037c07180ea81bf574c00a859701be0a1ca5141c9aba600542dc85970bba13a40ca85e313da56dc98087c0835f571c0174191a0ae3122098c6c50dda04c2074c26901d2072c76084b881ab0f4c36694a2817b02f414480d4820301a4a5140bd817a00bc01380d502025f3c2a482831eea1b3c0d985030a2a1594571410181aa02f4017802705060cfcaa095e70d9a31946fd83ab04d2195c39c948081d34404813822b2191035606a89ad005d03962f485a30c390356017806901a9037e2f481950b7238141dd84fd044103560138243294502f601783a121a200ba049c0df1e05019e5a18b410eba2cf2017c027005e024c34080bd2946019c01780930c6e4ac4aa740bd817a55a401340bd80ce00bc04980270d0219ec21186b30699024e0498d4b00cd024e017809301d2035408080bd00ce528c07292b1059503960c880e52515035608080e90426024c05e8067004e168ca2687930d924ac40d5926d006a25bc2208a0304de06bc06a962b0d861bdca6641018126019c017810104b6528a080c093004e168c0d58035020903a6109809300ce009c37794550a721cbcaa086db01d20724080425b869a300c081425799be150c08c8ad48427019c9588093004e00bc10992e701d2072458a8cf104ae28dc68b84e31a1e338ca548dc084af515408042138b464fda06ad6210b8e084c8c090670916462a049c0bd00ce009c01785e32562035412b809307da099c324847709d25d0c12d95750c9a528a133c5e3081a496403a842301c629040ed81ae81271b242a480270bc611d445e974129c618fca2a86e52b2e48b40498267254d095e03380d5017a009c01785e304ae113432485651daa024c3594257817a009c017927500ce0354013802f0bc6103412b860f0b4607244e08d3884af00bc03392b1017a009c12b954f2945095e31f85e30b46095a137ca0314b2295c4fa8a652952295206ac067256202f4013802f0bc6165c2d98649081a03545a883af24b2183ca2a82570322038cad94267832e06bc4a14257832606ac004800d052218ec95392f881ab00bc01385e3017a16cc324845324f102f60338027005e178cb18832d0c86190405e80d5049626ac30882570506009c92489c100ea119cada425780ce58c401380d5005e5eb44d582830c8611dc36482f881ab38bc03340bd8bc6064c2d182cc80cf009caa08067017a00bc6de94a280cf02f401380d500ce090e91581a880cf019c06a80bd004e00bca51819702060d3412a864b139633a44ce844d10d50406ab58d1081d303a4338866d236d03a68da866f2419035605e8067004e040406a80e92ad2038a06ac0270202168c06a80bd0125040606a80bd00ce07246ea40d5817a019c013802f0bc6165c68f95b70b6649e432284e906fe496430780d50202064436a81932b0a5cec4f68261000a00249ba8233865604da080c027005e178c05e95b70b66019c322927906fe49642cb860f01aa038c07440d58b2e390402384150a02142c28883bb0e5e002c40383a2817b019c013802f017a0354ad4824b2efe040407a954108ce3f342a88d110cda09a2080c02f00ce0354125828a81ab019c013802f0bc60354141864b0c8e0e0c9cc87e481ab019c01380bd2a8203546ea40df9e9607b479540d584861a5406880eb08ce01d427480d501be225cace853709325c141ba40eb845211c206fc4671406093c31e819d21fa413c714811913dd03562a88ac514ea19b46fc40bd80ce009c01785e30b2e347c2d992790c8a5b94bd5409383923ba42114067804e019cab48027005e19fc34094a31b7a040c01780270d02528c03385e32aea09ca033c4c9004e00bc340867b084619fc03394a301ca36f4080888e80e33394673875d19c1019e01780270cf6) (ReplayFast.packedGroup 6 0x5e5420e84e7254a087c2a682f3042a03a4118824305c21d6c5b782f9167d0b86013821f09ce4a941a3953d00ba0bcc2a6821501d25e5405f84a90462090c046800302462cb45cc8b5316820c74311811b0fe62d8c1938f9484872df40a8c75b16f503a610f83472a7a000c01382f30a9a085427393c1254a5e5420e85b50a3201740a88243030a0c2cbfa8327012a0d1403a80e90e720b8459c8b6905f31abc14342e1917221fca704243843e139c9529795083a0d1ca9e80030b6a1464013805d278205442a0847b04622cdc5ba8b671692046c357837d09aa1b1424888290fe220d49b3812b26162d62118c185004d0546118808d030a2e1c5b888b31681017601385b5068e54f4001847b0a325e5420e821f0a9a0bcc432844f00ba085412186e90eb629dc5038ab915624fac1e08829105e14fc40d815112f9090e1a3953d0246017443280270006139c952821f151629e45658ab31412046ca318a9b1a5a17ec2b18f9880bb219401383472a7a000c27392a5043e15341798215024601743ad886d048602340c281558c2a0552121c18516f501761a3953d2f2a113c091802710ca000c27392a5043e0174046818516a62e1c5a08b990c42046c3f98b631a5a055670d8f9880bb087c1184027868e54f400184e7254a0bcc17c802700ba05545098a251446089c50c415580ba009c17c83472a7a000c27392a505e60554574824195ce2b5c56e82278eb6094a0aac3472a7a048c01382f90006139c952815500ba009c17c83472a7a000c27392a5043e0c2c30a8c2105c24c341ac8371247242743ad81191ac905566138c0917ee017c097933080bb009c2a083472a7a000c23d84e7254a4f0402e8a13144a287450a8a1913de4fac1be86c5025e13549d4406189ae150423d8beb17ce2fbc1ac812f00be1b1452e405d868e54f427393c1004e0be400192a52f2a087c179830b2fea0c9c04a834500ea03a41138739011e09042fe815500ba39640308adc82ab0554786424195d2135c12142278006089c1208ad704a62b72120cb7900ba2fac52f8bee804f0be427392a52f2a0bcc432844f0482284c5128a1d144627bc3ad802686bb025404d8c5884835e54227886505f2139c952821f068e0c2c30a8c212fea0c9c0478241200a33b439c8279202e56e47f242f98a8216d428c83472a7a000c27392a5043e0bcc6198bff17da1abc36282f9183a0d749e084a918622f643ad8d6086bb0d1ca9e800309aa087c5f68bff09ce4a94619847b18560df456f93eb025e4ea217cc4e7254a087c61986e917da0d1ca9e800305e62194618875b105a2b7a170cc27143230943ad82c481db1d6c07642df8eb62b9a032c75b00c90b36089849d2d650b2e26a80610095094e2948252858b023c6fb405d80ba3962143c0911be50a0604885fd07c254fa13fc41f0a7e205492e427386b2045c4dd826f8f6a54fa133c6151c365e6c80d425b8e224dfc9f5425986fa2212129c35909aa1abca3d848c8497475c80e81e723410916432817b194d090e613969900be10dc0258f0908aa30f2113cae9011e089c43282418c2a308480d4227844e309a118c18516f908b640985ce8457050429f422780be0d6478993c9201d089627c87108427203440788210b9a084c201421f8a62448210ccca50eb6329a10bc17f1759084e2758490808b1494022409396fe14a492d8b9107b24edc04941078bee046408341cb8bf217f465641af8e7e1d0437486ed0d8a36ea0c7ce7b03da3a82094c6152cb9041e294947d12f64adc27a88870e1d03b6bf58064804f2de45428a02804b009401340dd81ba5da478a40dd81da03740738ef68203018c3d540f19dba273c74340e981d2039c0768f0481d33f740708f5481cb4ad4b7740e389020b1206fcdbd29f9036ea7983bc81ab1bb48b740cf8122405a03cc079142502f63128890814f018c3d640a38d5e0a3ca5740938d5e4fac4b58b7280fb0b7478d4079a7d6280a032c5f71931016e3138b84809b10f42fd81288097148c9be40458a522dda014cefb1e1a07bc77f4025804a07bc0f69016804f466c7e9820721a5009688d81f51f6100060178f6f004e016c00082890d021a44345921324360e5401280292b5232aa014d223207e036c2008a45268a2922000c05b000200bc7788eef004e00a46554025805e009c01295411d4900a62f48239076e215c30885390081009601780011de23bbc1104001805e3dbc0139155004a00a414282890d021a4434592232426486c0e280010462036c5204029804a194401791551ede46fc0e080292446087c5448f570fb203b41404029805e45547b78025237e00a490d81c10ca2009c33f921301e2372c026903e8053070401780270cf61a24911804b2425009601791551ede009c02d8065243601149118025000340fcad4918d2ee6400c017800103da4414048926d005100960e28024808b00bc7b781c5008a0004013807d2b5246340499213072a01e43cb9003100a07b404897131a624412049c24b0b1d01f60178f6f038a011481f807d24260e5403c87951eae063c10880ff051501f60178ef11dde009c801807d0126084411682252402463442280d306520fbc3a34093805e3dbc06781c5008a009c0c784b10f960e2cba287a507da029c1ff846e80cb016c0178001004e165c03295a9231a)))) (q (q (ReplayFast.packedGroup 6 0x2c0c3ad8b0080bf32bc3ad8cac809701740bd805d00be01841a3953d0006061452d802715f60d6426a808d00965a1406b87bd1029018602e817b008a009c02e818515ed017e02e8027043e06140bd8af880bb0114013821f068e0bcc02e80792eea54f495780030132018405e810700bd02f620e8a19184e309422b86e90eb60194bf68c1e80c30d1c10f8027008a017403c80992a7a000c23d9775083a150417984d701d203b405e812d02aa115c0bf825302324fac3ad882918760df4030955082ff2fd47ae8bee82ab288c1138a1281db03a41a3821f004e011402e8079013254f40019775255e28946278457187a1884aa8811917ed03a61a3804500f254f400192af05e603a46134099aa7a000c23d9775255e30745d58c311866286c26a875b08ae30ac1be941f17fd01e602e970b13de0174013970b141a087c50d8045143215041a382f309ba04b4a9e92af14b6000c5128a1d08f60df4509807904a620a477c80618e6e20d202ec045068e0bcca9e800300ba018404c824101d9041e56b822715cd03b602e805e8133017410f8ade80c301741a3953d00065dd420e8027043e296c56f805f15a201841ac84d515c22b5c04c86af14be0384a134061808a017456e405fa55e2ba202ec3472a7a000cbba841d008a009c179805f00ba01840bf80bc81d330945f5875b16f102f65d98ba917461d6c0834061a55e03340138a4a80bb033402e405f82fe0d1c10f8027008a54f400184d714b602f49578bb517522eb45d7805f0732203c2e693eb00c102f606689dc808b153417980bd008a03a40aa80ed068e2194a638a0684271c441eb849282ab0d1c9578045017a531c50440e9808a02f41a394c713dd01162a682f3008a03a40768045017a05ec4328027160103a6022817b004e4abc05e8b02808b02f41a382f301d21ba40229775167610740aa80650eb62204bfb8ae082ab2194573404581d22194013821f068e0bcc5d58c312a7a1d6c00180452eea2cec20e8c2b01324fe444092a30d5e2fb2074c0bd10ca009c10f834715be5dd42da92af1676107428c8bb5189e30f41e080990c42538441188172cf902f62a682f3017a055407480ed8eb601da074c0ed01d106860bc8a3a82ab0d1c95780bd298e009c1f940ed830a02f2074c02710ca0d1ca638a3b02f202f605e8865068e531c1799775255e2cec20e80e9143a289451186210dd203b2074c3472eea107459d92af017a531c01382f31c321ba4074875b00ca2204bfb821681d3009c4328b4c817b087c0138347298e02f40c28179146902f61a394c700bb009c10f89dc804f139c1a392a52a7a16d40018505004e01740748155298e1564b8594d7173a2dcc5c48b9b017a2cba0aac1a101d2017401383472a7a000cbca841d09ce055411593c10426282c5b98b431736023435785f7285108ae0aa81a101d2017401383472a7a000cbca841d043e084c5058b7324b62e245a1808d09aa1abca13421389ce0174013888c82ab0684074805d004e0d1ca9e800309ce4a9410f8865141602343ea812302a9068602e802715d503a602e8027043e2dfa02ec0270b6a141428c83472a7a000c10f82f300ba03a40d094c70ab25c2ca6b8213022e048c115835928fa20bc419881b0f760a02115c64b1b8a383c70f8d531b2a17dc31294a9214e34b46f44213985230fc6288dd7112106861a3802700ba03a4a9e80032f2a10740d0821304560d1ca9e80030342045c013805d01d2135cbca841d089e061455e8a7b159a0f0435785f70122520a115c3472a7a000c0d0802700ba03a4bca841d10ca084e0c28aa905f229ea0d0c347004e0174a9e80031816289c09781a1167630a441296b30f5506861a3802700ba03a42738a27034231442fb953d0006135cbca841d187e0f045fc96b30d5e023ca4141a1aa7a000c9e08865187e30a4412835d14bd03a6a9e800309ce4a9462981851ba501761a3953d0006135c01385b50a0a5e5420e84e7254a087c61a8e3b022e0174a6385592e16535c7058e271c72357c1be86251b3a1abc10981a11a0d0176013821f186a061455a402789ce4a9418583472a7a048c013403f986637346cd94631be1009e013855900aa0d1ca6385b50a0a140ca9e979509ce087cbfa930d064e03dc1b88c9b015e3c0401f4027868e54f400184e7254a1534179802700ba03a410a822b04ce28243ad823105c24f0453b8dc1154a5f7454c42e18462139c95283472a7a000c2da802701d208ac1338a090dd2150423d8519140227e44fd884113ed08c627392a5068e54f4001802701d208ac1338a0905e6153410a9795043e08c409189f702360dd2133c22b01d2087c4ff422b804e0bcc2a6821501d201741a3953d00065e5420e84e7254a087c13382e10eb608ac53b82f9154908ae17086e9043e139c95283472a7a000c2da805d01d2009c179854d042a099c09184d7022e150423d85192f2a4f041ba837728fa20a411586c5025e20d41be8a7128c62a4a115ca83045629f21bbca6d14fe518c5474375864e02442fe8f951f321ce433f8f9a85c30d1ca9e81230006009c08b80e900ba139c952821f151629e4b4b946315364c341b885631f2d099e26b854108f62acc54e8a6f15021d6c9f586c5025e2ac4414883527820df4555423184ce1d6c50340e980ba009c1a3953d0006) (ReplayFast.packedGroup 6 0x13ec00144618d8a02d4081841d119a2ccc10c83130dda60040014443816a040c20e8b53168a37044688b3108831c0410c8002887b2ccc17f8b40884714845a98b451b822d5459893dd12c2224c44c80031106214c49693a3262a2d2435592ed168d101e5ce830516850fae18e830f16c90e4659f8b9b29ca2d821c7cb1b165e539458f4227871e089a03cc2710bf2039403c8b8884a72d0c1298b4086ef15344338b2f164a17e4b7784071101094e2fc80e480c32d4c6e08b55163a2d2c2fc82710c460182113c2650616089cb5c874b06960764a51422784a6000c1bb83eb06161d641c8822706821b5ca7988d72dc20a4430a8e1b05810dde132837684a7094c1c7c149064e4e24a3694fd01520d1c1bfd26318ad094e36b825286ef15341bf8b4484a71224091854d04ca0ddc1c7825307d70c0417d8b3284a715341bb830b0eb2108c84583910bf2089c5a094e504a50e461c883ea884713dc7c39541052606cc14d905d161206b458d438f8eb2095c3ea886d023645e41c7437786ee2d1220fcb3516e62d1ca728b56866b141498340df866a037a072c0e511bd10360d6831d22651016ae395e70d2d100e17d838088032c745a58b490c4e32ca10cc32b299e0864a6b43ff8ee638f20b1c3070701037e0b180df0f910f1e3288b9684af122412b42eb878e0baa1f9c6ed180d0f963af8dda81db06040764045883e01121f0c0cd08850f7e3ad8cba87bb009c7ef43d789d22bf20c1c6c10305013e363804e87ab16043c143d1804e1d9a1e0c5470dfd0ef65938c36873f17bc1cf43bb9dfa461a1d7c1c509610eaea4d90d48747528c1f195888743282450589f90dd232ec44092d71e2252ec5004237a68608da1ccd5c5036204d49ea439597360c74595402f805e46fa1c8cb61080a2e6a1c7c187044e3f0c06a8252844f2d8c1138b6487031d64017437f830e0dde6e08b9716aa035458e4145878611340599341028e05144eb802086df1f4c3db418386de1282041c4390105027604e818286eb18e46b7437188b226921aec8bb16bd0c565d3818115b5090612082f98312061c4fd42e19fde55646868fea856f460c8c79156850f16f434d428188ca1a6434d85d10c0509fe13f81870316289a13fcaeb0312282a133c46b1aa1096618983171639094e62981871739091650880c11439090e0be90688483428456d42278d8a1ba428f8cbb0312220444592d710a63c4446f873b262a061c5ad861b16ae27ec2298226846308acae68bb2845705f4abf422796b62c7c92b8b5683072ed40c18a24844b41dc8e4848b23a5087e136934e8433141425d88dc842f1dacaa785ea84273a5c8928e6a82ab138c372409982860262094d5eb01db062c0c38a0c81af03b40c080d6820f05f457340e981d20adc57440ed95b605f457a40e9830e359a06bc187174d02f62fe80910a5a154c42688171106477c6e8409d82fa166204cc3152ec1023605b820d099605d203cc62500c310b404e405fa3aa469c8cf405d908e008a013c02700970d1c19c8ed4808b0d642918258804f087c1a3854d05e6009c957804500965dd4a9e841d000632e402e821500be01840bc80792e16115c04680931b4a393408d86af0bee51f44bd92b709ea51ca049c7d5130a2e6a046cdb71cc611f472740798096011403c8061868e087c01392af008a012c02e805f2a7a000cbba841d19960be4641405f996205e45bf405d868e54f4bba841d009601149578027043e1534179821500ba0334a63970b08ae01847058e211c3e365470785f7078205e4049405d843e012c1a3953d1972000cbba8045255e009c179805d00be01e60bd81791415017e20e8a3f1996329c641808d048a2cec08d86af199232dc2fb83c107be207c40d87bb111208940af405d996205ec55a404b808a4abc10f8347186a314c29497752a7a10740018bf90d5e012c6148dc712d620bc40d805d144e5c2c22b8c51271e30fa02ec3472a7a000c02292af18a62fe4357821f186a012c614896b105e206c6e39775083a4d72025c045068e531c513821f255e21941a28c51025230d2022c3470a9a0bcc02e805f042a5dd4a9e841d000601e409f804501321ba43ad804b2e16115c1ac847b0a560244143827f0d5e3682025c05d05e6153410a80990eb6017c1a3953d000601e402281792eea107402584e7017a4f0450340bd8dd204fc1ac847b0a560244143827f2e01026602e805f068e54f40018079008a05e4bba841d00964abc504970b08ae0d640488b990bf60f7440a881910424adc970947d0236368a022c05d00f204fc1a3953d000611ecbba82f30a9a085402f852b0096011495780bd2e16115c06b86e90eb63644706811b0d5e026206bd2af008a017403c817916e102f623d852b14da2a9c08d86af0dd21d6c5528a5b153e026629f87b310522204109815e80f30d1ca9e80032eea107402e82f30a9a085402f804b008a4abc013806100f25c2c22b80990eb60be463f4099998e320423e8cb480f3009c957804500960174179854d042a01841a3953d00065dd420e805f145a0be451e406194660864b858ca280bf0174957821f0a9a0bcc030805f042a05e4121405f80c201749578027043e1534179805f00ed0186025805d004e087cb858a3502f227fa025c05d02f6017402592af004e15341798185042a)) (q (ReplayFast.packedGroup 6 0x10ac03f80e50eba0faa215c0e5046a10ac0be8aad00f256043af822a885708d495880e500f205f41c7c38f19961d7c6634401a56236d2072c17d080210ac3bd823506120392200c079080110ae11a92b10006134c03c81871c2a44a2211c75f22510e3e3b0875d199108d611a827e84a701e4834423582fa08d40018079071e094c487830d0dd6134c03c85210a9a061c7648af302361abc9ca82e8871f0e3c20f807904a70fac03f8252883f01e4203c75d22510e3e12c838f00fe0e521d0d4e5145d08d613f8123074208d4001807904621d841f5817d121e0cb40a98759280201e42a681871d922bbc08d82f70702231caa790aa87d701e407443a184fe08d403c823102fa243c19681530ede50040018079071e0e541d083eb05ee10060c38af087d701e40c38d6b15e10e8603c88c7030e553cb648aee872b01e4aee438f89a601e40c38d7115e108d61ab8235045701e411542358ebe08d21bbc7152edd0d5e11b827f80f2090a12cc07904a7061c4f8423782fa08d403c854d030e3b24a728af2846b01e4894422780f255fa10fc5730af2191c2094219846e4e5a0d7c4332b25057e36f8800819314140644145a62a10fc2e2867681b70cac06d40d582b2056c7ce4079830e01e2056cd8d0ebe3622041c4a5080501e60418327121e02b40c48083061201e42a6838100c20c044fb40ad80f20184056407981060c9c487808301aa0c244d0877b00f203961808d6a81ab0354030842a81ab062403c806114161ba427d800309c627e444e889f060a020c193854d28da53f406a88b70f0a039418e89f5050a036c3fe8297033a051429a979b1f690516271951924de1b6c15b88471001039637493ff1126220c5618dd10d5621bc4ff40d580c227e45058083029203541d089f481ab1b143748521063a4e5c072958b112617dc4fe888313fe54ac5614083a18e0354041814516ca234c3af875d16c22d8c41c89c6828b020c06a80790a9a0bdc1c08061107202b206ac0610482020c03c800300c202b417b81410eb2046c26985210a9a062413f89f90ebe4d9c45b87f50ff24adc3dc9489091e057c35583572f364d6c3058e42815b15340c48b0c81070184120807900c2062413f94e513f101e6030854d0c7901ae147830d0e9259c4a8d91e480c3431c030406786020e02032c5db2d1d01860c3806700ca1d64030828900fe152c2a6806b064e4e24985930d09761304b2f83f1033a01e45aa8b2f035a09b478090b080f31d745a98b2d063a087a035c06100fe0194033894d00aa0a24290854d00d62e745b28b55080e0a3c03c8219000647842698d2080f301fc2038141173a1bac5aa8b2f221e0fc2035c07f0a9a1d745b182f706160e02033c06500c201fc2a6818700cd01960c38061129a0154144806500d602d49c482190206000c23584650236107c9da85fe80d70194030894d197a01ac03c8b55165e4c2c26084bb0512152c3c28b192cbe06b4136913c80f34c2c26084bb064e53f44a6828900fe152c3c2965f00f2020c0568627063a48d46de9552815b540498584bb064e2cb458386e909f606747b98003052e430c15a90f705ae0ada041cb1d16a62c2c37484fb04da0674001829721d501e65928b4b161e0c747b9406b80fe0e3c0358b9d16ca094c5aa406b8f0a0e3c144807f0a4201e403588d3168a2d8c3628f430dd213ec2078b590006107c23285db25da0d8c02783d7286901ae1c780790c4e148412c86ed0fe606bc2008b531126226427d888310a6000c99e95950d5601aa03ccb4b29ca2d6a032c061051214845a1806527121184598406591962d0c46680610512148458d8b310d8a0194193852f015e2ce47a1840f166e164459a406ba5da107a032cb430a42018458d8b3100fe2d0418e93ff112610f444196ef0bea0a240328371167101965a18b310d8a14847a1840f166e250420f4061830e09940308df500ca2cfc5cd8dc116562d8417b81410dda4262032c0611bea32f4032875f165e2d945aa8b4311d60c3c14782f7010607445bf82c90a721fdc3eb806b016e113410696a1097a0e0c4e59373028901ae5978b6503a209c45aa830f1712189411a81ad16310196030877b00c201940358b6516860bdc5aa828f071e0c3c03c8ce9052647b419c91e480f302dc17b828f061e1484b39841f262a212c3f881d1059101ae5b28b4305ee2d541c7830f0c962e24312877b246a0ce4911406580ca02dc1c78cbd0a4203544698b4511be22644299315083e114c27492f3015a59cc2f692c30a2601aca87406580c2192c1c7877b01aa188c2908b5b168a10b47a186c524762d64207845f083d0186290822700ca0524193852f271251b40b9809501520dfc17981870c9601845cd8dc117322cac1ca8b850eba5432030c64b0a9a0f1c0308377072201e45ce4391863a52521bbc54d078e0dda032c1870a9a0e441e38065016a0a0c221810308de10742204391973637045cc875d072101962a683c7071e01945ce8b6516aa2d0c129c40702821bac8878b1880cb15341e3838f0a42094c21186c529ca0fac46f8b6311261ba4182888309f6562c032870d0006107ca958b5888470e3c5a2825908450e3e1c78b1c84a715341e3852116622c6c21e8252844f061c1134441973a2d945a188ed088111be290846129ca2d8c46a86e90432) (q (ReplayFast.packedGroup 6 0x184c29f812887ab00342b581aa866312f4037c027025101b602a806d0c720f542098455025101b600d805506aa15e41a981dd00da25e44b68585083501b62bc801b03ba00342b5806f00da05ae2ac81ab068a12f2036c06d0d221a04209406d8af2006c0ee814f001a15ac0d5844900aa00342b9801500da06d479c833108a21a240b54331802a15cc0da800d00da104ca2f8d1f02d72004198406f8af2006c0ee814f001a15cc2b58015036a05ac2c2979528be01bc0d585891a3e1a0478e45898ab20cec25e45858cfe1a1c2ac416b864e003402a854706aa120c2b584130ec6112c0b581ab08fe161419d93bd1329161600d83a30d2212f223fc5790ad60c2c30b84bc829f01542be85810ad612fc0a78ca90e8a11fa0a7d2b100aa12fc36485470906007c00d858528aa1bbc0a789792ffa5d04916458580364ac402a84bf03b215e42b586110ab2015425f857d0b0215ac19f828b1952265a2b0c8e713c2062c45a4559801a15ac0d589948aa720ecb6d8fea8a8715e42be85810ae615ac11a89e123ba01da25ec579003626f4ac484bd03b914fe02a835106aa5e5a298d0d921d20a94825446b87c203f20ddc4e9051211ac3c285db00ca1a6c2f197b282bf057c0dd452b846a4ac4169806a8a53147cb1b4521804e1e2455f4515aeae145488f81f321ad14560f58205233d1446a8a83ea8a17142c7c282092051142e10282031f1514260b981288a03026c27ec181070507960f28f8f09163f2a27dc1fd03e2418c245916c89f3305c17a8bf489eb09ec13c8a2289cb08248ea44d5847a0a2a111c26d21ba431411190b0899307d48ba44c18a6a5aa225ec23f047a1d8a25cd5d7189504c660a8c05176204c4626446f88de11045fd43198632302c1888bb68873136cac843d7982e10e4607417f82fe06bc6b6436386c60f5a0d7c1af06090f8605c8a3084332f346298c4f181208645f1424987c209245518deb158912c64c4897f0ebe260a256c56b0ae616042bc905a89532f3c5e5875f179112665fc8bf50ebe2fca04dcbb717621d7c5d9407b80f638cc04d8bac80b7016c59544738a661de42ad8472892705e459f4489924208d44f343eb97f201e46d8422d845a0faa23cca1b00f22aba0bfcae516be05fc59e4477942a01e4543444795b201e45a7443388662b2221ecb9300f22b9a21bca2109122a5a219ca3f00f2289a19bc9a1066d0f864b883e11c2e10dc718441f8a9a1d643ba821c84ff2fdc11a8dae845b08b4515831d04fd0fae5468a3f0636299a1e3cc5d06260c5c6994395878e2e4a17bc43d0b960bdc3af8c5285bf0b7c574432d82f228e218fc32d063a0c7c636432dacda331210cc31d0c46086217fc43d0865036606c8dac85ef10f43b085ca813b0274625427585e60852116c31f04fd05fe17b82368147340c3ad8d068127009c3c3834d2f2a10740919611255e000c2a6832d02fe024c08b8179045a028c2238d931c42518c6e140a382f2045c0518dc1025e52a40808d90845b08b4051803f1c75028e08b82ff00ee028c839422d9b823664a318e3881471d6c13a854f0729024eb0892af0f0e153423c82ff00ee054411684d501261d6c6e08b3f10da028a049c093171108b65b7875b16e505460a88b7e82ff0e5c1f5817f189e309c5fb8c3d0b8a0df4b0b417f89ae107c031835902fe51f4080822d105d05fe08c817f2d65107e6148c2517fa11dc5f543eb98662ffca548bec872f2b9c56f8ad715d22b741cb8ae0865b048c00184a90926126426b817907d60cb420f844780c604041ac84ad2015107e6f48de51b06107c6f3432d89ce1e1c013854527da0cb464e8357088d0fae2738787004e15146f88c951b0a0fac1ee835689332d845ac8b5709322d6a254cbe915b62fec6068c0f0232129e09781008933171430f44939d264582219c433179112466029303189912367678eac891308dc17b8a7488fb2d0c3ad8b3e88f305045ce8b4116a61bb417b932f221e5a6c59683dd1605111e22383eb9d260faa23bc75b260511c65fc875b17e90b7e16f8aea86330c641898ba488df11045e9831718151186a318a8688874c0c4f7444188820c3c18e8c1a88832f541898be4887b312c624875b189910ce6268c4b180a2f7c1138ae4860b08dc18284179bfe0bdc6d74305860a0bfc6c344158e3a0d321c1cae515ce1d7c575430d882a105c1c185c8837706ec186974b106110ae3bd834c883f1d6ca2843eb860a5084839905d0db6070c8444395994e018c33a43578366579cb2f85650d965c7437241bb861a3cdc0dd8f46861b3d7cba590ea85d3135c248427f94ae0c84517424390b22ba211bc38100ed089ebec831d0fde4ffa094c12929ea41847238ae4832308c40c88b92825304a443a8bb082a725b44ce406b87d606bc3b78ed500d6153413f82ff046e05f437582350ede3b54186807913a6089c0c38af3117e2bc417489130ff2214c0a942278dd601e42a68227030e3b245798af905d2505c496423786720e020d7c27f02fa0e540be82370eba01e4ac0415395f206bc57b406b82fa0e54035830b0a9a058a035c35700f2090c0be82350a6a0e5417f8141046a243c3b781532802138c03c85210a9a061c7648af3067201aa12cc011206908d60c480e582fa09640be80e5046a4ac4215807f00f210cc20f8cca8867) (ReplayFast.packedGroup 6 0x4c18484f3004e0074005805f12960a3c08f809712a5017e036805f0032004c19c8345004e0074005827b04f2030c08f809713be01fc458409791fe127411a406d8032004c19c830909e6065c0cc819d05460a844a5806d0e4a5afc836406d802600641a2819703260074b1480970175017e00c801306720d1418484f3032e007403682a30542017c8b99063012f49ecace812680db065c0c9819503324374943814f2161017e19c8345061213cc0cb8193033a0a8c4a582c71a4a1c948e240198026009c00c801300da017c192830a80bf017c04b801301720674061c197032606540cc89b9013e0ad485890af03ce3e7a036c0970026009c0cb8193032a01b4061819d044625a447b807902fa248a061c0130173009c4a988c311e501b619c801280bf004c19c80970026009c02f8999133e065c0c9819512920674111895d1e7618dc4d1875d056d017e04b8013004e15ec2b68611032e064c4cf806d1b8217e402f4097868a004a036c9991b821d844cf40138afe064c00e800b0ada0664009809700da02e4a9e8cf50d860a6a05cc09700da0d2c0d6406d8026025c0cb819902a6097410a857b032615b41c081b5018602e40368eb521da07bc7a082c0836b004c04b81970332054c12e82150702064c0da85d2842b0c0c17a89b2836b065c0c982c30ada15ec04b87850c2106b62bd8197032615b416197b90c21025e0a9809682d7065c0c994a282a7065c0c9833f2945025e0cb819904ba004c04b80c30602240a061c0c3032e066412e8193032a252c0ce90f9216a053e15a898c8187065c0cc825d032643b40ce894a812f065c0c98199012e3fb4036c0b900260bd40c9801d00160b1c87c834b054201b467a90848173004c17a819703260074005819922ee4324150906706963ad467a8380812f004c17a819703260664161809722ee432415184152315025e0cb8193012e0b1c8d881e321f1025e0c9819929e1004e0cb81950026025c061951f029e4d4c0a982832c2a02e41304153931204842bd81970aea256c32381d1062e45aa0a7c0c32a3e004c090857b032e15b40cc89870c2217e416040c3802615ec0cb81930ada030c30889bc8187004c090819701862624b18832912b625dc13881d1067e45a417d88fa8187004c0618341032e064c19f85d281871cd495784b0812f22ac04b80c312b63aec4bb88ab032e064c0cc854f11f6053c17d808b2aca3fb2061c0c302a625dc193951e8187025c4554013802601fc0b588ab12ee547c1938097924e05ec47d40138af6065c0c9856d130e004c14482c30c2e5c6c00cc92b11f5004e00c8013115606d44ad821512ee547c1938975124e030c04b821f035a251210fc19703260654816902f03d6408a10ac1b512b6065c0ca82fd03a2449c4a281ad12e906d60cb8193036905ae0cb819302d6256c0dac285294505ae03f815383a2053e455819711f60bec0458fc680af076c01191ef0ade015c0da413d9b6a03646d74121827a04845fa413d967e04f463f80e51b5a54f46d481450a661de4bf8855b1b1236445fa82fb028209cc0c294c2828b36cc59f80e51b5a009c5fa81231aca0c1c0c28a77277e366430a8a72827b124c5fa412181ca36b43c0841f060e36ca072cbf500f231fc0be8bf4818355044ea40bd8dea4a62036c3812401015617d8d86808f080c8674025879e023c2fe86151ff9007e18080768037154c26f4015864e0bb2006c06d004a015400683550af2007c2c0801b0ad600540908613027a03940a2855903ba3a0cb0c83e10a5e011c20e80c107aa02f40a740c181ca04f4060806d0af215f42c085730ad6477425540bd897a0bcc006801f0036005410a817d126224cc26c80bd1279053e0128055002a007c00d800d00da15e42b581210c2605142ac8e830a5e0394a12813d01821fec2be84ad123e248447e88f1057624020a2c13d00da0094141899d01f2087a072c13d024201b42bc856b0c2603043fd8351001a15f400f801b002a56740d584bd05e60c242a18e83122e12b40728558827b048403685790ad6184c02a800d003612fc95881dd035611fc2c49352824301b4012805506a200342bc801f0b0215cc2b5844d008e104c1f08647024218441fb41218a722602072c06d004a003400f858101ca011c1f0821e81cb01b448e826b004a01541aa835308a603e4483841b0c36051447a40c180da009402a845713361db4bba406d80aa296c1a98055004a10644c58cbd019a0304144807f1a6a01b44e280e52a7224e2072c0e513b10306471835300aa009420c898b197a353a036c5790ad6185c2ac402586a215e400d856b00da03040ee8025138a5674307828b0ab100962b5800d0356053c03685790ae60304323801b03ba11242b581210c2212f40138025091104860a7806d0182054c2bc85730c8e006c0ee8449255e122401281210516528a090c48306aa15e42b586132c124abc24480550a8e00342be801f0036005417993bd0a8604f44158905095a0b3a012c0250c4622da060c00d0036015400f801506620304195812129fa3a0a090c33100da15e42b5816b0c224abc006801f06a25674090861309060d54b04877b0afa0a642b5800d035615e42be85810ae6158431e91dd056e0d14ba3416b801a15ac0b54331801a15ac22881ab0661114603685790ad6))))) (q (q (q (ReplayFast.packedGroup 6 0x4294791835f20bd0b1eb5c8030857746a47f881e722f5086e1308031003a0d1c15d834523aa236410d42bb9ef6490415d91f5054a5ae485442bb868a475416b821ba33e079c80d40e781ce0e4c10d83ae856b05e41c74273a35641aa131c4e316d50986078801d006204841a384f32a420d148ea901b03ce467c8ea827b04c2196c0d2923c84c317bc6f08dbd05ce05cc9178a4284a32f9c03c955c842b24bc8d481f91fe103c625284f325620366013813c806300c400e8345068e0b841a38339068a13cc0909521003a009c10a8ce11b5e09ec06c91c119f24ac40788d871b0246a418782b5058e349c89c825122e1085627984010949075e6e085fb0bf23732018c031068a00741a382e0806300c495880310612009c17b821f030e00740188309068a085401382f7043e067463c90e503ae09ec136905704ca104210ac0310612009c10a83728453045410fd6e907290856958803083af24447d740f1804e0a4435394f301e1054ea779622824f054c10391d303f2054a018c031213e00740854031803a00c4085c345132903c613189c280bb380c6f785f91be100c610a834506720174935801d004e00c40ec808506161c9c0788517041e067409340f198d2131a018c345003a0d1c17082150672017410f80f1068a00c47d1801d068e0b847d7866b004e22da018c01d068a083c1a382e1004e00c410080e71d6e042c39380c32aaa197c88d410b999e03aa018c01d068a083c1a382e1004e43940858c790aa2438423a80310451042e751801d21ca1c9c06195550caa439a078c345003a0d1c170821f042a0ce402e926b004e09cc078826103f2230476f830b01861c9c44d95550a2e075c8e8810b1a6e35bc23a426184e603c493580271fca40447448ff105423e64185872726a6226caaa851703ae405c08587390cbe0982139d26b004e081c0fd8fdd1cf63f6473e82a11f220c2c39393531136555428b81d71fce042c39c865504c3397c03c8c50843f003400e8347067201740058027043e077c2b385ef2a6a0994130819d0262098c63c89c3220d098e1c781812dd104c60ce86bd0006048c0988231884608c2130c02704a7099469c421f8672009c46d821f033a34e210fc339068a017400e892f003a020446d821f068a040c07e874b125216ac0ab8027075a0e9c185872726a60e0c24d879a843f0d147d78fa320223e1433581651919085602e87190615083e75089cf1ce507be66385fb195d07260fc820723a60a8c8d441b582a6384c15181ad83f63f620a9d01903f63fa202ec01d06160d1c02e81530a6e1cac0ccc74b0be1054e091805d803a017449a8153003a01740ce8339068a49ac01388d70046099442383fd2c6a3b4c49789290176242a0a9c003033a0c2c19c9353068e009c098823502a504c601382f3138604c202ec02706160d1c19c81270be21cac2828d3900ba05ca093c8db1a710076006800b004e18543f28d2d068e1c6c394872509e6049c00e85e92b0a5a8c935964b07c6184c45089e5001e001c2cb913f24d2036ca498345067206dc4e191590bbe424c8fc8262803b1854534801d024e34b401389c32a820d140a7c339137104c6098811b20a1007630a94b71a5a049c0a78293003a1854a5b8d2d024e55040cc809128aa13cc2fa802705e606b46fe8db916be38046778115025e067413d820f0f9e1f443f387e1057a0abc6a0818504ca51fa0d6c01d0c2a52dc69681272a820664048945509e617d40138141036a0a3c0d68d15033a3e920dac091004e0bcc6e0844719d604540ce827b2d8a0dbc10741ad804e0bcc9b387f328c61fdc5c98b130fa6197c0ce820e833351542798027189230546268bc9033a09ec1498c05051e0c4c86c833b21dd053ea2a84f3004e0bcc03b8c1509222b92093d541001a049c0a78d2d296e0a4c30a84f3068e002c01381990bd2592c1f188a1000e524c06d833902a50666093814f1a5a52dc14986150e4a0d1c2798195004e048c1a28339013e01b44dc935309520a94151846f02a6412c13284f482a70c5418c85012d15049e0a981610c2a1ca439281271a5a0d1c27083e3032a08c43af833926a644a20a9c6150e521c94093814f0e360d1c0cc85a10c2617a42f3819502a6009c169809a8333567430a4195868a0ada0a9c54b2512138c5ee414f80f2053c0be818715e5053e0be861504560ce49a9807909e6054c0c3814f1609054e6968252824f5994b5e401d868a049c013801d1b9201e40be8c86803b049c30a8d2d296e009c149801d1c6201e40be8cac803b13cc013801d051e054a00ec027003a054e6f6807902fa325200ec4f3004e054c00e96311c6a09d43f987390cbe0ce48d2401dac9600746ac415389e6053c534807902fa32c20a7c75f29c9049e30a84f3068e34b4a5b802705e630c46178c0f05262ffc147814f024e0844b188c350ebe0c4c64491ed0286153c5d5414f89e6009c6178bff051e0d1c19d88c7186a1d7c18991ec824f303cb258bd9003b09c400e40c3af42022c68e40bb818602ec0938425085e38c2093c1c90187587c061842d08622aba061d61f1556111471140bb9c8a23a421d8e248173009c9724097ac4a3f2a036c3ab295a43a202fc033076900760e8916680331a444de4013869242b482c400b80260d1c0098197032606641a2809f0032) (ReplayFast.packedGroup 6 0x30044c8811f021a0a0435b86c70dfa1aa2140cc9f0501036e01f8c7d051231b46628c8b18be0c7c0ce826d081a0f4c86e40d9807e03641878cc481b300fc06c8399064e4e2406d43998616100c6ff40db807e104406c80db011a192c1cc80671b5d0e6601f8e5d0c4609c46ee831d068a470a06cc0db007e087c0b1875b06160364193852f271204546e0864b1c8a104418e8627212e5ae41cc89c9171a42da06dc03f1cc2397c0b1830b0a5e4e24325881d1aee09c41938399121a0d1489d4077803e00fc03b8dae801b003406d4281801a0a021dbc00d26e10ed60068426875f00341de43a7801a2fc21cfc00d07810e760068602872f00341cf436b801a4db216fc00d2871095e0069434839700349d94151801a5c1a0a5c00d06d5051600693de827f00340a540af801a02ba080c00d24bd033e0068582804300340104045801a0c9c98580af0976011203bc30700ed024ea51834b00b707bc8c68fd70406435a022cc01064500fe01f8283051201145ae81450126033c02d8101027e383468580630512009cbca961101f638940488f02827f040401f828305122d7404980cf00b60514013813f1c3e34640319795255e584407d8e630c2a1d0c7b4413f808a00fc141828916ba024c067805b0c4e05e463797950f0e03e462c4101819e024c5ae8045007e0a241418307255e572441f405b80b62e6a067c093028a00fc1448b5d008a4af400180cf060e4abcb088e1d1732392c71b81172aa1033e0498145007e0a241418b5d0c9601140139795255e584407d86151ffe3dac90e80911c36381c0318d0281274abc01f8289019e024c30a40cf808a4af400180cf022e051401f828905062d7432580272f2a584407d8101060e17e4091908a82033d3408085fb1c1234140318f6b02b63c3a067c03f05120a0c5ae864b008a04fc7a696110c2a386c067413fac2217e40228307007e0a2401386150f0e48847fe809102a1040690e815b202d033e0678b7c808b2d74957803f05120a0c32581010396051409f92bd0006308430a97950f0e03ec0228bd717c62f6c5ec8f5d17c101160228623247e3e043ad82df00c6309a022cc25186230ec3138044839700fc049813f007e0a245e582831772188c0a28bc1257a000c5e185fb008a2d745e24145828a00fa09fc03f027e05161a594c6827f4af40018aeb09ae00fc1448c51179e0a0c1358c2900c617140808c351b8e148c21a85fb073a203c408881710e20f643398679077e186c6eb875908ae51042af4101807e024e1a594c0807f00fc95e8093179e2bac00197952c22302c23496b3186a04bc0808c28812700fc95e8003004e5c2cbca87870b6a4abcb08845708d20d3428c81231842185409f839701260c940a281cb189e309c6198c3d1e9a3be20e5c471060604648454145a15247541368256827f2b4c5dd8bcd19da028e1818b78807f4abc95e8003004e028c01f8b171a36045c3c3834d298e530467e8d0502f251f463188292a02153c3f883f319e500fe05183a72c2200fc5be813f0f1218545cc827b075d04fe95e8003027e046c5a0413fa98e2dc4013834d257a000ca3e882910661fc43dd813f2a02153c1f98b62827f2c0c09f96c5168100feb0880a3257a000c01381170f0e0d34a638179007e09b42a781cb195d00fe3c39611074e028c01f970b0289072e65284a7191d05163c394c7004e0d3495e961103960c040a2403f804e05e43288615075e32bca80803e875f02442fd8fe4874f58440518b9d004e38ec0488179199609946be826d1fb60c046db40a38146584418392bd0006009cb8586150e86048c3ea908a81470c1c95e8003004e0e9c3ac875b29820ebcb858615014621b40918a72875f0e9c3ac94c1298e009c1a6875b060e072e95e80030a4e009cb8597950c2a115c091886d0126422c19381ca874f4af41d343ad97be2f945f083e517b50eae12683b6824f049c88e43a7860e08d403b439590fa436a1c9c3fd071f574c34b436f92b225421afc19d12524474152892e86ab06cc590840486a723640604351899612ec9c243498aee15a430b86130efe1ae2198c59f2e050bb61768e7486335ab462a43179d7e3a340fc8ee082d353f449d816924990c3e660875b19850bb60f38ea285cf39e474f81f91d8d0b1e17d82fd0485098e0068f870c2215ec2f1842684230d0c19d821084c3434c1018fd2842308440f7c1ef03d6369a0f7d10503e23ed2052c0a5220a3ed4104911e814b029410281ee84230d0c19d826b1fae435c101978283df080c80d41cb8062386c0bc8c208063072c0f7401d858e00c40d18263042200c41a396132d720b9c1308345058e49b400e80270006025c46c830918f208d495882f685cf00c4b5c8345058e0844936801d05ce000c04b88d90612386a173c4a11c35025e17391cb012e122c8e642e783d207d447c42d3a9e604a2167d1db1f890b1e7bd803084c30d1426881391e2608047af421b86523b52108c0311ef60842073d171232e46448958f512332039c7e8421184c200c400e82c704220d1430c88d9057609cc87882a51f6e4672108c33904220b1c10d8261003a0d141848027121e0bdc10f811504e5084618482c704360984018926d003a009c16a834507f23df40d181a52c2608442b28005121e0bdc1b981b7043e0eec08a8091213a)) (q (ReplayFast.packedGroup 6 0x126487386070c660eda077cf5b17e501a603486cc801f06c404b94a3001e16e40d9824d0855003e3bd81b7040606c40fe80972b124aa4957800f00fe1a24870815b048d003e007809703625624a5185e90b2e184c29c81b7040607f475780ef05a20e8a077cea1294656242f485970c2605ac04280870baa0512007c1b7040606c40fe80972b12165c75094a30bd23abc93c80ef0c26177429c80410db61b8c97f948b0746590c0078017046503be0db81fd0362080c04b95890d124384305807f294617a40df90df12ca03bc79441bf812e06c4ac494a30bd2505400389be83334d840cc41b7812e06c4a5195890bd222847578587036e436c0e4877b005e00fc0df8221226206f47a983b1208a01d20dfc0970362528cac485e9114200bc01f90db2af2071c0df807522624d8422d87e52b9d07260d88097036e161ca5195890bd2228475781c9007e00bc3908253008107260e480970362161ca5195891d5e077c390837683bf025c0d894a32b12592c0db802f07ba28a20e4c1b7012e1dec01797f11a86022c5cf41b78ef607e404b81b10b0e528cac485e911423abc9548381007e06dc13d81c900ea4b6c9b080c283933cac0e381c1044242d20dbc0970362528cac485e925520e042c38eaf0a6601041ee88a1007e28a20dac00302cf059c0da81fd03fe403480c848b1f31060e78581832c4212140f39067091646020d8cf7b036106d6112820911f106c604b95410e65066622d8612830713ec0f288f8826348a411a8ec281cf0c5460a40158dea005204bc4f306120d14098926d2a8206947be961303465ae47bd88d90c3215940028183036e000c04b8273044a0ce487881e701cd04c627981b5004e008c69c819d00fe00741a283470612072484f833926a606c4170813106be06649aa41b18e4a06c41f1874b06f107261a38309004e0adc19c9353137208c44e141b5804601ba0d8c71b0e4a1ca41f1976f000e5cd435241ad87f600720bfd64b25321caa0a7d5d9071d008e1a2802281c30a2402bc2410361008e18484f3004649b4aa08f7d03465ae47bd88d9094215a400480030532025c11282bb04e643c415281e72395008e18480e100ae0c24070800b0656003446d800503be15bc0db802281c30c2427989950e4a01b40a780cd02fe067413c8fa301a203848128f292ca20024019829120960a9404f417f804e22ba0a7d4550612009c0bf81ad04ca33340a741ad949a01e4507417fa8aa0584184802702fe10cc23b833929e626e41488313035a027a0bfc4f3033a51540058309004e099419c89b9015e00140bf41b186ba30520d6d47f00f2285a0bfc1b1199a11bc1118079078e35020b3d621090a080484592070916487a0afc3812441054e132958901ef0fe40604065803a0a240328994814f000c08c811b0df5019616a83471daa019203ec2a1042a081c0d64065803a0a24032808123cd0196032834705ae0b54053801d05120c24013807d05c201c41b7819d0db6210c07b807904ca14bca7e8dbd02bd03de170812b02a501f61a3801d0512513c42386972ba203f2032c347003a0a24032944f0d2e57441a3801d05121a5c58880fc80e301c41f8811518f501961a382d705aa029c00e82890612009c170820f125e019403e82650a5e53f4a898dbd01ee1a5c36d911d054a210c03c81671a4d01f61a3801d05120b840138309014e0b5c0898d3900fa0d7c0a9cec9108501f616d82d5004e1b6c4008e9b0d3a1a5c1b084590bde01f40ee853b0c661adc35f83ae825707240da40dba12a07ec83a40a7803a0a241a3899505aa0c24013890f00ca0b84054908d0d060e4c07e8dbd014e036c03c8265108631ec0ce817f18e9029e1a3801d0512265403280a90d0603f46de86970db6170c0828459083a42341c982e105aa243c16b82dd0612009c0a98265261604ac0af911d02ce2ca466b8d63014e35320b3c16702ff09b49a890b1045e439a0b3cd011a2633ac68a8cfb1a121c0c9dd415f804e057c0b38d0119c22f2404881b482cf0674136851106b644ea0afc02716da349a0a9cd390512002c07e81051002020422c86db0daa175c2e886a9019e075491480cb04da42340a9904a81b734e407491290eba057a06cc5ef019d02a60a98928814301dc01f80a1189a00fc8ae40a180ee00fc05095d50152220406c40a9a5ae05e49558b92814301dc19080a9007e312c17b8c490dd24b74449889911061efc572812d122a2fcc181882d0e165bec00186ab0a3213bc24084e3132234ec978951902ce0db4084971f01420e7c61c40a981520c2c01f830481b305e45ca83df172502a601f82f7061605fa03bc04500ee02a401f826505fd02a6022803f176101de022803f176200fc6258077061630540bf82fd070101de2328289007e0c9c9c494fd189a2f7c60280a90f0a099a022c03f00ee1d6406c828908ca036c0228e6107320c9c9c494fd1bba35d4054826793c60c74a8996131371011623282890eb200fc0b1830b00160524193938929fa011405780a90006099c4f19513290a584c9ed89b9050236c4a7d8d8085030c1c296811b0d5e52bc036828d021b5bcc35082f081b701dc06c8759007e330c0b1830b067200fc57f8c7d022a0c1c49b828901b6317c0ce810d0502000c9f586af2ab50a064c896e10d6e0a02086c2890246) (q (ReplayFast.packedGroup 6 0x1c99d956d018a529410c407b835e1e2401e97750d0e26a452d8091019a0a140f28225137a014424680c717f22fbc5f3807b1e0d0146a5288d7261601443ab4225835e00f43c4834d0443139c0b6421d83463df40049280843307946918c77063635fa0c4c0cd2ea60624aa642158f2615a49214213ac965622107c02f09ca3faa106c0bd0e6106be04880cd0c79030606094a282a70694aa0869681ef1a4c3449588812302443c2820d007a0a24b85807f24fe2afca80815301ee06bcb2588430ba5083601e970b07fe49fa048c03d041a28b43148a950f120d945378a13140652f40488a6d06b2083c53c85fd060e3ff4b468ff6841f280c5378a6d06b2024401e97f12cce29ac17d8ff6841b3b3c50941fb81024b620f2cb1b071229543c88d27007e4fb41b48c6683bf1db4a0041d38d960e920e5c75d0a5101ee066807a81070afc04141c983b60b0a06cc19701b1071e1a28d48837f378c60941bb8a060bba0dbd4a30d1e26f20d9c0cd0b5222a475941a18b720a1a0cfc5fd143506667eb81e9203503662d980d881670d8c0598367074d064eaa7862e82eb0b742f8416f8a6205bc83882a320f105be15087cc82d75ebc0a3d4f30529044608786a302225ebc0b84141807a0bcc357852504b5045e1f79310820f32fc83d40ff806644dcabb40f182020bc2009c01321ee03c48fb40f5a222428c15091f081e30ab484140b58a1a5bac17840b38d6e4bb2057c2d7213d02268609047054a42ca03bc09f00da0a94151904a807b02bc013803d05e613cc5f9821d2562129201ec0f1011200f401380af09e636bc252863d25620524986807729ae14bc0dd83eb1b02365c6938d9f2fc6363a057c03d218e00f403c84a5004e18f40a4832702e602d45e88ad704a213cc5fb83eb1086089c5dd408982c200f2030c45f0b5500f6013927e806b17bc0ee40218112099401a8021158257a2010c035004209940448e2d02c201dc030944d0c9600fc01182f71ab648fc2fc886718a630241c883272bd100d671682650042192c01f808902c200d404a803d0a7214d40118077000601841d682f71ab609c48d091d701ea40740f88345000100f60d88e2d006a00f40108265007e02240b0807700c2192c01182f71ab6092a01ec0f924da06c41fb83f50b460f1430840358042064c132803f011238b40b0803d015e12ec0e58039006a03f419180ff04d610740d883d300ee0184325802300060bdc6ad821307b64592057c175015e00d419f80fc815f05bc289850524da06ac2d183fa804309947168020811338b4083802304ca02bc0448021889a02dc1e1820d01660c34a73803d0042132c1cd40af84f609c45dc40899c5a008c0838d5b068e49b401f8e2d0362064c083816100ee0d04057803912de000c01a864b00461d6408b930b29fa0d4404a80890426086208bc46f2bd247f480381f12325041e0b0807903620112044c089187210a46114089887e10b460f403d828e0222010c193004200f41fa40e59fe63e74152901e818741ec8d782a523b1028e2a88d8680d343347d581e721c100960348b01004a2e6c9f6843c80d3028c5038069173200945cd8ae7060e045c013877529822dec30a8e1b0e79028e0bd8ae680d34abc0838068804b1cd4011c0230006030c628801f0a9a2b9c0128c4f05ee028c072402581862fd400f8dc101862b9c01180030a36134c628854d0a7a00943ac8141158242420a0c119025e11ec3628919182e13e414783130dda492c95f83810fd21fb43f586b10d5a00743ef932d0b9a1ebc41e8895079e0abc164848f10aa102c0cf81d3071a16bc1a7402595ce37040c09303176637d460b40238186007c0a08bb315ce03946288dc10a9a00944d08c1709f24c0c0118380804b007c6e080e5018605045d98ae718a2153462782f72606305c45b9389004a2f820a0c01f0a9a045e0b08190818708ac00f4025844e2f2a00fc069003e1d640b59611004a061401f80c3060e0bec5658a992fe20682061c0c3004e0664b0180c31562009c0cc81410006045c7c9948f1fee0d645318aa4828314cc013872d25aa1aac54c81412c06000c08b826f134d066655886152c762b2a012c03f2c2205ac0138b7b255e281c5cc8307004905aeb08803f255e313c0138a23186200941818120803f01a401f801f02d6313c51187872c2230c430a82c482d700fc0b58c5102422b9c60b93031b8105aebf88b82803f007c0904069989201a472e830702d60074718861518f21cf20b5c069032222dc5c98179218e01120aec381231901a60908c49060205ac0ae833b00d22ab411b415d824231241808199046e1da40ae4199867205ae0908c4906024d4c04b823682bb0e049548001006a456a034c1211bfa0bd41c083430002584c4e49104801f025c0d894a32b1217a40349271002e001c00781b7023e12740ae40698ef601a20aec20303fa000c091904b02ba22945694069812e0d32007c77b0362025c00794a300d2025c0d892a9036e528cac485e9114220040b5807f007e06643a5812313420e8a0ccc20303fa1274825800302ba0e0c08c849882d706dc10181fd012e06c4ac494a30bd201d4aba84e907464b6493886f513424374127904b02ba000c0b581990d7602e20b5d2a9294656242f488a102d606ccbcd934b070506ce16681190e72) (ReplayFast.packedGroup 6 0x28842308a9681db1d6439a872d01da008c3af86bd1406048c0b586f525aa4d24299808f02765c3c510416ba55e10da076c07b0eb21cb435a81b102aa1bd496a85332b12019c19f8a2113de4b340764155a55e0e0417a8056827729d43af8120809f13a42ed845d0dca147412b86ab009e280c23d84d702320acc3ee87e3106a1ebc1bd93470275051e55d875d156d047601e838b161a223c03a8f7d00c6067419c8f2c82032a1c3ae8a8a811304a4985808881ff320c3af8c7c808f011c2c340fb85ce0bb40f681e31cf903e64008318815b02b46c340e981d207b40f8904e81d3419c101904881a70d2c1c080b9800255a40ae408f922230bc0478a208147284453080790459027e11785631865012675e8ebf0a2d011e73d81f71ce5006611f85c8801f003c30a87850031010e0818128803300641a280470032003c18582d52d4617a430b8267008e006400785e90c2e1854590803d004e167c2cb85a3010e010c01e80271a72067488b90e90386073486095cf1e69010e2d0859f0b2e168c35780030902055427184cd098a127c69c908d2cde200434180ff2491006602385e9001e185c2cf85a30032010c1a692a9119e01241c08707010f03a425c4043808e003c30a82852c964b6403b8019008501de19388da80870a240944019808e17a400786170c2a088443285970b460d34abc822507560124040801908da040a00cd04d1e4e28a2007c0470bd20064309859f003a1dec19a9585296e003c1a695a902e6010c03b850302520a0cb2592d9002e071a03bc04700321dec00e94b72b0a17a4309800f069a010c2cf83352b5205cc97f80f902fd010ead4801d008617a445085450ef24c5c2aa803f08e612cc25b80d30835003e2cf85970bd222840118225002e0a5400786f525fe14dca49829b0172012493f400fac96211412a92a92af2003c32b822a80930c9c195964a8033011c2f489bf0032138400c807b008e17a44df8097000e181c0d5801700fe1dfca49829b131e02e412f88db0251006603d80470bd226fc0438085012e001c30381ab002e1dfc38b872300320124a498077001e579495483cb0a2e0e041538e7280ef1c5c142833f2c964ee435181c68093065c1a4928906d6131426195e50d020a1434586cd0b81011e023804900ee027c3bc869104d5027e02380770efe01240d894a302ba1a441c08fcd0aa201fc09480150de601ea03bd54100ee012402394a30d22024ca5182892f2a0e04044c2c700ad01de08e8049008e5504a5181b705121a4419f825d2a2e15740a38128809355041a28347056e0ce44dc803d004e01240238997012e2c8408e830b00ee0c640ce96ad06aa088c914840710cd01de1a38339001605ac0a4930d26160bc425d9597020101262f180a3252e00f4023867d0cfe5e54aa080971642047430b830b009204a4986825b26150126340867d0cfe5e5433d85e3020604140dc804906e241049c4864e809301240368d39033a4924341807300120a5404f807701120a940e190528147011c34085e32946168c0d88616808f1854957801d0c2a09ac023801d0c2a0d2c0d8815c808f011c0d88614808f00741c0875901461f94a5b96610c2a528c0f780cf27ee07ac113802301f619740238fcd067e166c36d86e3066a34bcb938293024609a2113c01d2f96528a0f7c01d294618542cb80472f9603ee00e94a30702028c011865703d6093c07cc2830251028ea5b801d0c2a515400a826f069603ec30985a30b3e168419a825102ba0e04ace833f01f20a4c051817283d709840f881ea82bb07bc11390d704060572128d2af0c2907ae0f58fb081f70074137834b00861854a5b85e50bc606c4957833f29e65154011801501260e0407c829900ae0a0c63282730db6011c33686571f9a094407d8f33199909ce049801528aa0e0407c833f0696152c19a81732512028a07cc2f505f61262051c09300ae03e40918fcd0536028a137c615003a09ae0d894a284d30a6c93f4139a09e04e4795426782e24c3412dc4bb2b2d09663c2877b09ee0a52129d4fd025109468c9900703da4422127c9cb27ed093642c8243049308d45ca41b3a20e401410191fa831306cc4548a3c8177107405d83a9049102760c4830106060272125c1b12899091e11e94fd066506260c4975314ea05f411841af835e4852120c859048601e45ca4233870a5b5a118ca0d060e28f20d7c1af1f9e08248cc41af83e607c4809404784d2011c0f881ae845f158c0478a24841b405c90e82032235076601885fb0bf251e470d41af83d63eb2021c6150bce010a0b6c0270a660832028c5210f12296c02840cd80f64f0406688650f12009c142833f02da06bcb09904d04b226f41bf81d8835f033406383c906060c0472980cd018e1cb40d98f1904123bda00cc0270ef206bc00c94a2835f4dac3be85330f122a5401381af079a56241a682250e2e02144f2422b9ffe3ec40fb8fe6844f07bc7eb41af8a660a143c480270a8a4b1496a8d690081030630a979b1c363ff2048cbf70eb62fe2023c0471f9d01ee01e807b0122068c7be80070ace49c419f80c0812306bc432807b01220cfc066803d294656241128081209a0372112c5e924e101ee0d78789007a01ec1a642198a161d3a03dc1af0f1200f404880cd050a08947928a5b00f6068c10e83f9000a)))) (q (q (ReplayFast.packedGroup 6 0x13460b40dd807e4af43c38a91001e009c60d80dd14b6008a06ecc0f037e17ec80d900d0eb6599c60c40db942e003cb2e8c0e816304cc15840ab80f6048201ccfef015608040fe81e72442467c01e8f7b2482068c01c971701b502ae0cc901b03fe400c7bd803d03465ae4b8b80e48133009c48782f6812b14d44724065a3a641dc15291a880b300f40f38201233a0164b5c906a80b30a9410e917a807737640024011800a1c9c38f872525a9001600586dd0db60014008830b02461a0c032849708be0ecc05940118066162a002c6d70db61b4c1a28f7b0dba009c002801d00220c2c0918495092e00ec09481492616038c119403b8a920c5c7328372802300740138265020a03f422f844d0162526409184811a72399443c8800800b1b5c36d83451ef6001440080110075014eb5181751b7a045c34d403b804e22b2008c9e301fa02ac0078065132a4e8434b400586721b4c36b94610db60d147bd86dd001600ec002800d00b20044029846b0131016602c95d9029e526434d89cd001e133c23280fb095e0262002c027000a57640a7869b001e1194456403b80b21b5c36d86d3068a3dec19c86dd007a009c17986ab022639940ce82b30fba1f84410888702120374002803b2bb2053c1dc869b0bea2734007841d099e0fbc1f3844b026e0c2c9c38169012a1b9c08e846504810376005800d01b904260088487021259ba06ec1252f320e1a04cc0dd013104be154818f03c6079c7394065801e3dec032411d804e0bcc38884eb0a3e14b461c93cb1845040623280648057400c0ae9105047a08e4015858d207e06348aa40ed836603b410482051f5103b637890f881b747d415290a8818343c47cc404f809e289a04fc027009e2b2204cc04f14a5023e85e9113038a3cc202ec05d03ae0c44018405f8132017a023c0470b0e07f41018ea080bf017c3b686c909ce4abc047959704c5023e04780271ef65622047c099011e26c4beb92b100be1db40138ccf03be49cc93c87710ace0b0c12a81c881331db4beb81e0811f26c4005876d0bb20b7c19f86c900be26c42ec85d5001605443b682df076a023c27383d108b628dc01389d4811f0954742839701024a7a02fca95004e59ac958800f042e26d44ea4025804a282c810805e804b027c50480db013e282404c85fd13fe17e40128a95011d0266014809911024b5c06089fb256627e2060c09911024b5c04f8a090dd200a402f80c114025f944fc92c913e1023e0478a048183026444092d7013e2824374804f0052017c4fc8f112592009486589f08133027c50480292dde14b44f7405f811e281404f8a0900be282c02789ef060e0264b0880c08133013c014809f14122a543c489ff001e17f4910405f81324fb402f8a04813327d404c826d13e5026604c8129256227ec04f8a0905fa009cb0889b50181036e18389ee813327c44fa809f14124ac44fd80990fee1fc43e98881013e28244fd82fd01b600943b980ed061600ba076c09f141227ec17e89f503a2009c10b916881b7027c50489fb05fa27d40e885f92dda082c502819b004e084ca51409f93de036c4f8817d013d036e02f809fa55e281202fc07913dd013e027805f011f27bc03c882680bf00a4027808f013e0c2401e82f30302061c5068a2502920c9c3748b791406138c985946d02e6132c06d811f0076017cb6c89730bfa1aac69d8a1a80bf147c0148181141a220444592d710a6128c21c8245083a565402f8a1881b7023c014804f013e060401e8187141a0c9c0a4817305e60c245128b791406138c00580db1102222c96b8853094610e45088245001a10841918a1a81b7023c1848a250dd2013c17980292db225cc2fe86ab2dc2286a04fc027142a11dc517817913f1023e047804f007a009c01480db013e01e4221847681b7023c027803d05e600a40a1817d1912285204fc02907422832047c04f05f2285a027c02700521cd413a8a20805300a4076873513de2c3450483070a9a009c3ad801f152a003cbcd963b13fd00a60768735005201ec011875b14f100a607687350276013c007809f0f86019c0b08115061601e423c8327158e023c2fe90051f321ce480b830b064e0524a368173037225548a28dbd1f7e00a47d781bd111d027e027800f027603b43ac87350a9a009c051953d1406048c08c809f0eb60c0c00f908b1f263a9c2908865040e0fe403a8138814728341188a3d1b7e28d2027d61101da0404076813b02c21cd43e18067061605241938173012a4c3408a830101d6002c3ac85410d8a04bc06d8739063a028c1428375028e223c0ce804f0aae13741be806327e61ea4410883509e2102206dc12f0d8a03b409d81610e6a1f0c033830b02920c9c0b9930b026a12ec9868079158e1ba418080eb00161d642a080db050a223c0ce804f0aae01d408e80630ad2175c4c88f2d2dfa1b9206dc11501b617d40fd8141140614d41a288e51371036e005816b1406048c15c83451ef6036c828416b829614d41a2875711ca26520b0ca3d0eba28e209dc0ed0e6a058409d96110f8605f4196413b81da1d6439a800f027605e43e1413b804e54f450181230232027c181908b02f2067a04fca25013e5c3a076c73501da003c30580230ebe04ec9578a2082774abc39a80ed001e182c011875f14ea019c184813a81db025c076413b940a) (ReplayFast.packedGroup 6 0x2cc341401d801200cc013833905a6047a004c01d0da61b740088027068a0ce4010809700fe007c4ca80fb005a002403a812925420524088810c801300440148009006e216c19196f30062119427b4031a172032417840298b3e0044005807301665bcc19885710169007e1a28011003d00760088345003a007e0078994803b00841848345003a012c0098011007a009cb7080030d5e007c0148c7b033a1be2014c04b0052009c11a8179008a0932014c013004e092437d401f82360464574401d80220d140364013803a0d14aa08012803b00441a38194802700441a3803923aa13247f54011868a004c091801d0026003c2f48027002212d42a58507098204a404b895f0c221a0c4f14011803a003c29a84810026007cb5185e911360fa40a680111a75007e16e871b0615004e19c801d068e00f4013890f015e550404b801f11de008c0b7801304f634f200fc33900420b7400e9541015e003cb51800b068e009c304801f006a3a3c74880610052045c96c8031281a02ec64f81a10ba2074a01ac339003a5a8c01e8027033a00a600780611a7222b4a6b92d8803f0ce401082dd003a5504057800f2d460d1c01e8027006a0c5c0098029020e007c1f481170db601840fc815701ea014c88c902b1b16443201ac0970672243c00e800f007a009c03880312dc2029a018c02105ba0074aa0800f2d460d1c4e686db006a1a6c08b845d08ca00c201ac01d067200840138dbd0cfe53f4021401d868e00f4013801d1ef60b8419c86db015e243c0108097006a02a403e8071007e013434b81011b7a094a026c03d004e08a417b4035803a1b6c1a3803b02461d2c2f98035092a125c34b81ac803b0074010403f8d3a008c13d90e121ca1994871403180ea399200ec34505ae0074018834705aa4f8418482db004e069401f8dbd02a6008c1b9827b119100fe013922f0a1100c61a3803d00725ae4061401d868e0d1417082d5068e4f84184802700620bdc00e821f030a05e40c3804501d500c616b82dd281a0d1c184800b007a009c01885d70bb6174406c80cf0d320754080840500ea04a4093812b115a09043828f31217a0704872403185b60b541a380270d2e1a746de81010a1100a61a3803d1fe63ed41508f9c803f0d1c01e8ee31d7a0a8474c401980625844007805f007e009c00c89bd2b124abc040854d067e00a4142823d003e52940ec402980be00fcb08800f004e0064ac4833f01024abc01489bd2f2a139c2a2828b06ae296c432805101ee031c03a8a2908ce086418181888063009c02f803f255e58442da8505003200a400789bd2b1213fcbca84e70a8a0cfc01880ed050a597c432805101ee315403a80568063003c4de8081014a562419f828b09aa05cc076823f043228a41068165033a1ce47d78d2b176d00a600780ab00f6020405280290122061401840199efa020401380190b4e168c396859d24da24fc02f803f09ce1b9499f961300060874b5c84cd02ce0ee419f96110f1e141499d817111b255b4514804d050a0334116404d804e55b402f803f0a9a007c02e81af058217140268c9302f62a3a00cc01901475844007401981020062014c02914f500c623e8b408033009c00c94570ace017c01f96112b1226f494182190b6a141427397950bb2175c05f828b047652ec076816501462bb4018807501a23c3200cc5670aca009cac489bd014a3e8400c828503b6077400b85690b6a140c28281c68033009c4de958900be153400f80190cae198c10640dd8072083a05dc39d001d016610e805881030d1c040834b2b1202041a5834706824b2c370926d052e5ae40da4095860e0bf4006408186960d1c04a80030102528c2d1879324da3dec0c14081801e02041a382eb06820d2c3c3806107c64cec36b80bb049649b434683f481770d2c007809506821e1c03083e325b202041a38123053609a49c4863c812b1e1400780950bd21dec4c88610812b003c1a583472946138c04a4081aa8202ec1a3834b06824b2a030c08111b604a4081806101f902ee06d877b0f0a13dc3c3834104b2490ca7980bb24fd036e1a583472b1102ee1a583470f0a34e40c8819d04f60e5205ac13f01e1023e0fc81e31f1d023620e83f7017501fe28780b480b3465401e807f00ca0164878407fa32a02340fa81e900fd02368e582a5059d01fe7ec8fe9054a3e4202bc19d011d00360468057182a036c60c807f182e2fec56d84db218e306c00686c507ae072c23782652141036e03f8c1700ae30543bd8be9177e06c40ce808d28aa306c006875f001e303c2fd911e811b015c073407f811a015c5f4802107020c0c60c807f02a902de305800e811b1e1405b8021011902de02b80e0811b0d4c954405780be0132010c0970615003602b808d181a306c0268c150ebe1944481845f15b60c5426d8021016e00341418590816f013460a8c11085a306c310875f0ca22fec36284410c96072c91d877b1831023660d804d182a1d7c3288bfb0d8a015c56d8315004230446d584ed081e09945ea40218042113413b80b7011a0cac19e82110205015e02b804dac220134608803f1522303c50b878701b62194606953d00060b2c5df40db8f0e0134608803f1522303c0078a17004e306c60b827d01b617ec3108713202e3064aab97bd1379013601f8c0f001e285c06e8a5b089e)) (q (ReplayFast.packedGroup 6 0x3c30280150a7249c4002803f1e89002e006808100120c94026800b00f602ac0f28271005e007424c833700350036040800c80230204008402180124ac400fc01d00a60bda00dc301046a3f5407f40118022007c00d823d003200249c3812880370044006832500450046000802100460064008801b05160132008c01f0046004496c8077003204a2008c01900460084000805700860044027812901120cfc087803c804700640044021803e008400485330095008600f80bd0be6008496c8077010a213c09440138026009c0194021803e02f40008045006e05b4021833f00b21a8c01d8128803f000400f800f002a008c000802100a9008e051801e8043013c004809d064e0524a368048803f000401a401b809e027400f824100a20bda009c0150082009c018400180320002005c05f06520022000c21d00020024a93805d00720c941fc40018362087400d834b2c26000400982352a82006c1a5961300020694004833f005a0fe40e7823f050a002cb1f82f6803706c401080250056006c027954100450016002804680b7001402d405d800a06ea02cc0052771015e00280a480ab0014049402f800a00ba029c00500cd01460028162809f00141c04001800a0002026c0052551012e00292c48093001462b4045800a3512021c0052b1100fe00295e4807b00149eb403b800a4b3201cc005267500de002872c806b00144de4033800a3bc2018c0051ddd00b6002825c80570014001926d143e5aecaa0816680370014aa0801a804b00140108003036201ec055827f004a006c002926d2cca513443b869f0305009600283810ec2004a010c00503620024010808101ba0874012821b003900960028021010203741c0802380463decb5c80c103fa0192011c20903fe008c7ec829d053e3e446428fe8804707fc1048f61042a3fa41558f908027004c6d7830717e50086936800f2cca25ba00ec07b0279006e04080dc801b00141a640098102001400d802d01ba006c016800d000a002462d400d800a009400d802d24d65f84aab802b00620a1411d81b124da023400680210002488c90995e31da6486c72186530ea6008a006c01b005a025400e800d181200cc189831118a605dc5da4033a46608248044031abd20092015c2832bd10096002801b005a029200dc081000a006c012802d000200acb2583e3000e06a495482832ae900ae002802d003602e4012c2f50602003200dc025003600ac018800501a500ae002801b0102009401685e92c96555c142887725d600c490d802b244500c604a801d17ed006e0028081005a006c1f192a9000e06a200dc005010200b400d401d812a0072012c081000a009401681b125510096007860d067e06c40198015050608e412383e3000e02149a98a43004a003417c8d86804b00b4ba9800503620054935819705f600dc0008ef11dde4554b1c8807028a522c012402d800a0e0404a802d001a00740d88031000a0e0404a802d001a007418080350a56361a018c00507020254016800d003a0c0405b80332c6202b2016c00507020bd417d802d006200d405b8498806b00143ac80350e5900ce007964b002900c6016875903620014b18935303260054007833f13a900b6002838105ea0bec04a8bf6802b0014019802d002a006493f402d800a00c40408033005a00d402d4031800a020401980310c160064016853925fe057424c8083015900de0028019046a015411b4033800a024c002802d0062182c00c838100ce0bd400689a1002a001400c80670136000c019812301de2f24074819d1f1900ce002801900ce13f2018c005003200b4161803306961bd428a872d070200c401ac01900f6126435e8083046a361a019c00505860d2c9a4402da6a61da402f802d065e2ab493f86f305ea035a018c06705ea0032016c00507020572014c00500b6592c17282e30a0656a42f4800f051623bc7658463260a53f493f4027800a016c96c80852c9617cc29c86f50092080c7468e8b0081002e01381a70015009e0d896b901aa009c5e683031775009e0138209202a3c4c0e28fc0804f3e0c91e81c522c500960028e572209008604080050032057a00fc00501be04a200ec06b082d004e18083031895004600c800500f6036c39680a50702019c181824280130024005d19f04123f5a004c1f103e6406a002c0052a820024b5c8004801300141a28f7b00220162002c011068a265419c80090096004c013800f012e002c04c86fb000a062c4f1804e800b00f402580270026025c0058c7b033a1bec19c8099001e17d41a28005001200446258c4d0dd20504001896f25420fb461189e300d2018c04f80f31e51002e1a28005002200f400e81150015007600e8097001e00240258013004e00944f1821e803b025c1a2804b002600f4013808b030a0fc40ce82791f45002e37c808f05b10016002801d001e0ce41a2800b0012012c008812f01f626e400f89e3020a03f408b83ef089a1c6c2f28f8725d64984b5580f8803f002c0374005801601bc00e800f0a0a0d140058009020a03f4091908d0e9611341f684e30196567400292e880170ce42a5801d001200440058345001e04bc0108123211a1d2c184930b029253f44c884e30a6a2b8c0a580b113c600ec062401d8022042a004c011068a265400780fb0016002400e81230042) (q (ReplayFast.packedGroup 3 0x10473882031d21006e73782031d1d00360ad95df02b239bc0a6400380160064002834b00124b5429b80030a3200dc355801115820a0c1448057001a026c1c1812d0932046417488290fce34e40988181189a0af4602400d803200141a5805700160064027830106960024560927e8017004400c800505120d2c005802100ad002e00c80050696003c006805b00220064002828305120bdc208800b00f20282006c0110032001414185f30512007c1a5800909ee4b640148017010a071a005c01100320014144828305ee087c20882b5014100160048005064e0032002c081009a002c0278303010e003400480430dea) (ReplayFast.packedGroup 2 0x400c80092562004400c800505060a241a580090016000c0078605002a14e40ee8007002e004c08f804f003600341c189a10f361262006c01100320014141800b0006003c00a853900120d2c30281dd002e001c08f8013009e1bd4006401b8036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35618 : (runProg 6 (evenMask 217) (s35618,get4 s35618 0) p35618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3159 := (m.upC 61 0 [60, 63, 57] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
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
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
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
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h70 h78 h84 h86 h92 h96 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u96 (R u92 Z1446 92) 96) 124)
  have u90 := (R u124 (R u96 (R u92 Z1452 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1458 92) 96) 124)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35618 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R Z7007 u70 70),(R u1 Z8 1)⟩,⟨(R u22 Z1111 22),(R Z4744 u76 76),Z7775,(R u22 Z1111 22)⟩,⟨Z2006,(R (R Z5131 u78 78) u91 91),Z2006,Z2006⟩,⟨Z2762,Z5746,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z232 65),Z3873,Z7246,(R u65 Z232 65)⟩,⟨(R Z1226 u32 32),(R Z4841 u91 91),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5245 u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2870,(R Z6068 u70 70),Z2870,Z2870⟩⟩,⟨⟨(R Z402 u70 70),(R (R Z4144 u78 78) u91 91),Z7458,(R Z402 u70 70)⟩,⟨(R u22 Z1536 22),(R Z4933 u76 76),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u109 Z2315 109),(R Z5392 u84 84),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3158,(R Z6719 u70 70),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z784 16),(R Z4452 u90 90),Z7598,(R u16 Z784 16)⟩,⟨(R u107 Z1818 107),(R Z5036 u76 76),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2520 113),(R (R Z5593 u90 90) u91 91),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u96 Z3306 96),Z6878,(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,Z7045,(R u65 Z34 65)⟩,⟨Z1158,(R Z4763 u78 78),Z7793,Z1158⟩,⟨Z2051,(R Z5159 u78 78),Z2051,Z2051⟩,⟨Z2795,Z5816,Z2795,Z2795⟩⟩,⟨⟨Z320,(R Z3978 u78 78),Z7277,Z320⟩,⟨Z1315,Z4870,Z1315,Z1315⟩,⟨Z2206,Z5279,Z2206,Z2206⟩,⟨(R u113 Z2924 113),Z6302,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4188 u78 78),Z7488,(R (R Z507 u76 76) u78 78)⟩,⟨Z1592,(R Z4970 u76 76),Z1592,Z1592⟩,⟨(R u45 Z2333 45),(R Z5512 u90 90),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3198,Z6758,Z3198,Z3198⟩⟩,⟨⟨Z907,(R Z4508 u91 91),Z7631,Z907⟩,⟨Z1870,(R Z5059 u78 78),Z1870,Z1870⟩,⟨(R u113 Z2554 113),(R Z5634 u90 90),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3375,(R Z6933 u70 70),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3735,Z7149,Z88⟩,⟨Z1179,(R Z4785 u84 84),Z7851,Z1179⟩,⟨Z2067,(R Z5178 u78 78),Z2067,Z2067⟩,⟨Z2831,Z5841,Z2831,Z2831⟩⟩,⟨⟨Z346,(R Z4056 u76 76),Z7409,Z346⟩,⟨Z1467,Z4892,Z1467,Z1467⟩,⟨(R u107 Z2234 107),Z5303,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2989,Z6356,Z2989,Z2989⟩⟩,⟨⟨(R u45 Z628 45),Z4252,Z7514,(R u45 Z628 45)⟩,⟨(R u96 (R u92 Z1658 92) 96),(R (R Z4989 u76 76) u90 90),(R u96 (R u92 Z1658 92) 96),(R u96 (R u92 Z1658 92) 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5537,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3236,Z6800,Z3236,Z3236⟩⟩,⟨⟨Z995,Z4616,Z7663,Z995⟩,⟨(R u45 Z1892 45),(R (R Z5079 u78 78) u84 84),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2626,(R Z5676 u91 91),Z2626,Z2626⟩,⟨Z3488,(R Z6958 u70 70),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z160,Z3799,Z7213,Z160⟩,⟨Z1195,Z4821,Z1195,Z1195⟩,⟨Z2089,(R Z5204 u84 84),Z2089,Z2089⟩,⟨Z2850,Z5868,Z2850,Z2850⟩⟩,⟨⟨(R u16 Z364 16),(R Z4102 u76 76),Z7428,(R u16 Z364 16)⟩,⟨Z1506,(R (R Z4914 u76 76) u78 78),Z1506,Z1506⟩,⟨(R u107 Z2270 107),(R (R Z5347 u84 84) u90 90),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 (R u92 Z3097 92) 124),Z6492,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨Z724,Z4380,Z7558,Z724⟩,⟨Z1756,(R Z5008 u76 76),Z1756,Z1756⟩,⟨(R u49 Z2490 49),Z5566,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3278,Z6833,Z3278,Z3278⟩⟩,⟨⟨Z1094,Z4696,Z7702,Z1094⟩,⟨Z1968,(R Z5111 u78 78),Z1968,Z1968⟩,⟨(R u49 Z2682 49),(R Z5703 u91 91),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3566,(R Z6976 u70 70),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R Z7015 u70 70),(R u65 Z21 65)⟩,⟨(R u22 Z1115 22),(R Z4749 u76 76),Z7780,(R u22 Z1115 22)⟩,⟨Z2021,(R (R Z5136 u78 78) u91 91),Z2021,Z2021⟩,⟨Z2772,Z5794,Z2772,Z2772⟩⟩,⟨⟨(R Z244 u70 70),Z3877,Z7260,(R Z244 u70 70)⟩,⟨(R u96 Z1247 96),(R Z4845 u91 91),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2155,(R Z5252 u91 91),Z2155,Z2155⟩,⟨Z2878,(R Z6088 u70 70),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z434 65),(R Z4160 u78 78),Z7465,(R u65 Z434 65)⟩,⟨(R u96 Z1549 96),(R (R (R Z4939 u76 76) u84 84) u90 90),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u109 Z2320 109),(R Z5398 u84 84),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3179,(R Z6725 u70 70),Z3179,Z3179⟩⟩,⟨⟨(R u16 Z792 16),(R Z4466 u90 90),Z7602,(R u16 Z792 16)⟩,⟨Z1833,(R Z5041 u76 76),Z1833,Z1833⟩,⟨(R u49 Z2524 49),(R Z5604 u90 90),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u96 Z3310 96),(R Z6892 u70 70),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,Z7078,(R u1 Z39 1)⟩,⟨Z1163,(R Z4768 u84 84),Z7804,Z1163⟩,⟨Z2055,(R Z5164 u78 78),Z2055,Z2055⟩,⟨Z2809,Z5823,Z2809,Z2809⟩⟩,⟨⟨Z328,Z3996,Z7289,Z328⟩,⟨Z1325,Z4875,Z1325,Z1325⟩,⟨(R u43 Z2217 43),Z5286,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2942,Z6313,Z2942,Z2942⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z4204 u90 90),Z7493,(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u96 Z1602 96),(R Z4974 u76 76),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u45 Z2337 45),(R Z5521 u91 91),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3204,Z6781,Z3204,Z3204⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z4524,Z7639,(R (R Z933 u84 84) u90 90)⟩,⟨Z1877,(R Z5064 u78 78),Z1877,Z1877⟩,⟨(R u113 Z2558 113),(R Z5639 u90 90),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3432,(R Z6938 u70 70),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,Z7189,(R u65 Z115 65)⟩,⟨Z1183,(R Z4792 u84 84),Z1183,Z1183⟩,⟨Z2077,(R Z5183 u78 78),Z2077,Z2077⟩,⟨Z2836,Z5846,Z2836,Z2836⟩⟩,⟨⟨Z351,(R Z4068 u76 76),Z7414,Z351⟩,⟨Z1487,Z4897,Z1487,Z1487⟩,⟨(R u107 Z2238 107),Z5309,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z6414,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4266 u84 84) u91 91),Z7532,(R u109 Z660 109)⟩,⟨(R u96 Z1666 96),(R (R Z4994 u76 76) u91 91),(R u96 Z1666 96),(R u96 Z1666 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5551,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3246,Z6806,Z3246,Z3246⟩⟩,⟨⟨Z1002,Z4628,Z7669,Z1002⟩,⟨(R u109 Z1930 109),(R (R Z5083 u78 78) u84 84),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2650 u60 60),(R Z5682 u91 91),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3501,(R Z6963 u70 70),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z164,Z3822,Z7219,Z164⟩,⟨Z1200,(R (R Z4826 u90 90) u91 91),Z1200,Z1200⟩,⟨Z2093,(R Z5223 u91 91),Z2093,Z2093⟩,⟨Z2854,Z5984,Z2854,Z2854⟩⟩,⟨⟨(R u16 Z368 16),(R Z4116 u76 76),Z7432,(R u16 Z368 16)⟩,⟨Z1514,(R (R Z4919 u76 76) u78 78),Z1514,Z1514⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z5352 u84 84) u91 91),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u45 Z3108 45),Z6588,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z761,Z4402,Z7569,Z761⟩,⟨Z1771,(R Z5022 u76 76),Z1771,Z1771⟩,⟨(R u113 Z2508 113),Z5571,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u96 Z3294 96),Z6852,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u22 Z1099 22),Z4716,Z7707,(R u22 Z1099 22)⟩,⟨Z1975,(R (R Z5116 u78 78) u90 90),Z1975,Z1975⟩,⟨(R u113 Z2714 113),Z5724,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3574,(R Z6980 u70 70),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3654,(R Z7023 u70 70),(R u65 Z25 65)⟩,⟨Z1148,(R Z4754 u78 78),Z7784,Z1148⟩,⟨Z2041,(R Z5141 u78 78),Z2041,Z2041⟩,⟨(R Z2782 u86 86),Z5803,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u22 Z267 22),Z3881,Z7265,(R u22 Z267 22)⟩,⟨(R (R Z1301 u90 90) u91 91),Z4851,(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨Z2178,(R Z5257 u91 91),Z2178,Z2178⟩,⟨Z2882,Z6176,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z449 65),(R Z4167 u78 78),Z7478,(R u65 Z449 65)⟩,⟨Z1584,(R (R Z4946 u76 76) u84 84),Z1584,Z1584⟩,⟨(R u109 Z2325 109),(R Z5408 u84 84),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3183,(R Z6729 u70 70),Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4484 u91 91),Z7608,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1850,(R Z5046 u76 76),Z1850,Z1850⟩,⟨(R u49 Z2530 49),(R Z5621 u90 90),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3326,(R Z6905 u70 70),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,Z7098,(R u1 Z44 1)⟩,⟨Z1167,Z4773,Z7812,Z1167⟩,⟨Z2059,(R Z5168 u78 78),Z2059,Z2059⟩,⟨Z2819,Z5828,Z2819,Z2819⟩⟩,⟨⟨Z332,Z4030,Z7399,Z332⟩,⟨(R Z1330 u28 28),Z4879,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u43 Z2225 43),Z5291,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2966,Z6320,Z2966,Z2966⟩⟩,⟨⟨(R u43 Z531 43),Z4220,Z7503,(R u43 Z531 43)⟩,⟨Z1612,(R (R (R Z4979 u76 76) u90 90) u91 91),Z1612,Z1612⟩,⟨(R u109 Z2357 109),(R Z5526 u91 91),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3208,Z6789,Z3208,Z3208⟩⟩,⟨⟨(R (R Z983 u84 84) u91 91),Z4540,Z7652,(R (R Z983 u84 84) u91 91)⟩,⟨Z1883,(R Z5068 u78 78),Z1883,Z1883⟩,⟨(R u49 Z2588 49),(R Z5646 u90 90),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3439,(R Z6943 u70 70),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3761,Z7194,(R u65 Z125 65)⟩,⟨Z1187,(R Z4797 u84 84),Z1187,Z1187⟩,⟨Z2081,(R Z5189 u78 78),Z2081,Z2081⟩,⟨Z2840,Z5853,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4076 u76 76) u91 91),Z7419,(R u16 Z355 16)⟩,⟨Z1491,(R (R Z4904 u76 76) u78 78),Z1491,Z1491⟩,⟨Z2242,(R Z5331 u84 84),Z2242,Z2242⟩,⟨(R u124 Z3080 124),Z6434,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u16 Z673 16),(R Z4288 u84 84),Z7536,(R u16 Z673 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z4998 u76 76) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u16 Z2455 16),Z5557,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3260,Z6814,Z3260,Z3260⟩⟩,⟨⟨(R u22 Z1044 22),Z4652,Z7682,(R u22 Z1044 22)⟩,⟨Z1955,(R (R Z5102 u78 78) u90 90),Z1955,Z1955⟩,⟨(R u124 Z2659 124),(R Z5689 u91 91),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3530,(R Z6967 u70 70),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3828,Z7227,(R Z190 u84 84)⟩,⟨(R u22 Z1205 22),(R Z4831 u90 90),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2097,Z5233,Z2097,Z2097⟩,⟨Z2860,(R Z6036 u70 70),Z2860,Z2860⟩⟩,⟨⟨Z372,(R Z4124 u78 78),Z7437,Z372⟩,⟨Z1518,(R (R Z4924 u76 76) u90 90),Z1518,Z1518⟩,⟨(R u45 Z2306 45),(R Z5369 u84 84),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3137 109),Z6600,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z773 u80 80),Z4416,Z7574,(R Z773 u80 80)⟩,⟨Z1778,(R Z5027 u76 76),Z1778,Z1778⟩,⟨(R u113 Z2512 113),Z5576,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3298,Z6856,Z3298,Z3298⟩⟩,⟨⟨(R u22 Z1103 22),(R Z4734 u76 76),Z7722,(R u22 Z1103 22)⟩,⟨Z1986,(R (R Z5121 u78 78) u90 90),Z1986,Z1986⟩,⟨(R u113 Z2725 113),Z5730,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3589,(R Z6988 u70 70),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3674,(R Z7032 u70 70),(R u65 Z29 65)⟩,⟨Z1152,(R Z4759 u78 78),Z7789,Z1152⟩,⟨Z2047,(R Z5146 u78 78),Z2047,Z2047⟩,⟨(R Z2786 u86 86),Z5809,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨Z309,Z3885,Z7270,Z309⟩,⟨(R Z1306 u91 91),Z4855,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2202,Z5263,Z2202,Z2202⟩,⟨Z2890,Z6230,Z2890,Z2890⟩⟩,⟨⟨Z475,(R Z4173 u78 78),Z7482,Z475⟩,⟨Z1588,(R (R Z4951 u76 76) u84 84),Z1588,Z1588⟩,⟨Z2329,(R Z5414 u84 84),Z2329,Z2329⟩,⟨Z3191,Z6744,Z3191,Z3191⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4494 u91 91),Z7623,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1859,(R Z5052 u76 76),Z1859,Z1859⟩,⟨(R u113 Z2550 113),(R Z5628 u90 90),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3357,(R Z6913 u70 70),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,Z7140,(R u65 Z69 65)⟩,⟨Z1175,Z4779,Z7829,Z1175⟩,⟨Z2063,(R Z5173 u78 78),Z2063,Z2063⟩,⟨Z2823,Z5834,Z2823,Z2823⟩⟩,⟨⟨Z336,Z4048,Z7405,Z336⟩,⟨(R Z1382 u28 28),Z4885,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2229 107),Z5298,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2978,Z6342,Z2978,Z2978⟩⟩,⟨⟨(R u16 Z576 16),Z4236,Z7508,(R u16 Z576 16)⟩,⟨(R u96 (R u92 Z1652 92) 96),(R (R Z4984 u76 76) u90 90),(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,⟨(R u109 Z2363 109),Z5533,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3220,Z6793,Z3220,Z3220⟩⟩,⟨⟨(R Z988 u91 91),Z4592,Z7656,(R Z988 u91 91)⟩,⟨Z1887,(R (R Z5074 u78 78) u84 84),Z1887,Z1887⟩,⟨(R u113 Z2605 113),(R Z5658 u91 91),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3456,(R Z6947 u70 70),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,Z7201,(R u65 Z130 65)⟩,⟨Z1191,Z4815,Z1191,Z1191⟩,⟨Z2085,(R (R Z5196 u84 84) u91 91),Z2085,Z2085⟩,⟨Z2846,Z5859,Z2846,Z2846⟩⟩,⟨⟨Z359,(R Z4092 u76 76),Z7423,Z359⟩,⟨Z1498,(R (R (R Z4909 u76 76) u78 78) u91 91),Z1498,Z1498⟩,⟨(R u43 Z2247 43),(R Z5336 u84 84),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3092 124),Z6460,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u16 Z683 16),(R Z4308 u84 84),Z7544,(R u16 Z683 16)⟩,⟨Z1742,(R Z5004 u76 76),Z1742,Z1742⟩,⟨(R Z2483 u80 80),Z5561,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3264,Z6824,Z3264,Z3264⟩⟩,⟨⟨(R Z1089 u86 86),Z4676,Z7687,(R Z1089 u86 86)⟩,⟨Z1964,(R Z5107 u78 78),Z1964,Z1964⟩,⟨(R u124 Z2668 124),(R Z5697 u91 91),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3545,(R Z6971 u70 70),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z194,Z3854,Z7236,Z194⟩,⟨(R u22 Z1213 22),(R Z4836 u90 90),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2101,(R Z5239 u90 90),Z2101,Z2101⟩,⟨Z2866,(R Z6052 u70 70),Z2866,Z2866⟩⟩,⟨⟨Z389,(R Z4136 u78 78),Z7453,Z389⟩,⟨Z1526,(R Z4929 u76 76),Z1526,Z1526⟩,⟨(R u45 Z2311 45),(R Z5384 u84 84),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3145 109),(R Z6714 u70 70),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4428 u90 90),Z7580,(R u16 Z778 16)⟩,⟨Z1782,(R Z5031 u76 76),Z1782,Z1782⟩,⟨(R u113 Z2516 113),Z5582,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u124 Z3302 124),Z6870,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u22 Z1107 22),(R (R Z4739 u76 76) u91 91),Z7771,(R u22 Z1107 22)⟩,⟨(R Z1993 u70 70),(R (R Z5126 u78 78) u90 90),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u22 Z2749 22),Z5741,(R u22 Z2749 22),(R u22 Z2749 22)⟩,⟨Z3595,(R Z7003 u70 70),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R Z7008 u70 70),(R u1 Z18 1)⟩,⟨(R u22 Z1112 22),(R Z4745 u76 76),Z7776,(R u22 Z1112 22)⟩,⟨Z2017,(R (R Z5132 u78 78) u91 91),Z2017,Z2017⟩,⟨Z2763,Z5748,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z233 65),Z3874,Z7247,(R u65 Z233 65)⟩,⟨(R u96 Z1235 96),(R Z4842 u91 91),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5246 u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2872,(R Z6070 u70 70),Z2872,Z2872⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R Z4146 u78 78),Z7459,(R (R Z403 u70 70) u80 80)⟩,⟨(R u22 Z1537 22),(R Z4935 u76 76),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u109 Z2316 109),(R Z5393 u84 84),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3159,(R Z6722 u70 70),Z3159,Z3159⟩⟩,⟨⟨(R u16 Z786 16),(R Z4454 u90 90),Z7599,(R u16 Z786 16)⟩,⟨(R u107 Z1827 107),(R Z5037 u76 76),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2521 113),(R Z5599 u90 90),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u124 Z3307 124),Z6880,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨Z35,Z3682,Z7068,Z35⟩,⟨Z1159,(R Z4764 u78 78),Z7795,Z1159⟩,⟨Z2052,(R Z5160 u78 78),Z2052,Z2052⟩,⟨Z2796,Z5818,Z2796,Z2796⟩⟩,⟨⟨Z321,(R Z3980 u78 78),Z7282,Z321⟩,⟨Z1316,Z4871,Z1316,Z1316⟩,⟨(R u43 Z2212 43),Z5281,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2928 113),Z6304,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4198,Z7489,(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R Z1597 u32 32),(R Z4971 u76 76),(R Z1597 u32 32),(R Z1597 u32 32)⟩,⟨(R u45 Z2334 45),(R Z5513 u90 90),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3201,Z6760,Z3201,Z3201⟩⟩,⟨⟨(R (R (R Z930 u84 84) u86 86) u90 90),(R Z4510 u91 91),Z7634,(R (R (R Z930 u84 84) u86 86) u90 90)⟩,⟨Z1873,(R (R Z5060 u78 78) u90 90),Z1873,Z1873⟩,⟨(R u113 Z2555 113),(R Z5636 u90 90),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3382,(R Z6934 u70 70),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3737,Z7159,(R u1 Z89 1)⟩,⟨Z1180,(R (R Z4786 u84 84) u90 90),Z1180,Z1180⟩,⟨Z2068,(R Z5179 u78 78),Z2068,Z2068⟩,⟨Z2833,Z5842,Z2833,Z2833⟩⟩,⟨⟨Z347,(R (R Z4058 u76 76) u84 84),Z7410,Z347⟩,⟨Z1468,Z4893,Z1468,Z1468⟩,⟨(R u107 Z2235 107),Z5305,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2997 u90 90),Z6384,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4258 u84 84),Z7519,(R u45 Z634 45)⟩,⟨(R u96 Z1660 96),(R (R Z4990 u76 76) u90 90),(R u96 Z1660 96),(R u96 Z1660 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5538,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3237,Z6801,Z3237,Z3237⟩⟩,⟨⟨Z996,Z4620,Z7664,Z996⟩,⟨(R u109 Z1918 109),(R (R Z5080 u78 78) u84 84),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2628,(R Z5678 u91 91),Z2628,Z2628⟩,⟨Z3489,(R Z6959 u70 70),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z161,Z3800,Z7215,Z161⟩,⟨Z1196,Z4822,Z1196,Z1196⟩,⟨Z2090,(R Z5206 u84 84),Z2090,Z2090⟩,⟨Z2851,Z5871,Z2851,Z2851⟩⟩,⟨⟨Z365,(R Z4104 u76 76),Z7429,Z365⟩,⟨Z1507,(R (R Z4915 u76 76) u78 78),Z1507,Z1507⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z5348 u84 84) u90 90),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 (R u92 Z3098 92) 124),Z6530,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨(R u16 Z729 16),Z4388,Z7563,(R u16 Z729 16)⟩,⟨Z1768,(R Z5010 u76 76),Z1768,Z1768⟩,⟨(R u49 Z2505 49),Z5567,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u124 Z3291 124),Z6849,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u22 Z1096 22),Z4702,Z7703,(R u22 Z1096 22)⟩,⟨Z1969,(R Z5113 u78 78),Z1969,Z1969⟩,⟨(R u113 Z2708 113),Z5719,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3569,(R Z6977 u70 70),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R Z7016 u70 70),(R u65 Z22 65)⟩,⟨(R u22 Z1117 22),(R Z4750 u76 76),Z7781,(R u22 Z1117 22)⟩,⟨Z2022,(R (R Z5137 u78 78) u91 91),Z2022,Z2022⟩,⟨Z2774,Z5795,Z2774,Z2774⟩⟩,⟨⟨(R u22 Z261 22),Z3878,Z7261,(R u22 Z261 22)⟩,⟨(R (R Z1250 u84 84) u86 86),(R Z4847 u91 91),(R (R Z1250 u84 84) u86 86),(R (R Z1250 u84 84) u86 86)⟩,⟨Z2175,(R Z5253 u91 91),Z2175,Z2175⟩,⟨Z2879,(R Z6098 u70 70),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z437 65),(R Z4164 u78 78),Z7467,(R u65 Z437 65)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u90 90),(R (R (R Z4940 u76 76) u84 84) u91 91),(R (R (R Z1570 u78 78) u86 86) u90 90),(R (R (R Z1570 u78 78) u86 86) u90 90)⟩,⟨(R u109 Z2322 109),(R Z5399 u84 84),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3180,(R Z6726 u70 70),Z3180,Z3180⟩⟩,⟨⟨(R u16 Z795 16),(R Z4468 u90 90),Z7603,(R u16 Z795 16)⟩,⟨Z1837,(R Z5042 u76 76),Z1837,Z1837⟩,⟨(R u49 Z2525 49),(R Z5606 u90 90),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3318,(R Z6897 u70 70),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,Z7081,(R u1 Z41 1)⟩,⟨Z1164,Z4770,Z7805,Z1164⟩,⟨Z2056,(R Z5165 u78 78),Z2056,Z2056⟩,⟨Z2815,Z5824,Z2815,Z2815⟩⟩,⟨⟨Z329,(R Z3998 u90 90),Z7291,Z329⟩,⟨Z1326,Z4876,Z1326,Z1326⟩,⟨(R u43 Z2222 43),Z5287,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2946,Z6314,Z2946,Z2946⟩⟩,⟨⟨Z512,(R Z4206 u91 91),Z7497,Z512⟩,⟨(R u96 Z1606 96),(R Z4975 u76 76),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u45 Z2338 45),(R Z5523 u91 91),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3205,Z6784,Z3205,Z3205⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),Z4532,Z7640,(R (R Z934 u86 86) u90 90)⟩,⟨Z1879,(R Z5065 u78 78),Z1879,Z1879⟩,⟨(R u49 Z2576 49),(R Z5642 u90 90),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3433,(R Z6940 u70 70),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,Z7190,(R u65 Z116 65)⟩,⟨Z1184,(R Z4793 u84 84),Z1184,Z1184⟩,⟨Z2078,(R Z5185 u78 78),Z2078,Z2078⟩,⟨Z2837,Z5848,Z2837,Z2837⟩⟩,⟨⟨Z352,(R (R Z4070 u76 76) u90 90),Z7415,Z352⟩,⟨Z1488,Z4899,Z1488,Z1488⟩,⟨(R u107 Z2239 107),Z5312,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z6418,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4270 u84 84),Z7533,(R u109 Z663 109)⟩,⟨(R u96 (R u92 Z1669 92) 96),(R (R Z4995 u76 76) u91 91),(R u96 (R u92 Z1669 92) 96),(R u96 (R u92 Z1669 92) 96)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5553,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3248,Z6809,Z3248,Z3248⟩⟩,⟨⟨Z1005,Z4636,Z7674,Z1005⟩,⟨(R u109 Z1931 109),(R (R Z5084 u78 78) u84 84),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2651,(R Z5683 u91 91),Z2651,Z2651⟩,⟨Z3505,(R Z6964 u70 70),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z180,Z3823,Z7223,Z180⟩,⟨Z1201,(R Z4827 u90 90),Z1201,Z1201⟩,⟨Z2094,Z5224,Z2094,Z2094⟩,⟨Z2855,Z5996,Z2855,Z2855⟩⟩,⟨⟨Z369,(R Z4118 u76 76),Z7433,Z369⟩,⟨Z1515,(R (R Z4920 u76 76) u78 78),Z1515,Z1515⟩,⟨(R u45 Z2299 45),(R (R Z5358 u84 84) u91 91),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 Z3115 45),Z6594,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z764,Z4404,Z7570,Z764⟩,⟨Z1774,(R Z5023 u76 76),Z1774,Z1774⟩,⟨(R u113 Z2509 113),Z5572,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u124 Z3295 124),Z6853,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u22 Z1100 22),Z4720,Z7708,(R u22 Z1100 22)⟩,⟨Z1980,(R (R Z5118 u78 78) u90 90),Z1980,Z1980⟩,⟨(R u113 Z2718 113),Z5726,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3575,(R Z6981 u70 70),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,(R Z7027 u70 70),(R u65 Z26 65)⟩,⟨Z1149,(R (R Z4755 u78 78) u90 90),Z7786,Z1149⟩,⟨Z2043,(R Z5142 u78 78),Z2043,Z2043⟩,⟨(R Z2783 u86 86),Z5805,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z269,Z3882,Z7267,Z269⟩,⟨(R (R Z1302 u90 90) u91 91),Z4852,(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨Z2180,Z5259,Z2180,Z2180⟩,⟨Z2885,Z6182,Z2885,Z2885⟩⟩,⟨⟨Z459,(R Z4168 u78 78),Z7479,Z459⟩,⟨Z1585,(R (R Z4947 u76 76) u84 84),Z1585,Z1585⟩,⟨(R u109 Z2326 109),(R Z5410 u84 84),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3184,(R Z6730 u70 70),Z3184,Z3184⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4488 u91 91),Z7609,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1853,(R Z5047 u76 76),Z1853,Z1853⟩,⟨(R u49 Z2531 49),(R Z5623 u90 90),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3339,(R Z6908 u70 70),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,Z7109,(R u65 Z63 65)⟩,⟨Z1168,Z4775,Z7814,Z1168⟩,⟨Z2060,(R Z5170 u78 78),Z2060,Z2060⟩,⟨Z2820,Z5830,Z2820,Z2820⟩⟩,⟨⟨Z333,Z4032,Z7400,Z333⟩,⟨(R Z1333 u28 28),Z4881,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u107 Z2226 107),Z5292,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2971,Z6332,Z2971,Z2971⟩⟩,⟨⟨(R u107 Z551 107),Z4224,Z7504,(R u107 Z551 107)⟩,⟨Z1613,(R (R Z4980 u76 76) u90 90),Z1613,Z1613⟩,⟨(R u109 Z2358 109),(R Z5527 u91 91),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3210,Z6790,Z3210,Z3210⟩⟩,⟨⟨(R (R Z984 u84 84) u91 91),Z4546,Z7653,(R (R Z984 u84 84) u91 91)⟩,⟨Z1884,(R Z5069 u78 78),Z1884,Z1884⟩,⟨(R u113 Z2602 113),(R Z5648 u90 90),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3451,(R Z6944 u70 70),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,Z7197,(R u65 Z126 65)⟩,⟨Z1188,(R Z4798 u84 84),Z1188,Z1188⟩,⟨Z2082,(R Z5192 u78 78),Z2082,Z2082⟩,⟨Z2841,Z5855,Z2841,Z2841⟩⟩,⟨⟨Z356,(R Z4078 u76 76),Z7420,Z356⟩,⟨Z1493,(R (R (R Z4905 u76 76) u78 78) u84 84),Z1493,Z1493⟩,⟨(R u43 Z2243 43),(R Z5332 u84 84),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z6442,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨Z676,(R Z4294 u84 84),Z7537,Z676⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5000 u76 76) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2456,Z5558,Z2456,Z2456⟩,⟨Z3261,Z6820,Z3261,Z3261⟩⟩,⟨⟨(R u22 Z1051 22),Z4656,Z7683,(R u22 Z1051 22)⟩,⟨Z1956,(R (R Z5103 u78 78) u91 91),Z1956,Z1956⟩,⟨Z2660,(R Z5693 u91 91),Z2660,Z2660⟩,⟨Z3531,(R Z6968 u70 70),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3829,Z7229,(R (R Z191 u76 76) u84 84)⟩,⟨Z1207,(R Z4832 u90 90),Z1207,Z1207⟩,⟨Z2098,Z5234,Z2098,Z2098⟩,⟨Z2863,(R Z6042 u70 70),Z2863,Z2863⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z4126 u78 78) u84 84),Z7440,(R u16 Z373 16)⟩,⟨Z1519,(R (R Z4925 u76 76) u91 91),Z1519,Z1519⟩,⟨(R u45 Z2307 45),(R Z5371 u84 84),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 Z3139 109),Z6616,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z774 u80 80),Z4420,Z7576,(R Z774 u80 80)⟩,⟨Z1779,(R Z5028 u76 76),Z1779,Z1779⟩,⟨(R u113 Z2513 113),Z5577,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u96 Z3299 96),Z6862,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u22 Z1104 22),(R (R Z4735 u76 76) u84 84),Z7726,(R u22 Z1104 22)⟩,⟨Z1990,(R (R Z5122 u78 78) u90 90),Z1990,Z1990⟩,⟨(R u113 Z2726 113),Z5732,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3591,(R Z6991 u70 70),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3675,(R Z7033 u70 70),(R u65 Z30 65)⟩,⟨Z1153,(R Z4760 u78 78),Z7790,Z1153⟩,⟨Z2048,(R Z5147 u78 78),Z2048,Z2048⟩,⟨Z2787,Z5810,Z2787,Z2787⟩⟩,⟨⟨Z310,Z3886,Z7271,Z310⟩,⟨Z1312,Z4857,Z1312,Z1312⟩,⟨Z2203,Z5264,Z2203,Z2203⟩,⟨Z2891,Z6296,Z2891,Z2891⟩⟩,⟨⟨Z478,(R Z4174 u78 78),Z7483,Z478⟩,⟨Z1589,(R (R Z4966 u76 76) u90 90),Z1589,Z1589⟩,⟨(R u45 Z2330 45),(R Z5417 u84 84),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3193,Z6749,Z3193,Z3193⟩⟩,⟨⟨Z883,(R Z4496 u91 91),Z7627,Z883⟩,⟨Z1862,(R Z5053 u76 76),Z1862,Z1862⟩,⟨(R u113 Z2551 113),(R Z5630 u90 90),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3359,(R Z6914 u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3721,Z7141,(R u65 Z70 65)⟩,⟨Z1176,Z4780,Z7841,Z1176⟩,⟨Z2064,(R Z5174 u78 78),Z2064,Z2064⟩,⟨Z2827,Z5837,Z2827,Z2827⟩⟩,⟨⟨Z340,(R (R Z4050 u76 76) u78 78),Z7406,Z340⟩,⟨(R Z1383 u28 28),Z4887,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2230 107),Z5299,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z2983 124),Z6344,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z589 u28 28),Z4240,Z7509,(R Z589 u28 28)⟩,⟨(R u96 Z1653 96),(R (R Z4985 u76 76) u90 90),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2381 u78 78),Z5534,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3232,Z6794,Z3232,Z3232⟩⟩,⟨⟨Z990,Z4596,Z7657,Z990⟩,⟨Z1888,(R (R (R Z5075 u78 78) u84 84) u90 90),Z1888,Z1888⟩,⟨(R u113 Z2613 113),(R Z5661 u91 91),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3458,(R Z6950 u70 70),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3793,Z7204,Z141⟩,⟨Z1192,Z4817,Z1192,Z1192⟩,⟨Z2086,(R Z5197 u84 84),Z2086,Z2086⟩,⟨Z2847,Z5862,Z2847,Z2847⟩⟩,⟨⟨Z360,(R Z4096 u76 76),Z7425,Z360⟩,⟨Z1500,(R (R Z4910 u76 76) u78 78),Z1500,Z1500⟩,⟨(R u43 Z2249 43),(R Z5338 u84 84),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z6476,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4370 u90 90),Z7545,(R u16 Z685 16)⟩,⟨Z1743,(R Z5005 u76 76),Z1743,Z1743⟩,⟨(R Z2484 u80 80),Z5562,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3266,Z6825,Z3266,Z3266⟩⟩,⟨⟨(R Z1090 u86 86),Z4688,Z7697,(R Z1090 u86 86)⟩,⟨Z1965,(R Z5108 u78 78),Z1965,Z1965⟩,⟨(R u124 Z2671 124),(R Z5698 u91 91),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3547,(R Z6973 u70 70),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3861,Z7237,(R u1 Z195 1)⟩,⟨(R u22 Z1214 22),(R Z4837 u90 90),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5240 u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2867,(R Z6054 u70 70),Z2867,Z2867⟩⟩,⟨⟨Z398,(R (R Z4138 u78 78) u90 90),Z7455,Z398⟩,⟨(R u22 Z1527 22),(R Z4930 u76 76),(R u22 Z1527 22),(R u22 Z1527 22)⟩,⟨(R u45 Z2312 45),(R Z5385 u84 84),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3147 109),(R Z6716 u70 70),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u16 Z779 16),(R Z4444 u90 90),Z7584,(R u16 Z779 16)⟩,⟨Z1784,(R Z5032 u76 76),Z1784,Z1784⟩,⟨(R u113 Z2517 113),Z5583,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u124 (R u96 Z3303 96) 124),Z6871,(R u124 (R u96 Z3303 96) 124),(R u124 (R u96 Z3303 96) 124)⟩⟩,⟨⟨(R u22 Z1108 22),(R Z4740 u76 76),Z7772,(R u22 Z1108 22)⟩,⟨(R Z1994 u70 70),(R (R Z5127 u78 78) u91 91),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u22 Z2750 22),Z5742,(R u22 Z2750 22),(R u22 Z2750 22)⟩,⟨Z3596,(R Z7004 u70 70),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R Z7012 u70 70),(R u65 Z19 65)⟩,⟨(R u22 Z1113 22),(R Z4746 u76 76),Z7777,(R u22 Z1113 22)⟩,⟨Z2018,(R (R Z5133 u78 78) u91 91),Z2018,Z2018⟩,⟨Z2768,Z5791,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z237 65),Z3875,Z7257,(R u65 Z237 65)⟩,⟨(R u96 Z1236 96),(R Z4843 u91 91),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5247 u91 91),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2875,(R Z6072 u70 70),Z2875,Z2875⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R Z4148 u78 78),Z7460,(R (R Z405 u70 70) u80 80)⟩,⟨Z1538,(R Z4936 u76 76),Z1538,Z1538⟩,⟨(R u109 Z2317 109),(R Z5395 u84 84),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3169,(R Z6723 u70 70),Z3169,Z3169⟩⟩,⟨⟨(R u16 Z788 16),(R Z4456 u90 90),Z7600,(R u16 Z788 16)⟩,⟨(R u107 Z1828 107),(R Z5038 u76 76),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2522,(R Z5600 u90 90),Z2522,Z2522⟩,⟨(R u124 (R u96 Z3308 96) 124),(R Z6886 u70 70),(R u124 (R u96 Z3308 96) 124),(R u124 (R u96 Z3308 96) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3683,Z7070,(R u1 Z36 1)⟩,⟨Z1160,(R Z4766 u78 78),Z7796,Z1160⟩,⟨Z2053,(R Z5161 u78 78),Z2053,Z2053⟩,⟨Z2797,Z5819,Z2797,Z2797⟩⟩,⟨⟨Z322,Z3984,Z7283,Z322⟩,⟨Z1317,Z4872,Z1317,Z1317⟩,⟨(R u43 Z2213 43),Z5283,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2934 113),Z6306,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4200,Z7490,(R (R Z509 u76 76) u90 90)⟩,⟨(R u96 Z1600 96),(R Z4972 u76 76),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u45 Z2335 45),(R Z5515 u90 90),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3202,Z6762,Z3202,Z3202⟩⟩,⟨⟨(R (R (R Z931 u84 84) u86 86) u90 90),(R Z4512 u91 91),Z7635,(R (R (R Z931 u84 84) u86 86) u90 90)⟩,⟨Z1875,(R (R Z5061 u78 78) u91 91),Z1875,Z1875⟩,⟨(R u113 Z2556 113),(R Z5637 u90 90),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3388,(R Z6935 u70 70),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,Z7160,(R u1 Z91 1)⟩,⟨Z1181,(R Z4790 u84 84),Z1181,Z1181⟩,⟨Z2069,(R Z5181 u78 78),Z2069,Z2069⟩,⟨Z2834,Z5843,Z2834,Z2834⟩⟩,⟨⟨Z349,(R (R Z4060 u76 76) u84 84),Z7411,Z349⟩,⟨Z1471,Z4894,Z1471,Z1471⟩,⟨(R u107 Z2236 107),Z5306,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3018 43),Z6402,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4262 u84 84) u90 90),Z7521,(R u109 Z657 109)⟩,⟨(R u96 (R u92 Z1662 92) 96),(R (R Z4991 u76 76) u91 91),(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5540,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3239,Z6803,Z3239,Z3239⟩⟩,⟨⟨Z999,Z4624,Z7665,Z999⟩,⟨(R u109 Z1924 109),(R (R Z5081 u78 78) u84 84),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2647,(R Z5679 u91 91),Z2647,Z2647⟩,⟨Z3498,(R Z6960 u70 70),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z162,Z3813,Z7216,Z162⟩,⟨Z1198,Z4824,Z1198,Z1198⟩,⟨Z2091,(R Z5207 u84 84),Z2091,Z2091⟩,⟨Z2852,Z5972,Z2852,Z2852⟩⟩,⟨⟨Z366,(R Z4106 u76 76),Z7430,Z366⟩,⟨Z1510,(R (R Z4916 u76 76) u78 78),Z1510,Z1510⟩,⟨(R u107 Z2273 107),(R (R Z5350 u84 84) u90 90),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z3099 124),Z6574,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u16 Z732 16),Z4392,Z7565,(R u16 Z732 16)⟩,⟨Z1769,(R Z5011 u76 76),Z1769,Z1769⟩,⟨(R u113 Z2506 113),Z5568,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3292,Z6850,Z3292,Z3292⟩⟩,⟨⟨(R u22 Z1097 22),Z4704,Z7704,(R u22 Z1097 22)⟩,⟨Z1970,(R Z5114 u78 78),Z1970,Z1970⟩,⟨(R u113 Z2712 113),Z5721,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3570,(R Z6978 u70 70),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3652,(R Z7018 u70 70),(R u65 Z23 65)⟩,⟨(R u22 Z1119 22),(R Z4751 u78 78),Z7782,(R u22 Z1119 22)⟩,⟨Z2032,(R Z5139 u78 78),Z2032,Z2032⟩,⟨Z2777,Z5798,Z2777,Z2777⟩⟩,⟨⟨Z262,Z3879,Z7263,Z262⟩,⟨Z1254,(R Z4848 u91 91),Z1254,Z1254⟩,⟨Z2176,(R Z5254 u91 91),Z2176,Z2176⟩,⟨Z2880,(R Z6100 u70 70),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z440 65),(R Z4165 u78 78),Z7473,(R u65 Z440 65)⟩,⟨Z1572,(R (R Z4941 u76 76) u84 84),Z1572,Z1572⟩,⟨(R u109 Z2323 109),(R Z5403 u84 84),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3181,(R Z6727 u70 70),Z3181,Z3181⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4470 u91 91),Z7604,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1841,(R Z5043 u76 76),Z1841,Z1841⟩,⟨(R u49 Z2526 49),(R Z5607 u90 90),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3322,(R Z6902 u70 70),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,Z7082,(R u1 Z42 1)⟩,⟨Z1165,(R Z4771 u90 90),Z7810,Z1165⟩,⟨Z2057,(R Z5166 u78 78),Z2057,Z2057⟩,⟨Z2817,Z5826,Z2817,Z2817⟩⟩,⟨⟨Z330,Z4016,Z7292,Z330⟩,⟨Z1327,Z4877,Z1327,Z1327⟩,⟨(R u43 Z2223 43),Z5288,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2956,Z6315,Z2956,Z2956⟩⟩,⟨⟨(R u43 Z519 43),(R Z4208 u91 91),Z7500,(R u43 Z519 43)⟩,⟨(R u96 Z1607 96),(R Z4977 u76 76),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u45 Z2339 45),(R Z5524 u91 91),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3206,Z6785,Z3206,Z3206⟩⟩,⟨⟨Z941,Z4534,Z7641,Z941⟩,⟨Z1881,(R Z5066 u78 78),Z1881,Z1881⟩,⟨(R u49 Z2579 49),(R Z5643 u90 90),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3436,(R Z6941 u70 70),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,Z7191,(R u65 Z117 65)⟩,⟨Z1185,(R Z4794 u84 84),Z1185,Z1185⟩,⟨Z2079,(R Z5186 u78 78),Z2079,Z2079⟩,⟨Z2838,Z5849,Z2838,Z2838⟩⟩,⟨⟨Z353,(R (R Z4072 u76 76) u90 90),Z7417,Z353⟩,⟨Z1489,Z4900,Z1489,Z1489⟩,⟨(R u107 Z2240 107),(R (R Z5328 u84 84) u91 91),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3037 107),Z6422,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4272 u84 84),Z7534,(R u109 Z664 109)⟩,⟨(R u96 (R Z1675 u80 80) 96),(R (R Z4996 u76 76) u91 91),(R u96 (R Z1675 u80 80) 96),(R u96 (R Z1675 u80 80) 96)⟩,⟨Z2435,Z5554,Z2435,Z2435⟩,⟨Z3252,Z6810,Z3252,Z3252⟩⟩,⟨⟨Z1008,Z4644,Z7678,Z1008⟩,⟨Z1939,(R (R Z5086 u78 78) u84 84),Z1939,Z1939⟩,⟨(R Z2653 u60 60),(R Z5685 u91 91),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3506,(R Z6965 u70 70),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3826,Z7225,(R (R Z188 u76 76) u84 84)⟩,⟨(R u22 Z1202 22),(R Z4829 u90 90),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2095,Z5230,Z2095,Z2095⟩,⟨Z2857,Z6012,Z2857,Z2857⟩⟩,⟨⟨(R u16 Z370 16),(R Z4120 u76 76),Z7435,(R u16 Z370 16)⟩,⟨Z1516,(R (R Z4921 u76 76) u84 84),Z1516,Z1516⟩,⟨(R u45 Z2300 45),(R (R Z5362 u84 84) u91 91),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 Z3121 45),Z6596,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z767,Z4408,Z7571,Z767⟩,⟨Z1775,(R Z5024 u76 76),Z1775,Z1775⟩,⟨(R u113 Z2510 113),Z5573,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u124 Z3296 124),Z6854,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u22 Z1101 22),Z4732,Z7711,(R u22 Z1101 22)⟩,⟨Z1981,(R (R Z5119 u78 78) u90 90),Z1981,Z1981⟩,⟨(R u113 Z2719 113),Z5727,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3578,(R Z6983 u70 70),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3671,(R Z7030 u70 70),(R u65 Z27 65)⟩,⟨Z1150,(R (R Z4756 u78 78) u91 91),Z7787,Z1150⟩,⟨Z2044,(R Z5143 u78 78),Z2044,Z2044⟩,⟨(R Z2784 u86 86),Z5806,(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨Z300,Z3883,Z7268,Z300⟩,⟨(R (R Z1304 u90 90) u91 91),Z4853,(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨Z2200,Z5260,Z2200,Z2200⟩,⟨Z2887,Z6198,Z2887,Z2887⟩⟩,⟨⟨Z471,(R Z4170 u78 78),Z7480,Z471⟩,⟨Z1586,(R (R Z4948 u76 76) u84 84),Z1586,Z1586⟩,⟨(R u109 Z2327 109),(R Z5411 u84 84),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3186,Z6736,Z3186,Z3186⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4490 u91 91),Z7611,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1856,(R Z5049 u76 76),Z1856,Z1856⟩,⟨(R u49 Z2532 49),(R Z5624 u90 90),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3351,(R Z6909 u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,Z7119,(R u65 Z64 65)⟩,⟨Z1170,Z4776,Z7816,Z1170⟩,⟨Z2061,(R Z5171 u78 78),Z2061,Z2061⟩,⟨Z2821,Z5831,Z2821,Z2821⟩⟩,⟨⟨Z334,Z4036,Z7402,Z334⟩,⟨Z1371,Z4882,Z1371,Z1371⟩,⟨(R u107 Z2227 107),Z5296,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z2973 124),Z6334,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u107 Z556 107),Z4232,Z7506,(R u107 Z556 107)⟩,⟨Z1614,(R (R Z4982 u76 76) u90 90),Z1614,Z1614⟩,⟨(R u109 Z2360 109),(R Z5530 u91 91),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3211,Z6791,Z3211,Z3211⟩⟩,⟨⟨(R Z985 u84 84),Z4548,Z7654,(R Z985 u84 84)⟩,⟨Z1885,(R Z5071 u78 78),Z1885,Z1885⟩,⟨(R u113 Z2603 113),(R Z5649 u90 90),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3454,(R Z6945 u70 70),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,Z7198,(R u65 Z127 65)⟩,⟨Z1189,(R Z4813 u90 90),Z1189,Z1189⟩,⟨Z2083,(R Z5194 u84 84),Z2083,Z2083⟩,⟨Z2842,Z5856,Z2842,Z2842⟩⟩,⟨⟨Z357,(R Z4080 u76 76),Z7421,Z357⟩,⟨Z1494,(R (R Z4907 u76 76) u78 78),Z1494,Z1494⟩,⟨(R u43 Z2244 43),(R Z5333 u84 84),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z6446,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨Z679,(R Z4296 u84 84),Z7538,Z679⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5001 u76 76) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2472,Z5559,Z2472,Z2472⟩,⟨Z3262,Z6821,Z3262,Z3262⟩⟩,⟨⟨Z1083,Z4668,Z7684,Z1083⟩,⟨Z1959,(R Z5104 u78 78),Z1959,Z1959⟩,⟨(R u124 Z2662 124),(R Z5694 u91 91),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3533,(R Z6969 u70 70),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3830,Z7230,(R (R Z192 u76 76) u84 84)⟩,⟨Z1208,(R Z4833 u90 90),Z1208,Z1208⟩,⟨Z2099,(R (R Z5235 u90 90) u91 91),Z2099,Z2099⟩,⟨Z2864,(R Z6044 u70 70),Z2864,Z2864⟩⟩,⟨⟨Z385,(R (R Z4128 u78 78) u84 84),Z7442,Z385⟩,⟨(R u22 Z1524 22),(R Z4926 u76 76),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u45 Z2309 45),(R Z5372 u84 84),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3141 109),Z6697,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4422 u90 90) u91 91),Z7577,(R Z775 u80 80)⟩,⟨Z1780,(R Z5029 u76 76),Z1780,Z1780⟩,⟨(R u113 Z2514 113),Z5579,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u96 Z3300 96),Z6863,(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨(R u22 Z1105 22),(R Z4737 u76 76),Z7729,(R u22 Z1105 22)⟩,⟨(R Z1991 u70 70),(R (R Z5123 u78 78) u90 90),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2734,Z5738,Z2734,Z2734⟩,⟨Z3593,(R Z7001 u70 70),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3677,(R Z7035 u70 70),(R u65 Z31 65)⟩,⟨Z1154,(R Z4761 u78 78),Z7791,Z1154⟩,⟨Z2049,(R Z5157 u78 78),Z2049,Z2049⟩,⟨Z2790,Z5812,Z2790,Z2790⟩⟩,⟨⟨Z315,(R Z3974 u76 76),Z7274,Z315⟩,⟨Z1313,Z4868,Z1313,Z1313⟩,⟨Z2204,Z5266,Z2204,Z2204⟩,⟨Z2892,Z6298,Z2892,Z2892⟩⟩,⟨⟨Z484,(R Z4176 u78 78),Z7484,Z484⟩,⟨Z1590,(R (R Z4967 u76 76) u91 91),Z1590,Z1590⟩,⟨(R u45 Z2331 45),(R (R Z5509 u90 90) u91 91),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3195,Z6752,Z3195,Z3195⟩⟩,⟨⟨(R u22 Z894 22),(R Z4500 u91 91),Z7628,(R u22 Z894 22)⟩,⟨Z1863,(R Z5056 u76 76),Z1863,Z1863⟩,⟨(R u113 Z2552 113),(R Z5631 u90 90),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3372,(R Z6916 u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,Z7142,(R u65 Z71 65)⟩,⟨Z1177,Z4782,Z7845,Z1177⟩,⟨Z2065,(R Z5176 u78 78),Z2065,Z2065⟩,⟨Z2828,Z5838,Z2828,Z2828⟩⟩,⟨⟨Z342,(R (R Z4052 u76 76) u78 78),Z7407,Z342⟩,⟨(R Z1385 u28 28),Z4888,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2232 107),Z5301,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z2984 124),Z6346,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z618,Z4246,Z7511,Z618⟩,⟨(R u96 Z1655 96),(R (R Z4986 u76 76) u90 90),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5535,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3234,Z6797,Z3234,Z3234⟩⟩,⟨⟨Z992,Z4600,Z7658,Z992⟩,⟨Z1889,(R (R (R Z5076 u78 78) u84 84) u91 91),Z1889,Z1889⟩,⟨(R u113 Z2614 113),(R Z5662 u91 91),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3464,(R Z6954 u70 70),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z158,Z3794,Z7206,Z158⟩,⟨Z1193,Z4818,Z1193,Z1193⟩,⟨Z2087,(R Z5199 u84 84),Z2087,Z2087⟩,⟨Z2848,Z5864,Z2848,Z2848⟩⟩,⟨⟨(R u16 Z361 16),(R Z4098 u76 76),Z7426,(R u16 Z361 16)⟩,⟨Z1501,(R (R Z4912 u76 76) u78 78),Z1501,Z1501⟩,⟨(R u43 Z2251 43),(R Z5339 u84 84),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 (R u92 Z3094 92) 124),Z6478,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨Z688,(R Z4374 u91 91),Z7556,Z688⟩,⟨Z1754,(R Z5006 u76 76),Z1754,Z1754⟩,⟨(R Z2485 u80 80),Z5564,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3267,Z6827,Z3267,Z3267⟩⟩,⟨⟨(R Z1091 u86 86),Z4692,Z7700,(R Z1091 u86 86)⟩,⟨Z1966,(R Z5109 u78 78),Z1966,Z1966⟩,⟨(R Z2677 u84 84),(R Z5700 u91 91),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3563,(R Z6974 u70 70),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3866,Z7239,(R u1 Z200 1)⟩,⟨(R u22 Z1217 22),(R Z4838 u91 91),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5242 u90 90),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2868,(R Z6056 u70 70),Z2868,Z2868⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R (R Z4140 u78 78) u90 90),Z7456,(R (R Z400 u70 70) u80 80)⟩,⟨(R u22 Z1528 22),(R Z4931 u76 76),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u109 Z2313 109),(R Z5388 u84 84),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3150 109),(R Z6717 u70 70),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4448 u90 90),Z7586,(R u16 Z781 16)⟩,⟨(R u43 Z1789 43),(R Z5034 u76 76),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2518 113),Z5586,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3304,Z6872,Z3304,Z3304⟩⟩,⟨⟨(R u22 Z1109 22),(R Z4742 u76 76),Z7773,(R u22 Z1109 22)⟩,⟨(R Z1995 u70 70),(R (R Z5129 u78 78) u91 91),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u22 Z2754 22),Z5743,(R u22 Z2754 22),(R u22 Z2754 22)⟩,⟨Z3610,(R Z7005 u70 70),Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R Z7013 u70 70),(R u65 Z20 65)⟩,⟨(R u22 Z1114 22),(R Z4747 u76 76),Z7778,(R u22 Z1114 22)⟩,⟨Z2020,(R (R Z5134 u78 78) u91 91),Z2020,Z2020⟩,⟨Z2771,Z5792,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z239 65),Z3876,Z7258,(R u65 Z239 65)⟩,⟨Z1237,(R Z4844 u91 91),Z1237,Z1237⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5250 u91 91),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2876,(R Z6086 u70 70),Z2876,Z2876⟩⟩,⟨⟨(R u1 Z414 1),(R Z4156 u78 78),Z7464,(R u1 Z414 1)⟩,⟨(R u22 Z1539 22),(R (R Z4938 u76 76) u84 84),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u109 Z2319 109),(R Z5396 u84 84),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3171,(R Z6724 u70 70),Z3171,Z3171⟩⟩,⟨⟨(R u16 Z790 16),(R Z4462 u90 90),Z7601,(R u16 Z790 16)⟩,⟨(R u107 Z1830 107),(R Z5040 u76 76),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2523 49),(R Z5603 u90 90),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u124 (R u96 Z3309 96) 124),(R Z6889 u70 70),(R u124 (R u96 Z3309 96) 124),(R u124 (R u96 Z3309 96) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,Z7073,(R u1 Z38 1)⟩,⟨Z1161,(R Z4767 u78 78),Z7800,Z1161⟩,⟨Z2054,(R Z5163 u78 78),Z2054,Z2054⟩,⟨Z2807,Z5822,Z2807,Z2807⟩⟩,⟨⟨Z323,(R Z3988 u84 84),Z7287,Z323⟩,⟨Z1324,Z4874,Z1324,Z1324⟩,⟨(R u43 Z2216 43),Z5284,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2937 113),Z6308,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4202 u90 90),Z7492,(R (R Z510 u78 78) u90 90)⟩,⟨(R u96 Z1601 96),(R Z4973 u76 76),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u45 Z2336 45),(R Z5516 u90 90),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3203,Z6779,Z3203,Z3203⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z4520,Z7638,(R (R Z932 u84 84) u86 86)⟩,⟨Z1876,(R Z5062 u78 78),Z1876,Z1876⟩,⟨(R u113 Z2557 113),(R Z5638 u90 90),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3418,(R Z6937 u70 70),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3741,Z7188,(R u1 Z100 1)⟩,⟨Z1182,(R Z4791 u84 84),Z1182,Z1182⟩,⟨Z2076,(R Z5182 u78 78),Z2076,Z2076⟩,⟨Z2835,Z5845,Z2835,Z2835⟩⟩,⟨⟨Z350,(R Z4066 u76 76),Z7412,Z350⟩,⟨Z1477,Z4896,Z1477,Z1477⟩,⟨(R u107 Z2237 107),Z5308,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z6404,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4264 u84 84) u90 90),Z7531,(R u109 Z659 109)⟩,⟨(R u96 (R u92 Z1664 92) 96),(R (R Z4993 u76 76) u91 91),(R u96 (R u92 Z1664 92) 96),(R u96 (R u92 Z1664 92) 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5541,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3241,Z6805,Z3241,Z3241⟩⟩,⟨⟨Z1001,Z4626,Z7666,Z1001⟩,⟨(R u109 Z1925 109),(R (R Z5082 u78 78) u84 84),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2649 u60 60),(R Z5681 u91 91),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3500,(R Z6962 u70 70),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z163,Z3820,Z7218,Z163⟩,⟨Z1199,Z4825,Z1199,Z1199⟩,⟨Z2092,(R Z5222 u90 90),Z2092,Z2092⟩,⟨Z2853,Z5978,Z2853,Z2853⟩⟩,⟨⟨(R u16 Z367 16),(R Z4108 u76 76),Z7431,(R u16 Z367 16)⟩,⟨Z1513,(R (R Z4917 u76 76) u78 78),Z1513,Z1513⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z5351 u84 84) u90 90),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3105,Z6576,Z3105,Z3105⟩⟩,⟨⟨Z750,Z4400,Z7567,Z750⟩,⟨Z1770,(R Z5021 u76 76),Z1770,Z1770⟩,⟨(R u113 Z2507 113),Z5570,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3293,Z6851,Z3293,Z3293⟩⟩,⟨⟨(R u22 Z1098 22),Z4708,Z7706,(R u22 Z1098 22)⟩,⟨Z1972,(R (R (R Z5115 u78 78) u90 90) u91 91),Z1972,Z1972⟩,⟨(R u113 Z2713 113),Z5723,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3572,(R Z6979 u70 70),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3653,(R Z7021 u70 70),(R u65 Z24 65)⟩,⟨(R u22 Z1121 22),(R (R Z4752 u78 78) u84 84),Z7783,(R u22 Z1121 22)⟩,⟨Z2038,(R Z5140 u78 78),Z2038,Z2038⟩,⟨Z2781,Z5801,Z2781,Z2781⟩⟩,⟨⟨(R u22 Z263 22),Z3880,Z7264,(R u22 Z263 22)⟩,⟨Z1255,Z4850,Z1255,Z1255⟩,⟨Z2177,(R Z5256 u91 91),Z2177,Z2177⟩,⟨Z2881,Z6174,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z446 65),(R Z4166 u78 78),Z7477,(R u65 Z446 65)⟩,⟨Z1583,(R (R Z4945 u76 76) u84 84),Z1583,Z1583⟩,⟨(R u109 Z2324 109),(R Z5404 u84 84),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3182,(R Z6728 u70 70),Z3182,Z3182⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4480 u91 91),Z7607,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1849,(R Z5045 u76 76),Z1849,Z1849⟩,⟨(R u49 Z2528 49),(R Z5620 u90 90),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3325,(R Z6904 u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,Z7086,(R u1 Z43 1)⟩,⟨Z1166,(R Z4772 u91 91),Z7811,Z1166⟩,⟨Z2058,(R Z5167 u78 78),Z2058,Z2058⟩,⟨Z2818,Z5827,Z2818,Z2818⟩⟩,⟨⟨Z331,Z4020,Z7398,Z331⟩,⟨(R Z1328 u28 28),Z4878,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u43 Z2224 43),Z5290,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2965,Z6316,Z2965,Z2965⟩⟩,⟨⟨(R u43 Z522 43),Z4212,Z7501,(R u43 Z522 43)⟩,⟨(R u96 Z1608 96),(R Z4978 u76 76),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u109 Z2356 109),(R Z5525 u91 91),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3207,Z6788,Z3207,Z3207⟩⟩,⟨⟨Z959,Z4536,Z7642,Z959⟩,⟨Z1882,(R Z5067 u78 78),Z1882,Z1882⟩,⟨(R u49 Z2587 49),(R Z5645 u90 90),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3437,(R Z6942 u70 70),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,Z7193,(R u65 Z118 65)⟩,⟨Z1186,(R Z4795 u84 84),Z1186,Z1186⟩,⟨Z2080,(R Z5188 u78 78),Z2080,Z2080⟩,⟨Z2839,Z5852,Z2839,Z2839⟩⟩,⟨⟨Z354,(R (R Z4074 u76 76) u91 91),Z7418,Z354⟩,⟨Z1490,Z4903,Z1490,Z1490⟩,⟨(R u107 Z2241 107),(R Z5329 u84 84),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3042 107),Z6430,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4280 u84 84),Z7535,(R Z665 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z4997 u76 76) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u16 Z2451 16),Z5555,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3258,Z6812,Z3258,Z3258⟩⟩,⟨⟨Z1042,Z4648,Z7679,Z1042⟩,⟨Z1943,(R (R Z5087 u78 78) u84 84),Z1943,Z1943⟩,⟨(R Z2654 u60 60),(R Z5686 u91 91),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3527,(R Z6966 u70 70),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3827,Z7226,(R Z189 u76 76)⟩,⟨(R u22 Z1204 22),(R Z4830 u90 90),(R u22 Z1204 22),(R u22 Z1204 22)⟩,⟨Z2096,Z5231,Z2096,Z2096⟩,⟨Z2858,(R Z6034 u70 70),Z2858,Z2858⟩⟩,⟨⟨(R u16 Z371 16),(R Z4122 u78 78),Z7436,(R u16 Z371 16)⟩,⟨Z1517,(R Z4923 u76 76),Z1517,Z1517⟩,⟨(R u45 Z2301 45),(R Z5368 u84 84),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3134 109),Z6598,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z772 u80 80),Z4414,Z7573,(R Z772 u80 80)⟩,⟨Z1777,(R Z5025 u76 76),Z1777,Z1777⟩,⟨(R u113 Z2511 113),Z5575,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u124 (R u96 Z3297 96) 124),Z6855,(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩,⟨⟨(R u22 Z1102 22),(R (R Z4733 u76 76) u78 78),Z7718,(R u22 Z1102 22)⟩,⟨Z1983,(R (R Z5120 u78 78) u90 90),Z1983,Z1983⟩,⟨(R u113 Z2720 113),Z5728,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3579,(R Z6984 u70 70),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,(R Z7031 u70 70),(R u65 Z28 65)⟩,⟨Z1151,(R Z4757 u78 78),Z7788,Z1151⟩,⟨Z2046,(R Z5144 u78 78),Z2046,Z2046⟩,⟨(R Z2785 u86 86),Z5807,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z308,Z3884,Z7269,Z308⟩,⟨(R Z1305 u90 90),Z4854,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2201,Z5262,Z2201,Z2201⟩,⟨Z2888,Z6200,Z2888,Z2888⟩⟩,⟨⟨Z472,(R Z4172 u78 78),Z7481,Z472⟩,⟨Z1587,(R (R Z4950 u76 76) u84 84),Z1587,Z1587⟩,⟨(R u109 Z2328 109),(R Z5413 u84 84),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3189,Z6739,Z3189,Z3189⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4492 u91 91),Z7614,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1858,(R Z5050 u76 76),Z1858,Z1858⟩,⟨(R u113 Z2549 113),(R Z5627 u90 90),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3352,(R Z6910 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3718,Z7139,(R u65 Z65 65)⟩,⟨Z1173,Z4778,Z7827,Z1173⟩,⟨Z2062,(R Z5172 u78 78),Z2062,Z2062⟩,⟨Z2822,Z5833,Z2822,Z2822⟩⟩,⟨⟨Z335,Z4044,Z7403,Z335⟩,⟨(R Z1381 u28 28),Z4884,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2228 107),Z5297,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z2975 124),Z6336,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4234,Z7507,(R (R Z559 u76 76) u91 91)⟩,⟨(R Z1624 u91 91),(R (R Z4983 u76 76) u90 90),(R Z1624 u91 91),(R Z1624 u91 91)⟩,⟨(R u109 Z2361 109),(R Z5531 u91 91),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3216,Z6792,Z3216,Z3216⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z4552,Z7655,(R (R Z986 u84 84) u91 91)⟩,⟨Z1886,(R Z5072 u78 78),Z1886,Z1886⟩,⟨(R u113 Z2604 113),(R Z5652 u90 90),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3455,(R Z6946 u70 70),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,Z7200,(R u65 Z128 65)⟩,⟨Z1190,(R Z4814 u91 91),Z1190,Z1190⟩,⟨Z2084,(R (R Z5195 u84 84) u90 90),Z2084,Z2084⟩,⟨Z2845,Z5858,Z2845,Z2845⟩⟩,⟨⟨(R u16 Z358 16),(R Z4088 u76 76),Z7422,(R u16 Z358 16)⟩,⟨Z1497,(R (R (R Z4908 u76 76) u78 78) u90 90),Z1497,Z1497⟩,⟨(R u43 Z2246 43),(R Z5335 u84 84),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z6458,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4300 u84 84),Z7543,(R u16 Z682 16)⟩,⟨Z1731,(R Z5003 u76 76),Z1731,Z1731⟩,⟨Z2482,Z5560,Z2482,Z2482⟩,⟨Z3263,Z6823,Z3263,Z3263⟩⟩,⟨⟨Z1084,Z4674,Z7686,Z1084⟩,⟨Z1962,(R Z5106 u78 78),Z1962,Z1962⟩,⟨(R u124 Z2665 124),(R Z5696 u91 91),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3540,(R Z6970 u70 70),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3848,Z7234,(R (R Z193 u76 76) u84 84)⟩,⟨Z1211,(R Z4834 u90 90),Z1211,Z1211⟩,⟨Z2100,(R Z5236 u90 90),Z2100,Z2100⟩,⟨Z2865,(R Z6050 u70 70),Z2865,Z2865⟩⟩,⟨⟨Z386,(R Z4134 u78 78),Z7443,Z386⟩,⟨Z1525,(R Z4928 u76 76),Z1525,Z1525⟩,⟨(R u45 Z2310 45),(R Z5382 u84 84),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3143 109),(R Z6713 u70 70),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z776,(R Z4426 u90 90),Z7579,Z776⟩,⟨Z1781,(R Z5030 u76 76),Z1781,Z1781⟩,⟨(R u113 Z2515 113),Z5580,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u124 Z3301 124),Z6869,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u22 Z1106 22),(R (R Z4738 u76 76) u90 90),Z7732,(R u22 Z1106 22)⟩,⟨(R Z1992 u70 70),(R (R Z5125 u78 78) u90 90),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2748,Z5739,Z2748,Z2748⟩,⟨Z3594,(R Z7002 u70 70),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3679,(R Z7036 u70 70),(R u65 Z32 65)⟩,⟨Z1155,(R Z4762 u78 78),Z7792,Z1155⟩,⟨Z2050,(R Z5158 u78 78),Z2050,Z2050⟩,⟨Z2793,Z5813,Z2793,Z2793⟩⟩,⟨⟨Z318,(R Z3976 u76 76),Z7276,Z318⟩,⟨Z1314,Z4869,Z1314,Z1314⟩,⟨Z2205,Z5267,Z2205,Z2205⟩,⟨(R u49 Z2902 49),Z6300,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4184 u78 78),Z7485,(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1591,(R Z4968 u76 76),Z1591,Z1591⟩,⟨(R u45 Z2332 45),(R Z5510 u90 90),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3197,Z6755,Z3197,Z3197⟩⟩,⟨⟨(R u22 Z900 22),(R Z4506 u91 91),Z7629,(R u22 Z900 22)⟩,⟨Z1866,(R (R Z5057 u78 78) u84 84),Z1866,Z1866⟩,⟨(R u113 Z2553 113),(R Z5633 u90 90),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3373,(R Z6932 u70 70),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3733,Z7144,(R Z87 u70 70)⟩,⟨Z1178,Z4783,Z7850,Z1178⟩,⟨Z2066,(R Z5177 u78 78),Z2066,Z2066⟩,⟨Z2830,Z5839,Z2830,Z2830⟩⟩,⟨⟨Z343,(R Z4054 u76 76),Z7408,Z343⟩,⟨Z1466,Z4889,Z1466,Z1466⟩,⟨(R u107 Z2233 107),Z5302,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z2986 124),Z6348,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u45 Z622 45),Z4248,Z7513,(R u45 Z622 45)⟩,⟨(R u96 (R u92 Z1656 92) 96),(R (R Z4987 u76 76) u90 90),(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5536,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3235,Z6798,Z3235,Z3235⟩⟩,⟨⟨Z993,Z4608,Z7659,Z993⟩,⟨Z1890,(R (R Z5077 u78 78) u84 84),Z1890,Z1890⟩,⟨(R u113 Z2617 113),(R Z5672 u91 91),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3465,(R Z6955 u70 70),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z159,Z3795,Z7211,Z159⟩,⟨Z1194,Z4819,Z1194,Z1194⟩,⟨Z2088,(R Z5203 u84 84),Z2088,Z2088⟩,⟨Z2849,Z5865,Z2849,Z2849⟩⟩,⟨⟨Z363,(R Z4100 u76 76),Z7427,Z363⟩,⟨Z1503,(R (R Z4913 u76 76) u78 78),Z1503,Z1503⟩,⟨(R u107 Z2269 107),(R (R (R Z5340 u84 84) u90 90) u91 91),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z6480,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨Z696,(R Z4376 u91 91),Z7557,Z696⟩,⟨Z1755,(R Z5007 u76 76),Z1755,Z1755⟩,⟨(R Z2486 u80 80),Z5565,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3272,Z6828,Z3272,Z3272⟩⟩,⟨⟨(R Z1093 u86 86),Z4694,Z7701,(R Z1093 u86 86)⟩,⟨Z1967,(R Z5110 u78 78),Z1967,Z1967⟩,⟨Z2681,(R Z5701 u91 91),Z2681,Z2681⟩,⟨Z3564,(R Z6975 u70 70),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3868,Z7240,(R u65 Z231 65)⟩,⟨Z1220,(R Z4840 u91 91),Z1220,Z1220⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5243 u90 90),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2869,(R Z6066 u70 70),Z2869,Z2869⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z4142 u78 78) u91 91),Z7457,(R (R Z401 u70 70) u80 80)⟩,⟨Z1529,(R Z4932 u76 76),Z1529,Z1529⟩,⟨(R u109 Z2314 109),(R Z5391 u84 84),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3151 109),(R Z6718 u70 70),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u16 Z782 16),(R Z4450 u90 90),Z7597,(R u16 Z782 16)⟩,⟨(R u107 Z1815 107),(R Z5035 u76 76),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2519 113),(R (R Z5587 u90 90) u91 91),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u96 Z3305 96),Z6875,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u22 Z1110 22),(R Z4743 u76 76),Z7774,(R u22 Z1110 22)⟩,⟨Z1996,(R (R Z5130 u78 78) u91 91),Z1996,Z1996⟩,⟨Z2755,Z5745,Z2755,Z2755⟩,⟨Z3613,(R Z7006 u70 70),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35618 ok35618)
