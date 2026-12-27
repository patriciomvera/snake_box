import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s34621 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023808609) (lf 9002812839971183280166) (lf 57349)) (node (lf 31339370061833) (lf 927848737836482614) (lf 31339370061833) (lf 31339370061833)) (node (lf 117111747322053) (lf 7822320299542938452008) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 1044957720103157796) (lf 1892547) (lf 1892547))) (node (node (lf 110510650499205) (lf 3227941) (lf 8781496953679609561138) (lf 110510650499205)) (node (lf 35737416605713) (lf 1144037463741677664) (lf 35737416605713) (lf 35737416605713)) (node (lf 100344237589254090412032012) (lf 9150593961442522431532) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789388457) (lf 7674593206973476683784) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5435957257) (lf 3359067) (lf 5435957257) (lf 5435957257)) (node (lf 4362543159) (lf 9150449830861283524624) (lf 4362543159) (lf 4362543159)) (node (lf 123709085556881) (lf 9150539925943575281722) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856913457) (lf 1153014971685486604) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 105014031999119) (lf 878307490117713936) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548461) (lf 9371783745845017919518) (lf 1548461) (lf 1548461)) (node (lf 8120967257) (lf 9150666036628746534988) (lf 8120967257) (lf 8120967257)) (node (lf 66528306077753) (lf 7010591491709087449108) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1597579) (lf 141304358969537) (lf 936842186350526506) (lf 1597579)) (node (lf 1044936279962468516) (lf 1080971125435793466) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15503794375) (lf 9372026945722454507560) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 1071972721200316458) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476885643) (lf 3244337) (lf 9002866893062316474424) (lf 11476885643)) (node (lf 1089973376620322978) (lf 9150296708473952649232) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 100949364644899552838074382) (lf 8855301946572114755638) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7181262891) (lf 9002839845076273135624) (lf 7181262891) (lf 7181262891))) (node (node (lf 5704425491) (lf 3228009) (lf 5704425491) (lf 5704425491)) (node (lf 136902151184567) (lf 8265096187314162008080) (lf 136902151184567) (lf 136902151184567)) (node (lf 1745107) (lf 7822338327135587500096) (lf 1745107) (lf 1745107)) (node (lf 17248952553) (lf 855787287454646284) (lf 17248952553) (lf 17248952553))) (node (node (lf 303139) (lf 878294296917508126) (lf 303139) (lf 303139)) (node (lf 106115691372703) (lf 7822338308443889827870) (lf 106115691372703) (lf 106115691372703)) (node (lf 761883) (lf 9372062998708729348180) (lf 761883) (lf 761883)) (node (lf 141303956185273) (lf 9445480653445977653284) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 828760191729549360) (lf 13221666949)) (node (lf 33538393350187) (lf 1080969471201927232) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912455614661) (lf 8855274919476792344620) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 1153044112770859068) (lf 6912794663) (lf 6912794663))) (node (node (lf 87420906365067) (lf 3375425) (lf 8560226102284798001212) (lf 87420906365067)) (node (lf 7852236857) (lf 7379472327789397770256) (lf 7852236857) (lf 7852236857)) (node (lf 44535523155985) (lf 8855392018564662329398) (lf 44535523155985) (lf 44535523155985)) (node (lf 16174915757) (lf 9445669789237164769288) (lf 16174915757) (lf 16174915757))) (node (node (lf 819742003734659206) (lf 3424633) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 94902964506261946789871642) (lf 8264898036627138740254) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1098997070630109332) (lf 9371954901322555981888) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 66528306045013) (lf 936826793187737614) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1026913085091496068) (lf 1080971123556745246) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738356228145) (lf 9372026940224896368670) (lf 35738356228145) (lf 35738356228145)) (node (lf 1126021966727823514) (lf 122606955347980) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 17114816747) (lf 1153011673150652452) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11208417415) (lf 3162383) (lf 1098981670956531760) (lf 11208417415)) (node (lf 16040419495) (lf 1008919579315667022) (lf 16040419495) (lf 16040419495)) (node (lf 8560262138234951729288) (lf 9371846803936382615596) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642313) (lf 6936615357632695353352) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9346855575561) (lf 3408207) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407757334) (lf 9150404794865009737744) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 62128917192721) (lf 9371810782835944980538) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735787) (lf 90163174998028) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671579283) (lf 3342721) (lf 10671579283) (lf 10671579283)) (node (lf 9224218816401005428890) (lf 7084369466302363254814) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777815) (lf 8855446071655795523656) (lf 1777815) (lf 1777815)) (node (lf 8523800631) (lf 6567806583544469602324) (lf 8523800631) (lf 8523800631))) (node (node (lf 26940786663461) (lf 837764092583575587) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197728441) (lf 9150404808059149271080) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214564909264) (lf 1004392886789505044) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 70927023792239) (lf 7674692301558441803812) (lf 70927023792239) (lf 70927023792239))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70927023611969) (lf 9445561719338782097446) (lf 77978150488493595035746308)) (node (lf 89464347826477860678582280) (lf 1080971125167358006) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8412670172896167502018) (lf 8265060171711282511912) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 950352991003951142) (lf 1925283) (lf 1925283))) (node (node (lf 900799099506311300) (lf 3211559) (lf 9003056040948131495986) (lf 900799099506311300)) (node (lf 62125695639569) (lf 1144050657881211000) (lf 62125695639569) (lf 62125695639569)) (node (lf 14027432139) (lf 9372062976718496792620) (lf 14027432139) (lf 14027432139)) (node (lf 136905372803241) (lf 7674611221371986198536) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 114358941237384) (lf 3375457) (lf 114358941237384) (lf 114358941237384)) (node (lf 66524816023607) (lf 7822320286348798918672) (lf 66524816023607) (lf 66524816023607)) (node (lf 132505178546321) (lf 9371954898024021098554) (lf 132505178546321) (lf 132505178546321)) (node (lf 70926084153425) (lf 104457765781516) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 999903581552427150) (lf 918841536031588368) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823350956091) (lf 7822284265248361283614) (lf 69823350956091) (lf 69823350956091)) (node (lf 991321) (lf 9150539936938691559502) (lf 991321) (lf 991321)) (node (lf 113643749955258445950812216) (lf 7010609506107596963860) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 872488965) (lf 17249018097) (lf 6936777505910978658346) (lf 872488965)) (node (lf 1400875) (lf 900827140743299136) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 7379517379178834346028) (lf 1646665) (lf 1646665)) (node (lf 1876165) (lf 116011093688368) (lf 1876165) (lf 1876165))) (node (node (lf 9887797105876965343236) (lf 3506485) (lf 9445669815625443835960) (lf 9887797105876965343236)) (node (lf 4094107699) (lf 7084306408210998558736) (lf 4094107699) (lf 4094107699)) (node (lf 131405666967695) (lf 8855337975369133785142) (lf 131405666967695) (lf 131405666967695)) (node (lf 1925323) (lf 7674692286165279014920) (lf 1925323) (lf 1925323))) (node (node (lf 14295408773) (lf 3162479) (lf 14295408773) (lf 14295408773)) (node (lf 136352328261814) (lf 8855446040869469945872) (lf 136352328261814) (lf 136352328261814)) (node (lf 1744981) (lf 9371864829330008408128) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 1071960072789655564) (lf 1990771) (lf 1990771))) (node (node (lf 1351843) (lf 878301993499017246) (lf 1351843) (lf 1351843)) (node (lf 140200686117023) (lf 9371864810638310735902) (lf 140200686117023) (lf 140200686117023)) (node (lf 1007691) (lf 9372063014101892137072) (lf 1007691) (lf 1007691)) (node (lf 9445854497302812229816) (lf 6936741473815424745508) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 846777889042399280) (lf 2617319431)) (node (lf 33538124898317) (lf 1144019869408149568) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912455614601) (lf 7600923344060025405484) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 1153049056546455635) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956871) (lf 3547567) (lf 9003056046445689634876) (lf 9731956871)) (node (lf 4093943829) (lf 8264916043329066860560) (lf 4093943829) (lf 4093943829)) (node (lf 62128917192783) (lf 9150593966940080570422) (lf 62128917192783) (lf 62128917192783)) (node (lf 1679533) (lf 846754799297871884) (lf 1679533) (lf 1679533))) (node (node (lf 466965) (lf 3539321) (lf 466965) (lf 466965)) (node (lf 94905178124557991190806554) (lf 6715389548831227346974) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 974937) (lf 7600977402648716738632) (lf 974937) (lf 974937)) (node (lf 13724918087124272316500) (lf 9445579720543152078862) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10847144912192706764834) (lf 1144021518340046878) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8657575999) (lf 7084324435803647606824) (lf 8657575999) (lf 8657575999)) (node (lf 794719) (lf 122607492284428) (lf 794719) (lf 794719)) (node (lf 17249034485) (lf 8781451909986754379812) (lf 17249034485) (lf 17249034485)))) (node (node (node (lf 2751537159) (lf 3408153) (lf 1044949469739221040) (lf 2751537159)) (node (lf 12819161231) (lf 1117005970372755534) (lf 12819161231) (lf 12819161231)) (node (lf 5302231115) (lf 8855355984270085161004) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205487820872) (lf 7674512142180183867400) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1140973577) (lf 3293521) (lf 1140973577) (lf 1140973577)) (node (lf 135802102669491) (lf 7527109330774125920272) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085573325) (lf 8855337977568157040698) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735759) (lf 855774093314916364) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12550627467) (lf 711647910458277904) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026797) (lf 8264961087021922041886) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827015) (lf 9372026963314640552008) (lf 1827015) (lf 1827015)) (node (lf 16712130743) (lf 9445498659048394145812) (lf 16712130743) (lf 16712130743))) (node (node (lf 31339370061863) (lf 1008900880973791267) (lf 31339370061863) (lf 31339370061863)) (node (lf 140750441922744) (lf 9150422822457658785832) (lf 140750441922744) (lf 140750441922744)) (node (lf 1153045214564909264) (lf 1004403881905946644) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 115457138711704186634616894) (lf 9445579732637779984420) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1335429) (lf 70926084087873) (lf 8560136018197622521894) (lf 1335429)) (node (lf 101716168335497) (lf 878307492936286266) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412670172895966150788) (lf 8265096200508301541416) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 122606955397162) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900812294115631236) (lf 3457321) (lf 7231970454783723536440) (lf 900812294115631236)) (node (lf 11216124835161333661712) (lf 6862900443329807499280) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1695823) (lf 8264979114614571089974) (lf 1695823) (lf 1695823)) (node (lf 9150666052579048063144) (lf 936823494652854280) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13959831688) (lf 3490145) (lf 13959831688) (lf 13959831688)) (node (lf 532537) (lf 7822338300747308433424) (lf 532537) (lf 532537)) (node (lf 8855378520966094717072) (lf 7527172407557188288576) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13577380161132323209296) (lf 140746078683148) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 794655) (lf 1008913528579162128) (lf 794655) (lf 794655)) (node (lf 34638576148511) (lf 9371810767442782191646) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101272265) (lf 9150666037728258162766) (lf 15101272265) (lf 15101272265)) (node (lf 136905775554793) (lf 8560145015501272629268) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4630618117) (lf 17248952513) (lf 9002839863767970807850) (lf 4630618117)) (node (lf 10994736881380184383522) (lf 954868685058244672) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 57729796874309) (lf 8264961094718503436332) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 140752454680624) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887797121270329483268) (lf 3424567) (lf 7674701321951836094524) (lf 9887797121270329483268)) (node (lf 4094058533) (lf 7822176171160722800656) (lf 4094058533) (lf 4094058533)) (node (lf 8191291231262545068174) (lf 8855355989767643299894) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15772246187) (lf 7674701293364533772296) (lf 15772246187) (lf 15772246187))) (node (node (lf 188423) (lf 3457393) (lf 188423) (lf 188423)) (node (lf 1531963) (lf 9372026932528314974224) (lf 1531963) (lf 1531963)) (node (lf 102762974726248130400632900) (lf 9150512907644345892928) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662515) (lf 1153029265336860684) (lf 16443662515) (lf 16443662515))) (node (node (lf 1351717) (lf 900809546275553310) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 8265096195010743402526) (lf 12819292319) (lf 12819292319)) (node (lf 2056415) (lf 950373879711924232) (lf 2056415) (lf 2056415)) (node (lf 2056315) (lf 9445498667844487168036) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4765048839) (lf 3211529) (lf 1044936275599491120) (lf 4765048839)) (node (lf 33538124849165) (lf 1080973874818842696) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107668906181) (lf 9150449846254446313516) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 74770012012552) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892722831) (lf 3293511) (lf 7674728344649111994430) (lf 13892722831)) (node (lf 11363464596172407341076) (lf 6863008529720864587792) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 62127843418185) (lf 9372062982216054931510) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574823) (lf 81367081844748) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1269787) (lf 3359103) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 7527046288075924013086) (lf 103916399583387) (lf 103916399583387)) (node (lf 974919) (lf 9150503904843137646664) (lf 974919) (lf 974919)) (node (lf 16712114405) (lf 6567779561946705330196) (lf 16712114405) (lf 16712114405))) (node (node (lf 15503532199) (lf 927848736896958504) (lf 15503532199) (lf 15503532199)) (node (lf 8657575997) (lf 7822194198753371848744) (lf 8657575997) (lf 8657575997)) (node (lf 1843423) (lf 122608297689100) (lf 1843423) (lf 1843423)) (node (lf 16846332093) (lf 7010591500505180471332) (lf 16846332093) (lf 16846332093)))) (node (node (node (lf 4899086345) (lf 3522841) (lf 7010591508201761865778) (lf 4899086345)) (node (lf 104465014505614) (lf 1080980466318344259) (lf 104465014505614) (lf 104465014505614)) (node (lf 13893214411) (lf 8265069181109560524844) (lf 13893214411) (lf 13893214411)) (node (lf 108807751488355205487591464) (lf 6789140484234552836104) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 44533509398543) (lf 3490133) (lf 44533509398543) (lf 44533509398543)) (node (lf 101717107859607) (lf 9150422809263519252496) (lf 101717107859607) (lf 101717107859607)) (node (lf 114912858284177) (lf 9150503897146556252218) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114718443) (lf 1153011673150554124) (lf 17114718443) (lf 17114718443))) (node (node (lf 1540250) (lf 774698305241579536) (lf 1540250) (lf 1540250)) (node (lf 106115557187757) (lf 7084387480700872769566) (lf 106115557187757) (lf 106115557187757)) (node (lf 2023575) (lf 8855365009061525962828) (lf 2023575) (lf 2023575)) (node (lf 17114783927) (lf 855765297221992468) (lf 17114783927) (lf 17114783927))) (node (node (lf 57728185999399) (lf 1080958479508570156) (lf 57728185999399) (lf 57728185999399)) (node (lf 581699) (lf 7600923341861002149928) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 1004396186398179364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358887615) (lf 8560226089090658467876) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1335431) (lf 17249067249) (lf 801734195516145706) (lf 1335431)) (node (lf 128105521160357) (lf 927848738104918074) (lf 128105521160357) (lf 128105521160357)) (node (lf 4899528711) (lf 8855446054063609479208) (lf 4899528711) (lf 4899528711)) (node (lf 7047258149) (lf 950363986388828202) (lf 7047258149) (lf 7047258149))) (node (node (lf 2885804043) (lf 3309867) (lf 9002857885863061717048) (lf 2885804043)) (node (lf 3959873587) (lf 7600770206279531741200) (lf 3959873587) (lf 3959873587)) (node (lf 100949364644900102929465414) (lf 7379562420672666271798) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150666052578913616040) (lf 6936804508817045258248) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 12013707411) (lf 3228003) (lf 12013707411) (lf 12013707411)) (node (lf 991289) (lf 9371864802941729341456) (lf 991289) (lf 991289)) (node (lf 1728595) (lf 8855337980866691924032) (lf 1728595) (lf 1728595)) (node (lf 16175194345) (lf 1153019369732063244) (lf 16175194345) (lf 16175194345))) (node (node (lf 532497) (lf 1116971880478695440) (lf 532497) (lf 532497)) (node (lf 106115691405495) (lf 8265042151815214858270) (lf 106115691405495) (lf 106115691405495)) (node (lf 778333) (lf 9150593983432754987092) (lf 778333) (lf 778333)) (node (lf 136905641238745) (lf 6789149506826970382372) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 10000343173) (lf 141303956119745) (lf 8560136020396645777450) (lf 10000343173)) (node (lf 12550758539) (lf 1008911876090257472) (lf 12550758539) (lf 12550758539)) (node (lf 99135754527527676485877828) (lf 7084387488397454164012) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274567) (lf 1153044112502423608) (lf 7047274567) (lf 7047274567))) (node (node (lf 43432789794823) (lf 3391803) (lf 7674728343549600366652) (lf 43432789794823)) (node (lf 7852154917) (lf 9371702673355143708688) (lf 7852154917) (lf 7852154917)) (node (lf 1712209) (lf 8855364996966898057270) (lf 1712209) (lf 1712209)) (node (lf 1974501) (lf 9445615746041636225032) (lf 1974501) (lf 1974501))) (node (node (lf 12282159251) (lf 3178869) (lf 12282159251) (lf 12282159251)) (node (lf 67624059232299) (lf 7084306415907579953182) (lf 67624059232299) (lf 67624059232299)) (node (lf 134704738771093) (lf 9150539929242110165056) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 6936723447322287325198) (lf 2007157) (lf 2007157))) (node (node (lf 95119098552453) (lf 954870333990141982) (lf 95119098552453) (lf 95119098552453)) (node (lf 9371810785588751548574) (lf 8855446048566051340318) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1728667) (lf 122605478772748) (lf 1728667) (lf 1728667)) (node (lf 2056435) (lf 855774093315014692) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13355786375) (lf 3178765) (lf 882808885621522480) (lf 13355786375)) (node (lf 12684992677) (lf 1080976073842098252) (lf 12684992677) (lf 12684992677)) (node (lf 128107132035209) (lf 7822320301741961707564) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642343) (lf 882780298318807048) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13892706439) (lf 3457353) (lf 9445777908613570691140) (lf 13892706439)) (node (lf 1499191) (lf 7600878292670588829712) (lf 1499191) (lf 1499191)) (node (lf 62127843418129) (lf 7822284280641524072506) (lf 62127843418129) (lf 62127843418129)) (node (lf 13503521126143666995278) (lf 882786895388639244) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1302683) (lf 3473791) (lf 1302683) (lf 1302683)) (node (lf 7010609527555859234970) (lf 8855211861385427648542) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1777875) (lf 9150512912042392404040) (lf 1777875) (lf 1777875)) (node (lf 2023543) (lf 9445471637450629873684) (lf 2023543) (lf 2023543))) (node (node (lf 12282290311) (lf 1116985077504344104) (lf 12282290311) (lf 12282290311)) (node (lf 8657575985) (lf 9371720700947792756776) (lf 8657575985) (lf 8657575985)) (node (lf 1843297) (lf 140752454680588) (lf 1843297) (lf 1843297)) (node (lf 2105533) (lf 9002839860469435924516) (lf 2105533) (lf 2105533)))) (node (node (node (lf 92918464454791) (lf 3490079) (lf 9002839868166017318962) (lf 92918464454791)) (node (lf 130854635749518) (lf 1080987068958376032) (lf 130854635749518) (lf 130854635749518)) (node (lf 1679437) (lf 8855392013067104190508) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 9445471630853560107016) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3288473613) (lf 3424599) (lf 3288473613) (lf 3288473613)) (node (lf 9076626847213796245654) (lf 7600923328666862616592) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709085556937) (lf 8855364999165921312826) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718415) (lf 828755793682972684) (lf 17114718415) (lf 17114718415))) (node (node (lf 2080563215) (lf 837748700024881168) (lf 2080563215) (lf 2080563215)) (node (lf 1548475) (lf 7822257243650597011486) (lf 1548475) (lf 1548475)) (node (lf 5973385289) (lf 9371900864724097204300) (lf 5973385289) (lf 5973385289)) (node (lf 70926621139061) (lf 6789203541226405904404) (lf 70926621139061) (lf 70926621139061))) (node (node (lf 57727649128485) (lf 878304194132918326) (lf 57727649128485) (lf 57727649128485)) (node (lf 1613893) (lf 9150449844055423057960) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 1004400584444756004) (lf 1876163) (lf 1876163)) (node (lf 9445881518900173848766) (lf 846767993437683750) (lf 9445881518900173848766) (lf 9445881518900173848766)))))) (node (node (node (node (node (lf 90119) (lf 70927023808577) (lf 6936804525309719674918) (lf 90119)) (node (lf 57728186064937) (lf 1008906383028650038) (lf 57728186064937) (lf 57728186064937)) (node (lf 125908377215173) (lf 8265042157312772997160) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 1098994318561935396) (lf 1892515) (lf 1892515))) (node (node (lf 110512261111941) (lf 3309861) (lf 9002857882564526833714) (lf 110512261111941)) (node (lf 62126769446957) (lf 1117024662070427760) (lf 62126769446957) (lf 62126769446957)) (node (lf 12248998395249496195084) (lf 9371954890327439704108) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 136904835899561) (lf 8560036922513145774088) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 44533509398537) (lf 3391835) (lf 44533509398537) (lf 44533509398537)) (node (lf 466999) (lf 9371810759746200797200) (lf 466999) (lf 466999)) (node (lf 132505178579089) (lf 9371900854828492554298) (lf 132505178579089) (lf 132505178579089)) (node (lf 70926084202577) (lf 97859890708492) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 999886538786652302) (lf 900799095143686160) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564735) (lf 7379562407478526738462) (lf 1564735) (lf 1564735)) (node (lf 794713) (lf 9372026965513663807564) (lf 794713) (lf 794713)) (node (lf 70926621024313) (lf 8560117993903508357140) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 1335443) (lf 141304358904033) (lf 1098971775351783466) (lf 1335443)) (node (lf 1044928033423917192) (lf 1116994973108994106) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13490512007) (lf 9372062974519473537064) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 1098994318964588586) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624500363) (lf 3309873) (lf 9445588750832151019576) (lf 13624500363)) (node (lf 1089971177395601554) (lf 9371657637358869921808) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 131405666967755) (lf 9150449851752004452406) (lf 131405666967755) (lf 131405666967755)) (node (lf 13355992209000575352874) (lf 9445561702846107680776) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 5704425477) (lf 3309929) (lf 5704425477) (lf 5704425477)) (node (lf 136901614297257) (lf 8855391997673941401616) (lf 136901614297257) (lf 136901614297257)) (node (lf 1728707) (lf 8265060184905422045248) (lf 1728707) (lf 1728707)) (node (lf 16175145169) (lf 882808885621522444) (lf 16175145169) (lf 16175145169))) (node (node (lf 319523) (lf 774708756708950046) (lf 319523) (lf 319523)) (node (lf 140200686117047) (lf 8265060166213724373022) (lf 140200686117047) (lf 140200686117047)) (node (lf 680011) (lf 9150666047623862812768) (lf 680011) (lf 680011)) (node (lf 136904835801273) (lf 765702099828031524) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 846774590507466800) (lf 13221798021)) (node (lf 26941055131661) (lf 1080971125838446656) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595147973) (lf 9371783753541599313964) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 1044951124778221630) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731956875) (lf 3408193) (lf 8781587031169715273788) (lf 9731956875)) (node (lf 3825508373) (lf 7527046280379342618640) (lf 3825508373) (lf 3825508373)) (node (lf 53331750412361) (lf 9150539923744552026166) (lf 53331750412361) (lf 53331750412361)) (node (lf 1876173) (lf 8781695088973470040072) (lf 1876173) (lf 1876173))) (node (node (lf 188425) (lf 3449251) (lf 188425) (lf 188425)) (node (lf 94905178124558541550665770) (lf 8855193846986918133790) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9002984002601856041108) (lf 9150666030031676768320) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121131109) (lf 7231970431693979353102) (lf 8121131109) (lf 8121131109))) (node (node (lf 1026915284114751620) (lf 1116982328389730334) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362592313) (lf 9372062969021915398174) (lf 4362592313) (lf 4362592313)) (node (lf 6510321749) (lf 14160363532) (lf 6510321749) (lf 6510321749)) (node (lf 17114816699) (lf 6789203550022498926628) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13356032135) (lf 3293455) (lf 1153024867290284080) (lf 13356032135)) (node (lf 12819193999) (lf 1080977173353726030) (lf 12819193999) (lf 12819193999)) (node (lf 8560262142083443769480) (lf 7600977387255553949740) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642281) (lf 7674485120582419595272) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1140973581) (lf 3440975) (lf 1140973581) (lf 1140973581)) (node (lf 105015777091763) (lf 9371765723749927010320) (lf 105015777091763) (lf 105015777091763)) (node (lf 101553901350691461298454544) (lf 7600959380553625829434) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194347) (lf 801730896981164044) (lf 16175194347) (lf 16175194347))) (node (node (lf 10671579275) (lf 89619861889040) (lf 10671579275) (lf 10671579275)) (node (lf 9224227823600260169882) (lf 7379517371482252951582) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728711) (lf 9150593976835685220424) (lf 1728711) (lf 1728711)) (node (lf 16712130803) (lf 6789167512429386874900) (lf 16712130803) (lf 16712130803))) (node (node (lf 31338833174565) (lf 837764093187670060) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115624304824) (lf 7084387486198430908456) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709958062288) (lf 950352989795991572) (lf 123709958062288) (lf 123709958062288)) (node (lf 70927023726655) (lf 8560136017098110894116) (lf 70927023726655) (lf 70927023726655))))) (node (node (node (node (lf 1106053) (lf 70926621089889) (lf 7010609516003201613862) (lf 1106053)) (node (lf 101716168335525) (lf 1116999922186387510) (lf 101716168335525) (lf 101716168335525)) (node (lf 7822338331541218279556) (lf 8855355982071061905448) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 1004406082137194534) (lf 1990851) (lf 1990851))) (node (node (lf 7379454313395251101828) (lf 3227943) (lf 9445777898717966041138) (lf 7379454313395251101828)) (node (lf 11215908654132547092496) (lf 6198817656675055681552) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 13758980293) (lf 7084387493895012302902) (lf 13758980293) (lf 13758980293)) (node (lf 132506789159081) (lf 828737101985349640) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114358941237384) (lf 3408225) (lf 114358941237384) (lf 114358941237384)) (node (lf 3825655849) (lf 8855337954478412857360) (lf 3825655849) (lf 3825655849)) (node (lf 132506252353681) (lf 9150666026733141884986) (lf 132506252353681) (lf 132506252353681)) (node (lf 70926084153393) (lf 114354578391052) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 8191210140077751713934) (lf 1008885487810928656) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356211743) (lf 8265006123018195828766) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272277) (lf 9371900865823608832078) (lf 15101272277) (lf 15101272277)) (node (lf 113643491687329514818043960) (lf 9002857866071852417044) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 2483101701) (lf 17249018081) (lf 9002812842170206535722) (lf 2483101701)) (node (lf 32438613270539) (lf 918839888039215168) (lf 32438613270539) (lf 32438613270539)) (node (lf 57729259987013) (lf 7527091331768779194412) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876133) (lf 122608163455024) (lf 1876133) (lf 1876133))) (node (node (lf 81000834017446539126980612) (lf 3522869) (lf 9445777902016500924472) (lf 81000834017446539126980612)) (node (lf 3825623077) (lf 7379454313390888255504) (lf 3825623077) (lf 3825623077)) (node (lf 131405532717199) (lf 9150485880549023481910) (lf 131405532717199) (lf 131405532717199)) (node (lf 1925291) (lf 8560136001704948105224) (lf 1925291) (lf 1925291))) (node (node (lf 116558232961156) (lf 3342703) (lf 116558232961156) (lf 116558232961156)) (node (lf 136351858475176) (lf 9150593946049359642640) (lf 136351858475176) (lf 136351858475176)) (node (lf 64327672045637) (lf 7822347334334842257472) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852679219) (lf 1098981670956531724) (lf 7852679219) (lf 7852679219))) (node (node (lf 1368227) (lf 878304192522305566) (lf 1368227) (lf 1368227)) (node (lf 105015911309471) (lf 8265069173412979130398) (lf 105015911309471) (lf 105015911309471)) (node (lf 1007643) (lf 116009886015530) (lf 1007643) (lf 1007643)) (node (lf 9187586568371679461560) (lf 7010528450110397169700) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 855785088431358000) (lf 4764803079)) (node (lf 33538393350181) (lf 1144021520621748288) (lf 33538393350181) (lf 33538393350181)) (node (lf 128106595147913) (lf 7822284272944942678060) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577847527) (lf 1153052361456877678) (lf 16577847527) (lf 16577847527))) (node (node (lf 113809185431687) (lf 3178821) (lf 9445777904215524180028) (lf 113809185431687)) (node (lf 7852236837) (lf 8855211853688846254096) (lf 7852236837) (lf 7852236837)) (node (lf 53331750412305) (lf 9371954895824997842998) (lf 53331750412305) (lf 53331750412305)) (node (lf 1080992568731861164) (lf 936826793187459084) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 3825377289) (lf 3187075) (lf 3825377289) (lf 3825377289)) (node (lf 105016045559987) (lf 6862963501421172195358) (lf 105016045559987) (lf 105016045559987)) (node (lf 729111) (lf 7822338331533634011208) (lf 729111) (lf 729111)) (node (lf 16712114419) (lf 9003056021156922195982) (lf 16712114419) (lf 16712114419))) (node (node (lf 10847144904496058220550) (lf 878296496611885096) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 4362575929) (lf 7379472340983537303592) (lf 4362575929) (lf 4362575929)) (node (lf 778319) (lf 116011093688332) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 9002812838871671652388) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4899020807) (lf 3424537) (lf 1153049056546455600) (lf 4899020807)) (node (lf 16040583335) (lf 1144027568137027662) (lf 16040583335) (lf 16040583335)) (node (lf 7181279307) (lf 9150503889449974857772) (lf 7181279307) (lf 7181279307)) (node (lf 108807751488355205487820840) (lf 6125057697579801018376) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 26939175854089) (lf 3375445) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015777091751) (lf 7822257235954015617040) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912858316945) (lf 9150485882748046737466) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114734831) (lf 936838887815544844) (lf 17114734831) (lf 17114734831))) (node (node (lf 12684845205) (lf 878288798419763216) (lf 12684845205) (lf 12684845205)) (node (lf 4094124077) (lf 8855256897381701435422) (lf 4094124077) (lf 4094124077)) (node (lf 1826967) (lf 9372062992111659581512) (lf 1826967) (lf 1826967)) (node (lf 17114783987) (lf 801722100888240148) (lf 17114783987) (lf 17114783987))) (node (node (lf 26940786663433) (lf 1008900885470511148) (lf 26940786663433) (lf 26940786663433)) (node (lf 140750441906360) (lf 9371783751342576058408) (lf 140750441906360) (lf 140750441906360)) (node (lf 843877) (lf 950362885400789012) (lf 843877) (lf 843877)) (node (lf 115457138711704186097745982) (lf 8560145024297365651492) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1597573) (lf 14167680482238152835136) (lf 8781496947082539794470) (lf 1597573)) (node (lf 128105521160359) (lf 900822190994817082) (lf 128105521160359) (lf 128105521160359)) (node (lf 1630279) (lf 8855392010868080934952) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 950357389318963242) (lf 1876069) (lf 1876069))) (node (node (lf 1138699) (lf 3162411) (lf 7674692312553558081592) (lf 1138699)) (node (lf 11216124835161333628944) (lf 7084261372214724771856) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 61028331806735) (lf 8855274924974350483510) (lf 61028331806735) (lf 61028331806735)) (node (lf 8855486620552901755048) (lf 1044909887320358920) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 82814444134824463330082835) (lf 3514795) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8120705081) (lf 8265060158517142978576) (lf 8120705081) (lf 8120705081)) (node (lf 8855446076609906966672) (lf 7600959383852160712768) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577380161132323012656) (lf 828760191729549324) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 4362330129) (lf 1080953530431176720) (lf 4362330129) (lf 4362330129)) (node (lf 69823216705591) (lf 7527172388865490616350) (lf 69823216705591) (lf 69823216705591)) (node (lf 16711950553) (lf 9372026966613175435342) (lf 16711950553) (lf 16711950553)) (node (lf 136905775554745) (lf 9002866873271107174420) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 2483200005) (lf 17248821441) (lf 9445561721537805353002) (lf 2483200005)) (node (lf 10994736873683535806474) (lf 954870336271843392) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535120437257) (lf 8855256905078282829868) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 950362887414054962) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3473719) (lf 8560145037491505184828) (lf 1171471)) (node (lf 4094058517) (lf 8264898028930557345808) (lf 4094058517) (lf 4094058517)) (node (lf 8781650092566125297806) (lf 9150503894947532996662) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974507) (lf 7674728314962298044424) (lf 1974507) (lf 1974507))) (node (node (lf 450583) (lf 3482023) (lf 450583) (lf 450583)) (node (lf 34638710399027) (lf 9372062961325334003728) (lf 34638710399027) (lf 34638710399027)) (node (lf 102762089264516544363790356) (lf 9371873836529263165504) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 1153035862406725644) (lf 16577880243) (lf 16577880243))) (node (node (lf 3020234789) (lf 900827138461597726) (lf 3020234789) (lf 3020234789)) (node (lf 17114325175) (lf 8855392005370522796062) (lf 17114325175) (lf 17114325175)) (node (lf 1826971) (lf 1004417075240370184) (lf 1826971) (lf 1826971)) (node (lf 8523833451) (lf 801730896981262372) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 9597689991) (lf 3227913) (lf 1098979471933243440) (lf 9597689991)) (node (lf 103915460059301) (lf 1117002671837872200) (lf 103915460059301) (lf 103915460059301)) (node (lf 119310502109321) (lf 9371810775139363586092) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 828737101985054728) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480971) (lf 3375433) (lf 8560226103384309628990) (lf 10671480971)) (node (lf 11363716799950966112276) (lf 7084369458605781860368) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 44535388905489) (lf 7379562422871689527354) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826572574799) (lf 801722100888010764) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3959676955) (lf 3383707) (lf 3959676955) (lf 3959676955)) (node (lf 105015911211163) (lf 7600833264370896437278) (lf 105015911211163) (lf 105015911211163)) (node (lf 581655) (lf 9371864833728054919240) (lf 581655) (lf 581655)) (node (lf 16712114389) (lf 6789140490831622602772) (lf 16712114389) (lf 16712114389))) (node (node (lf 100616656707719) (lf 1008898686447255592) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362543153) (lf 8264916056523206393896) (lf 4362543153) (lf 4362543153)) (node (lf 1827023) (lf 134154579509260) (lf 1827023) (lf 1827023)) (node (lf 2056381) (lf 7674674287159932289060) (lf 2056381) (lf 2056381)))) (node (node (node (lf 40134926016521) (lf 3359007) (lf 7674674294856513683506) (lf 40134926016521)) (node (lf 130854635782310) (lf 1080980471888609364) (lf 130854635782310) (lf 130854635782310)) (node (lf 13758980235) (lf 9150512896649229615148) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205353373736) (lf 6936714436824497684488) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1140957193) (lf 3539285) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841255) (lf 9371783738148436525072) (lf 105015642841255) (lf 105015642841255)) (node (lf 132506252353743) (lf 9371864826031473524794) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773452495) (lf 846767993437601804) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12617728148) (lf 878296495001272336) (lf 12617728148) (lf 12617728148)) (node (lf 12953559227) (lf 7379535385880762466334) (lf 12953559227) (lf 12953559227)) (node (lf 9076798002143725928598) (lf 8265096220299510841420) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577781943) (lf 882786895388868628) (lf 16577781943) (lf 16577781943))) (node (node (lf 57727112241161) (lf 1080971124496269356) (lf 57727112241161) (lf 57727112241161)) (node (lf 1614019) (lf 7822284270745919422504) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 116009482977316) (lf 1892581) (lf 1892581)) (node (lf 9445881521099734106334) (lf 9445831934216913190948) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1597575) (lf 17249067233) (lf 828755793683021866) (lf 1597575)) (node (lf 128104447385737) (lf 954870335869190202) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302181895) (lf 9150593959243499175976) (lf 5302181895) (lf 5302181895)) (node (lf 7852564517) (lf 950367284923760682) (lf 7852564517) (lf 7852564517))) (node (node (lf 10403045515) (lf 3326251) (lf 9445579743632896262200) (lf 10403045515)) (node (lf 3959840787) (lf 7822131135164449013776) (lf 3959840787) (lf 3959840787)) (node (lf 100948774286038799349235726) (lf 7527136373262611120182) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1925227) (lf 7231952413996934955016) (lf 1925227) (lf 1925227))) (node (node (lf 12013723795) (lf 3309923) (lf 12013723795) (lf 12013723795)) (node (lf 8120705081) (lf 7822347307946563190800) (lf 8120705081) (lf 8120705081)) (node (lf 696403) (lf 9150485886046581620800) (lf 696403) (lf 696403)) (node (lf 16175194321) (lf 846777889042399244) (lf 16175194321) (lf 16175194321))) (node (node (lf 794641) (lf 1116999919636250640) (lf 794641) (lf 794641)) (node (lf 12953575611) (lf 8855337962174994251806) (lf 12953575611) (lf 12953575611)) (node (lf 761939) (lf 9371954912317672259668) (lf 761939) (lf 761939)) (node (lf 136905641238713) (lf 6936723459416915230756) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 11074084997) (lf 141303419248833) (lf 8781496949281563050026) (lf 11074084997)) (node (lf 8633913990596238000266) (lf 1008913531800387648) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135164195684672269221896) (lf 7379535393577343860780) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 1153024867290472508) (lf 7047274535) (lf 7047274535))) (node (node (lf 9961376916589078724614) (lf 3178813) (lf 8560172059089269456956) (lf 9961376916589078724614)) (node (lf 7852154901) (lf 6715389541134645952528) (lf 7852154901) (lf 7852154901)) (node (lf 44535523156041) (lf 9150512902146787754038) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175112397) (lf 8560226073697495678984) (lf 16175112397) (lf 16175112397))) (node (node (lf 10671546503) (lf 3252619) (lf 10671546503) (lf 10671546503)) (node (lf 34638576115755) (lf 7379454321087469649950) (lf 34638576115755) (lf 34638576115755)) (node (lf 134704470204565) (lf 9371900858127027437632) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306159701) (lf 6567806580245934718990) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 774711505958748292) (lf 1008895937332641822) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1581121) (lf 9150593953745941037086) (lf 1581121) (lf 1581121)) (node (lf 2056395) (lf 116009482878988) (lf 2056395) (lf 2056395)) (node (lf 2056427) (lf 936838887815643172) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10134610055) (lf 3195149) (lf 936852081955274800) (lf 10134610055)) (node (lf 103365704237220) (lf 1117004870861127756) (lf 103365704237220) (lf 103365704237220)) (node (lf 8560262142083443769540) (lf 8265042159511796252716) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500755017) (lf 936823494652559368) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13892837519) (lf 3391821) (lf 8781695128555888640080) (lf 13892837519)) (node (lf 34638307680295) (lf 7822239221555506102288) (lf 34638307680295) (lf 34638307680295)) (node (lf 62128917192777) (lf 8265006138411358617658) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503584177088541573198) (lf 1098959680723648524) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1269907) (lf 3506559) (lf 1269907) (lf 1269907)) (node (lf 9224227824150620029098) (lf 9150359766565317345310) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827033) (lf 8855392028460266979400) (lf 1827033) (lf 1827033)) (node (lf 8523817079) (lf 6567788569145960087572) (lf 8523817079) (lf 8523817079))) (node (node (lf 15503646887) (lf 1116999921246863400) (lf 15503646887) (lf 15503646887)) (node (lf 96718788228421268288241712) (lf 7084369471799921393704) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8657838161) (lf 1004392886386851854) (lf 8657838161) (lf 8657838161)) (node (lf 2007229) (lf 9445561718239270469668) (lf 2007229) (lf 2007229)))) (node (node (node (lf 110510650499207) (lf 3522847) (lf 9445561725935851864114) (lf 110510650499207)) (node (lf 35737416605737) (lf 1117015863829921888) (lf 35737416605737) (lf 35737416605737)) (node (lf 42336231399437) (lf 9150539918246993887276) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835915945) (lf 747672308155727880) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5435957261) (lf 3473751) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651826838) (lf 7822284257551779889168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132505178579145) (lf 9150512904345811009594) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762366017742) (lf 846770192460890124) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 4228112399) (lf 878304191582781456) (lf 4228112399) (lf 4228112399)) (node (lf 12953559213) (lf 8264979101420431556638) (lf 12953559213) (lf 12953559213)) (node (lf 8120901717) (lf 8855446073854818779212) (lf 8120901717) (lf 8120901717)) (node (lf 70926621139049) (lf 7010564470111323176980) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 31338833158153) (lf 864791194952532022) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734412161093) (lf 9371810772940340330536) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 1004403882979688484) (lf 1876131) (lf 1876131)) (node (lf 9408965512754617893054) (lf 936839987327270950) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 548871) (lf 70927023743073) (lf 7674674288259443916838) (lf 548871)) (node (lf 57727649128457) (lf 1008913531129298998) (lf 57727649128457) (lf 57727649128457)) (node (lf 117111478853765) (lf 9150485872852442087464) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 1099000915631702052) (lf 1990891) (lf 1990891))) (node (node (lf 110512261177481) (lf 3326245) (lf 9445579740334361378866) (lf 110512261177481)) (node (lf 62125695672337) (lf 1144046257687216240) (lf 62125695672337) (lf 62125695672337)) (node (lf 12249052440094493458444) (lf 9150666019036560490540) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 128108474212521) (lf 9445480638052814864392) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 114908697059465) (lf 3490139) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639543) (lf 7527172381168909221904) (lf 8120639543) (lf 8120639543)) (node (lf 132506252353737) (lf 8855446063959214129210) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084202545) (lf 101158828245004) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 999903581552459926) (lf 900827137522073616) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356244535) (lf 7527136360068471586846) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120901705) (lf 9372062994310682837068) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445950943320) (lf 9002839851673342902292) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 1597587) (lf 141304358904001) (lf 1153014971685535786) (lf 1597587)) (node (lf 1044936279962468488) (lf 1116999922454822970) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15503843527) (lf 6863008545114027376684) (lf 15503843527) (lf 15503843527)) (node (lf 15638241445) (lf 1153037514493132842) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217707533) (lf 3375413) (lf 9445615772429915291704) (lf 42334217707533)) (node (lf 1089973376418857106) (lf 6346436645261274316816) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 114912858300559) (lf 9371810780636921724982) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958123) (lf 7010609499510527197192) (lf 1958123) (lf 1958123))) (node (node (lf 696341) (lf 3342697) (lf 696341) (lf 696341)) (node (lf 136902151184553) (lf 9150539902853831098384) (lf 136902151184553) (lf 136902151184553)) (node (lf 1990867) (lf 8855355995265201438784) (lf 1990867) (lf 1990867)) (node (lf 141303419314385) (lf 936852081955274764) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 352291) (lf 878296495940796446) (lf 352291) (lf 352291)) (node (lf 12953575583) (lf 8855355976573503766558) (lf 12953575583) (lf 12953575583)) (node (lf 1007699) (lf 9372026976508780085344) (lf 1007699) (lf 1007699)) (node (lf 9445854497302812360920) (lf 6567806592340562624548) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1105927) (lf 3252619) (lf 1098976173398310960) (lf 1105927)) (node (lf 33538124898341) (lf 1116998271643877440) (lf 33538124898341) (lf 33538124898341)) (node (lf 110514274869385) (lf 7379562415175108132908) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 1044957721847988286) (lf 16577798375) (lf 16577798375))) (node (node (lf 113809185431691) (lf 3440961) (lf 9445669817824467091516) (lf 113809185431691)) (node (lf 7852204069) (lf 7600833256674315042832) (lf 7852204069) (lf 7852204069)) (node (lf 62127843434569) (lf 9371900852629469298742) (lf 62127843434569) (lf 62127843434569)) (node (lf 1876141) (lf 9445777875628221857800) (lf 1876141) (lf 1876141))) (node (node (lf 466967) (lf 3473785) (lf 466967) (lf 466967)) (node (lf 94905178124558541550665754) (lf 9150341752166807830558) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1098995421161226388) (lf 9372026958916594040896) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121131093) (lf 7674692289463813898254) (lf 8121131093) (lf 8121131093))) (node (node (lf 1368103) (lf 1116999920575774750) (lf 1368103) (lf 1368103)) (node (lf 4362592305) (lf 6715389554328785485864) (lf 4362592305) (lf 4362592305)) (node (lf 6510321741) (lf 14965669900) (lf 6510321741) (lf 6510321741)) (node (lf 16846315707) (lf 6936777502612443775012) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 7305658333200028598407) (lf 3391763) (lf 936853181466918960) (lf 7305658333200028598407)) (node (lf 16040583339) (lf 1117005965339246627) (lf 16040583339) (lf 16040583339)) (node (lf 8560262142083443753096) (lf 7822338316140471222316) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129453998121) (lf 6789068426640514777096) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 26939175854093) (lf 3457359) (lf 26939175854093) (lf 26939175854093)) (node (lf 101717107957927) (lf 7084387473004291375120) (lf 101717107957927) (lf 101717107957927)) (node (lf 101553901350691461164236816) (lf 7822320309438543102010) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 140203907735783) (lf 828752495148040204) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12550660251) (lf 107215269134371) (lf 12550660251) (lf 12550660251)) (node (lf 1548349) (lf 7527091324072197799966) (lf 1548349) (lf 1548349)) (node (lf 2023635) (lf 9371954905720602493000) (lf 2023635) (lf 2023635)) (node (lf 17114800375) (lf 7231889370199221420052) (lf 17114800375) (lf 17114800375))) (node (node (lf 22542605918217) (lf 864785697394393132) (lf 22542605918217) (lf 22542605918217)) (node (lf 1153027620231151800) (lf 7379535391378320605224) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668568) (lf 122605479002132) (lf 140752589668568) (lf 140752589668568)) (node (lf 69826975227967) (lf 8781496945983028166692) (lf 69826975227967) (lf 69826975227967))))) (node (node (node (node (lf 1138821) (lf 70926621089857) (lf 7231970444888118886438) (lf 1138821)) (node (lf 92919941079177) (lf 1144021519950659638) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412634141899923931268) (lf 9150503887250951602216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 1004407181648838694) (lf 1990819) (lf 1990819))) (node (node (lf 900812293645844612) (lf 3309863) (lf 9445831941913494585394) (lf 900812293645844612)) (node (lf 11216124835161333661736) (lf 6346391609265000529936) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14027432133) (lf 7600896327959819272246) (lf 14027432133) (lf 14027432133)) (node (lf 136904835670185) (lf 846751500763267080) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13959831694) (lf 3440993) (lf 13959831694) (lf 13959831694)) (node (lf 66524279136297) (lf 9150485859658302554128) (lf 66524279136297) (lf 66524279136297)) (node (lf 8855446076609906966728) (lf 9372026955618059157562) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129454063665) (lf 127550328537100) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 253969) (lf 1008895936393117712) (lf 253969) (lf 253969)) (node (lf 69823350956087) (lf 8855301933377975222302) (lf 69823350956087) (lf 69823350956087)) (node (lf 14564368585) (lf 8855446074954330406990) (lf 14564368585) (lf 14564368585)) (node (lf 113643749955258445145505848) (lf 9445579723841686962196) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 4630585349) (lf 17249018049) (lf 9445534699940041080874) (lf 4630585349)) (node (lf 58827831877675) (lf 918841539252813888) (lf 58827831877675) (lf 58827831877675)) (node (lf 40136939708425) (lf 7600878308063751618604) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 134155384815664) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887797121270329483274) (lf 3359031) (lf 9445831945212029468728) (lf 9887797121270329483274)) (node (lf 3825623061) (lf 7527028265980833103888) (lf 3825623061) (lf 3825623061)) (node (lf 131405532684431) (lf 9371846809433940754486) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846282987) (lf 8781496930589865377800) (lf 16846282987) (lf 16846282987))) (node (node (lf 1237015) (lf 3375473) (lf 1237015) (lf 1237015)) (node (lf 1116998273120780456) (lf 9371954874934276915216) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 51132995510293) (lf 8265069192104676802624) (lf 51132995510293) (lf 51132995510293)) (node (lf 111830139851395719213236274) (lf 1153024867290284044) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1400995) (lf 864780749256523806) (lf 1400995) (lf 1400995)) (node (lf 12819325087) (lf 8855364983772758523934) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825608356753915930) (lf 950352988990685192) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445854497302006923448) (lf 7674611236765148987428) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 882806686598234160) (lf 2617368583)) (node (lf 26941055082509) (lf 918844288233209928) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035269) (lf 8265006130714777223212) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 639585914816921608) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671497359) (lf 3195205) (lf 9445804925813288452156) (lf 10671497359)) (node (lf 7852236821) (lf 9150359758868735950864) (lf 7852236821) (lf 7852236821)) (node (lf 62127843434513) (lf 9150666024534118629430) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 738671705165299724) (lf 1957999) (lf 1957999))) (node (node (lf 466953) (lf 3219847) (lf 466953) (lf 466953)) (node (lf 103916399648939) (lf 7084324430306089467934) (lf 103916399648939) (lf 103916399648939)) (node (lf 680007) (lf 8265060189303468556360) (lf 680007) (lf 680007)) (node (lf 136905641320661) (lf 6272631656766815633428) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282306727) (lf 878307491728326696) (lf 12282306727) (lf 12282306727)) (node (lf 4362575921) (lf 7527046293573482151976) (lf 4362575921) (lf 4362575921)) (node (lf 1040479) (lf 122608163454988) (lf 1040479) (lf 1040479)) (node (lf 17249034429) (lf 9445534696641506197540) (lf 17249034429) (lf 17249034429)))) (node (node (node (lf 4899020805) (lf 3473689) (lf 1153055653616320560) (lf 4899020805)) (node (lf 16040386703) (lf 1008922877850550356) (lf 16040386703) (lf 16040386703)) (node (lf 5167996939) (lf 9371864818334892130348) (lf 5167996939) (lf 5167996939)) (node (lf 108807456308923179341512744) (lf 738665108900970504) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 44531361898505) (lf 3391829) (lf 44531361898505) (lf 44531361898505)) (node (lf 105015777091735) (lf 8264979093723850162192) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085573321) (lf 9371846811632964010042) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194319) (lf 1044925280483049484) (lf 16175194319) (lf 16175194319))) (node (node (lf 1261716) (lf 878294295977984016) (lf 1261716) (lf 1261716)) (node (lf 4362575917) (lf 9150404802561591132190) (lf 4362575917) (lf 4362575917)) (node (lf 2023623) (lf 7822347340931912024140) (lf 2023623) (lf 2023623)) (node (lf 16577880247) (lf 828743699055116308) (lf 16577880247) (lf 16577880247))) (node (node (lf 57727649128487) (lf 1008900880973979692) (lf 57727649128487) (lf 57727649128487)) (node (lf 1597507) (lf 7379562412976084877352) (lf 1597507) (lf 1597507)) (node (lf 876645) (lf 1004393987374891044) (lf 876645) (lf 876645)) (node (lf 115457138711701987074490430) (lf 9002866882067200196644) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 1138823) (lf 14167680478939081080896) (lf 9445579733737291612198) (lf 1138823)) (node (lf 128104447402121) (lf 900827140340645946) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302198343) (lf 9150539916047970631720) (lf 5302198343) (lf 5302198343)) (node (lf 7852597349) (lf 950360687853895722) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739467) (lf 3195179) (lf 8560136028093227171896) (lf 1006739467)) (node (lf 91882494649641645356941328) (lf 7379409277394614468624) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 61028197556239) (lf 9150422830154240180278) (lf 61028197556239) (lf 61028197556239)) (node (lf 9150634525732254580904) (lf 1152996279987863560) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10134659219) (lf 3162467) (lf 10134659219) (lf 10134659219)) (node (lf 466985) (lf 8855355968876922372112) (lf 466985) (lf 466985)) (node (lf 8855446076609906933904) (lf 7822320312737077985344) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 111225898279995991730552880) (lf 846774590507466764) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 6509813777) (lf 1080943082922860560) (lf 6509813777) (lf 6509813777)) (node (lf 69823216705567) (lf 7600959365160463040542) (lf 69823216705567) (lf 69823216705567)) (node (lf 16711885001) (lf 9372062995410194464846) (lf 16711885001) (lf 16711885001)) (node (lf 141303956300009) (lf 9445588731040941719572) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 4630683653) (lf 141303956250849) (lf 7231970447087142141994) (lf 4630683653)) (node (lf 12550774955) (lf 1008911876090232867) (lf 12550774955) (lf 12550774955)) (node (lf 57729259970569) (lf 9150404810258172526636) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 1153019369732333618) (lf 7449944167) (lf 7449944167))) (node (node (lf 43432789811215) (lf 3506487) (lf 9002866895261339729980) (lf 43432789811215)) (node (lf 7852236851) (lf 8855193839290336739344) (lf 7852236851) (lf 7852236851)) (node (lf 8781650092566125265038) (lf 9371864823832450269238) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1925325) (lf 8560172030501967134728) (lf 1925325) (lf 1925325))) (node (node (lf 3691241495) (lf 3506545) (lf 3691241495) (lf 3691241495)) (node (lf 34638710399019) (lf 6346436652957855711262) (lf 34638710399019) (lf 34638710399019)) (node (lf 102762974726248130400632852) (lf 8265096213702441074752) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315699) (lf 1153055653616320524) (lf 16846315699) (lf 16846315699))) (node (node (lf 3020201989) (lf 918841536971112478) (lf 3020201989) (lf 3020201989)) (node (lf 140200551833759) (lf 9150539910550412492830) (lf 140200551833759) (lf 140200551833759)) (node (lf 1728715) (lf 1152996279988248584) (lf 1728715) (lf 1728715)) (node (lf 8523833403) (lf 828752495148138532) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 10134560903) (lf 3293449) (lf 1153022668266995760) (lf 10134560903)) (node (lf 11611234469) (lf 1144024269602144328) (lf 11611234469) (lf 11611234469)) (node (lf 128106595131529) (lf 7527172396562072010796) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 846751500762972168) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671480967) (lf 3408201) (lf 9003056047545201262654) (lf 10671480967)) (node (lf 11363716797751540088852) (lf 7379517363785671557136) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 62128917192781) (lf 7527136375461634375738) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438324303) (lf 828743699054886924) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3959644179) (lf 3408255) (lf 3959644179) (lf 3959644179)) (node (lf 138001528610987) (lf 7822194193255813709854) (lf 138001528610987) (lf 138001528610987)) (node (lf 974871) (lf 8265069196502723313736) (lf 974871) (lf 974871)) (node (lf 16443547861) (lf 6936714443421567451156) (lf 16443547861) (lf 16443547861))) (node (node (lf 127005875314855) (lf 1008913530189774888) (lf 127005875314855) (lf 127005875314855)) (node (lf 70922862534705) (lf 8855211866882985787432) (lf 70922862534705) (lf 70922862534705)) (node (lf 2089183) (lf 134155384815628) (lf 2089183) (lf 2089183)) (node (lf 2105589) (lf 8560118002699601379364) (lf 2105589) (lf 2105589)))) (node (node (node (lf 4899282953) (lf 3440927) (lf 8560118010396182773810) (lf 4899282953)) (node (lf 130853293572238) (lf 1117009268907638868) (lf 130853293572238) (lf 130853293572238)) (node (lf 15772278987) (lf 9371873825534146887724) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803303) (lf 7674584199774221926408) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 26939175837705) (lf 3359063) (lf 26939175837705) (lf 26939175837705)) (node (lf 7010591510958326464662) (lf 7379562399781945344016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709085573265) (lf 7822347331036307374138) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114718439) (lf 93461709930508) (lf 17114718439) (lf 17114718439))) (node (node (lf 1540244) (lf 819734301515366416) (lf 1540244) (lf 1540244)) (node (lf 12953559227) (lf 7527109338470707314718) (lf 12953559227) (lf 12953559227)) (node (lf 1777753) (lf 8855392030659290234956) (lf 1777753) (lf 1777753)) (node (lf 9372063017957968363702) (lf 1098959680723877908) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 31339370061861) (lf 1144008874291871788) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630403) (lf 8265006128515753967656) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 122606552743972) (lf 1925349) (lf 1925349)) (node (lf 9445881521099733975230) (lf 6936741474914936373286) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1204363) (lf 17249067201) (lf 846770192460939306) (lf 1204363)) (node (lf 128105521160329) (lf 1008908582051905594) (lf 128105521160329) (lf 128105521160329)) (node (lf 98531217785703672605851654) (lf 9371954888128416448552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 950373881993625642) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 3178801) (lf 7674701319752812838968) (lf 11476787339)) (node (lf 133603213598867) (lf 8264852992934283558928) (lf 133603213598867) (lf 133603213598867)) (node (lf 100949364644900102929465358) (lf 7822284278442500816950) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449960491) (lf 7674674271766769500168) (lf 7449960491) (lf 7449960491))) (node (node (lf 12013756563) (lf 3178857) (lf 12013756563) (lf 12013756563)) (node (lf 8120639529) (lf 8855364976076177129488) (lf 8120639529) (lf 8120639529)) (node (lf 680003) (lf 9371846814931498893376) (lf 680003) (lf 680003)) (node (lf 141303419363561) (lf 1098979471933243404) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 794689) (lf 1143993478645571600) (lf 794689) (lf 794689)) (node (lf 140200686117051) (lf 9150485867354883948574) (lf 140200686117051) (lf 140200686117051)) (node (lf 761931) (lf 9150666041026793046100) (lf 761931) (lf 761931)) (node (lf 136905641107641) (lf 7674593222366639472676) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 13221568645) (lf 9482770504547611443392) (lf 9445579735936314867754) (lf 13221568645)) (node (lf 1417261) (lf 1080969471201902627) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877768) (lf 7600896322462261133356) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927751) (lf 1153037515701092412) (lf 7449927751) (lf 7449927751))) (node (node (lf 9961593089371192508422) (lf 3195197) (lf 8781532987974186729532) (lf 9961593089371192508422)) (node (lf 4094107685) (lf 6862963493724590800912) (lf 4094107685) (lf 4094107685)) (node (lf 53331750412365) (lf 9371873831031705026614) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974477) (lf 8781587002582412951560) (lf 1974477) (lf 1974477))) (node (node (lf 12282224791) (lf 3375481) (lf 12282224791) (lf 12282224791)) (node (lf 34638576050203) (lf 7527028273677414498334) (lf 34638576050203) (lf 34638576050203)) (node (lf 1098997070630109380) (lf 8855446067257749012544) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121131123) (lf 6936741461720796839950) (lf 8121131123) (lf 8121131123))) (node (node (lf 1026915284316102818) (lf 1008913529518686238) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738356260913) (lf 9371954882630858309662) (lf 35738356260913) (lf 35738356260913)) (node (lf 1663131) (lf 122606552645644) (lf 1663131) (lf 1663131)) (node (lf 2056379) (lf 1044925280483147812) (lf 2056379) (lf 2056379)))) (node (node (node (lf 11208351879) (lf 3244301) (lf 1044938474622779440) (lf 11208351879)) (node (lf 12819194023) (lf 1144026468625399884) (lf 12819194023) (lf 12819194023)) (node (lf 7969930299079227113608) (lf 8855337969871575646252) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642341) (lf 1152996279987568648) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7600770206283894702214) (lf 3457357) (lf 9445804936808404729936) (lf 7600770206283894702214)) (node (lf 93696104730989123407855654) (lf 8264961079325340647440) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53331750363153) (lf 8855301948771138011194) (lf 53331750363153) (lf 53331750363153)) (node (lf 13503584177088541540430) (lf 1153002877057400844) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1269899) (lf 3539327) (lf 1269899) (lf 1269899)) (node (lf 9224227824150620029082) (lf 9371720695450234617886) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777863) (lf 9150539933640156676168) (lf 1777863) (lf 1777863)) (node (lf 8121147447) (lf 7010510426915794632724) (lf 8121147447) (lf 8121147447))) (node (node (lf 8486322021408760414342) (lf 1144006675268616232) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691421881) (lf 8264961092519480180776) (lf 106115691421881) (lf 106115691421881)) (node (lf 106390194929471084095537232) (lf 950352989393338382) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 140754267570364) (lf 7010609514903689986084) (lf 140754267570364) (lf 140754267570364)))) (node (node (node (lf 110512261111943) (lf 3178789) (lf 7010609522600271380530) (lf 110512261111943)) (node (lf 26941055115281) (lf 1117015865977405536) (lf 26941055115281) (lf 26941055115281)) (node (lf 44535388872717) (lf 9371900847131911159852) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608430249) (lf 6789149491433807593480) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 44533509398541) (lf 3490135) (lf 44533509398541) (lf 44533509398541)) (node (lf 9076653868811560468630) (lf 8265006115321614434320) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 114912724066449) (lf 8265096210403906191418) (lf 114912724066449) (lf 114912724066449)) (node (lf 1974385) (lf 855777391849848844) (lf 1974385) (lf 1974385))) (node (node (lf 86441664369572064459407374) (lf 864780748316999696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559213) (lf 8855274911780210950174) (lf 12953559213) (lf 12953559213)) (node (lf 729173) (lf 9150593979034708475980) (lf 729173) (lf 729173)) (node (lf 70926621122665) (lf 9445534687845413175316) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 57728185999397) (lf 878307492667850806) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681079912863791333380) (lf 7527172394363048755240) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 950362886474530852) (lf 1925351) (lf 1925351)) (node (lf 2105473) (lf 1044926379994775590) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 548875) (lf 70927023743041) (lf 8560118003799113007142) (lf 548875)) (node (lf 57728185999369) (lf 1080963977066709046) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747289221) (lf 9371846801737359360040) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 1153044111160246308) (lf 1925315) (lf 1925315))) (node (node (lf 756683911430455428) (lf 3162407) (lf 9002866889763781591090) (lf 756683911430455428)) (node (lf 62126769446953) (lf 1144046259834699888) (lf 62126769446953) (lf 62126769446953)) (node (lf 12249052440094493409292) (lf 9372026947921477763116) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136905372803273) (lf 6936741458422261956616) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9731948680) (lf 3318163) (lf 9731948680) (lf 9731948680)) (node (lf 4362543159) (lf 7600959357463881646096) (lf 4362543159) (lf 4362543159)) (node (lf 123709085524113) (lf 9150593969139103825978) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856716849) (lf 103358119936012) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 999903581552459918) (lf 918813493921603600) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35738356244511) (lf 7600923336363444011038) (lf 35738356244511) (lf 35738356244511)) (node (lf 729161) (lf 8855392031758801862734) (lf 729161) (lf 729161)) (node (lf 113643749955258445950943288) (lf 9445561709443177447444) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 7158066364012550996100) (lf 141304358772929) (lf 6789203553321033809962) (lf 7158066364012550996100)) (node (lf 1044936279962452104) (lf 1144021520219095098) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8486430125394151096454) (lf 7084369473998944649260) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007269) (lf 97862105317424) (lf 2007269) (lf 2007269))) (node (node (lf 9887652990688889487364) (lf 3391797) (lf 8560226100085774745656) (lf 9887652990688889487364)) (node (lf 8929061901273685835922) (lf 6862945479326081286160) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858267791) (lf 7822320307239519846454) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056427) (lf 7231970428395444469768) (lf 2056427) (lf 2056427))) (node (node (lf 14295408787) (lf 3457387) (lf 14295408787) (lf 14295408787)) (node (lf 105565532897448) (lf 9371900831738748370960) (lf 105565532897448) (lf 105565532897448)) (node (lf 1728659) (lf 9150503900445091135552) (lf 1728659) (lf 1728659)) (node (lf 1153054011731804368) (lf 1044938474622779404) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 417827) (lf 819744752982736926) (lf 417827) (lf 417827)) (node (lf 17114341567) (lf 9150503881753393463326) (lf 17114341567) (lf 17114341567)) (node (lf 679963) (lf 9372063005305799114848) (lf 679963) (lf 679963)) (node (lf 9445854497302812360888) (lf 6789167521225479897124) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1006706695) (lf 3293443) (lf 1153019369732063280) (lf 1006706695)) (node (lf 24741897609229) (lf 1116999922857476160) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035271) (lf 7527136367765052981292) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 1044951125180874820) (lf 15638257863) (lf 15638257863))) (node (node (lf 87420906365063) (lf 3522881) (lf 8781695117560772362300) (lf 87420906365063)) (node (lf 7852204053) (lf 7822194185559232315408) (lf 7852204053) (lf 7852204053)) (node (lf 44535523123217) (lf 8855446061760190873654) (lf 44535523123217) (lf 44535523123217)) (node (lf 15369609389) (lf 78068546912268) (lf 15369609389) (lf 15369609389))) (node (node (lf 172041) (lf 3506553) (lf 172041) (lf 172041)) (node (lf 94905178124558541550600218) (lf 9371702681051725103134) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778329) (lf 9372062987713613070400) (lf 778329) (lf 778329)) (node (lf 7852564565) (lf 8560136005003482988558) (lf 7852564565) (lf 7852564565))) (node (node (lf 10846928731713944436742) (lf 1144003926154002462) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 70922862583857) (lf 6862963506918730334248) (lf 70922862583857) (lf 70922862583857)) (node (lf 6241820749) (lf 116010422517772) (lf 6241820749) (lf 6241820749)) (node (lf 16846250171) (lf 7010564478907416199204) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1122313) (lf 3375385) (lf 1098982770468175920) (lf 1122313)) (node (lf 16040419471) (lf 1117005965339246659) (lf 16040419471) (lf 16040419471)) (node (lf 1663051) (lf 8265060173910305767468) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 7010429355525432049672) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 44531361898509) (lf 3490127) (lf 44531361898509) (lf 44531361898509)) (node (lf 101717107957911) (lf 7379535378184181071888) (lf 101717107957911) (lf 101717107957911)) (node (lf 114912858317001) (lf 8265042167208377647162) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194343) (lf 846766893925957644) (lf 16175194343) (lf 16175194343))) (node (node (lf 12550627475) (lf 734173610343907344) (lf 12550627475) (lf 12550627475)) (node (lf 4362575931) (lf 7822239229252087496734) (lf 4362575931) (lf 4362575931)) (node (lf 1728663) (lf 9150666034429723279432) (lf 1728663) (lf 1728663)) (node (lf 16712130791) (lf 9002776801278559600660) (lf 16712130791) (lf 16712130791))) (node (node (lf 57727112241189) (lf 878307491996762156) (lf 57727112241189) (lf 57727112241189)) (node (lf 140750441922748) (lf 8264979106917989695528) (lf 140750441922748) (lf 140750441922748)) (node (lf 140752589668560) (lf 950357387842568212) (lf 140752589668560) (lf 140752589668560)) (node (lf 115457138711704186634747998) (lf 9002857874867945439268) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 1204357) (lf 70926620958785) (lf 7674692302657953431590) (lf 1204357)) (node (lf 128104447402149) (lf 864793393975787578) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670170696942895236) (lf 9150512894450206359592) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1597603) (lf 116009885630506) (lf 1597603) (lf 1597603))) (node (node (lf 900812294115631238) (lf 3326247) (lf 7010609525898806263864) (lf 900812294115631238)) (node (lf 11216124826914660876304) (lf 6715326490739862650896) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 114362968260804) (lf 7822257256844736544822) (lf 114362968260804) (lf 114362968260804)) (node (lf 9150666052579048063176) (lf 855758700152225800) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 114358941237384) (lf 3473761) (lf 114358941237384) (lf 114358941237384)) (node (lf 8120639543) (lf 9371846788543219826704) (lf 8120639543) (lf 8120639543)) (node (lf 8265082710607389065360) (lf 9372062984415078187066) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 70926083956785) (lf 134148203610124) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 532511) (lf 1008885487811190800) (lf 532511) (lf 532511)) (node (lf 69823350956063) (lf 9150449838557864919070) (lf 69823350956063) (lf 69823350956063)) (node (lf 16711885013) (lf 9150593980134220103758) (lf 16711885013) (lf 16711885013)) (node (lf 113643749955257345633878072) (lf 7231979442191768993812) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 2483134469) (lf 17248952545) (lf 6936804527508742930474) (lf 2483134469)) (node (lf 10994520700901422022666) (lf 927848738507571264) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 57729259986953) (lf 7822239236948668891180) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 140751649374256) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887797121270128132100) (lf 3408183) (lf 7231979464182001549372) (lf 9887797121270128132100)) (node (lf 7852204083) (lf 7600815242275805528080) (lf 7852204083) (lf 7852204083)) (node (lf 8781650092566125297862) (lf 8265060179407863906358) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943819) (lf 9445579717244617195528) (lf 16040943819) (lf 16040943819))) (node (node (lf 253975) (lf 3441009) (lf 253975) (lf 253975)) (node (lf 136352328261800) (lf 9150666003643397701648) (lf 136352328261800) (lf 136352328261800)) (node (lf 64327135043605) (lf 8855365002464456196160) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 936853181466918924) (lf 16577896691) (lf 16577896691))) (node (node (lf 1466531) (lf 878307491057238046) (lf 1466531) (lf 1466531)) (node (lf 17114325179) (lf 9150512888952648220702) (lf 17114325179) (lf 17114325179)) (node (lf 1827019) (lf 1004407179635572744) (lf 1827019) (lf 1827019)) (node (lf 9445854496202495295672) (lf 9002776810074652622884) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 4764852231) (lf 3178761) (lf 936849882931986480) (lf 4764852231)) (node (lf 33538393350157) (lf 1008916280780783688) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912455598217) (lf 8855301941074556616748) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 738665108095467528) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124972175) (lf 3227973) (lf 9445831947411052724284) (lf 113810124972175)) (node (lf 7852040213) (lf 9371720687753653223440) (lf 7852040213) (lf 7852040213)) (node (lf 53331750395977) (lf 9372026953419035902006) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856929871) (lf 765693303332175884) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10330573028832359645192) (lf 3416479) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 103916399648923) (lf 7379472335485979164702) (lf 103916399648923) (lf 103916399648923)) (node (lf 974931) (lf 8855355999663247949896) (lf 974931) (lf 974931)) (node (lf 16443662549) (lf 738671705970737172) (lf 16443662549) (lf 16443662549))) (node (node (lf 11342766215) (lf 900827139132686376) (lf 11342766215) (lf 11342766215)) (node (lf 70922862567473) (lf 7600833269868454576168) (lf 70922862567473) (lf 70922862567473)) (node (lf 778271) (lf 116011227922444) (lf 778271) (lf 778271)) (node (lf 2056437) (lf 6936804524210208047140) (lf 2056437) (lf 2056437)))) (node (node (node (lf 2751602697) (lf 3490073) (lf 6936804531906789441586) (lf 2751602697)) (node (lf 16040583311) (lf 1080980466318344227) (lf 16040583311) (lf 16040583311)) (node (lf 7181295691) (lf 7822347323339725979692) (lf 7181295691) (lf 7181295691)) (node (lf 108807751456828358694338600) (lf 6567779555349635563528) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3288473615) (lf 3473749) (lf 3288473615) (lf 3288473615)) (node (lf 135802505339063) (lf 8855274904083629555728) (lf 135802505339063) (lf 135802505339063)) (node (lf 132505178595529) (lf 8265060181606887161914) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773485263) (lf 1098968476816801804) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12617728148) (lf 774698303698001936) (lf 12617728148) (lf 12617728148)) (node (lf 1423172670715281452) (lf 9371765731446508404766) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1630359) (lf 8265069198701746569292) (lf 1630359) (lf 1630359)) (node (lf 17114783975) (lf 846758097833033748) (lf 17114783975) (lf 17114783975))) (node (node (lf 31338833174537) (lf 1008913530458210348) (lf 31338833174537) (lf 31338833174537)) (node (lf 565315) (lf 7527136365566029725736) (lf 565315) (lf 565315)) (node (lf 876647) (lf 950352990869733412) (lf 876647) (lf 876647)) (node (lf 115457101795695841518534718) (lf 9445588739837034741796) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204359) (lf 17249067257) (lf 8560226090190170095654) (lf 1204359)) (node (lf 101716168319113) (lf 918841538850160698) (lf 101716168319113) (lf 101716168319113)) (node (lf 6912811079) (lf 9371900844932887904296) (lf 6912811079) (lf 6912811079)) (node (lf 7047258181) (lf 950362886877184042) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885787659) (lf 3244331) (lf 8781496956978144444472) (lf 2885787659)) (node (lf 1466419) (lf 7526983229984559317008) (lf 1466419) (lf 1466419)) (node (lf 61028197523471) (lf 9371783759039157452854) (lf 61028197523471) (lf 61028197523471)) (node (lf 9150666052579047833768) (lf 7674647250169005228040) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10403094675) (lf 3195235) (lf 10403094675) (lf 10403094675)) (node (lf 8120639529) (lf 9150503874056812068880) (lf 8120639529) (lf 8120639529)) (node (lf 8855446076609772716176) (lf 8265042170506912530496) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577380161131920359472) (lf 1098976173398310924) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 6510092319) (lf 1080971122617221136) (lf 6510092319) (lf 6510092319)) (node (lf 69823216672799) (lf 7822320294045380313118) (lf 69823216672799) (lf 69823216672799)) (node (lf 1117015867454554312) (lf 8855446078252865290324) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 136905775456441) (lf 747687701318516772) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4630814725) (lf 141303956250817) (lf 7674692304856976687146) (lf 4630814725)) (node (lf 11611234443) (lf 1008911880586788928) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 9371765739143089799212) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986815079) (lf 1044936275599712312) (lf 7986815079) (lf 7986815079))) (node (node (lf 43432789794827) (lf 3522871) (lf 9445588753031174275132) (lf 43432789794827)) (node (lf 3422855189) (lf 9150341744470226436112) (lf 3422855189) (lf 3422855189)) (node (lf 8781650092016033906830) (lf 7822347328837284118582) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1925293) (lf 8781532959386884407304) (lf 1925293) (lf 1925293))) (node (node (lf 10671546515) (lf 3391859) (lf 10671546515) (lf 10671546515)) (node (lf 33539064487979) (lf 6862945487022662680606) (lf 33539064487979) (lf 33539064487979)) (node (lf 102762974708232082422267924) (lf 8855392024062220468288) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9224480056519836713138) (lf 6936714440123032567822) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88255274378863047984037892) (lf 927848736225869854) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 9371900839435329765406) (lf 17114325151) (lf 17114325151)) (node (lf 2056403) (lf 116008409006092) (lf 2056403) (lf 2056403)) (node (lf 2089211) (lf 846766893926055972) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11208302727) (lf 3326217) (lf 855787287454646320) (lf 11208302727)) (node (lf 12684992683) (lf 1008918479804039244) (lf 12684992683) (lf 12684992683)) (node (lf 128107668971721) (lf 7600959372857044434988) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 855758700151930888) (lf 1908841) (lf 1908841))) (node (node (lf 113810124955783) (lf 3424585) (lf 8560226106682844512324) (lf 113810124955783)) (node (lf 11363716799950965997588) (lf 7527091316375616405520) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 53331750395921) (lf 7600923351756606799930) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503584177088541573222) (lf 855765297221763084) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 3959644171) (lf 3441023) (lf 3959644171) (lf 3959644171)) (node (lf 102816351084699) (lf 8264916051025648255006) (lf 102816351084699) (lf 102816351084699)) (node (lf 103367511432038938879508502) (lf 8855365006862502707272) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1117027414004498644) (lf 9002749779680795328532) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 127004935774343) (lf 1080971124227833896) (lf 127004935774343) (lf 127004935774343)) (node (lf 8657575993) (lf 9150359772062875484200) (lf 8657575993) (lf 8657575993)) (node (lf 1826975) (lf 140751649374220) (lf 1826975) (lf 1826975)) (node (lf 17248985277) (lf 8781478931584518651940) (lf 17248985277) (lf 17248985277)))) (node (node (node (lf 79791760605864921497911300) (lf 3473695) (lf 8781478939281100046386) (lf 79791760605864921497911300)) (node (lf 130854635782286) (lf 1080987066810892384) (lf 130854635782286) (lf 130854635782286)) (node (lf 8634004080183119200394) (lf 8265096202707324796972) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789404841) (lf 8560027915313891016712) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 44531361882121) (lf 3408215) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925158) (lf 7527136352371890192400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132505178595473) (lf 8265069188806141919290) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040911055) (lf 801734195516096524) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302559) (lf 878301992559493136) (lf 1302559) (lf 1302559)) (node (lf 12685107373) (lf 7600896314765679738910) (lf 12685107373) (lf 12685107373)) (node (lf 6510288981) (lf 9150539935839179931724) (lf 6510288981) (lf 6510288981)) (node (lf 2039929) (lf 1153002877057630228) (lf 2039929) (lf 2039929))) (node (node (lf 26940786647049) (lf 1144021519279570988) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663171) (lf 8855301938875533361192) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 950357388916310052) (lf 1990885) (lf 1990885)) (node (lf 9445881521099197104318) (lf 828753594659766310) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1335435) (lf 141304358969585) (lf 855777391849898026) (lf 1335435)) (node (lf 828755251310133384) (lf 1008913531397734458) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13893181639) (lf 9150666016837537234984) (lf 13893181639) (lf 13893181639)) (node (lf 1908965) (lf 1044951123436044330) (lf 1908965) (lf 1908965))) (node (node (lf 13624270987) (lf 3211569) (lf 8560145035292481929272) (lf 13624270987)) (node (lf 837769598262853778) (lf 8855148803294062952464) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 100949364644900102929432590) (lf 8265006136212335362102) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255266859) (lf 8560117987306438590472) (lf 8255266859) (lf 8255266859))) (node (node (lf 1220629) (lf 3211625) (lf 1220629) (lf 1220629)) (node (lf 106115288719529) (lf 9150512881256066826256) (lf 106115288719529) (lf 106115288719529)) (node (lf 679955) (lf 7600977398250670227520) (lf 679955) (lf 679955)) (node (lf 132507192074449) (lf 1153022668266995724) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6510092305) (lf 1144021517400522768) (lf 6510092305) (lf 6510092305)) (node (lf 12953575607) (lf 9371846796239801221150) (lf 12953575607) (lf 12953575607)) (node (lf 1007709) (lf 9372026969911710318676) (lf 1007709) (lf 1007709)) (node (lf 141303956185305) (lf 8560036937906308562980) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 11074183301) (lf 3162371) (lf 9445831937515448074282) (lf 11074183301)) (node (lf 26941055131685) (lf 1080969474624847936) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485861384) (lf 8264979109117012951084) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927719) (lf 1153024867290570812) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961593097067841052682) (lf 3350935) (lf 9445615774628938547260) (lf 9961593097067841052682)) (node (lf 4094107669) (lf 7084324422609508073488) (lf 4094107669) (lf 4094107669)) (node (lf 62127843434573) (lf 8265096208204882935862) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974445) (lf 9002947931467330224136) (lf 1974445) (lf 1974445))) (node (node (lf 12282159239) (lf 3408249) (lf 12282159239) (lf 12282159239)) (node (lf 32439015923739) (lf 7600815249972386922526) (lf 32439015923739) (lf 32439015923739)) (node (lf 972894631594852500) (lf 9150593972437638709312) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7852679253) (lf 846754799298150414) (lf 7852679253) (lf 7852679253))) (node (node (lf 8412490009117514285188) (lf 1080953531370700830) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592317) (lf 9150666011339979096094) (lf 4362592317) (lf 4362592317)) (node (lf 2056347) (lf 116009885581324) (lf 2056347) (lf 2056347)) (node (lf 17114816755) (lf 1098968476816900132) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13355835527) (lf 3293453) (lf 1071960072789655600) (lf 13355835527)) (node (lf 11476983951) (lf 954876383787122766) (lf 11476983951) (lf 11476983951)) (node (lf 8560226109437932765320) (lf 9150485875051465343020) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500738633) (lf 639585917098639368) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187857) (lf 3359055) (lf 9445804950002544263272) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 8855256889685120040976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62127843385361) (lf 9150449853951027707962) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503584176538450182222) (lf 765702099425329164) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1532059) (lf 3211649) (lf 1532059) (lf 1532059)) (node (lf 9224227824150619963546) (lf 6863008537417445982238) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2023641) (lf 9371900862525073948744) (lf 2023641) (lf 2023641)) (node (lf 8523800691) (lf 765693303735009300) (lf 8523800691) (lf 8523800691))) (node (node (lf 1384489) (lf 1144021519011135528) (lf 1384489) (lf 1384489)) (node (lf 141300197744825) (lf 8855256902879259574312) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345441489) (lf 950349691261059092) (lf 141302345441489) (lf 141302345441489)) (node (lf 2089087) (lf 7231970443788607258660) (lf 2089087) (lf 2089087)))) (node (node (node (lf 92918464454789) (lf 3195173) (lf 8560136024794692288562) (lf 92918464454789)) (node (lf 62125695672361) (lf 1144037461594194016) (lf 62125695672361) (lf 62125695672361)) (node (lf 12249052440094493458500) (lf 8855446056262632734764) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 136905372803301) (lf 6936723444023752441864) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3288473609) (lf 3539287) (lf 3288473609) (lf 3288473609)) (node (lf 1515577) (lf 8855301925681393827856) (lf 1515577) (lf 1515577)) (node (lf 132506252353741) (lf 8855392020763685584954) (lf 132506252353741) (lf 132506252353741)) (node (lf 70926084202601) (lf 1098971775351734284) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 105014032031887) (lf 864770297789153296) (lf 105014032031887) (lf 105014032031887)) (node (lf 1581245) (lf 9150422816960100646942) (lf 1581245) (lf 1581245)) (node (lf 6510288969) (lf 9371954907919625748556) (lf 6510288969) (lf 6510288969)) (node (lf 70926621122617) (lf 6936804515414115024916) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 57727112224777) (lf 918841538581725238) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115941660810297348) (lf 7600959370658021179432) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 1004406082002976804) (lf 1990887) (lf 1990887)) (node (lf 70927023808625) (lf 1153012772662280230) (lf 70927023808625) (lf 70927023808625)))))))
set_option maxRecDepth 524288 in
private def p34621 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5a40b3802690b7253442d517592a624f28b9c7bd06c120fe41f8008a2df039414550e792720a4a438c1a921cd122e24585c0909b213443841c1835218940e0516984d63ac28a0c62b108706a40e047958c920774348806100c61e7c3ca85729083017c2b9441187e610422fac6430d25070e42d81a7929a227a002c1a9034e001419881c30bea18ac0e0800f10823afc8a6825504b23a5c74483371d5121060e181a90c56070401f8e690bea0b348b745f583860d5e0d491688387069c0028331035221040e18e9d0bea3a5c1ab8ebf058e45ca1abc1a92281070e42081a7000a0cc40d483570c5e070c007803f229a39a474b82b30fb63aa21abc8411d7e210c74b83571d520b348b88e68908721040d482bb1cd200fc4215171807e45aa1abc841034e001419881a9227245c41ab91739cd200fc08c81c30bee0a928b8c8410646086475d81a91d12210c75f8e911b62010c01f8e5b1d6639a42a282430a5e31ec3be87d91d8144e60d491389083069c00281a904aa3a244208e9722e23a748b78331066a3ac417182a1053e1cc408c8ebf059a39a28b8c8411d2e069c00283310352096475482bf058239a475f916d82324532420c1a704aa0014744833707023aa2129c94b110d069e0d481a3034a069c7408e891d2e45b41058e9d22e2094c75482bf058239a475f8119108145c60d18e8122da082c74e81a71d2e069474481a906ae39a401f8119038617dc31782a51d7e0d341608ea8a2db06947449165835218ac12a81bc800b06a40029165047a45a631581bca2cb001474881a90c5606f40e0825904aa00fc7548e8922e639a2445c1a9008618c40e04841846a4532002c88b04aa222c7449169112621040028e9722ca3a4412c8ea9056a45c475f514381f202aa445c0051d2e45ac01f8e690566450a422c845111545ae0d48842a2cb08f40d48843000a3a5c748803f1cb639a412791438576246675488bb8fb63afa44ac1a9001a210a2fac1a9055a0abc7348ebf007e18bc0e144ad87ea017c256864d084d00160d485f51cd200fc00288438c56070a3e2d1431d1100162fa8e69023200fc0ef81a904aa3a248b688bb1d3a082c10c91651d023aec16c91690c76438c44a88970c161ca439887c51086211475f8889123218540e59135000a011473185f1004e1a740b48ebd04b209bc1af48bb84aa3a2411e91691126210445d82591d520b048b58ebe8d4f1a9c35485c0a2d745ac7485169a2d23a428b6c2550bea39a408c81a9229a0a7c75f82d922ca3a74160916ea2cb45b47444939910e252c44e474987ee17022fac7491d1209541abc1a906ae17d42fb862f1d7e0b34754834d054a007411d43578352070c006800f06ae0a94302823a86af047c1a6835702e51d268b282d922ea45dc75f82c71d3a086475d862b22ee3afc30a82cd1d523a440d481c3001e010c1518e5b1d661ca48b3852f1126210449c87d90e921df47605177835218bc39881c3001e0a8a8bac23d1d22096475491739cb60b348b38ebf112621048b8c8bb22d71f541b783cf1d8145960ef8e9122ca45c48b58e9ca2e30afc8b7c2591d5145968b68e9d058e459475f516d83be3a448b5c20b04323a0475d863b03922224421889522d3396c8b3c097048608ba8b2c1df1d2206a431787310386003c00982a31cb6025c121822f112a210c4449165039a3a028b2c1c90c6618fc30886a51d79458e4a68894a2c306a40e1513b835244ea8afc3f3008618c4206515d87e6010c318840ea2b706a431281bca2b3252c44951578ac20bea8aac0170255454e886817290bf241c42f51518b1a15028a7c85d119f24ec467514d8e620a928a5c1a9037545260d480430c6206fa1a9c3530b81451e49d8880a28b1ac4051823aa2870d3475451418c5e1cc4152800f038544fe44b869d227b211448c85f0a2770d2c89cc29f0542003c2fb81c2a26f162c2f15135834a01340e5487392a621ca899c5bd091d44c673a8ea9059239a2897c1af02b6057c152512d809218ec0e5512b97ae199462f51298622346a893c225043e1894347511b82ba028c2e048c59282250c462484ba2362cec5ce8663173521264a289471092212c46c886f087a44962a9814ea2472514890c93311b1447e2e885910a0e178a88ec0c72209446e88d8b450cc22d0a88dc6650cce2efa34cc7250d2f1a642f98696a2331744290858b0ae5445e0f681e11ced20d62e88593106a179288ac5d109d211c4258510582b2060a6e8c5d32209114622884430ae5373e6e78dd10ae5444e35686fa8f8f1f1c3e2861088cb058c013445f88ca157422f511187e614ec3168410a21f06a431881c28d5b1abc35685c0a21b056c0ae8026a217242c339c94f11d919c633985eb0ce14426234848091cf212c47351078ba6107c23884e70961441620f84b4a207174427c85e086b70e040ba435186a2028411d435986b616fc1ac51018c421a3a87fc6b50d86184287ec6b70d8a184287dc165030943e6180838521ef0a6416f50f5826604940a750f385320d9c16950f18b1243be1878788a1db43b48778bbb03262caa877c197033e2a82876cb8f1a7e065458050eba1d62e3c0c88d3ea1d706740c78bba8a8f146c2a385990a6943a60ac818499470c441818ca2a1cf00fc0e150e5834a0cd411850e382320a8a870c1a1036d) (ReplayFast.packedGroup 6 0x24f28f9c41511eb254c47a8556a3e31dac3b78610a36346c45e985d10ffa17942af85e7179e0dfc8c68b35031a2a948f5850b0a022f643db87f323df1f7435286270d9546c63fe8bcf226e2f5c4008bd906fe0e9c1f351a78baa469c1d485710fe946b62e885050b221782463c8c9118d2f3e5e48bcf031e2cd25e7d1f1178a44dc5eb8bc9061246b45e991f3179e46c28f3c95911cb24cc4724bcf82b2175c89b8bd7178a1d7488f8bcb0b0a47bc73185e317a2158428d9105019e04cc5e785cb082a155c47a8953127a1e3433091e6a3df44dc5eb85850bae12e428584f50a022f545e78bcd0cc2172c20a84690f1a24f44a988df0936126405986d323de061a8f9d1ad17a6175c5e485e50ac244140cc80cd154947c689b8bd717921ff4406880f17aa2f4c2e885e70a1646c28f7c3b717b147b63ae830521ed0e761ce837507cd47ae89b8bd70ffa1ffc5ea91e98a16179a8f3c82f17a9479641985e4a3c7206c2f251e18b0a477e330878c87330e648eec37307c5476e0ac83a0a3b315fc26d85dca3af14942e051d58c921a4a8e9d10d02e147463dc87dca39f17442c985e4a39b13dc25a467f8cfe472e3598610a3930344883487b919221ea8e3c5010bc547162df87dca38705648e0c37f02e146fe1658fcca37b0b7c8ddc943116121ae4a1886aa3731d9c8dbc7630c2146d60938026a3671ef41bc87dca36306645524e699cd225428d7c0cd220946b60ce8bc8a3571ba425751a98baa0ea43fa85bf0309469e2ea83a921d146963e087bf0c21468e29287bf0e6d468606784b0a33f14842a0519d880214f28cdc4eb08e2123a8ccc5210a79244648989109d13175474451978baa0edc37587f88123108c2b9408f811e002c048517d8c86187c8be51958de21bd43085193824a14d28c8c7b70fe945a637086e50c2144de8b48b35226e45a459a8bc9107206445e9518f823e05d28b4d169231b05640b8518b86060b7a1d0c5d7074204f40c2511d827644728c3c1630182060a89bc197226d22de46488b6a30b165434387aca307057c0b848398ba2164c41c5181921245ee4a98950a2f317343b0838d0fd145b62e68761072e1fa28b4c37f179244c40ce8bd2a26f2f4c898c5d11d11439614c82d2907320e42f24ebf887e3af6476894f11a90eae1d5813d21f53ace476894f10d13a262c98e889d63190c3f94e918e961d443084879922621e2744c82b0bc93a064888913128d39a64a988c09cc7174489b41b78b1e1ea201bc037036d396e2c6853e910f100429f484f80ee221c4a5884e8ca7194c32885729b671dc43fa49198356194c8bd411d8c0a182408e82a490df244c43749158c3e1a4245dc09901750cce75880071d2e0ccc75480071d2e001473a82b9117514ee0038e97000a39d415c82b11231001e48a8379000e3a74002853b1ce936c605085c0922b001c74e80051cea0b0c1628e691d7e224e0d7916c91031a7439947c582321e560d7829e8e670264119453b857a3aa2118c1af0e620a8a0d3c42108c5018e211802680670fbc29783fe800f3a440028e75000e078474081df05ca06bc0fc8ebb0c9207740308063002e36c46d982a30e6615cc3d1832a800f3a440d780051cea06843e282e522d20cc40d38e89047e1e54440853b03ba3aa41098eb31d7600cc394823110fa252c4498915230e001c04c91791d7908c60028e750342396a019c0051cea08fc0d781a121c608c47348ebd006609b40db8e6310fa02644a58893045d22060028e750bfe193c3248ebd1d7618641184795866201748988e630e62439475f41a79d221f148b482e5035e001473a8db11b66098412e834d1d7a3ac4754824b034e1bf438087051d763b0430f82130f2908c60d780051cea068411f869d0462225c49d8881036e00cc8718e68a2630b940d78017054543960028e750c36068411f8099045e225c49d88811cb5001e34e8635000d14ee0028e75047e14ec43e894b112644c404c8e6304da09a475e8eb10d3a43928b4c7c505ca06bc0028e7505420a7c39881191d7e0b3c73441a78a760ef443f81a7051944c60028e750496068411991870d3a0cd48b48ebc8f8b3a440028e7503421f144a5887d0a763aa48c28eb31cb7396c0db4eb3800a39d430d88ba8a77001473a836504960b2c75f81af0e6246040028e75034236c46d98627230606dc898861d0c32438c7598ebb05d20fcc020853b08a2103a8c1c0051cea396e0178e5a8f8b3a0474891830f89462604a80e5014d460e4498887000a39d40d082d92306071c2f7863f0006013475e8e63230a08cc1338e88a30b001473a824d1cb51f167408e91035e001473a9185053e0a8c3988ebf0f8a001473a833103424624744834d05963aa28c4c893110e08c411785ef0006072a8c2c8931d2206bc0028e75023239a48c2918905421cc41678ebea313001473a91890f8b092c11f87c4a3130cc40028e75034208c48c45185800a39d408c8893110e3a0474881a10bde072c00191850662461c8c4ce89069a44c28c3c1a1047e08ba8c2c1191cd206bc15087311d7e00141678e74a307001473a81a105b20b9474081e103914606173811b054545fe2c68572a2fb1c64349517b80c60772888c041222145e61368e628f4f1e9c2af87ae800f08cc00385f085e70bcc89d51779142248649d892082d3)) (q (ReplayFast.packedGroup 6 0x24244a98951102e314c92981878bae48bc61c80cd075a061a8e5c4fd019a04220c5c5d703151ebe3fe89e513ce165434385090f5a1ebc2b687670ec6116c31691caa1d3175c8745253984e04f41d5910521d230e406783830f6a312436987eaa01340246265229825e04cc5a681bd184d489e2108572908f13249138846a44711a423f51ff807245540465193a44a10ea839c19116992f4e08f812517a540260c8819b169a2afc1938ea18bae056409e80cd030539962ca88290d0e1e925e5c5830e721d4c625851b0b86464a34cc0cd0a8305941d6853d8bae061a0ddc32f03750a7e8fa8788837b175480441bb989a06f42ad855f0ac20a7c2cb88b1188a01d46288667063a06ec929853d18a62004751808f03222d340ac911d24be023229ec7b70fe61ba462484c30e321c6c85341bb9162311403a8c51063a27944f3819103362d3455f8159223a05c492f9187011a1f5c01381bb1ce23a8409382cf1cc90a7e6288c4d053e163492e8c4a853f16346258c4d0ffa170c28d88b118a20c742c181250e8a14d4476894f127e1e243c7875b0cc6314c40c8c4e837b313434c81bd1162314418e89e513ce2f2c62585210a82313c41e86630baa06440cd8b4d157e056488e922902e2497c09e813706f21f5c613829f004e30e429e8299018241d4423844d20e5150629087fd063a160c2e489e513ce2064629875b0322066c5a68abf0bae056488e850902e2497c1bc87d718721504911811f024e254401389530182461c4338109025a019c0a74bcb989a1a640de87fd1162314418e85830a36170c5e58c4f0cc604943a291fe979731342e1851b0ffa22c418e85831032314c3ad81250e8a2f2a92bc5ff0d21402609e83b521d106f64588c51063a279492e8c4b17ae06f492b8c4f0cc6202c8558fdb0d22192480481e120a9495e4f2925d18962f5c0de88b1063a160c2e4819103362d3455f815924ae05c492d83791fb630e4931895312a24964911c7b5245e1fa4613813d2445498e18e893d0f1a07e482a4bd78a421d545eb4eb18ede3ac2930c7550e9e45a292ec8b1063a160c28d85c303222d3409287450a6a23b44a7893f24ae1e2c3c4866324b6313a92bc75b0eba314c6138e398f6e36ca34ccc4d24ae312c4588c4500ea3144333831d1c7206440cd8b4d157e175c0ac911d24be023474f8699022138e64588c51063a38e462280750322066c5a68abf02b2447492f808d24ba3a8a92fc12902d949769298c5124b7200492cd23718a5495e4588c4500ea3144333831d0b06146c2e181250e8a14d4476894f127e21a43c58555029d495635991f0a4a731444588c450cce313c34b880b215538e62ea92091c7149462e9841f0ae5493e16382cf1f9d493620a84690da610f49128498a30f175c8c3444b889615ca925c65708b549062e89240a49317443698c4909da178a923c6250d25491675e843891b324cc2a888d90879490e8fe878a818f03040638026a48313e42f148c5918a0f6a91fc7bb0f72184246bc94311ad48f63088e910ec61e9291dc6b9239548e63668272a46f1edc1db9136a46b174441785e4a4671e3449e923192a617344a887e8a45f1ed42e683930ec21fa25e9cbd3189547a62e891e8a45b175437487f30ada03448e651a18bae107c27891a0861b0c34915c75d0f1948a62eb83b70309489e0678c489b67175c1da8db2a44b480446945338a3614ca911c5d7070603340c452218a7a467420186caa43f17442f2521d8cc6199c62e521b87f6436290cc4150879485e38b92159282250c49752138972173c8d684f309fe46446228c49188e234c05a841508d2254c9015191a35a13cc6229191189148462c78bd2a41f1d943d4484789aa136c2648c47188a441c62440098012241c423520d8c3e1842905c509021d48264008c52a357107c8d55207a24221b287dc78d0da643ec4a248f1922623c2902c8b1011e01bc74a520391be126a900c95311bd47e641791aca26f175489b4bd38a422f4a8cec5212339221e2908886a323199c2c28073082a131c21e513790321bac3fb50fb8e2a24c6499893097b31d9c33a87a497af100c29e4bd58baa205c3b287f497a71d4c2a04bd18bae43ea5e6c8ad12112f2e29a8bc9a3fa1e2259ac4710b810bde330843885eb0bd42b882f6954b1dc42ea881d23210eae2eb83aa9397174441d91e8916347e459a819117a62f642c58bd111620634552911f179617440c78bc9226e2f5c4e5837f1066179c285850117aa1a5c5e6866107f6436420591eb808205d25ecd1f9166a06445e985d1031e4802458d1f9166a06445e985d1031a2a940c78bc911621ff48f585e517b2157c1d19190a40347945e451ff8f1e14d48fec673127d47ee41883eaa3f3175c45891f7827a05641d88184a3830c4c8d8c7450f1145462909150a34f0b7c1a288af1173253c45c4bcf8a360fec29848ad92a622b25e3c29920e12f1637891f091632f3c1bf88b10baa20743db87dd234e189c59a8bc517a6179c8f2855f0fe61c6c352818d0d9614045524bc5978a2f3c458881d0f6e469c59a813506fe1f7439c91b1226e2f5c3ae85812382057c5e38391060a47b43c49175a2ea22b2458d1b1178a44dc5eb8bd923ee2cd409a83972382057c5e387b522da255c4a188b123d947068e08bcea3ef470c5e751f5a2f6) (q (ReplayFast.packedGroup 6 0x4822901cc4d023e06448ec8b4ca3cb049462551e388d2126a8efc15f06f205ba885c5c9221614d2003cc4d13ca279c8e58191169a056474b80071896484474ed25f024e009c060810c800f06445a681590b06061c29485c3024a001c03f816d025604dc0668182800f061c74e800717a60c8c15c8c270a6a3acc49251d982b205b28e6cebd0875472e0338110a38f02cc24d51af8f6e1fda8d5c80b23bd468e00485f0a33b1ed43f4519181a212d28b3c41d0be144ce40d9132a29b1b340e68278a28b445c3c251378e7243c2887c043221d44ce3b8912d8f6e1fd288bc551087143d637490f38f6e1fca4b0d2610fe5254e2348498929f0104206494d891217024a5c6d30931250e346845e9283188c204493b9106217c0584543811a00e401e8542926f00e401e853e926704fc495c0590ae504e609c80269253148491048498b0e2122493c30121e524962be90f4859b0b34927491b89de46aa48bc5d323990e7640e839c806f187401b473383461cca489c1eb222d23260f9912c8bbb06948b341c78346071a0e5c1a3039507260d181c884670694119422f834a08ba1fec3ef07f90ffe1f783fe8a6f146c29b449b8b96126a29ac51b0a6914c628d85308b9317242ee47e98b9a1fa20bec5cf02f91fae2e687ea8fcf17343f347ef8b9a1fba250c5cb0941127e2e5849e8933172c24c449d8b961272455c8c9115516b648985ac91a3244c46848539276214a47fc94d11fd23364a688cc917b253445e487f929a21fa351c9330d45237649988dc912324cc44848f7928623da483c94312811cb64a7872c91f7253c47d4113929e044a46dc94f11b5229e4a788a691fb254c47e48bf917e2582482c8bf1255240e45f8924883b241c20e48e9920e23a2431c90710c521564838854907f252c41f4901929624a2430c94b10c11cb649b872c8d47249c35145f1923617c247fc9170be116b648285ac91fb24042d648fb920616b22abc8fb0aad23e647f855691ef23e42ab48d191fa155a432c8f70aad1076468841c82272194089511d8b924762882c58d23391fb62e687eca1e31d748784eb18baa3ac2881c5d1238d438e3db91369cb7148472d50a78baa478a804c5d123c922060d288809d2f175c88e4e758bae44125eac1af229910261f98408881f0fcc20747378a4a1cda1a8c1ad06a106fe0d481be83bb06ac0ee45e78ba2179a2f1c5d10bc5151629085448a7f148429f45438a42150a23bc3f708ed102e1f9840a881b0fcc20644b18ba612c22f4c5d10bd1109e1fa8426847706b411d44b38ba612ca257c5d3095d12d62e984b4896f174c25b47fb8baa1fea3f9c5d50fe51fde2ea87f697a7001473a4007800e3a5a152c1af05490a9e0d782a6854706bc15142a1835e0a825e5c1af21c506262eb81888307175c0c141858bae06123fac5d50fe91fe62ea87f8954b164492048ed8f6e2f521d1c3a31549237e3b591a28bcb06b48a241bb8b22440a0c3c8b1030e17440dd87fd11da31445e591ad188a47a455f85e50bce158425c919109e613fc90988d31892311c5a689530b961054234910511be02cc24d4bcb91da31442c481bb0ffa22c462786630ffe314c3db8bd3157e01bc1448bcb0ffa36d62e885910bc92f4e2e8911f0bca179c622855f0b1612e427a850100ea1fcc6258c49188e1b341fd85cb082a11a424c9225087d23b60dd87af8ffa473a0ddc5d1116244c462881bb0bc22afc03791f9188a023c4178db50bce12e48c884f309fe234c6248c47240a254c20a846901de480a2f0c5d10a1620bc2f341bba26231442e888b1189e198c0dd87af157e01bc14492051d2a41ac2c884590bc11ebe62888b1189e198c2e889e70bca447c2f3858b188a1a5c2808c4b00ea3b1462383fb11da43620ddd13118a222c46278663063a06ec55f806f05121ebc5e5c08f0d2e3a4a3d7c5890ba216444348941128624bc2f184b90e2a49243d748698f1a1d6c3d7c81b18a506ee8988c511162313c331911f0d2e06ec2ae858b0bbe447c62287af189622c4622807513ce3aec4348c4707f6435c476c03d081521a60868053011a00e401e913302d91ebe26884c5188e0c2e62480d1222906ee4588c4f0ba206ec8f18c52837717342e885e30972471c88f84f5188e3114624858700ea19949264187916231340dd90090322066c5a68abf030e429c8fb8c27061622c43d78c4500ea175c61388690ac246ba434c1330ffa160c4f289e717a6053c434894f11da2f2c33fc7a90f4e2f643b1867ea14f061c6268191169a066c55f88b1062a175c88e8159116220a48e59185188a01d485351cb8bae15c48d750a9823e05b20c3cc4d03222d346278187100a314c3cfc7b7076e2f520c3c8b1062a313c626819b157e06445a685d7223a056445891f7184e061c62280750cca1e7c853cea3011a254601c816c8f3f31340cd8abf03222d3462788470bae494c2b0879f220a3a7c08290a6830f31340c88b4d03362afc8fb8c27189e211c0ac85830b9216548e590a909fa311c2e285dd1212242c4a9894f12a223b40c38c530eca2f2c3d451cb8b2a31340c88b4d23ee309c8e59252a3ef175c8fb5253989a06445a6815903362afc2c18133102e314c5e9814f10ce254c4a88186a39731340cd8abf03222d34627884702b2175c2c185c900ce472c62385c50bba) (ReplayFast.packedGroup 6 0x4536059914ca59f140c08552cd801a0222965c39f07c94b262bc9258a58f027401352c580ea22c2961c8ad10cd137626b84dd18a94b065e58172a57f0c7c1f252bd88561e2a95dc6e9095d4ae61fd90b8a56f15c40c552b583b2009a959d1a50fe54ac63ff8c82a55f1d6c3c452ad8cc622c2342c67d0d0a1842955c1cf043d4aa640e87b706fe1f72953c627254b1a9430852a3a29e0ff2950c68d0f594a7e2be858318ed4a763fe921ea5371a243d346ef8de61bbc30852998c52103294bc0b5108d4a562989203090d44262e39109240614c2949c53123fa1e12948c8d1128d4a3e3b088f712ad18b63168408a51b21ec4a452878d7a1ae420652818ada118a93ec41f095d495633183170f1d492635c9254a3cb056c0b651cd8b7e05b2629c41512a531462e18577099e0fec92740cb8196009a627c629081d19fe414867e81ab034c06a8026989b205c3db8c4b8eca1fca624c49f01d61c52341c6830c21311e3188410988b107c2894c27872247b25a6c6f50de23a4255fc6a50d9521a61fc8739233105161da8184800f001c55f8869028a4a1c89891f9105e3144622921f0bce01c42c584b909fe312c62385c70e8a4732434c5830b1231348988c50828b313c93e8007157e4a1c8988c51028a162c90f87fd063206345a6815923ca047c940858b243e001c55f818d169a05648f2811f1cc644c4628831910d2311c8538c530eb61ff493e84ed24923124234928d184e02cc24e88e111c6239446d890710d625643c4814f0fce1ce4079859f23320fe42405281988a01c4940528d825a154c0c2849907064a2e47289590fd947968cf87d702dd21a690f87fd2262314493e8007157e2a942748c45189201c4330841510d2448c21e4145a50e44c46288c4f24fa001c55f8c4b23ca31140388661031a2d340928ebf188e05143fe87ff243e179c629855f0ac213a43db87f31cea312436680b3082a4a320a2cc4f24fa312c94391e5188a001c55f807122623144330818d169a05640928ebf188e146c9318c530b9a1d6c0a285611cea02cc945853b09d2312420a86d3251b10f4912849ea517014c4a8c951011105160038abf00e244c462885e3243e13a46248415087a234c89088f5128a051443452639036429c3db92629d7f0fec2e38ebf0a6547968988c5124fa2a942c88c47214e178c90f85c718a613b43fe9249189211a40928c270166127447086730e8a14d2613c007157e06345a681590eb6479473a853d027a0e0c61387ed061e255c4ac886b11ca053c074849ca5132f2429a5287800e2afc0cd8c4ca50b04cc181814ea4fb12e40038abf09c2137c626927d18894a0e24c91e70fcd4a06330884910d1473627f84f3188e31241fd8415239a14c293fc6730a6949f62c885e2a4f71dc41da87faa4f3019c23052778012228a93ac68d0d061032937c15f06f21ef4937527380a60222934c75b24d1024602d8090a4e348fc2e0526f8fba170431386a90d9549b62c18125221549ae9338460a4d31b4c3f352678ada1eb2932c5a90fcd498e2af9261876e1fd292ec557224210f292dc58b0bd145b68b691f521e148ae01c8088a45310fc75ecebd0a6120fe41f887c8d5b154c21d44ab8d5a12ac23b5105861e48aa839c41f096130e65ec89e7a47e1f724f2c473091d211e20a849a861719ac47f891e830f00f42054007800e12e40c3830b188e447c2f38c45105e13446274139827e04e2185c187000e12e42f3882f220615745528c45189e131418546bb8faa44120c3c0070972061c62686bb188e133c25e8c451892021461c810e8d77061c4238c4d000e12e44f289e720e631142618c49022201e403f86baa0e7061c00384b9010a0442423cc4d000e313c4239072a36b1f4c2e046bba3364434086816d0d7603148da840e9873033c8394007800e30e428085070a1613d46238c45189e31242c3841508d2496c628866124524914625858b214e487c62987fd0eb61b4c24c88e3120e235c3c6814d0879496e8988c38a4b30fec299847f240723744774c39800e31342c18191169a0564901925900ce04148f28e750a7a04f41c18c2724b63144187814f10ce05c4456837923da30e292dcc4d03222d340039259020a39d409e8c2702b214f41c181370ac247940c38085188a01fc03392030b0605b40b8812b06f20c0c3a98c39029e466414c886710da0fe4456912105be154421d510b8b861d148855259989a06445a680cd020d03060948127004e03040835253a38e39d2927c5330ce6242c2e452458b8e0fec92285328b5b16b44ad524d8b16429a920c4990e22239c49a5229823e0494625858b233e487c3eb8174a44304dc013521380ce10ea8f2c12d025e39d45a64007800e479474e831918a1481647b89570fdd4796626800703222d3418191f7184d001e0038e63189615f474e8c51240a479488f85e7188a1ff4417881b189e314c330875b10921e328f2c0071cc64792904d1fd0a6148160038e63189615f474e8c510a36051c0a1911f0bc6179c622855d0ffa20bc40d8c4f18a619842e6875b0f1a24f449f917b11ea19cc21684150a6631242cf85c70fce311c36691cb88e212ba74ec5930bc5001e4f289e7189a001c62891cb240606445a681591d2e48146258e9d23b148162c185c30e8a14d44798673109a242c0a785c92452)))) (q (q (ReplayFast.packedGroup 6 0x146c2e68597175e33ec5338a6502a60a643da82df115e22d48dd8cbd1172044c437887911a2255c3a3873f06924a140be841708321fbc34e809900db01b48d145978b9a12e420a88f90aae213445b88e5250a0b7c038829915e2342c28086d312a633c2215c41505be22dc47c406b823e179c2cb84b90f8a077c215806b196e33046628ca70da61ffc33087ed0a8f47d43c6406b8266151c0358d5b19ca1ffc9a291ec80d7173409988e714e22ecc67f8a6f1b0e054c14c91ed0f6a105445788b511a222e443788790a3e389c1a4814f02fa0634149809900d601b493b48e78ffe19843c6893d115a45ec8f687ed0da633d22a3cd031b3e357c98f8bb71b1647b42e78415116a239c46885a31c6a389c38284988857047c2f38597191a04cc2158cad267204cc65e842d0ce624fc3c5866123da3432216c51b0a8e14dc216814f10ce213447a8949257910b6216843525ed32f628d88af116a19cc43785470a6e053c21688d0995b33b43a291ed115e229c33990e5267a31843648d52885704cc2f384b9023e10ac3ff8cad197a1b4c3f68957120e4ce43c44cbd99c62e543a29328995b1ffc2e6851b0cc21e34424893d127e45ec47a86730fd210b42cf853288571734099851b197a10ac49e88ad11ea10548f68cf888571734099851b195a33e43a291ed0f1622bc45a867311a210ac29b4cad995a1d143c54cbd826633a45cd874523da22bc0c6867316164cf42808d4e995b173428d841510ca23e447b8673109a255c0a784350a6e14cc3be859f0fd1323628d8cad0b9a32346548b6b19721d1420a812f10ca23e44688673109a251c29b814f086a1e2a646c7ff236224f48bd87e90fda1ed43698c8c995b146c6678cad197a2dbc3a284150cc2172c09792f791ea24f43c54597897215443ae92f50eb6333c6568661248a32d42809100866f0b741d283a707be0e0c1bf92fb023e0c9418f82ff066e4cfc2cb92f70eba4bd43ad8cbd262a132493652f7a6624bdc998859726864d1e099819123da2edc9a2d1bb12ae48ba9a1d3312686340a998c5810e8a4cc29a1c5970b024d0c4ab87e90f621f740c8873926622de29a1c581120e1e243a2934183222de299fc4471e7633ec6858d011a1e1b4c26488050afa170c3b091818fda46042e44f3b82660a6439787610f6a0b7c8dd89571e761fa219bc2ff066e33246d18d071b4e363c14c87b50ec204cc24bc6d305be4b6c3f74337823e0bfc97693370e72162424b859f066e1e24944893d19fa22b49874337866e39bc3da87ff1a09125e2c492ed267e0cdc73785cd0ffe365c5dc8d051b1a146c099815323da22d48dd887911a2255c0be84970fdd39be2c48bbd1b36342409a91ed115e229c33990e5267a320c3648e6ea67f4bb43c4893d115a45ec3f48bbd1a12332c09a91eca67b171c29a533b8c8e19142b953398e724cde3ee93358b7e05c216ec37f05ba4c82995d32b09614cce2e18534a1cb0dac87253318b2e4c4a997c4d11d7d4cb62be85890b063662995c26f095d4c5e98b8bb8a3fb171c79ed1fd0a6939be79e8d7f1af633bc7378ba2a6531ed48b652dda5ba2c92993cb17031a2e9a737c7b51cdd121646d8484a407171c24292030a694c366558cc3261a32ca988cb6d2603063457052fd8b3e4a22885d2fd16cd44063ad930116dd3cf66648c91066e4c4279dc5970e5e20140c88bbe8e5f06445e145979002202c253c1911781111e0c88b6c867306445ad433799961ffc66342dd87be0dfc1928039007e05c42de85bf0fba189c3ab85ff05ba09741328263044612cc25b844722010b761bf83df02e216fc3ee83250c4e1d5c39786050bfe1ce42de85b9001e0c7c1d2800b028200fc02080390ba60e9c97d87c5023e096c365848f233612e427484e70b2e1a3c2b98223094e071479d838305fe442c974931b25da0cdc98e829905ba22bc45382d3048a0ce45ab8c8318fe39be3ff916c866f0cdc79b8fc5264e39ca19bc33706d63b8c7d98e6f01ea2b2279dd2e922164c6c79e836b1e76320c63f87ff1f613cf679e90291d0e4c9e074932585322b7279dc2b106d63cec77b80e31591442e974819122154c8e4009312a217442c400880b1781442e2c0819b22162a6a990c12b02b605c296fc245049640928dfd2df264246fc8425321856a0ae47f452df9fe64b7c867531f998a0a646815231a462172298ecb69031a2b7298dcb7b031a2bb298cc8b711e54c5e0c68b28a62b06445b553138b864a22988d2ed0f1224f4456917b261e4a242cf85c70fd235fa987ccbf25d704cc8f652e9a5d64ba2986c5c724b14c2e08c812aa61315ec983c7450b8e4a22982c7bd06b94c0e1fd8532a6031d740c68ae2a5ff063459352fd831a2b6a97dc37323054be66cc819117694bde0c88b66a5eb1d6c3ae8cc4a5e706445b752f18f124bbe74085c8a5db1d6c3ae8ccaa5d7066c0c68bbaa5d32a840c88b2a9797057c8d987bd06ba1cc45e552e7978606446d352e589ee0442971cbc3031a2cca117c099045d4b8627985e6a5bf0ac484652dd831a2ed21f0c3e1243d4b6e45b895c91e322ac4a448a991e222a296cc4ff0bcd4b5e1c991eca37b16fc0b75163a45e1d841c991bd12ad396e8b1889e880b10140948e5aa5ab1bac3fc5231a46224228dbce6517b246da969c30f16914b462ca868708b5) (ReplayFast.packedGroup 6 0x1e327d2c1f31f2d3c0e781907b211a1e048454f039e0642243bf90749e071e0c3be90789dc73e94771823f1e053e9612382431f653bde77b9019049a3e92533ca6721c14ca62c5921ea64f116c10e845ca33b1d6c8ce53238b8a172298fc5c509aa172298cc1ab0352088a98ac03f008614fa242c48512154c4e2c590088b5316a424c5311920e4782987c95911ca361a647c0db191d4c360e88654a6031e248fa87e6910f163444352fd8d5211da97cc12902e94bde483878c818f44fc06352f380f2032408349618f6e49244b04557893623942ab52e78c3e088a232c1cf04e1031e063813ba27e062429e813b08c94b8e8f887f8a5bb030c0648026a57b05740ad929580fe01e4013529189fa044293fd1a5178b1fd45e287f6a4ef033c086525d810a043a92cc66d2487240c4425221899248c2902c7b5246147ce8de87dca3532484336516d810a13f422f4a65810a29928b1c13522ab48bc96d92d6a27f058409b8184a2171d8416f50299f8a08fc814510186d63f14814823f208543961c88135184e054c45a887902f9408e1bf8fa382b205ba454c5351152439279dc66d00ee3bfe42a89229deb12a42894ee188d2127276fcb290ffe2cb20b3c167054539be09d92209b0f1344234894b882a252a6b2c0cd0a79354e27a85e69a07209c68145998b323312685c3a5019a0622681d21f0abe15848d44cf9a5221e3267ac5cb23e533c62c885070bd133b62e5841524b9338e21c91210aad33162bd92430a69330e28085e6984f04d46134cbd882a33d265bc7dd0c4e1d5c656c6050d95329e0ad8c8f88ee1702646c15b0f292d9641985e695b30dfc1f3406b80d62b5e1bf817495ab171c1fd9294907f012c41f4a718e8a10b2169c53511520b4a537cf0f048e408a533d14710b92996345850908bd25262b0921e91cf239c5328949203a094477a4a65847e09341258efa929309141238f0691cf239c7db8ee104923e8a473c8e71dbe093c7d448e784860904773472f847e093477f472d822a050227dc00b22a9111e01f81138c5e4582035c37f00d64634089883307cd10ae5cd87ff173d0b765de818d16590b56006801d0255044e035837f25f60c9418f82ff07ce1ff440e883102260b5422382dd066f06445bf42dd8e5e0e4c79d42d59992341c6d382990266458a089c37f00d60f9c418881d0ffa4bec192831f05fe044c18f92fb023e0bfc21582d525e616043ad833685ab16043ae931305ba0b52215c58105fe1d1497a82d505ba0cde0c888e685bb4d041c9934685ab06445db4113823e0b7408987451b35044e19b811f02264bb42c487b505aa255c8dd83930e8a4c3a19bc745197d0b7608992ed0b121e2449e917b05ba1ed416a42dd999639bc1c88bbc85ab1fa4917839511cd044e9768589192233f45bd8d090e8a4bf48b6406b86fe4bec18f82ff07be0e9c1d2806b02260b742c493370e720e0c19b842b05aa13ec9a08cfc89f704cc08f84fb0b9a4c8c2168ce7263614244a4442d8a3610b447588f30ce623d4426893f029e10bc3c544fb9a1206445c042d58266047c19b8a6514ce1cb416a91ed115e32f43398d65267a252427d8d7e8e5b04cc08f91ed115e32f43398b99267a252427d8ba285ab146c099811f02a61ed42e691ed053222bc45a88ad23761cb445388b910f2234449e895721ca0b541a4817d07e21e2c3f788810342186431c913e94cf4c3c45788a721ca1afc63b4a65826606445328bb710024d1a532d1ed0b8649fc457442b823e0cdc532842b11cf2da45b388e716dd29966488c8f192e239e3a2932288570e0c0c88153197e1d1465f812f023e05c40ad86bd025632bc01c933d11d64c744398107016605f219bc75d25da1d6c97942dd822601ac1d283a707be0e0c1bf831f25f61f1408f82ff2012179c28291e925b24b842ba84b9266e1ce439186bf2642002c0068039007e037411181c505ba1d7488042dd85ba442c47385c7066e2b642158ad491cf2d940c68ad6866f0cdc07180f301f2397a19bc33701fe03bc72643379e063b841588f0685bb04cc17088b510de053c16e80f301d203fc76342dd915e229c09982dd21ca2bac65e8ae685bb2b1c65e8ac0822701ac1d283a707be0dfc18f832505fe044c19b82dd201215d499b91e925ba179c25c92d90a0a0e0c08f87390e464c8401c803f044607144738cbb196611a498648e782664c9c170931926790b76089833705ba2994473821d25d21c8c08848e785fe239c99681330706047c35e86b90d7e299c09591610046009411181c503a20b8491f88af0fba19cc39c92f9197a4cf46a84a67807e088c134826b020e143c3934a659292142497449498d161af435c859708be239e01c93208b2f01042084337a5c21bb419b8727043a4ba4068810e866f13dc974411382260b743b092e685bb111c6644113a3d24b8c3b0931080d70e941d383df07060dfc18f92fb023e0c9417f83bb05ba0cdc80485e70aea164403581130972165c3b08da11b2a35ac9718501092e36122cbc4b9197632ac5b68cc3092e32cc2809300892f171c215c46924b1044e0898cbb195632546688ccd16da330c2e584150f6a1b4c097851b2409044e09981131786343c6d08d951ad6173c14c851b0855044e2cb81131b12340424b8d9c8b2f33ac6b38d59092f0a643da84968227)) (q (ReplayFast.packedGroup 6 0x45849f986010c0e1bec4e089c9136e1b4c7ad53fd87e60dfc0ba8013004a04ac9a9918d26c247ec1f1838327e64ff2a02c107280702142865401896e14329fec6070c16183c30085f913823d449fe53ff8b0615f453653fd936a27044e289c9137a26ac2e284d50b124f5a9fdc58f23314fe62c59198a7ef0fdc1fa84f501a212c29fac3f307ea18042fc85910a0e116c22e80850d214fce1bf8bcb10663a4c0b8815102ea047c9b0881d0ffa4fac097819114fa2a0450f85890eb60e543da87e912ae256c435887902fa02cc08380670632053a9f8c5d327c94f5e3ad9204a66b13f42474bcb86fe4cd45e55343a6521d5a5e5cbcb26860dfc00d9361004a008400986c91c56330c2fc91610322239c4f74bcb86fe2f2c9a1817102a21f7439c8ad7023e4fac0098607004a17e436593e907ce0bfc1c1812b265214e4097819114fa29e49ed858927ae1e3c49e894710e621bc9f7c17d029e02cc9f6c067020d4d0e1bf93eb0026182c01285f91d264ca43ab812b23e53a4e0c8818d13212f2e1bf819102ea004c30580250bf204ac9948bca9d074d0c53c49139cda3a4c4898f9f03ee3a0a3c9c52307ea1e743c98572a7d7004c1bf83f326a600940958174a7d30df41f54bcb97960fcc9a983eb22030cac814c39f07cd3ea650f8a7d13aa0c5c00980250042006c4f78e2b06d606cc7d48fcf1f8a0cec195839f1fb92f2e01283eb063e281415191011796287c814836b0d7e27ba814ca1f0532410c35f8013004a008400d916113de38ac8144bcb87362f2a880c3f30a7e156c00980250042006c9f28a1f05320d6c8b089ef1c5644029f3c32507d54f961fb852327c7057c3de85c0a7c31edc2ea93df87ee148c0ac85c0a7bb4f74407880915114f76523880114954b461fb83f525753a4e7368e931f7a07947fe507787e60fd49684f519ea22014408861127b641dc56b8611100a0fcc009802527b22a249a9812aa0ef41dc5255081832a260283bc7b70baa0fdc29185c1032205644d74f518c223d4451d8807150228ec7f2c7b70baa0fdc29185c102b23f5e0c789bc9f930d2c1524f5b9eb63f247eb82b1212d3f2615582a91fc93d6e7e49077057a42027a8c61127b629f4009802500364f7419283210546210c4ea81dd140a1ff41f98013004a4d4c536812b024a3d4414c8a1f06eb0dd41cd83e69ea33dac7a881e11eb54f763fe837f07d54f6e406880b0ffe2a0451d93d9874e4ce29ebc77707e60fd432b86632686118404289d4a7ab28b41fd8a328b57207c62543438aee17221a0c3430b560d02341c67b0d054f4e0c68ac8a7a3066c54653cf89a6345a371c6e70dc618429e6c191135d4f1600993c488ab115424753cb8ffe2ee29e4c19b15454f1e579839115c54f1632a8610a6d309ac1124361835e06b41b048c9809a4da20d1c1a311914f0e0c78b409c5706b411d8607004d37fe0c78b569b9b098c083425184a237146e6824b1b7909461288df5049e37fa128c24d04a238aa9e0c62504364efe01d81bea74b08549d253bd90aa220a9ddc5fd0d954dce1219372a773015c9dbc64f03b94ed63908914a7670e7c1f153b18c9207729d7c05700a609d295ac23725694e169c287dca75b2e241fd8b82a7532a8c1c38af2a73f17542eb939f27524e549d5d39317214ea69cf85d50bae2d8465293a7872a322a9d2c64900ae07729d1c459020d382e6ff8e2b03c2382a9d0c4290a194e7e2eb939f16bf0e3c1c6838916bd4e7e2ea85d7273e325c1c38b6ea73f17542eb838507162e029cec5b30b6217542eb83b9046a0d829cdc85f014d4e661ca8bfaa72f0e245a35395872e0e4c5b8538780924e1a9c9c39119c14e4634e8232a71f1c0431a866ca71b01349c3538b897a48c25f5c38f17d54e2632185d30baa1a9438c86faa6cf000c9b353878c7e072a9b7c09926dd4e1635f883ca707013431d81caa7032fd45f884bd17dd4dfe481888ea6fb06440c68ab29cb7396c145537b857e0b0c7f353798b2a02329bbc03107fa453c05453758056438292cc63524b14dce04b936ea4b3186492c9371805e43829b7c69d051e396e72d8232a6d701349b5536d851e070c055536b8c764da614793679272072a9b2c09704654d8e1d28d64a6c30de48c1535f8eb61ffc3f3535b8ae21fcc13587f49ae34d6c6a784c31ae14d7626a935c9a9b12fc2628d4ca6bb132426d8d48a6b712f42678d56a6b312bc25b9357820a145a9aac05526914d4e2c7875323314d4622a8623007a103a56ac57915a94d3e30f86270f49045e2bf84c30b91026e08b809b004d4a2e3698d870ec24a2a9a6c57f09b648c29a5c03d0c461154206521d8d5618ac12a86ca9807198c3308c02894f129c6d24e778eb64c020fdc1fb1faa3e7c0f78e7683f748740f181fb1d05487674f81e5200d3e96498890e9cf710a43474e6d9cda07e40f682051cd539b673681ff03ce39ea736cfa51cd93c3e7e082511e213c367df82511e1d3bb67768fe31e4e093482e4eeda43a3c341258eeca43b09441278fbca25722c490e912b19094d2601c808ca68f079c0f68fb6a68b1c6448a534394fa19845274b4383222d0a9a0c019003647c299fcf1b0f063cb299cc81d15b14cc627485e8a6374c6c0cd819115214bbe035832aa117090c78950898eaa18a48cc507591e622ac16b5019a5de) (q (ReplayFast.packedGroup 6 0x73c972925d19ee339c20a941b127a441432b916b044510be06f830f0b1204d43ae82d90b9e1ddc41283eb0656077ca3b8c27053222d445688b7210a38d4823886f127a0dac47c8295029e441487888a10c2a18e421791a8a8ef287c50e9476a8ff342414c88310d7e42141b58c8292c306444b040cb89720442062c0c5019525860918ad726c22582a35c95700ce21ac0a751519116117a4b0d1510eee20941d1943b25522814501896125dd45468a8931b22a251aca3f54818c5e210aa3fc58910620dfc16e875b0f6a0634a0689570632241ca3787890252049c39c87dd0d7e1ae43dc9161054a46fa8a8d151192251f61cf93ef90622b628a8c12f0b12047c0a9837f28760bfca3e915119960e7c9f7547d87064fbe41883e6a2a31ed4a06895712b621ac43c93ee88db4544236547ba07a40941258fb0a8f345442068544a8ef20c44b092a8a26f0e4409a91ed115a44dc16e54758dda0344259547386324c1aa38c23504e551be9838b20a8db027413c546b90620dfc1c183e6a8d30dec0ba54678eb64c1aa32d2ef28770dfc8fd53d7824a1d1499e53178f12052499e52b5872a4672877c279256a09da1e9c1911691048e09191c3147e34f452185c50b020f4c68c84cf0b92242445690ef194204cc0cd8aff1d2e4f5c08f8c511a6e04a48e980c706f24c5a9ebd1d902454c5e1c191ed19b90f4e09191c31a7a290c51f81590bae1ddc98b8ca10eba0c3c8ec819b15fe3a5c19493071a6e1014a2e91d317ae4ff41bc800710e233743e282991e2641ec7e183d3048e409a98bc123238634f4877c13d0b8a066c1d590e91cea2bfc66e80cf21de12f469750ef8b020e0c1da93d71a8941ce0999154988b1184622845e9253076c32a4123824634f40c88b8c8b2f18a42cb44a78eba43ba236d15f0a89048e1bf812308da26fc4e08bb903362a7c25383a317821d6c18c930712522eca253c46d16d604cc9b08b7d22aa129c95493390e720e0c878917523d911b6a3485cf02460dfc1d19361025e4fcc98b8191094e29dc682875b02a60e543da87e912aa256c43c817d016611b4a188d97125310148e98533827e01eca1d446d88ce11a48398d8c883301ec23144178b1a24a2091d46517722e6c2c485c5099e1724484890d22f6241c0918b6b21e21ce49548bc1245e4d845be4123a8ca16245dc85c51736133c2e4890d120e24248bd837f0eee0e8c5e0875b02462df43da87e907060f8c17f831f10961e32091c3a317821d6c2c4877706321e34a33884a824314cc0918121286223dc298846b08da106420b87410e76468aa32d46528d34d840c8812f1a0a331c8aa8c271b4a22b489bd2a9127a44daa32c37f07464d8418c93f3094e4c5c3ad85890322358453b8d0517920e543da8d970fd24be44ab91d3120e1e3432b866728ca306298bc191262d519e18f8398a8cb0c7c03c81d30449518e047891326f951860af837702e126a63a289a8a6d719843318aaa992f0e2c1c38c9696bf2d7c9b58b80a42f485c3c6545f854a0bf2a2ec1270252009aa2dc58906361e32a2cc3b322654a4e2c285c707f61d149495457903644b2a2ac469082a50aa340c6770d024692a29caf528a306345c1544f96c20634569544d82ba05c2a25caf9031a2e1aa24c3f50a4615ca1e9c15d01460f4c0b685c10a420b52653c01d0a4e329aa23cb8d031a2bfaa22cb71031a2b92a21cb9128830634581543f8b8a4472a1ec9150c3e4eeaa1dc0c903b2019283ad075267950e61fd866721b1412e3ad8bc88f9b16fc3e6816e87a716fc3e681708797412c1e583d320c5412e82a83cd21350f0e82583cb07860f4c82b504ba872412c1e6908ea8730f141df904880cb108c032536b870e4daaa1bc7b70dd620643f95435a86a064c0cf8bb0a86b2a6c0cb8b20a36315ec8d8543392aa22e41a254318a36171c47d50fb8eb643ea75ecebd08711e1e3c385490f1d50be26886611d7d482649e917b268926a62e3857b0cc20fec904878e934f269c4d48026979316142e383fb0e8a2f22a16c3ad17a125264a48188a4c31edc930443f89a210fa839c4f120e550ae3ad87b50da64a0a0bcc5cf08d2105421c88d3240223d40bc849a887f171c1fd843e928b1edc3fa8bc50abe422221fc58923c2198449f89450ce644842998147087d50a69fe83812389509e1b4828307b550963b8876b0545508e2c884ed0bc54c1e2c48125260d50862ae85e2a83f04949225123a33e14fc39c83f90f1e448c21c541d8da612fc389525d8a124972a0dc5cd22f623d4a0cc5a52819505e27a85e30aba158425885bd030550562e39302a6d70e141c48b6ea65f07b49b551ab8af24cba2bfc57f23553afe2bc8ebea48b15e49225395871a4e52a09c24326c935c69ae8d709a9b13246a65411826e060a9bdc2c726f544162c49104883b0fc420e4925860624929a2c80328210d0e2e183429237190c9a24145827a05120d0c5d5123500de0d080368a7f162c29f4bd78b1a2f5aa08c7b507125032a07c6d30b521faaa06c75b0fd1502e88e84db121e24c438b54098ede1dac8d291690fed45fe290917e97932f2429854078986105424c44ab8b82027c25553fd870205c26b2c1591ac94d8e0ac93629eb70dfc0ba8013004a04ac98993d907e60dfc00980250c164d84152918d23f617e49fe919b0d92) (ReplayFast.packedGroup 6 0x2ffe227844d044e2ac60218c46926b20cc55845ada23e162455786fd08f21ddc1bf88331822102c2f383e71aa60bfc03592fb09720e0c34b846b182e146c2e391eb126a173c5f28bff0b5a301a60bc7770dfa1a5c2c48c171abe339460086631805305e09786611c92305c09785890b9e1d6c6018cbd19f1305e3308589182e362c03a8ced073e4bd28f5c6612435102e8f5840aa3eb05240a6942ea0eb1d6ca394cff863226a265bc40b0812457c01e8623044d2ac60b885bf196d2abe23c8777182201ac67f837f201220cc97d859107ce023c7d4838308d601ac17f877723fa2abc970869728ca06346ad8b0a955f1d6c2c485cf155e0634558851b0b8e41d45738b070b5b054c3da84690b5a5032558caeb23ea2c22557c12f1562063428d85cf15562abc5538469082a054c3da943110c947f68b392ff20ea06345875167831a2ae283ac3fb00ea3ae26b4c745024a41d26adc66700ea3b1267fcc1100d60bfc23c87771396447c41992fb1f5211ac6b4875b0b12459c9838cff1ab647d63338c02a2cf4c1c6094d698eee1a5c6108d692872367a7d4c629081104863da8395281a25544ab8673024130461bf883307d5300e3ad87b5072a48ca217ceb112290e6697d82e907320bfc2c483bb02ee10bc601875b18224c1c67e4c118eb601ac17f87b5072a50344ab89070f1a198c9838c1098070e641748589077605dc2178c030eee32fe1cf92ee980701ac99c8d9b183a24d63a2812523fa4952235c3a325dd0e7601f8842873311ac1ce893505d205dc1cc928d25da0634a374bcb88b21a5a235c93505d20eec0bb842f06fe0fac40e846b061e4df498e446b87c60e0c2c4817705ba4c6c3ad812f0b9e054c3da940d031a25544ab895b1642262c4c786732862241c43c851b08d211ac98b817d11ee1d0439d804f087e1e3432c9166926b0ba41bf83e3126a51a49fe815b025600fc01c8dcd04b524d6174837f07d620740979361126a4ecc3a28d9b19fa455465f4935926a0dfc1f5881d26fa0c64a1e90532132093c78e493586fe1f541f546258c3e089a174d31305d1182608c82a485d34d845e587390c124aa4a448bcb0e720dfc0ba81290c4a0c7c8a082e907be0b8c8df42e98c12339c1dd8177085e0dfc0ba81290c4a0c7c9f989350eda5134a2e81390d8a076417482fc8edb1dcc3b690fc85d307640949141024e1bf43bb82a505d217fc34881710b663d2ca31493582ea52449e94609a6c218943048bcb0e724aa48fa837f25f24fcc8e9877725e60caa304c62517961ce41dd8177085e11e430445478eb6151ca064609863e0dfc97c82ff228205d408f86092852096c1ef81ad27e6474c0ec80c904f2043408386cd0972019c03d8c030e2224d443791a88c130dfc0ba8127063e4be48a086fd0eee32b41528fa90c12474c00a839f03b2032413c82710d4a08ea304c5fb0c121b2a312d36117961ce4954862526fa5222673c18d1319189697d847906fe4be47ad83e3077605dc21786fd0c4a4ff42de86c519ce096c0d4884325574bcc8e94ce7a5f206b48e980c904ca041c086805900f64d64286462586fe4be47ad8ce70352452c8b091d300f218949724ce788f22f2c39c837f07d64be46738f5b25524df48fa91d325565244a1ecc3f1862458c64151f594fe28748b18a028a8f198c2a34bcba6262f2a89bc15d047524de227893708192f2e97d8bca86e70dcc0b84bcba7b20eec0bb842f179644dca1e831f05fe47d2a1ecbcb26fa44de0bb8319192244dc98d51a98b1204bc0a7506786fe0f8a7a5c42322fd32b62fb8cac9797522c56b8129077605dc21786fd08f23d2c3e2877706564bb4648837f287a4ff40a8906725e62f2ca4691d2a0cf0bfc83382172352041aa1ec37f22d6419c8df87550d96182430386a50d56521c8e9506787be1f5484390b505623fb27a5d48b15ae0eec0bb842f08f20c7c1bf812702524504833825b035a0e7c1f387d527e61ddc8e980c9020e43bc03d891b180643540bd8f4aa0cf0c7c1bf86fd0eee50f4814812922820dfc1ef87d520ce52446418395187d5246094914102e2239c0ae92ad8d5608ea833cfed20ce42d486a824b2559522ea458ad6a55701e4955548b9eb60dfc09483eb0faa4df418c87c5213241e4a459141291f0ac47ec548ba0a6522ca2692f328ba52360d481ad04b5522e84c81711e3a4bcc0ae824f13d651729bec37f2765121e2c691988907120c2ce8486a3eb47d40bb931b072a0b7289bd2ed226e1ed4a068957120e16243c4513782ee44dc6654c9199220e541c88cca992334241cb8c90a3eb05dc98d82dd26fa1ed4331940d23ea1e1aa44c177263a4c6c8b182dca90f0324a42c1cf04e951e682482b3208146a605991a885f3157c2b082f899cf1f546739478a90747d48f0547f894a17029e3c03f02552b469e38395072e2b42a3bc053010d51960c68ab4a5cb073c112528d861e4c728d4c589025e1e24946817c9c6b1dc43fc4cf78ab61702673c6270c521512558c18d1561258602980c328b910be0c8842e904b12f4991442fa6c225840918ad7023e10bc187875d2612339c89b882519f9339e09a91552635209689b94771a1110be091896106fe2b5c16c877728ca0b643e28589026a1d7408f8777025210bca3f839722aa4fcc35f943b143a474c19580790192))))) (q (q (q (ReplayFast.packedGroup 6 0x10ea97bc05d03b9481e0a79207243144560599114a5eb01b469252f18b120c3c3ae8cf886a31aac1a852e58b7a05c296ac5bd221a101c247441980f6041a031c0630831120626884808187043408880c300a6009a955c0c3020d313e627848ea52f140473152898a064a22946c50302194a260b692bd022114c61fd853118a712ec629524da32a2362922c4010b1a018c03d845c918b23143c3516d880245b26a7c21d02212ff65fe8d4f0cce302a5fec6630cc22ff2920c4e92842472a90dc4e90bc5356e2028d5b28b947f62c092f0a2cf1be446c478f89a21e3a8a2c5850e7b19841744317862e1cf2891c397274d14c6944853099d30fec298478f8b8e0fec330878e97cb2f943318ce88a6315ec2e38530a1c71dcc913509f8ee21edc84ec3b30fe91e3e2c2878e948322b4520437786ee05d27ecd3451cd339a4a134f4b87f642926e8c9072361290649e91b0868b20bc279925a85d31d6c0a983950f6a300ca06895512ae22e4483878505820abc1a2406d85d200240364a3d908a21722f8c5e128c217c2389c2830e2528d60e682229353206c3db90a70abe1be43f9492f905e4b82434c59109da17a23c7c53111de19cc890893f22891cf633187868d631ac423b46d591ae10e232fc4d308d24a5a32dc067044517c640d91b30f86189c2e886cb24de1a942b287f28b371984882451f8b16467a031c3f500c512062e38661260649143398551127e4782004d361031e002205cd23f2435002618c800902ee120467080b92889120600481770eb64c1c66c858b288a1d6c88f85e119a6178c66e84f523c2335c49e92011b0d002618c8009103602e49268481031a36d457d89a915e912063db881b02ee0634a23923525c2179c57d855f15f212e43f986cd251902e63db881b0b12447c51a8d53243e4ca42f3855f09721fcc36680b909024a344d48d1289033454695866108d224ba05ccd37251a34ba004c00902a604bc2c48177031a510c3ad91550f6a0e546019307289e503457d895512ae25644ad858b1cc6236c483886b126221e491a84b90f1205f4a2387390cc2198c8cc919f28a62aa41fc8403023e04a4a11844f2352512c0e6941d008e195c111848322c200a411e8077231202de42d88508013447c2f08009016e02e468a94671a3902e62c48661180633fc69d40b7a23e1784004812f0b1211e42c58e6309ea02dc68e8d130eb645543da839518061b4c64c940d0cae198c980895717da1ce443581cd2332467c8af811f0446019c8d440b79cc613d425c858b223e1784004858908f219846018d3308d2105405b88e3093602cc2c585891cc612e433084f51a6610548918129223e02e43c7873902434a648cc40b9823e398c25c93ed109102de48388d70f1e21a421c400982a604bc2c485cf147a290468c8d4502421d6c3da8395180634dca06865f0cb6162c731895512ae25644ad84b909ea236c48388d711ca21e4697878902fa11a420a87390e7a02dc05c849911a2466436a859b0a3e0fe42f88481087600a400448d98ee20ecc3fd412187f6171c28d8153025e16242e7875b024121b646c886c9b17208c970454d8a9a23ea6afc7710fe533f609c87711e952f5e27a8e62947308fc7f44a35904647a2427c61f0d1d1d0e23494308537068c024884e80db4d841748fd900da0c6409782e9031e28dc51d8c9f0eba309c8729155115a02cc0c68d41127a2bf4882822d024647843318d1717ea0214083422da49250da036c2e900da3f62115c4f11ba101b60c7806c821f0ecc871406d85d20c6467e847900da1edc3b883b3286e1fec09186cd0df21bd469684bf251a34d41158d8b0766459c087422b8eee0cbc5fa909d0cc6143484f8bd70d21043e3b894370f6e0ecc6af406d825e16240a982e90eee35043ad8c030f6a4c1c0c6940d1a6a2bf44aa895712b622e4483886b10f21e240be873900da048c41e86630cc250a45fa8d17039a10145eb916123f901b6059873d0e86162451c8a350d7e001c1b58345068e0aec14d822b045a053c0338047021e142468b865b00d9486e3ee874f21f933f667e921aa2cf1edc3b887fb147628dc23c90e30f6e17548b3521b85d23f6267ec2e9063247ac1c187b70ee21fec37c86cd21c617542c48387024634b423484bf251a33f490d818d15fa49045fa8663125d490651d8a3708f2459e094852122ce4aaa90dc2e9070647ac3db87710ff61b3418c86f9070e34b48718123097e4a3490d8cfc925f1c44920892f0aa24bda946c4690b124c1c3a281250aa24cf424c928991ca23ba90dc38305d247ac87183870f6e1dc46afc7fb0df234b42ea81230d9a357a90ac787242a1c428fec6570cc2088c0428d169abf12fc2348a3b146e357c68b8661082a49028f5d1eb19b60e3c68451eb870e0e546a0516782d617042558107021a0214251850c99fb34d41c38cfc9fb3063c66d4e49822212a40834d8b831a2bf26afc40502da05748868d5b82723d2a65ed09905923f62623c65303b91dd6300860b0eea512260bc5f90c021a3a603c0d10a1911ae2bd928887330e9c96a42e985d211ac1cc4aaf80d630422d6c06b07d511ae55784790eee16b480488330b223ea460882ff00d64bec047846b031a1ddc37e86970b124dac86c8c17180e300c1fd8ae6982f459c6ad8b0e980f2c2457586611805) (ReplayFast.packedGroup 6 0x145a992d32515d93df6a4e8f7d1eb20acc7e64f7d85920ac47be549d9fd23e3415b9084a9373abc21a90bea933108423054978b2a164c28b447588ea12da4a5c94b292e201c4088da6a92f368c4048da8a92b524c6a288011a79524e401880d101e36924a5c94b1a7d0dc61cd8370a9231b4c24e53bd8b8a3a0280cd3bd006d3a062c090188f0b1604330911d1d021e12a47c03b0381522e39882a0a15342a4a05548982a604d41c8817ca90f011c01480e100ed51b6a10803f22814ade25592b6a13351b411d5083a1323f2c84182bd20f14266a438fe705564262a43c2a9291d4f7e2eb93dea8df0dac14c81b31f891276900917b093951ae2c4831b0f11519e0fc9370a8cb02540555463809a072aa29c057041a0232a27cfb51faa07b47cc453d82b214f2a25c7b710361f72a22c3bb0626328aa0bc76105c149960ac93fc86e30dc41f1437382b20dca24ec49f093a154493240cf819e505aa0ac7c30fe53e1621a83fc9eff09548b54f539efe3e141658f52a8230ea499c540f9a76201469b4d9f9022367a977c05b0e59325e977832896bf325c5af540b8af25052a04c16128214b0689792c0885b161c2164c49899a312224bc4c5092d4d36402934ca7db4be48e952298af248a28abd1570f590e663b2882107314cce33c87a4a62f15443f752678aba499a97ac32125954afe5808811165d4aee95d880910222cc295dcb03100a2bfa955c6f7096d4a26293812aa4ab0c8c3d5522da282096a907c7670f5947d601280130255475e33c87ac9e830d2c17d4ecb9d9603d47a051c78fda1544a07481f903e1d9490787a50d120c9a4a5cd47100a350a2f8c5f1129634622f8c4db0be145d62bb91748e93148c3a44249849240928bac739266545b63308710a22b17e43058756a15703442758f3d88e212ca22dc68b08b52cd62e98b34984f023c34b891289cf11c4273927c97df0ebc5e24a71873e4afa3e3c6110f8e475a520c4f72575252e26d8bee928f4b7408349458cc2502a478d0ab12a91e1e3db88d88be3132468945378b7a05b2281c739094d11ce2c085c30e8a3cf418b443f91be45a2186c6630619101ea2c8c9883a747d421f410fa8121fd2084c10f03a6101c2399361031e173c09785890a06447c2808e630be2198418c9255180634ec3a281250f0e10b449e893f128e1544900867310de14d429b91a90b3a0fe42198067233604248e38d328be334746698d150eb60e543da85f08a074d840c78503032247ac66d8d411a6a1ed43ad85f1a81a255c48383192361140e2c49361031e064466d8d4105d2195c330916d1a2d11ce0c785cf025e1624a31911f0012344469486610eb623c466a87bd23be057c08f831923c224f4900847314e23482239d11f1a2217442908e6317ae170425c8d1f08ce252a203c1d3021e101c9b0818f0b9e04bc2c484730bc2447c28091031a8a337468c8e630aba1d6c0a983950f6a34dca06851b12ae256c47b8879082a05f488a8d2e88e716240979361031e3e0c0c88a371a7a47ac66d8d4106324a2428187b5023e0444a35940c880f518c0c792f483a7043c91685f127da17c40e98589025e063c2f893610b9e0c640c88cdb1a2e19844a28c9f080e34d40928745085a1e1c2a8893d127e251c900867310de14d429b91a90b3a0fe4033919b262e34b2203ca37147604bc3db85d508e612e427584071a59251661391752209101e1d992f3128a101c08f945d240e019c955440782da05d488687d7080e1512239ca3714764bcc23945f1831e518c2ec881b0be201b49948d2119aa0c64520943da8b2326a96ac1cd043d48b60c7943d28c6064435e8d3ca15722e41a34f838d7a290a239c52125aa05b423985c097df130c697473d8c52104235dc8190f6e48b21b0c15f06c1043e087818f06321ddc19786fd0d76176488f806d2156206c5f7850122064d8473185751f062fec5f1873d17d93e0e37e87770d2e198c18c8777065e173c0979255180634ec68e812500ea3e0c8ff8e9ea4ab33846698cd90eb604945384bef863234445fe8bef1a52161403a812f0eb60ba43c68cd5128e477c437811f029d42ae3bb869719862ff485548f18b120ba235dc18f06321ddc19786fd28c61b249b0800703222fd466d81b30b12198c1b594670d7634d4092874505ae23c492a46bba88a1aec34b5445a12a3f543eb9444a5eb17642f092f4a727448c9c98ca4821f063c18c810f0322512c2f0911f17ee351468c85890cce4d846018cdca897063c69e86bd28a5313e88f8c4e821f063ca1e810f2896513c35e9462a89751943bb832d2896519e84d8381000e0d5c7ed819103662fd2a32c31d061e2f6aa25c8192895043ea1e818f021d518e0c7819128a701b4691544f824634949b08cdd06d61b24003410f821e512e0c88d3ca88b452c44581290a8950f60c785d90bc2206c66192f4a843098c12d519189ea4642a0eceb1109d313e28081710b7a313a9f6c81b198511ce239945ca74f24144474beb870e2faa14fc313053d30260368c08a4671d6c919537d807e452a9acc6f90a1929063ae8a41184d4c5e0838111016612e424d4c97871e325a14fc7450eb60a7c9a25307a14e157ca2b529183d64e1a0e9c085252101960e980648e2b198c1438714a60700fca4053018702513248bc0d10dda245a97fc4150976)) (q (ReplayFast.packedGroup 6 0x5e465088030b1205641888a0714124d144ab8199120e235c56f946b22a2447c0678739198232a465c851f27f2497c7318415024e0fe425c9213128d2dae0cc8ade8ef3063c5b546af82f2067465044778d5e11da0bcd1c316d605e40c88cc682f352dc56f91c316d6176441c911f199a32a42c4883319864ca46a985e7196233045578cb90972171c03683fb0a362f7c333807502f21de491454b7a38606345b551258b2a4942426c3fb099e502c47788f322422134892843aa96b165423154b3956a2ae43ff8805018244c455954b18ffe200460c4f858c2e3e1289ac0f3014d221e31f869d110d1cce1299159226a17bc399537f83964dfc33554af90061d6c3f6418b876e036c3fd85bb0b7e12dc2b7818a88d71d1418c846a9b6317943558db10475231633088c4a95b149415254a38b8e11aaa49c9af00da28b2a3fca9300da2bda8a7d14f015d50d607480e31ca150ce0ac89af135a44329e7c6651619354669c83fb1a352ff65fe80c11b0219946a8538d835606b413a52459cbe03cc76351518eb646c20bfc17f28fd432641792d8a147163ca574f53823e408a3c0c7810f061dfc8644781a19e1e048654cbd8c861a947a8442f8f6e10ba166cf53059a32f27e1c2cb1f853fbe15a90829f2b3e5415782c51f893e567e782b920dd0ba62c286610ffe0ba2734c3fb24512c9e284868722a2244a591c21327612c46900917b12a62bee2a887e68f0b20143ad878495d7428c85b82bd057e3fbc1ce8f94958f20ec96c4a9b96462bac5638afb23b620e49e78a9a95d72c8c57587fd158e2bec1cf837f158e0f9c57d4aeb96222a6c0c88aea964b20b41f54b2396222a6c9e78ac715f620e464b8c1096370a64a19922e96232b1c8e18afa958f4914563818f15352bae5928aeb00da2c42584c6890f492b6e25c85e6958f2b1c56d8b08958f44c4592938d164620340ac85912846178c58d84b9214e2c9c73486d312b224c438993fd158d2b6e5759131164a47dc56d938d16462034184875d23c224f48bd8e69164e50660ac85d1214e206c2ac855f0ac2528c73a5253882a11a4929538da2622c948fc8b090b0a05648fb8adb0eba17445759235125e20bc58885590abe158458d84bb21d239d42e5841508d20e0c05994a30266126c59388e311ca200c47b895928314ace24e8908964304f48744aeba5662c9c5758b250eb61af4591949315f6201c18d819d16422a9458491e1127a45ec734d34529592bae9598b270d7a2c8ca498afb0d922b1c898938d06f22bac7348adb23ee50d2734c389100e0c04734922ea71b44c4a49938ca95f1f743d387a90c8a48faa49d493295b4d845755493a9261af459192b3164e1ed48e18a9b03222c8441c8aa510662c9458485890bce1ffca068661097213a44ab8c031636235c0a6c14d2431524e9598b2725f62bac1c983951536476c56d53cf83222c829c6cafb231a50d2959d2b327b22bea959c18f1536498c922c19d1641471e8f890f2a033187c3d34eb9827a06126c9c28d114221149c64d87873608ea3fcc7650ff13056311840e981f08f436542f18ac20bc4030494b9a5e36344048d929233252ca49949510161ffc6a04061923207740308572919318fc0f088c8981b4f3c57e4c05901e3a025f4c25527812f8600a800d010d2d1682c8fdf03c2403222bc7a308ae1a5a4f2c02d203201da4edc099110202f44318898910f072c00182328a7f1ba48f892b280f70444086817102ea020403d809a880313f4202888708022794093924528b90306060853f181e471c75c8c1a8183030455b819917f2471c4198c1a93b30dec8c6486790764b8229fc53f13b2301229fc0c1156e06645fc91c7183606345a28d031846476c5f08761026617342c38071082a14fc47a88f710ce255c4ed89251829276e0608ab703322fe40c68b4523b62f848e38c1b1a06308c1b9932917d21ff4917453f81822adc26384150a7e06645fc91c7183606345a28d031846146c2d18c1509324ca4369883b183d14fe0608ab703322fe48e38c1b031a2d146818c2323b62f843b081330b9a238c46b886b13b230142c38071082a131c47b843b0a360fe460a853f023e4a124ecc0c1156e06645fc91c7183605ee2c890088183471c60d817b17f2063c5a2911f019e301460794ad181a52bc60f80c1097611a420a8d870936308c05983b70a7903068e38c1b02f62fe488f818f168a3a5c0ac89db13b205b49a4811f295a303460288e10ce6502c0608c14a95f471c2f08c1aa95b471c60d817b17f2063c5a294aba20652a62b094a7819a39d20bdc37f238e306c0bd8f4b8a02313c0b881750b7a0104247417ba38e306c4e58c1f223e301460694a702f62f841958303201220cc2c58c1508163d2a0bdd1c71836447c60289cb183e476c5a284d1238e306c80488331d720e8c2c58c0f184630540bd812511d6502aa53d1c71836447c60285870ffa354c9948c0f182a463c24b4c4fa52e313a8e3c19b156e06445a2819d26c62fe20bdd17b24021b4c24e817b238d3ae6a11892f0d2e307c6028d532652179c90f808f156e3054274856100e230341fd8fa91d723ad437f818d1d6e2d142548e74a15319cc85454a587ba0ca2a51c7b709561fcaa50c2e30f29527e0cc818f15193ffe0f281f71ffd52760038199033a2b22622d497188a) (q (ReplayFast.packedGroup 6 0xf6482852638cfe498ca4f529f96b247e45a7520b835606a4110401f8032007c06e938ca3cb1ebc33f4ebd8af20fec25d84151d79137626e8ac3099e2b02827c4590a2d3f4e8f2904f200a07847e951e5a3ca3eec0f48f9ca3cb078c0fa8ffaa26b4a9c393504d873e0fa26ffce8b1cfa078473849f5874a0fa233fc9f5200e001c6ff8c83100e31fc33f8c77254201a43fe8311226a1e9c3438c5b0d7a0f647d48c6707f6413289acdff200e001c95089f519064acc39c818f16ae46341bc8c3f226a04b409e8c310ec243e449388a7115d44d6803800713ea52740c794a716ad427645690f893eb401c914467f9bfe4a84034935307e64274404881113ea19fc643509d9bfe4a849a983f300d227ac641867f100e31fa803c37f00d21ff41f54ff7812a44d233fc58f0ea619fa7c2c19127a137fe61c819d1bfe1ff47c28c810eca498236ac8e30efa1b527c2cdff2822001c406923718fd37fe5ab818f18734f640034b278ee2427245fc02d1f0922ce00d802502825122448c18d16ad205680381f91fed100e2dc817087a71e543e291e4826f1d94a1b4069826e01a420188ed07660e9c1934397807204aa034c7fd00d2473c201406980d204dc1cb8327000e063c8fb8b56872f48a4034c403064201a48e183d300d2470c9bf80692386066c201813705fe1ff440287610266160c45881911bfe2a341ba93ef16960e0c14c82df116a21bc1cb928500ce01d45a78b2704d2482a1cbc11f024a48445aa4209a6a61d4c3148c3880d3320c03491c316ad01a60348099a6c230fa034c403064230c41cb81330ec20eec3bb813711620bfc3da829902a60b7c45788b5116646ec45c88791122255c1a494890fde08a404c80b3031a1b3444088991136218c45f8275102a071437f87050da6082403480bc93b7276c3f74403880604dc195525d916231a403a89e8a31f2d3c5a9866719d943960c68a9a9c4f31b43ff8c6898df31843ff8c5c95b331f43ff8c7893d312e48c78ebe90db0fec75a440393d20dfc8c789e90746100c872925c8807100c2c48e2713d2476c1d1813711620bfc3fe85e718de12e43a2929f0b9e04bc56c8c610cce01d4216886d23512b6609785cf05fe1ff43ff875b085a2b640c68ac0a53f16245ae8b4f0eb6199c03a913390921e2a637c7fd0bce12e49948589026e22c417f8c7d18b22d543ff866700ea04bc63c9207125e31ba872c39f13d1389e4f4837f23b60e8c20187fd1b6a389c8729133253e27bc9e9850900f54a7e4f484030746476c3fe8db5032244ca92ed3ef1c4d44ce5ae880116ad27a609b832e880704dc19787fd13d232040c8840293d344cc6398d5313d144ce1d18c8913d2272c89986d3190944ce67893291986317c63d823118d53ace759814e95b347a462e49e9959a0634201d1db16b50d763fe91e8826f04dc1ae8403063e0c8c00389e922662b644018b2116b92b665908b5a93db20fc2d349e988060c7c0c780068807100c3d7835c907f20344038c888b4f32144018c8686bb0d7409b87fd0f6e1fd43b888ed08072b64194435d95b2001c09b82ff25420c8c0ce80072542077c3fe89ed13d2320c61892b30b9a201c3b0838d026631fc201835d187e0d9c87c82990f6a22bc45a91a7114e21bc2d3815502ae249c168928511a2186c015883f26e90d763fe8007031e2d5c0b287bd06f246cc1ae874b25812b6609b87fd15b146de0cd8acca1cb27ac40089f49c4f389c6448c81100a3212713ce2710164ac2713cc7f1002321a6ffcc7f18e306445ac4231824a251a09bd0e5226243941928007245237fc8728323064a001c9148c3102661ff42e688070ec231fc344840307b2063ca4e8b570d32033473a8c3f021a49742b08571026e0a6487c84f718b61e941188e27116e31c420a88f88807161c94f8c5b26a6100c35991b6a567047c092921118ed46de4f589ef0aea161c94f8c5b0ea646da914c19d000d439691492b321ca001c950880d101e31fc4f789eb045943961c183dd063e01ac1d283a7073652dc4f789eb1862320c5ab8c3f25da04bc96b815321ca1ed414c88af237602cc45c895706921fbc9f682290d9a5212a5bc80126ff06445ae52b399024acc00383a506714ace64092a1076e065c5ad52a1a54232244078c82a543200c4048c80a4f7066456652298ffa49ac0039229100649ec0c78b5aa4f70ec4194526ba65201aa914c3bb06520ec41d99213831e2d726ffcc83076e37fa8f6c047086a01dc77f8670a2270d2c15040358b821edc8894033806a00ca789c055010d333e2e885d51079333631d937e998f44bc0b64cc1807a4a6265cd17108d92c1623e8b04996b32d45d483bb032e064c6bf8b190bc232846c14cb59972056418d877707764994636836d1d42033434c8d65196a0ca473a8cf3070604cc09b829923da1e5478988af02da229c45c811f0682091c1684cb983322c62658c59524d532a62ca876906464a82650c80d0211324e2c6808e97bf51749084947928e502a5b5c1450b7e49ea5a6c80d00d92b7e737857294134acc1a1438b87160e4466e4a078a4248449a9804109164a624a3c8eb2402314a3bcc7fd26511abe3d287a90d060c9a28fcb4d189905e60bc86af198d05e60bc8ca10ef205e4650851f199e506440d8cc316d5147e28f93611925147e8988ccd0eb6) (ReplayFast.packedGroup 6 0xb862a0883f0aae05ec4198007103620bc898806905c206645668acf15960e3439586cd0da6490456242e1a26220cc0bd881b105e1764003830700d2161c0cc8acd159e2b2c561838d0cc2134491982e10f6a127455e45578a8220fc2ab91c3000d155e898806903322b3490f81330eba16240bd93290bce158454d8e750a3602cc2ab8acb0cc222ec2748ac50b96105497848bba43e158473a85e71b6a036c2884557a6522a6c28d85e7097205ec49792d9158a2b0c2e5841508d2155a431c7610eba322241fc541117620fc003886303322aea431d131186a05ec03485e1019e30cc6168863186e219e40d8cc32831218e18d84c50cc2161436990fb078a1caa41fc541117620cc8988d03186e173461a875b186a4ca4617817b1b6a01a43a281250632325c21693091f0e050c615815909f63a8c66189508cff1d4c3ee45418a8244c445d85d900d219fc5a48c35021220cc661806d185519fe2a0883f0cfe17840bd84292262063c00388331aa64ca42f38cc318e631ec55784b918d61054895941e8cff1784898817b0bb201a408488331aa64ca466188630cc204d42e7806910ce318c63284150cfd219e034806c907f1784898817b00d22d6c5ac875d107e001c4198866907f44c45ad875d0bc22d640bd8069107e2d7440d8867a652330c5aa81d316a120fe09980690eba0c248f0893d22f648042c2838d0e5616a4a0d86cd16a6104c8c84541917644c40bd85d900d2527c0038833243e4ca42f3857510ce2b345468541157620fc54d875d061e173c09784e90cc2146c67c84151589219e419837f2262179c25c921f0aea4ca40bd842900d201c40c692a716b62d545a4875d0a3604cc4b8886725b2463c2058b5111620fec93590a492e3146c5ad84b9085201a45ac92a103a633b45a884e916a524b63db941c917722ec8fb892d000e516490945a9882a131436985a926bd22ee45d818f000e24b6419837f2051218e0348862917717348fb817b2262161c45d858b16aa146c9b08b4b0f6a24b437e882f0bc224bc96c883f0bce2d4c5a88071097211a42e383fb25fe25bc469811f11fa05440b6496f8b8e11a4964492da3ee22ec2c5936116961ed45aa913116b605ec2148b5925421d6c0bd858700d20c643a292931cee2d4436686d324822d4a45dd1f722622d6c3ad817b00d2402491a800716b20c6c8f0893d22f64d149b08b4a83c7078c8284863990a01b4634483f8bb22a342a092d915951cae3ad831b290652ba38ad2db0cb919fe28d92f08cbb04cc14c918a8a9b04943a2842c8a8301a4561806d1599106e9a28957120e0c4c8a8435d8a9a25520bdc41b06ba31740bd800703321784560435d883605ec003854108360d7462a817b000e01a48818cc3252e15842c98c5918be0c6c6508b4f019e315c40d8c610da6197432fc957120e454232ed4af268a0e0c5e88c3a8b4f0edc6b2435d883605ec003835d0a830664560449d81b615021aec41b2262317c23c85d900d201b45a7941918c2106c03486991d420d7220dc5a7154a16440bd80070bb2447ca1185e3097244c4853819905c301a45618ac5159a2b3c036875b0da62a34170917b093a1fb405983830a790b86567875b000e0c6c034893d125a516ca3582e10f6a4d8455e42e18cba19640038acf0da601a438a8a8d0eb611a44b8896f26be4a0c4ab89590aa6106c8dd88e51dc202cc73a853d027a0e0c55d82e105be1cac369846928c6222444688ff10c622ec35145a782f647e4003911f03322b2a0bdc17b0bb201a441c8c5f0cbe2b042d38b4f00da31544198cc28b4f20e462f80690b4d197e41c8c5f00d206345a785a79a06476c1b98c6106bb30a48398c3a80d31ff433f835d00d2169c40187ff000e197c8d689cb15820dfc8c6818d253d197e33f806906ba498c3fe8db518dd169e33f806924c61ff46da8c6080d319fc3fe932900d20d7493185e70b4e31f463a84f509d213cc567865f190e01c4092942e8b4f01a433f87fd06ba200c3ff800713da169c9708ac506fe46340c68b528b4f0d7440180070ffe27b4565837f231a06345ac406980d219fc3fe8ada80d319fc03485a7107e31b24f6c7fd0cfe179c994842906ba1ddc93191e919862b641bf8aaf225649722d3c18d0cfe1ff49948071082a172c1ae85850eee498c4f688e311ae10f421d877b0cc2401c4fa8ad90b4e146c00388f723b604cc0bc49f58cfe1ff4994835d24c601a44fa83fb1c4e31f2803c67f0ffa4ca4214835d0eee2d5495083fb25b22d424f6c41506ba498c33f806913da2d74713c80318db304400349ed8ffa19fc90f856106ba1ddc93190e91cea02cc24d846913ea0e944f649f586ba498c33f80690ffa4b64636880313ea001a4f6c9ed000d20fe1ae877724c619fc41f88030b4e1784567465f86ba498c713435da3ca19fc3fe926306ba20fc64291e924f50d7600391c323ca19fc3fe8b5b06ba4ca463d435d86ba32149318c89100e401c003435d86ba2b340c9835d159a19fc3fe8007243e46b443385e70aea2b1c62f8c73097231ac03884150cbe0fec8c9435d86ba19fa674c8f511d633a2958d31502254a9e9698b5aa4c7498c61c52a196b22d6c3308b4ea4c719fc8f280690ffa498c90f911f23d2157c9838cc321e6516437a826b288a213c55f92a10c560882950c0692256)))) (q (q (ReplayFast.packedGroup 6 0x1bec41e87b50da64d7c86e895b09fa24449918a2c8aa71bf41cc898104f6291c34c83f307ea195c3308a2927ea021451d93db08c213242c6926d14650e66410833f816a17541fb85230f6e1704009801b073102d63c98a430d3209ec5238a4b0ffe1b4c3da935f12ae235c4ac88e512620fb4514895b10f213344598553067e054c1ca80b502f90cfe34c827b148e292c3ff86d30f6a4d7c4ab88d712b2239449883ed145226bc9ef91f7154a27f419f8a2c9167254c5528a2c87db13342c28661082a2b2a19fc3930ffe1d6c266896507e60fb4a2a8a291b6a1f249fc833f14652086009801b0f26116c0c6943327fa001c51480df07e6004c00d92350d7a162c516808927aa02945a94793833628ea08bc7b52462045c1c18393121227f48bd81cd24721f9a22dc3f307ea1644282845a87d3208c0c689af0753487c2af919687330634a1942a7a3b6218c502427b804a44c400982a713ea14a4095913104f628ec81193f313790a9e0cd88b314be44c4198860b004a1e4c4c8899f07d20c8419282a712ee25b414c89df1042181c305860f0c0217e41d48399132e0f9c7a8837b208e09fc4b943e99166297c3c9899f104244c44fb896b07520fa24fbc1911321277e0c8896a8f2722cc52f91310f262a047ad83310026182c01285f906420c941538a0d13be210c53489f706fe51ba534c37b02e206440ac89c88f271754012801b07464aa47ad93e102821e4a459ca5f226209ec303860b0c1e18042fc8a4b11663e0c7a883f3002600949a988170d9228cc095916b000e049476e8f59049a3dda459c27b116628a434c83f3145a4d4c6268a3314c71b3411848b38b2a22ca530c3f307ee4cd2459c7650baa23b49f083b31165297e13d8a5f14c226bc009801b286620fa530c27b14be44c40c88a3a94bf004c012802100364fcc52f8a6126c6269c1908f5a94c325dc8ed896a94bf4fcc52f8a61238625aa530c3930ec2160c3da91310d32298c8e186070c16183c30085f9138229842e1887694c7470c19880250c160b6415380130bf23d6c1bf83250d7e2684421946f134929867a8922094bf4fcc898899126c626f24eac32120991b6e36d8fb91f56090c77449d1a10627447e18f9493a3420c1608f9491ff05ac2e0487b832a26ba43bc3f326a626e241fc83f02e1127e43d895d10ee23943698395262e127a3f0c19313211ebe1c48a0084f7067413d87af13ea182c30785f904f6181c300869911fe1ebc7a88a7902b2172c28d857d27c22a044e88a4f082a1af452b823121521f844328133060d274683b85090332264247fc18f11fd26de0cc818f12d626f42f089c084f7063c13d88ffa26226da13dc9d1226209ec4ae922f060f0674183427b87e64d4c34c913127fe27441c485cb118e06640ce899113ea499428d89ef04f6293c20a8a2f060f47dc502427b86d20fcc2ca88ff140a0c1c1ed942704f629e453289d4945f04cc947922e943348bc500817893a32744898819d150128063da86d30fd527d61f9935314d927460c793e1033a3a244de49b7833a26f23a4c07113e91a6634c8bd114d51b760af87488d3327445178b5d14c627445178acd14320e2436e869914011b7653086dd127a298c4e88a2f07e604f44db8a6906361d6c2c487890e724fe48a88a5e936f1da456d46dd94c2298c4e88a2f22f630a44db8acd14321ed41c49345245e1fa45348a010eb2164c36e4acd8f7a2b32614c9d1031e28ba530c9d114c228ba531c9d1145e298c530c19d14c1298e4e88a2f17a229ac403880314c620d45344bd193a228bc9f08b5d831e26da5a9c0711cb12c460af83b8959b175c0b2874893a327443de93df159927ce2e893e493a328644e88a5f13e62c4450049f393e629a49f989b7282229ac43187fd10024ca453049d1804a182c1528a1913e629a400986010bf2006c2948745222a2c445008305053241e403589d103ba210c8008fcb03c24112588d1db15992b6e2e8859328912b6610d948e93e727cc012801302564fcc81189b6959b4fcc4db48ff8ed21b762eb813d2891020604081108db71b6c1268247203d1b6e784823f1df91b3e36d85ef0db91a8e1c38d0c8cb330844058c1c8067185421a803288df085ca40441d823e45d219fc7ff233a255c483857b061a146c8dd895912aa1ed42e68133061e43c4882941705be23dc3a0873b0cb201440e58889111a23fc20e846f0d9e1a8c19f94309597312490c4ac38af23acca054ac1a9021e92504cf051dca08fc77c49f5882a0fec23492ff244a126a104c20913e70fcc9a949f1a7da01aa4f6c77d087108262c782088a8f1ed42a349719ce607ac7cd48bb8da62c4241fc7d327bd1c5626486d314111a663b0871485c305ec170869910ce20fa38ac715245d219e0348863a45e255c8dd83930ec2197241fd36102f6150461f469982f63a842a08c308aaf13dc93b4541a6c648a2170cc83231a0dfc914417b80d2150441f82e10bc205ec898886710c6155c6428c8713e227cc74b94ab18d20c640998bc922aa31e4620837927d9155ea55913110ce218c0bd80cf0bc225c441980070d32155c1c68c888d330c2434c806923c224f44568d65070622ec32e8c4292e352a490f48bb8b0a01a48f08661127a48cc900917b0f6a16a461e455780d232246428c73251631aa24ec6612465) (q (ReplayFast.packedGroup 6 0x4d8c4bd445b84f602d4566850484f709ec08b883f016a26ac34c89bd08b626f42428831104b06744d7448591ae26f42c0880127ca0de435e8e410d7e26d44d28e3108d21714412824f090909ee4a48699107e2704303811727b602d44d5860104f6272437d86d31221252605a89ab107e045c3bb827b25f620f241fc0b513e626aa3f6c6d3100e1fb208bc117107e02d49b08a1e822f44c408b483f907e25240ce80b5238628424a4cacd107d0e6e1cd91dc9223392c9f2483f816a4d8441f48d784f6272241fc19113550c2e30b830a8dbb16542304505833a284213dc7c30baa1b7208bc0b526c2289205ac27b022e02d428291c313891f263da92688cb31964330866713ad19665288663139d14169f980b4822f02d49f9811688b712f435e89b4863b182c2fc87572551045e05a93d9022e162418e80b50d3227243da875b08b61af42f093ef136a26f41c185c510024e2a22dc96b08b6131e0cd89bc88b725ac418837f08b64c4c5638c110bce26cc4dc89b524d601c44d0866713d10cfe81b902104963eb218ec0b52386270413d80b5067e20cc6da8c17063a49ac608431d906636d44d986610026006c4d0808d063a01d47628e9f0ffe27241d1832a867f1a6408b89bd138213244058581067e27243da86d326be25644ad88e5122220942e4819b136a16744b58a61280e26ca19fd3d901690c1ea588658822f470c05ac0b5033209ec05a8117067e0c1c26388d70d321f24406850527ea25244b5897706120e149f093f512ee04cc2c493df0f6236d42c883f307ea267c50c87cd2466255c08f865710d61c4e93c814e8a0b1f2440689bd132220fc25f93e115024d14369895912621c4c28248d78326235a4a4d3f523ee25aa46bc7c9169a20fc9fa8aa5131120fe4c88a6114ad1f264cb93f514f114160ac93f527fa27ba183c0b5033a1f2416c8117016a14140c7830713791f2619f8117016a131c2828a0506360e140cc89910a121f240c789bd0b120fcc1fa8fe527be2a04a5387b12466158492547c990063f945404505a23e116e1f9801307ea006c2c8845b0a0a20fa19fc27b016a1f2419f47af900e1eba3e4c0b504f6045c8fc93f511650fb690f87c927bd0cfe0ce8a7c822f09ec05a8117067e305c0ce8e831fca0fb23a4c6070c16183c30085f91ea22a0c4078a7887db182c30785f90c0e180453c8f510d322a0437d883d0da6437a1d4c13325e10cfe4108117016a0cfc0c789c0867f02d413d85530c0e045c300833f0df609ec60b80b50d3220341d489b31392131433093450da651544ab895921b626d446b88e5126214041f6896a8753063c05a433f816a0cfc9f0818f13650cfe05a8117067e09ec2fc881b243e4ca4661855f21e62afc88a9428867f4f8413d80130036022460b881b031e27144b589c100e220343308ec4822f02d437e81170bb20cfc2f08749136e208c1d44749905e1d22459c19913351d2637e92d90bb226dc2c3827b0d3247dc90f85e72652158425c8e75016622cc52d899b0e9229d2459c587082a172c459849b0b4611a452e89ff100628ba459c8e512b24d140cc899e8aa7063c4e2433f822e0cfc2f08984867f066405a4117816a09ec34c8117067e294c5278581031e26cc9f08a55268a256c48888250d7a293219fc33f098f067405a43e9832e067c4b5433f867e1af452b433f84f61a6408b833f01690e6625d9252867f12ec2348a7d082a063c4de833f1cea02cc24d88e512b24d141cc433f94fa04b409e8a0527c245545404117816a09ec19f8117101e200c1ccd3e115010cfe05a827b067e02d44078fd6867f29f40cb89c4822f252453e40b584f61a641f980130c0217e400d8a47022e27341cc89810aa60fa43fe80b51452022c34a84c70cce01cc75d8eb5067e22cc51d8949a7c24f72459c4ff26524f5219fc399067e260205ac55327c202d241fc08708b902d61f48399130209ec05a93dd23f228ea1f4c3e914760e640cd898087d320fc08b89cd07322604037827b148e0c7400d8013010e154c30085f907d206f45218691065a198c74f483f8732260408b89cd04f6291c1f986010bf202d48fc923514521a5435e882f0b16199c9ea90d88aa70e644c0818d135d0e6608b827b073228ec2a9881b139a291c1f980130c0217e400d8cf119864ca45148695011a4f5433380751d69154e34c827b148e0e6451d8a4b022e273400986070c0217e400d85e114864fd434886fb0cc61b4c514808d00ea3b0a1ccc27b148e154c9ee83991043056441f455384f64f845238553148617649ed83988aa748dc9e64399821226ba08bc399130209ec34c85531486045c2f08a3a822f290c7c18a2d279a1714523858907e6299451484c3148e0cc4303802127c2499452593dd04761d6c08b45538732260413d8a470d32181c305860f0c0217e437e8553135e04243fe8f510ffe4fd45258a29243e4ca42af8cc3146643cc5318a2c8aa709ec52388b313fa0c3c099875d0aa61bf42c4839913021a642e58821182e28a420a80cd12a6252467c83291c6d2526303860b0c1e18042fc87fd12923d424a9c383076e292c3da87ff246520869f0882091670e644c0827b148e3a844d788b314961ffc08448b3935e181c305860f0c0217e408494591ea1208634c827b0dfa4fd451d84c90c0e291c9ed86011496) (ReplayFast.packedGroup 6 0xd460f68a3d27050a8e34e93910e0218d444d89050dad017634e82331132217c8a1403380ba37bc0198ad900ba37bc019803b0546085c8a042a3854601743158dee854701746f7840300660d447118e150076210c10682a3055e384a1a8c5250a4215942ac862f06a21d5c3eb87ac8a33100c272c259221d00ce02e8def0806139470a8033043209648ad403380ba37bc20182591c3e01746f784030ac6156488784610fb645c47118de31b5a01746f784e51c2a443c70d84351c1e0814290852f00663004465820b04a6068c70444e59b5a01746f783cd0296378a151c5250a4e15942b382a51e820a8a271c21903810f362908527278d0ef6290928886c700f439e40ab8c32079c31d866c80bb1c747078dad00560ef411e81f7079a21fc44f805d1c3a040c0558e2102631c1c14740ab9b5a017470e8103005607dc1e6887f113e2214481888311d221541de823d1b5614640558e1f0e1a04c40ce8294815736b402e8e1d020600ac0fb83cd110621542908643143606ac0088e09009201dc2148433182a386a02ecdad00ba10a45068e1f01561c7c70f86431422139470a40ab9b5a01745068e1f0852138c710405d9b5a00ac0fb83cd110621545088e15142a37746df80f500ee0124704863704da387c710805d0c3e1c8c10986490e0a1a443d08e2480bb387c25c8dad005607dc1e6887f113e21f412980ab077a08f45088e150b6e148471092910c663824712821300ba2c8c39287a118260bac46c8c191842307c2e18e19051a1f9460240ab9b5a383c05583631c3e283431146379c1e0ef411e8dbf04da388438092588c4736b40158e0f03ee0f34441885510be0ef411e8dbf01ea0f8603b8003014d0d8e70780ab005607dc1e6888310aa21f412983bd142238540d885b90b6e15643118a151bba18dc71092911c12084c324805d03ba0bac17288d91c320d8c31c85071b7e096c07a83e115522ae41c48aa68c73138c707463783ee00ac1e6888310aa28546ee826d1c12012407f80768c4710a43114633805607dc1e6887f113e21f412983bd047a4a444a98e0904d23862311ce0f0156284470a84e31c42190c38f84e59436213c0d7879b1c260ae471144e3805607dc1e6887d04a6284470a92911c12084c32484a18c3e1c8c34940ab805607dc1e688851206220c474885510be21f412985d9077a08f45088e151b56146429085591c3a17a408181311c3e1e8425084290866386c311840908f236fc390884f015618cc324800303963822250ca111c2a1e84081802b03ee0f34441885500ee012470482130c924ed2098c10303ee00ac30c870d086e2854336867109c601dc27286350c7218dc2c48469026223dc47184a0941b148421484351c3612347d443cd877a08f45088e1521c2186c30c8e23079a387a3f8c64314351c7650c86218a42149c1cb43cd8a4a1484310879b0ead0ef670783bd141a383c1de85250a4e0ae4709837905490ef61de8e1f03f2385c125852114223854458806b079a001a1dece17049601a47128a111c2a149429087a1144e38240f088b1043a01ac6d6800700560ef470c871d1c424a44444887f21c20b2c30987571c451c7638e87f102f620f2513ce170496284470a8213116207dc6d693a505ca0ac47094a1b8a4a148c30f92a4943316e40b64a15808e03ac03b4a11857a0b1470b8a0d8fb6388a504c5250a4e3f22502c55919ed27fe42d80a893fb0d5469449f98a4217024fbc579179d0d5665a8d84859b0b341aa937b1eaa0b147c549d193a23e5484149d19fde27424fac6210ead0d56166937b057a0b047ab435386aa0d4a4f9c02901ee01da4f7ca0913de3ed41218fa693df0934123901a93d30c8c15049df9036179a4e7c0711d691f3621a83fe85e315c417847c38f862fba239c80b08e5040608087cc841320a410447c98ffe1f224e6c5c71d7927064188374936f0934a33440194c210024dac3df24d526ce1719112934300eca29413f903243d2032c13f00c911be9fb80b486a300ec237425784ae0d42358c0a30d61267e96880b493134e3487749858b0e481a240c57b090125ee3ff942a892f15e424b4945901625124bbcbff196d25ce2e392c880cb01f40324965871e448a4adcf5f048e3b424a9c3c7051925267ea81f31f3124e60f581e91bfd244690f8514902b20544888fbb03da3fc2488c1e703c241a240ad0171ff607e47ce41e3902a078ca2781e903e23ef240ac911102a07d40fe8ffc92233e647cb82031f3d078e0f081e703c5235e76a8edb055e3b4a41fc307183d1f3607f80f31e151e260f080ef051622848a388450e5743842f594628e27227c14641c9851a24e40e446998bee495a0c5c6f9031516a63db88190fed116e2bd851b0b961054674427b80da295a05ad361016904b68408a3a822f157c87940b5816a04b408b818f142104b69f9811784f64f7c3db8117016a16a441f8a11063609ec22d8a1f27be1ec42c4869907e60fd451388030f121584096813d243e48d44fc87cd14420e348bc811f0da648cc4ab872b0cae21ac3898a148f1309ec05a845b0b52287c08b883f14220c6c513880327be1ec48748383281a255c48383f30b121d6c3c4873927f2454450d483fa38609ea2d4cacd04f5121647189570b51116e13d848508b514163ae813311e9121656680b50336))) (q (ReplayFast.packedGroup 6 0x2dcc1fd8b7499f30ec475c4ccd882a12ec90091e287830fec5ce418b999a16a20c4d0b70782426a041c083044504ee1db8189227e02d409d4189876e062c06d8571031133de120906299db1edc3fd4ce9a1e61adc8f84ccd8dd202d2493c19d1321229637c80b52329152e8d28c4a8a930a6449382d3114a152c2a4909c996f16543d249479736251c5d64b6b87f62e6a27ccd991006366a1aec7b50b9a0d72256c4bf1dc105161da813d0ee2175427c814516d606242dc85bf095a36cc2ef8572996b07847f04ca19f4a45b227bc4f728e9327e269853a97ab12dc465c5bb0fb9043e465810e97432f548674a01905a27524bdcba112f6200469c47f794021fda635c4b701692e86404897a94032024a07497b9a76203c6d047f79b3e34ea2d1c7f70b46470c5d045a38b4606446b947f78b4635cc0ce8d208b4b1bac1db87f68b4725ec5d0818f1a42168c6ba85ad21c9168e4bd8ba1031e3484419812f140235e42e68c6b1536354c41c8cf11ada487c6bb8d4b0da6131420a85750eb61ffc24288f70b4a168a635c97b031a2e824bdc97b063231ac6ba85e11536470c6504c6b940235e43ff875b193e31ac54d4c9f940235e43ff875b193e352c2c89009194306646904c9f8cc2137c03891e1033221247a98d2098d7033c88f8d6d1a964c442424a01a7b234840c79419174125ee8988d7683cf079c73e45a38b464a0a3e4c39514010d763e4846906ba25ea634c59501112f6e01d9140887f030421f8c6893bb0c441818bda93a7277440489d298d32fe45fa880117f510fe40788031839093e6708cdb1002337a125c24f087e092c1268f2a887f3c34830424f9fce3efc1278eee867f10fc8e34245867e31ac1228c6898d731ac7f04a5594aa41ec7e682c5211932261679044979f3b345e78f4e990f377c6fb82bb1c0531f66fc8de1057638122d6c6bf06fe16b252aca551fb60ae48564a4d9dc63bda155c9ef05562932636c6b90d7a4d4c8dc80411cca4a62155c2ab055e2ffa62fc0490c763cea317c6150efa01322d6c17518be16b4473883118da1af4a3e943b02e246342dc85b30b7e056c3ee91110c5e4d4c192879d09f604ac458872d0072311c489462f98be16b4473806902f61af4317819118ce01b4640462fa8fa50ec4188171192e3154195815b0d661ae40ae918d27de317c2d688e718da268c4d2929518fa088a2d6c5ad0c5e458401d801306ae06a463688310d660fac088806b04161c6c62a8c150c2215742af865498fb31f40e886108b5b443c8b885ac990b00b48f645ad86ae20c42a285ac98fb0fd41fb80b509ee4caa61ac3f7186931ee8bb829298f33a1c81d8c75a5223fd2639ce551e524a447794c6f841e31ba120c241207a093c7804241848609047964c6d8e4651f48fd8c6d02220434029817526921a1c1954c6f8c924bda636d1fb0e46353a635c33f04823eea634d037047e416a51cd47b18d228e48314c69a5be09047e04c6587ea0fdc25780b498bf0dfc62f4c63842e0faa4e0c9c10475318662a861098bf20c41f386bf0d6631766c380a102e131667908f0904963ba24fbc5c713ed315e62b8fcf205e08fc8244c5798ae406c1258fa698af09141208fb498ab1ee43a787dc986b0fd461a80b498933124787824b049e3bc2624cf2d1fd2093483146e38dda02d437147438b961d0a621c677247d0afe62182bf1ed9310ea3c82bf98860afc156904298873dbc1548f6a988330dc8b54c3d83222d1a61dc5ff0ee6517a61bc03b020d30ce3ed87d3186530d627b84b098671cdc91d4c2f807645aa09dc0d502751ea68dc87a88b9316042e44c2d80764f0408987a6982b443c60a4c2b84863dac7ba82af1ed930a66148f6320620aec8134c2998523d9c156902a98530b1c1578f60982f21c42fb8608982b4ac48cc4c13895223a2602c23f049a3c02600cfc1204a091c7884bff9dde090c7d74bef9de23f041218fb097a319d47484bcf84863d325e3c2cf1eda08fc7b14b5da1423e041678fd096a7090c78f4b3b841e456a56dc03b22952b3615087950c0a007411d4acb820603ac7654117822e487a563c07116751c5e2708716954f36d42884a7580da0302536c307018129ae994812a860b0c145e342c3a11e3f7453582c5058642d44498f8894d7423c7ee82ab20f929a63b287f494c7298c60f8c1b100a4ce46114a63a6720c1a063c0c714bf056492f4a5d8b3e39da52bc4e90bcd295615582af1fe5292e5258a55033606345c54a558332292a529c565256d29365268a53208a0aac7df4a53858a0abc7d94a4da0a63ed415c90409497292c0ce818f1539292e57e8191152527fe4ff8850947b17cc9dd4a2783e60a6a50dcd6107f6365a50cc74b0e6d28463648362853700a414d4a0d8b1e15ca4a9cf3301e63b02474c0b524fe1bea12cc62b04b221c23e0c25f020d1efe3df87c1232a4b8a19dd0b70676421246cc1ab035a09ca465c7bf0f8245a4971433b867640f217dc1d505f5226e14c8c9e8c730c0c31c45a18b42469a43ec25b11ce01a2026c04d1999109e32684268fcb00fc0e047578c564b9a39ece8d03e64172392d00b20ae07840f681eb1fba42cc752803b09c51c7629394ac8d234fc405a4639853241ba31bc44f030d070e0e1828e8c67217c07c80b08c4706b429285230d564832297c1ed2705) (q (ReplayFast.packedGroup 6 0x81407a9373207a00a421a8617271e317c491901510aa521c12f8f4886ef418c79680f5160a42fc8af862925323fa4624894f001e13741bb8f8d059e2e847be4b0588662c125fec87f113e0a3a5b5c43108fa185c9bb4ac7888e4cda4dacfa925f24a623c4c47d198242fa320c31322510146320805103951dce9be81748293460c0a4462d9a4634d41fd8d16878b4cbc80a42dd8da608c2115cd4d1aaa13446b74149a31a08ac16e814886b301bc56341939afe01b46d34149829247a48fc9329106a102c85f819316d62bea0c9d329081642fc0c7819917f905260c98c0906b20f140c78359078a47ac85b9063029232a4191862d253505263b48bf50ee6426c8c28149040207a43c48f8c878b418c5c583cb078a0c8c85b877316810d661ac89b51715302609b81929137226c66d47899d5e405402b93488ee70bac3b9901483271e240c990ea8f131e245c58bbd17762dec1ac8389268a1d6c85b8957120e0f2c171908528d61ce415d91bf1f1a00fc4eac6bf22d51e263c4819314f629f41164789937a26ec11642dda7b208ac3c48c09107227542d6931b1c3a0b72604c83916f62ef44ea8e168f131e2490f858b07d632fc1f347898456324483185ad18121e22648c22b0b5a418c54e8c0981f23cb2060cc0901811dce0f681e103d6432c3b98fe88f132cac13fc06d162508ae13f822b22621e224dac3b9272642da3c4c27f04561e244da818f16d706345b58cf116012dae036810915ed26d64da921f265236d42ba8fa9217e286467983c1063632445d28b6b17650f065d383c1176933ce6868b7899230e249a287b52466255c330890722a22e5a5fece0f15360fec54a4be7970e21a45c149b5a65237ba3c4c27f04561e240c7827f04561e246a88e090212349a3c4d44b0c4e045c99493071b6a2afc7d4892d217e432c57d884b03320a1c6a993fd016a523495e8e12850f2a545508661153d08ae5258789136a0a1c8f590b7031e34f451b8a3b19b635043da906317ce433436987011a5a432c068822b0c3e18b43ee9429147a48fa316cd171a461d4c3168d6d1a692f9e69186cd04ca1fac4aa867317ce50a40038abf0c5628e25f3c7390ea634d4092857d26790a1e5c58b7b17722ef41c490b70772418c1438b4106460c4484d49b58f121edc62687dd0d4a1d2c3a886cb13435234452478994961e244d08b8b16f62ee45de8bbb07124d1418d875b12ae257448388c728d6509c39c942916ad1e2652587891343042487547898f6e2c9c5c58bbb06360ca484d427f84fe44c413f93d91b6a487c2c5840b136a1e244d08a71031a1a5c04790cb29362ff40368b0c8f132d943c492ca94332ea45db83fb173d26d66da921f0b16102c5b28a191342063456890b7182226d422b8be7011e432ca4d8b0a97cf26d422b808f2196526c9b58b0c934330444d0906297bb01b458c4a1996ca30443c4d21f1b6a49ac22b8cf284ff4f6470a92f504fe3694682886302f109fe70a92f51c32324485b83bb1432418c1f5832517ce09fc3c48c3e9433385497a8e19192242dc1dd81531c36418c1f5832514322f7413f8dab0f1351a4a1493030f1128660a98a189c3b054c50c931c9c374bd4665906307d60c9414c8c1d210a09fca459429190538665bd8bbd1c2f218c5b44e159c2a0f9c1cf8e171b4e341c4318cc89c2f01b46bf8cef10c632ba70acb7b177a218c8148b689c2709bc083419380da042458981931a45383e0cc8a969c13292c9948e091bdf36d42058dee9c13380c6a8d3291b6a102c74490bf00da3542701c18d15ed33c66789329243e102c2c990bf1a36349c1fd8d389bf30e245484def95f642fa351ce031bf21a8c6a24cf39096432a1c3cdef1a520e1c6794e03971a2f041c48b7c9bf30e3c1ca8cdc9bdf0e3c1ca8cd493434c4c0358cf1243e20e42f384572196212c5fe806d018208140fc81ed1d5e3fa44d090148f133cb4831823d1fd2096c017826304ba3d243c490149bc7063c5dc4afba75a2e12470c4690da612fc47047c98f6a1d0c4aa87c891c3173447d88e112aa2bec24c4ddd83d63e826dfcd1907f63492256c6d309592fb65f68aa900ea2bd25f6c07100de2fb21aec4bf06b936ce1be91fa9b5b20ec994477395b23aba17dc77305f536ae6188a19187d367e34e86d7809218fc0e593a70dad1b5629886d518a5334620a8b1c997b1adc87e8685293112ce23384b2963720bc40d8bc0955f162c1f980b523321f549984847898a1054423914d09311b6631f86d894331ed458d47cd8c2e1f32178c56705e126de9898aae822f206c08b46e98ec62862372c619136d1b8637286e10dd202d43084cbb8ea6428a24fc7b5093d21362bb884c82ff174c0bf4cb38c3e32f258dc393163514162c4850488d704942354cab876e1efa64ac179196632ec6558cd11b2e32526cdcb33100e2cba6cbd30f0f5d343e4048d0e978b0fd41fb8c6a8f7f1efc5e24d85a6522a6a499d28726a5150e1a587c486bf1484499854286b30ee45af90b682cf0d640b3835e98db4d4c1f992110ea61acc63645ab8dd216aa6bcc4b1016935de33a87269aeb0e341c48c949ae702d496e4d6d87f642fa6a7c5bf2709352e1ea908e896702cc259430b8c6a0fbc1854d218ac215c43d2482986464a6a326c8290d0e165473284630e4e1d2c32691349a1b) (ReplayFast.packedGroup 6 0x3abc05d8f2d005211e4862810301622174422885922b20ff4430825504ce3d240858261008e025480a817b03d62b2405b84c301790ff67968eaf20c643349489015195243348318eaf218a040c12a825f1e92042c79e8493158902ee0018479091a42fc796802d01ea02c442e885910be21144679159114622fc86583fd202a01240f59291219a02ec81e93650bde072a1fecf2d091a42fc23c8649041e128421483fd0bda4d948b2903c8177218407a82671e92011c04a8261202a07ac145818f017504c6831818907ca001a015ceaf20c6000c23c8fe9005607dc7968c4914ce03d485f80b1091a217442c885f218a451c422915911464dd42f585ed02624334442826704c23d24a319014826303d409843e198aa43f21bbc70109b90d0e31581a918c108ce226915e845f1c7c1bb40aba0c640f451c936e8003186431d80ab123a247c129887f0396000487041498e46413a065c02d0c2e285477f938e808b4a449d386d880073cb40658429000642fc022844f007a4d2c86290cb02923dfc81e809720c603f4386847b19ee0a3c450889d1242456411985ed0bde19b20a4cfe91892000c85f80452696432c79680cb089e431483180fd03f21c3458240a7a21a1f1a022c003217e08bc02190631efe090479680cb000642fc11780431efe40f404b8eaf20c611ec07a81a900520fcc2148149218a113486580a710ba214c64880770c2a0114867911122a50526757822f000642fc0218ab120c611ec79680f5019616340d4802907e610a40a484b906860ffc45189232196118c1f0870d08462174338915310a644444f987812282012484d820b202911ee0ef914087ff3abc796906301ea000c85f822f008600a4065842902920d0c45183e110ba214c4f980492282083c80a43e181621354147422f9e5a3abc0148003217e032c2148fe920c6312407a81f7045e3fa4870861b219e44447be8731225e05ca1a1c02910be21545d080a6816f00a47fb80b714290cf611e910e845f220c42f885507c1000e001861d00762204065800308521874796906310ae11648658617097200c41f781490bb213bc81e81a5012e00d42e2822f1e9204144f290cd0e021a7431a93910546225c49088cf227a4e3c33483ff0ebe080c39d91fc845f185c04b803508f617140188e3b1c7e462442e8859108a233c8ac852f07fe08cc9c8822f202a0d0c34f90cd121209ac47e833d216d13be315803b0352487412a84ef037e02d403e91d290af418c79690c501fa215c11e8cf727824874865872716d6099c04a8f4890af11f407e803110ae02c42f6861710b2432c8ac8be9110b4d9481e461d80063cb401880cb085205242ec8fe90c3a418c6248857218a116486586e503f2220c442885f120646249c78f49219a04144f2c71b1de9215e01880fd08fa4a8c05840358062453c1fe400387f2032c2148f2d1d5e418c4f2800319ee487437e8bfd18be117a001cf2d019610a48318eaf01ea00c401a90cb040a185c648885d2312029c7a48003012e01dc81e885704ce240c9c790cc992308144908853271e01dc50a90cd0d4301247a4826d202900d679680cb20c610a475789e5192212e407a862b035200c40a48e3d1c7638fc72086570e46487481e8097014e217442c88cf22b24d949c885ed0d3e1a8486683fd07fe190c2e2857706862424485890f11fa19cc49881510e2205cc08f85350e721f742dd923f006a13c44cb4c9188523abc07a803107f2431422f847d0162217442c88cf22b20ff42f69365207a487462fc68b22c92796796906301ea00c47f48c4903ee00dc4f2888300064e6a0cbc03f02e9032e79690630196065c85f915f007a4d2c7f48c49219600bc372888310be462462f8f49218a1e260829272832f032c8318f2d032e324401d8789110308f48b5478980761bf43c490c50e461c6c86590cd197e216442f9159114603e44408f4900a633c4082808a99e3077c14748818c56220481e828f04aa077c0df4cbf8c6a00ec01891891e92014c082808b03be083480a80f9014e4d9c147478980621e2462f885d10b2233c8ac8cbf2196185c21883fc997f1c645f490cd195340f404b93909923065c37e8f2d0062032c8318fe918923024441887f10be227c62f90c50e46432c0fc80f9051d30267f480370dca077c0fa81e12196426c80a861f274a192434a82e50f3646fa0cbcf2d0062032c83181490bb2302490e903d0482025c64890c50a2e143406f81050922029c7a4817502e2216442f85bf10c2228c05f87dd032e4c0c0ef916e9923025c01880fd18be2dac42c90cb22b20ddc9c890cc98133cb40189063029217647f48c491812220c42f91891e92317c9ab90c498bf03f43c480b0981300dc37281df03c2432c80a89b58c3e47521bbc6430436491a065c0cb136a42fa065c0cb218a3abc8318f2d06ee1bf45fec7230e36432c26e90cc86ef3cb48318eaf019643141bb802901ea05242ec850d09222ff490e903d0482025c053885922b221849c890cd09523d2402380bc97fb3cb4757802920c63fa462481f70c3a4384441885f231203447a44a679e5a00a483180f51fd231240fb861d14ce02c2065c0cb06ed2e8600189f286ef418c7968eaf01ea05242ec8377218a145c391871b0dfa432c866820509ba42fc8af8fe918922c165fe86e489bb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c1a0f7d04305b6415a0f4c7910f32112c04741e58e7a07b40f58eaa81d303a40f581e91d3103a674681ef2091012604a81e51f6d00a6024802881c7038c76480e91ca91e267a889d68f030e9c531475f860e308c4028c1a8e9b36046bd88011b051cc66c18d25101235ea395cd291a462004693471f96022c0c4008afc8e272fdc5fa880b17f11c1e5fb8bf5100a2fea11dd49704763112219ca77147e20245424431886210ca36cc781194510de2eb8a4a827704ec5254433886e3a9a218c43108663aaa367cec91e723d1c34f8f368d43187c62140e381c603cc730469f8c761864335924326e119b62908a0c8a1f12dc36e850e8cd31094287463384ca1efa30ec2611ff24d1c02641e583ca3a3230dc20d041613722f7c0ed1e7d17b678385eb81c63cfa046c015001a02320dbc74d036d071e1ff81c68bbb3d441a9452f87d624621e3c3c703c207b47f143c79f3607e480840019fba42cc000900a87170f1c1c58b8c89f742ec7a1932f201913be2eb8ade89d739bc73a44dda6d20f92249c26f07cd0dde16d837687ff040c07a8f2487fb09941f3402b80563aa40788e60878b3e6c79b8fe30c5e3f9a1bbc63b03910d4e5218a87101229e21a8c21907d50cee9ee8a811476200c53e40bd81ba02f4420429b8aca16dc3f9429189f64de203bc4fb010d00a6014807684a70ecc71a423ba2221e92101c39d02e907d655b8ab910022aca0e5c42f1231071e72a80fd0009070e2ae84b6831303d4756414b82b604aa098c3c71a9503ae6da808e81973a448dc87ad0aba195205fc20503d6404205ec05b01b902ee5948b2f10022cc205bc55d0f4902c67438ead1cfe0a34450889d108a456444340af815e3aac1009094815f08141018e98815b09741f340ab815639cc1028fe2815707e40fb8eaa812b25c40fb81e11cfd024e2148510811708441f5405d8c6a18fc808405187aa1c4a023c3f518d500d6214840c805f10d4065402b820603ac7a24003a0c600ac01a90c500a200bc01d862b008e432c3868003047a06fc0ef820d042e4054796824101fa099c7a4852f04a6227414982650311000e8318035218a011c865870d005e0144015800308f23cb407e805d207a025c056885910be456445185dd051e077c0f68203202a426c02b93b704d60b9419d405d8c5600ec12a8267037e3d2410683c4808f02dc017cc491fd2418c01790cb006a43140018479008d00be7f48c4920c6000c0158051011640540f08035218a11e402e903d1e5a00bc07e80b110ba21648a3915921c217b4a09408b8e32190c30f86a5035608548be826d09b901760288035218a418c00184791e5a00bc07e80b110ba451c42282671e92098480a81e10e5501460158051047a30bc6244051806a431483190cd000611e4028903d1e5a03f404b805d27210146028802b00763dfa02ec0bb1131014601a90c520c6000c23c8fe900a23fa401a90c520c64334383805d1e9203c404588c92029022e01a90c520c63fa402e8f4901e24334383802b274a022c055827703ea0bac84d408ba19a418c7a48035218a124c0788707000611e412e90b71e5a0254056885910be218448088a3017e1b3c1c7829080bb00d48629063219a1c1c001847900ba40540f08f2d005e03f40e180b080bb4334831800308f2097c81e8f2d005e017201ac02b017a00ec44080bd0c5600ac01d80031e5a123485f803120c611e404990cd0e361a9405490cb0c2e04c481e8097015e00d442e8429108a022c80a852f0f123d22045c03b0352015c106864f011609ac27588e8826300ac05e8093219a02a4865862b0076000c796848d217e00c4831825504ce06fc7a4820d23120d4480a4093817a18ac015803b00063cb424690bf0062122483184791c7a390402e903d0d562fa412a90cb037e1c040ef821702620d4c11d826301263d24072936c80bb025c02e40bd800631247f48f2d091a42fc018906308f2052c86580bd0dc9052e0018c491e5a123485f80310056418c23c8459181202f631988828177217c05640b795b200aa054c459045d014686580479e5a03f4017893b0dc900ae831800308f23abc01580b7008e43140818f2d048201448658205086e02a47a4825f05364052054c029012a27fca4340519d5e000c831802b016e08f402390c51e5a00a4120810308f238ec71f86571676405402481eb0176433438c82671e92042c04a80a910ba2164422885310c201440e389f3017a0ea426284c3165e3a7459440bb83d601240018f2d0052040c23c870725222224446825310b6215444e80a913e60a4c04a84331e9242fc131914904320622023c23d0c5606a40018479091a42fc7968241005a03d435580bb219a1c6c1338f49008e0254054885d10b2233c43088bf2196190c05e849104ca23a205dc0031e5a03d424690bf005a11e41bb90cb0e462cec80a804903d64a44444888d10b621540548077012610a495687bd0fba111c7c6814b213608643cd8696816f00ac7579063000611e405d90c502063cb401480b110ba2164422885322b20ff40e590cb040a10dc4f980b70d41072e001802b20c63abc05d8f2d005211e4862810301622174422885922b20ff41ff903d26ca17bc2779015009207ac0e544ef8e32190c352862b035209b4107917d09bb441c23dc26b11d10ffe001802b20c6) (ReplayFast.packedGroup 6 0x11448c86450cee188c48c86bf00d2094410f469b9e0e3bcc0f08ee68c8b10fc70589190d7e01a402283ff043f4cdc9b087cf1b61068e10f81a310ba0faa1ffcdfd1c5209346e5421f87fe01240d1861f008a1aac0d687070cf6087c31fc60b0bb9087e022861f07fe068c02487070cf6087c3cd81ad13cd14be35581ad0d9623242ee90fe87ff068c149c0450d5606b43918c650c3e220a0d1c04503460a4c1ff888501c6124613183e687ff37341f342938346187c02286ab035a1c8c63282930cee087c3088c5500d50f661ec849120b60ffc754449181ee03f4746442f81f2112a149c049034601142d686bf03ea0a4c1f343d99e0e0ffc72a42938d56361c04e80e2834701140d689190676012421f86770d42188c48c86bf00d209449b08db081632ccc4048b2a812f068c04b4045808a02c49f382a284772f1442f41e58ec61e248dc41138076214a058c04510fa18ac0d48c4d0162079401d89d517b6085c3d3874b02261adc06586010bb9079643e8045016231343158a15017e1c1c112832303ca08ec1398c4d24ca460c1dc423b84ea21c413980cd23be0ee20f2ca1510fa01140588c4d0c5606a410181e50d921adc62283f3156246e411d921083cb21f40228c4d0162285410180bf0e0e089431581a9119245ac887801303ca1ad448190ff23721e7432a9499084a2442101c1c7127624020f2cc4d147a31144a18202817f079405f8ff881630114626887d016209d414986c907b2086c346867b085e301c43e8045189a02c414983d904361a3433d8111085f1b2431582030a2e182c0e3893b10b10f6643e8ad901620114626870710fa18ac074839d0f3647ca149c0b104ea0114626887d0c5606a403493c1119228e40ef82190d1a19ec10180df01a202d465d90ff1562143449d850d0e620a541d3829304860f5481743a7a0b211f482d42958a1a3c8c7928d711435080e31581a904061c0c7a886b50a2e2482101c1a912020d4c0e390ff0a2d02c6022887d0d12264a022c87d008a02c463182a2816302c443e8045007628548b58189a1e61dbc3b5862b03521adc43080bb9ea21d2452140b190fa011450a862b108a246204bd05f0dfe4172022c0bb012e01143ef80b1034602fc13a8a6321e61f7c43e862b0352034405a886123e21b5c03440bb808a0e9c04b80450fbe02c40d180bf142a228c53180bb01ea3a1c14a8eaa81633fe480e905f1d1a41740f286ff1b3d011604b8a1510fa06a448c83bb008a037c05880bf052606240d1c7050e16431a0c4c0bf03461f1a05fc1e5017d02c613a89191ff2079453680d10192089405a89f0808b285448c809710fa18ac0d488850e7a077c112806b18aa071c22580bb0e0a011436486b5182a45ac2ae855f2789025e50a887d0162025c1a8842e812f21f450a80970162080c0c480df03521c4c3db82191d62449c24884f1016a0f64430806905270a4c382903b04863ca2101c1df085d0626058809701be28547fc905f1d1a3c1c21781df270e223442a80290852213c32290f28163285443e891901620d4453640b190fa18ac0ef8202812f025c43e83511509025e29787df10fa2a1410c81df142a18ac0d487b721e63ac43b5818901621c147a8903b1e52425c05d869b012e090c1ea8e5a8163228c53180f51d0e3a6412183d501611246879856d0abe06a4632845d10c2443a0c4cff9203a417c74688870c7e4e1c34e87031ea2223c82d86b5120a144c24886de81770624794404592320eec44285130922011407a80bb016114be43e8a15150a08642974a85942a21f4217873d910a24640e383bb0e7a2214225827d051201a43648513092203e4022484587d6085c10142a3956e21f205fc0bf1cfd0a5604b82430545068e14a80b11142211454290130346431a55bc62b04052a169b98c7485270a4c450884518e6090c63c40e981d239fc80182011ff101167948ef31df6395434e804494cf2b640e3c1c71d1a3c1c07b905a8daf090c34d8ff520761b5c7434a639e523bcc77d8d9f1ca9221e4438ff894730d5c43e4a1593e621f2506c1050e4d1f1e78387c71de527fe07f8e5493e71afc4f2c62b10e205d24c9c6bf06ad25c668b84bb1a59221e80e905f1b3e3a321d3c3a704e51a068f88680910b221c442493b92421c0e381870f20bd248682d8705218502ee05d80a50e99247600880230255240e35a86c321fe46e405bc0b70ca9240695d8b28919f463452548c98e964742451caff165e203c59448998caa3a423afcab50ebe2aca44bd24921e5222631390188ebf201455c473d8ebe1cf203bc03900ed11565e58454910f02ec402880b1665221676f8b2a910719d45e889e6878f416c65a900e812b0f1c7fc934720b9012602480951ff121863628ce888672464219873109a6358433c885f9d22279a389c71310be20344088c1a90bf30644078c1e8e0f1c1c42f8811100e307242fcc191012308242ccb291326216242ec79b266d216667492ba90af138c0058b22815f02bc82e9049040e3a32055c0ab1f6e3a340ff905c8427084c1f545ef9d1a3cfc824905920ba1e0c642402b805617bc7464853a6f22b02420c21d07d520fe6c383e68d031a043f947c7a1ce39549488f288897112c74645ef8bde416a3ccc4290a2d1e4602a892a8f0300eca40473d97ee1e0441f444b81e6)) (q (ReplayFast.packedGroup 6 0x47242788abf0146523442f4049808a02a4024875f17b6038a024c0a90c5601240e440a9815203a60748000828307943d2874b0f123a42074c3fd10f901260548095008a000435293890c8645f437d8595083e441c50081e9047203a40248797035248740e087f104e2002c0079251074a050211cc0010d4a02549c48643008a1bec8be841f220e07a4071875e83d3187c0a480a3096216d42dd885f0fba004478981e8815301143838077008a10bc000823901c602a4023423980021a9402286430df645f4883842f0e0e01240a48046812b000448d804514da01de55b8094806300c4a32847d206e1ccc807404780ee10cc02341c9812a02fc01d8842808b1afc0228c2f0471032e77688e7012a032c12581c90efa185430e8f3e8473000403488e70d4a188a104d03904863c9a022c20900021c64022862b0352264c112806b18aa1b8a104c0010e32088c05f8069008a1c6c35286b90d7a16b44738eed07b206b44b681f5155a08248dc8a9b0c9a3ea4555843125710116000804504ce285211acc2f10f9087e0d4885e83df0e9c78341a3a1623c8423e90ae81cb0ddc1fd897b0c5901164f980010e36028c02240cb812a128477640b182b22c42053c23f2069028e1fa83f71af1011635f86bd0d72000438c80450446088438d86a50dda1b9c43e81ad0d621b8c91f80a3064646e474886e90f4a2b342b08239078e0a7494a40a38a4a1ae40d6923f0d7e01a435e8223014601fc03c8251035a029c6d840a386ee01a404680a500ef15bc764404d8d721a9442f404580021c6404a80450dda02d435c86a5035a10fc373885e808b000438c80950d7e01a435e86b9087e1c6c35282450dda1b9c05a938113a6217a000c00127b2000414d85d5008a013412a91af0f6e0ebc6d8404d800201148d782630002011403b81df178a1aac0d690f310c247c4034861f0c4e013477640778526000462681cb012a1c4a026c04d0efa092a02ec61f0d01011e79f80e720b500de0d688970b520fdc131804680030114355800100ba095403b8037008a017412a8c40806f011402e800104aa1aac03b804500ba00041499165006e1aac0d68bc5089245944428c6301c501760008037008a06b40588223044201ac02e80790146041463293ec8147000405880370442088c02e807900d601140d68bc527d901760518293000202c401b8221064a01ac62a8097063e05e402283bb110a032c11e8095046a098c15080e500ba3bcc79082db1e2903960f78ff88197028c0008037047a0eec04b823b043d02c601b8293012e00040518045012a06b435589d714da02c42488095060e025c60c823d07761b3c10f80e50ebe342c5a140a38002011435580ca80ef027441f4001808a01440518293123201140d686ab006e025c1a9807708960c8c0ef82230cee1b2439881a3020a08f411a80d104c603344a586a3000212ec85841a3846a09e493283b8809b3bb404b86130c4e092c0d181c91ff2013479f41c9849a0f12051c045035a1aac01b809705260d4c48c8077089610bc051821706a1028e1498045035a1aac01b809706a6246403b844b0162088c0e4809d00a6115436286c9237217aca4b80a31d221e922f5c6ab035a1b148dc817517be48ac5088595264e1e942108e9088ab02741e392ac83930a4c2178045006e025c22581df292a115411e86cf01ca3bcc7738f270c320132072c0e5039115be78380f11e4911561498919119201a40228037035a1aac04b8353089610bc0ef827904a20ffc77684e712061f3c22a8db089cf01a436587310c4e0294250c1a3049511561d68a4a88971c1c04a80bf04aa2b6a058c571016111261928077911201da217c90125762bf44038b2c80a309543158f7f10e2003402843c7a85a292a1bbc72b13fa200c4048d7c86a3112c21789fe851b005496641c9812a3fe47db869f20b9017614688a1228e01743728f9b1fba0ddc7e2405da18e4044859907f00ba0b6c0e4423b81f217aa0d1cef30c5e3b22065cc5d07cd02c62b0856f11321e92051c655089219a2050caa915722024559407781961e9a01bc045006e01dc35e80a106a24592050c2550c3e2464297867b22c901de022803717d248743918111008a00dc90e86ab04aa01dc8b2821907ca22546c3407797d21c8c1ec80770d12023638f80b11006203c596407784aa187c0df800d007e01468ef92ac806f068c01b884100a21b2402881a3006e0a4c03b808d04761164286810509420fac323879b17a902369a58bcb1276023203bc1a326960a4c01b8149127602349a983eb0f3601dc8f9408d94da1d3434d83c708fa2d12028c1a3006e2104149861f008a1aac36581a3006e01a41ff8251035a139c02880a3014249c422a86790119115622a869689cf180405a84e70d2510ce07e80e51e890a4e35f867684770f9ca10810c843f3c1c7948ef30d36364c76440518d5620fa01bc1a30c3e011435581ad043e00dc028867b0526041411d42938cf6187c632885e80a300dc0d182930cee1b249a5861f0e0e2d1434d805108b2143408286930c8e12dc2de93fc80a324ec1e3847d0e6100de0d182930cee1b249a58045047a187c355814918ca24ec4808433078e3f8482d90b90e0e00dc10e887f00a2424a219c73109ae10ca33bc0450c8b1aac311c17126c244da149c293043f) (q (ReplayFast.packedGroup 6 0x2be0e4802f0e0e24640a58bc5000206ac44482090f4e02bc02b878110fa1aac8dc87ad26f200e41ad864483f307e425a80ca841322245e281ab0c921a4c2ca823b0d6e1aac59d887c8393000405681c883f3416c7f081f9218107be35581ab0c92217c48a41c9805e0a8a0a5c02f0002052c38d810b04c22f6c43e414b8002098432786a5035621f4315814b038f070448c863f10bd052e000826b07cd00be017814b000104c64b884cf097a344a053cfdf014e4162017c1c7000200bc106803780d200c632288e6805f00bc01881c707d601a461a86fd03be037c08592cf0e461424113915f0bde011401b86ab22be00040d581d104ba0d0c024813101ca42f485d9091215e1e0c0a0c7e31a8d01162f78209008a05043c183d518f60722072c62d01ca079668e88011a35072630b86710cd610d431a8eac808b011479141c78d7e00ba0a0d0971e364dcc8174045a17a4dcc81a402d805a1f32018c00104c221f401780010e360834085402f8062011400091af04ba00bc04ac20b10f900be04a800100620114879865103562f143b590ff10c201a42b6855f0f6e357c8d78c4d01be09740a086cb08ea21f40ef8001041e0834887809708c217bc065850d1d5242e47a290c1005e430a0a0c62b0c3e189c0a041c18c9e06ac37c847a808b011401841699b7e34da022c0010c9e1be4130826b0089050636c8c56812b4f64018c00103a20254018816903562f1448c88c921fe050443e86ab0a5e3a443418629111203a44658211096e042c36e850c828306ac5e288c921fe18ac107820d0416184408586a9221e05020b4c00100622f140e781ab13e20faa0a0ccb124ce5002018c00104c200c443e40e98aba15b49a74095800207440d5809510fa1aac130825d178a03a448c81410092052e10881068283085408340e987ca0f8403540958002083408340499d221e9a018c20b041e18ac0e881ab0d4a186c48c87a70e9608e2000c03100021bac0244077808e116407140498092025403b8031000205a4000803111da03a4315826510f903a600080310092052c0e38abf291a03a40a080470382072455a41418062012400086a50a26525c37981c9028103a600080310092052c55f948d0d4a190c0748001006201240a581c70df2144a0e3c001006205a40868049012a071c03bc1cb00ee1c4a0e3c049006200040a58169038d052e36186c906ae052c43e41c7800200c43db91ef000200c402481c70d4a1b14a4686f913421d2c0f241c7a74645f20b4c6f90dea09bc1338045808a21f20a5c6f9016a06b431940e98146217a065cd711ac235ec25d8d8c8093025401880010df21bd407480cb0292052c2898049008e09bc022414b8dea1be435286c30296011447481ad10f9052e364826f04ca08d407141499146052440592be82932bf44068b2a8197000401886f9016a1bd43db86a50292052c3fa80450ed621f40d6826711d243f430f862700d20704065414b84de04320a4c00100621bd437c86a5029221f40d6826511d21b0ca0187568293000401886f90dea01141378c410d925012074c00100621be405a86f50d4a23b4132887d035202fe315885e812b4f6401840838eca32da024c87d04ce011a022c6a5035218ac4744031809200c402280830002044410b809501060434022c0e9009200c40418001008a021403f821710fa1a9405f86c90c4502fe43e86a519824d4c31193fd02960d6a022c0e9009200c40a4822326321d5c02280010d4a05a425486fb0bfe071c36480be838f02d43528abf03ca14343ce8753156232f20b4c107010500c602281c70292020c074804900021a94444822504421e9c9058079010a01fc3e787530e9645746168f7f047208f4364864b0f5a15642ad85610436070439881ef0c02037c0ef86f7051e0a5444e889f10b600c413780cd09560bec0d18169071605e2018c4fb08fa00c47a2421b808a071c0a48049044a088407487a7185a1b2400086a51112482c3a582390106021437b850c838f03a49f38048829303a402493e70291046e08d87948293011400086a50c860124074861f038e086c43e81ad0291071e022800101061a943218e490df50526464822a810703a402493e701d2012402280010d4a10bc041826710fa06a4315814900a6085c01d821b0f4e1d2c11c864b18d21eb20a4c6a5038e12a477a86fb0a2a123432185952931020e022842f01d2000435280e3008e020c36286c9291a0524a4b85130dee18fc91e4083808a10bc02380e301d2012400086a500d22324117821d042e21f41ff8251035a091436184890472180437b864b0a2a020c03e85950f4a1f3c2e081691b6109160248045085e038c00080e9008e08bc10b8069043a3bb40ef86a509ce0a142f6422f911208bc6168220845f190c346822f0a5e21f211dce910f5108e62ee885e8457177434140e981d2011448c8493000103a60228919009208ac631804501d22462115c04501c6041c44240bf958e05d2024c0010092124c024804500021c1c04a822b17b602fa115c6a50c861bec06884a914ce10ba04ac26710f901260248095186e450204ac045012a03a438341c183821c3c384905c812b025403b41e9a47e1cdc87e41e5816a14348dc8cb68383416c38590c081534d7411540958092025402280010d4a187c321917d0df6) (ReplayFast.packedGroup 6 0x2e3a077c0ef286a4912077c0ff01de03e4726406180c2351a10dc18d17122e3c83a8b848143349c0508b84842b03d40818f2e81e703cc07c80ff1cad084e59c939917c503ce78480f31d1d083e5818ae516022a6c32f919c8393072407c80ff1ca50836a3f8b0084131ed447842039c062e120fcccd910c632720fac1a5275632920f7c097160507765808745153507360a9849f02f9025e04b8a9283972e241ca8cd8834b25940d241c99d1603cc78241c789be1984038884923c107062c2849c834b4e545b041a3975e0f049114189831e2dfa0b3c38f1bf1022e0c7808a8297063c5d24141831e2f0205fc0bf1785044e067911f295603f446083db07062c846ba40fda2f647dc64a8d750ec248bc3f68cfa81ef063c5d340e9831e2efa072c58927ad038e8fb8178817f2edc67f8b9e815f2a8c0558a90815b063c0cc8a9e81570e247ec40a78eba04cc87b40a3831e2a8a050c06d1c05025e1ca8ae4812b0494216408b83322a8a043c0f101fa393203bc0f71d8d01865c8806d1a5101260c78bc2808f0664022c18f154100de5c380091a3d00be5808d1b09a6349a015c06f00ea2c32001c00300030004015802f04be0a8a017c02b0002097c02380010056097c04a802b000209b41348037005e01140e8825f10fa077c000820f0c56012437e8001035616a435e86bf0d660cec046837700d218441a180a50e522ac477d8f271e463ca499f81a50d3a0c2a017c0010056097c04a80010056097c43e800103560744107802f0226004c4ea402f8002083c3d3802b04da025c13487f9006e01140e881ab06a61d4c3a590ff005e080a01bc001006e00aa022c0010056097c04a8044809346bc48c4045800200ac12f804701a202d413481ab008a1efc3158624808b0004015825f008e011401b8919009227cc1134049800200ac01b825f008e01140d581d101a202d448c923b18aa1afc03486bd039a09a4637868b1282029c1e180e4808f083443e4045808a0004015825f01290116000802b04d209b43fc803701a202d406681d1039a097c0d58889247e011404b82270f4e044c024874b0d6a1adc0b3910f0e621a8c658850d034501160e6825f18de21f201bc26907cd00be4bb8c44805700040d5802f0056011c03080e3008a00dc35e86bf010e01a421f837704fa029478340378002246401b862b277e1adc0e0818880c302340438148808f00040308045008d018603b80450056018401780e327b21afc05581f480ef0004022802b27b200bc44280e3008f2f6c0564045800200ac030802f03560114106821100ee1af435f808700d2022c1f2808d06ee02941f280471dda3164783871b267e0a040a08f288117097443e407780020114106802b00ee246443e826104ba46ba03bc00101160116000802b00c200bc0d58077008a021c071808c810f1bac5e28896808b1acc35f86bd03a206ac022820b00d621f462a8261178a48ea022c0e300d21bf40e881df044e13741f28bc50e4e09741a18977008901de015802f042600ac01793d901c62212026c88923724612015c001005e01340158057010e00e40ba402b80c2013401580770146038c5e2802f000206ac35f8897014202ae1ab80aa814701dc0268001132602b203bc02b005e03a4071802b00c2025c026802f156a2ca4055916504ee0e940c88a9e80570134030802f0002193c13080770e361bac051802b015e0284055862b0d4a087a057c00125ea0774005914110f901de000864f0d4a01340d58077003617e40ee81c125ea18fa03bc00104c2193c35281ab017e21f2026c0010356018402680af178a08440e8820d00ed02be106826110f901de02486ab10f9013600081ab005e01840e88077009a1c9c5e286b90d7a1acc63680af247a15742ca8fa90a1d013603b800103a206ac38d80a3009901de9f3802f00ee03a662681ca80ef000413593e7005e23b40e54061805e00040d586490c3e071c0308719178a03a40a5869500ee07e20a5c06100021c645e2814a81d301840e380012052187c35986bf2762002c00a81bf138221f2030c1c70002192448a861f0d2600bc0d5806101d22f142a58077085d03a632489150c3e1a4c2ca81ab0d4a1fc49c481c104d623a431f91b924a20bc407440618002071c324891525ea01849d8801b0c92245430f820903de215c43e4061a762006c32489150c3e1a4c2ca81ab0d4a1fc49c491b900c1071e0178001035608540e481c70e321c8c3448bc5005607e644b808c838f07240008215005e071c0fc821381c605220fccbc50002085430f8649005e06ac2a581cb81c610ba0e3c1c90002187c32481ab0d4a071a0e4c2130001052e30f81ab0d66220a057ce91119500de2ea800127b21edc9ad80370536094c62690f30e26072c2af80ab00ae311a01bc7b727b20004352826b038223b43fa861f0e261dc49dc80aa805f00bc0578357006d044e3598048815f1afc05740ad815a21f2074c1ab0c921a4c2ca823a815f07240a5802f000202bc8d7825304ba21f46268189229643cc005865103b902be0e4814b178a00bc00081ab12321c1c057821b012e044c355916511920c9c0ed87691d22184487f934f119603a42ca84b70a1a07e2089c001005e052c5e281c9123202bc10d887d04ee0bac083805703ba1944089421b8356192430f879b13cd)))) (q (q (ReplayFast.packedGroup 6 0x8ec88f85cf025e04943a28d11085a1d74a1e4141a832050c0c680a5171a2e3c5c484d90b1204943a2920315aa11a45f34113806e0e040bd802f008a50642ec85e11b1647e4898811315ea2bdc57c8a93153608340ee8b01025e05044e64113828602940c68143170e2e0c5c78b8915f613042c38112828706345c240378fb24ca401b41138e8a442201bc199022644c40c787d9005e00dc4968045070205eca0c8143176a2e5c5d9880d0cc20a0c83541438fb201140179419070205ec01b836502860c4409285e7260e045c25c83830d9a052c6a98947028a230c14183db101a2e7424b8bae82972a8454a8a9f101a33fa0a2c5c711b619cc07281a2828750642d1814b0506473c9838383031e0c445d38b930e8a20344624037805e0114a0c87d90bc2362c54d803722621edc0c7851b15422a6454a874501ca172c20a853111d614143668d5f151d05063bd845a82271f646da40fd831a2bd2071c199152902fe1fd8579082a1b52051c1251a6d0286961865c805f1f648e7802e806f063c54b402f808a1f6401b80a306f20dfc017911f23d2487c6a993290ac202844fe8da1017e35aa050c0a11a72201c6ce40a181c6447c09280a1100e0bc407bc4971a61028688f8d43031e529c05040e39a4e201c6c0402f8fb20114017803706fe028c58b8b011b3647e45868d851b36049414e940b0bce487c47584f30ac248041cc8b1e817f04946d484971b29028e3ec8365008a00dc051911f23d2487c6a993290ac2179c25c837907020dfc0bd80bf13fa36846ca8d6b024a25ba05fd11f017e038c69c8d5d1b3a36246cb8d0081c7447c05f812501c603dca05897311d611a4698818f01fa0a3207bd11f1a361904141818f02260a32071cd43294e03a205fcd271b0203dc18882830225028e017803716660de41bf82351602063c8fb8aa0806f0dfc01780450fb2050c1bc838102f600dc051911f23d2354c99480bf13fa038c69d8d451a3a34cc092849681c720340a040bf8eb6200c3ff8b8d1a6e349468c8d2f025e1d1422d40a38fb20114017814306f20e040bd80372652028c551818f1605028e54d85cd0eb6200c54981dd044236d40978125085a2bd201bc0a3223e47a46a99329021200dc4fe80bf178100de07180371712094c5c640e38eb60c4413693450156255c6e88bb281471764a3f93290b120c6454d80a3024a1d143ad94a301c5050e3ec921f02b215840c180cd0fb2487c2b08159030602cc0c283830b2201142c585750bce00bc1b28a9b06f2050c4fe8b0315e60c4c2e381250e8a15248fb8ae282872a6c0a188030ffe2bdc57a8aff01ca13cc4758ccd15f1050e0a18221041d050e54d80e320ea2a6a071c29f15d102861468bbe805f0dfc3ec9329033202843ec8db51a36037c022802f1a4e34e41fd8381000e0494052940b11de237424140a18fb24ca42c48199008a1f640508d291a760c64072812511de44846da8d1d00e2134c1fd86ad158502860cc838101420de402287d90eb61ffc0718db50286134c0a28cd91a6e063490f92e11712158469590e91cea11a420a83830166126c47191f72376197464e41458fb201141bc819901421ffc07183811b6a050c26980710eb617342c483fb063203943a2812511de10b489086ac8287001c2c48d1519a60c643a281250b8e22a464c818d23ee2e0a071c75b0b9a08ec2d18d250e8a04948fc8d11085a04cc0978c9b23ee2e12050c19906f2037c02287d901420e0499481431a76487c2c880e31a39050e3ad821b28e647dc0fc40e3800e029407140a1808a1f642ec89fd19aa1d6c050921f02b215842c581850b460e0c8ce8957120e08ec8d840e380e20fec72e81871e6101163ec8cc306fe0112057c18d177d01163ec91cf01c601143ec81bb15ea161c580814504422be42e58415015e0a8c54d81dd024a4b6457f84c50cc2045c36681f5087a050c216875d28b22b4a057c1bb15ea2c0c3ad92d915fe12143ff9310808b1f648e780e3052602bc022880d052a0a3a057c29301c6011407180af05462a6c28d8293028a1f640dd8295031e2a5454c82870b9610541d49459151d02be0718293015e0a760518803008902be1c0817b06f20a541478047063602ba071c7d901c60664149814505460b6c89884df00e206342c38b8f170e087c5c486610e8a049414e41f591a62354900867303e90bc668e87ff1a350b6e0dd945085271f642e885e7243e05642ac82da83eb0a4c24c41458fb2295a071c0e3052a0664a2340ff96be07d2071c7d90376179c90f84ff09d2162c2c980e3028a05e409981991a8634646978d3701fe1d742e5854c81c71f6490f85930b16179c27f81bb0332350c6a28d191a6e03fc3ad85cd024a1d14216813301c50b6e24491b485471f64994429d930a21242aa878a84a70c6436987ff04a50a563ec92d88527167429a428f831e2a7a146cb7f173a2ebc6cb8ba6850b1ed41a342819b86091c6f9427d8dee4c32136cb7316ea2f245bc40af831e02ba135c05500b24462130d16b13dd09760ac825d0036254212ec15912a20a34005801900a613aa129c5890eb611ac3a28a5c849700e498541a383462e9a122c1530f9108ee18c8d2684731734517423595e2218c570422f8632328a115cbf902122ce2110c3191601087e18c8b8e81ff0c646a140f9831a) (ReplayFast.packedGroup 6 0xf520ecc37d103a03aa0c9c37d032620b4075419380560df49d9802b1822064c0bb92e8832700ac60893d902ee00ac6d981d903261b241f24193832a064a0ecc19327b2065403694610d920ebc677419386fa064c41980ea83274f6401586c91b6605dc13f41238eba218c2358b7881d700ac1f540c393a21f1416640c18cf6483a050c5950529019e3b3859523ad00ae1bd802b28d24ff40ad8067064a20b4a1483e70ea60e5c14e406780564ff42d9837b291a51a4932806700d60c7c06094290a724f6497980a127d903069b0837b00ce0c7c015806b0d9226dc2d687fd103a499403792f927fa056ca46944d25e64fb40c889c9134e218c4d5406f871e0d0c075406786f644043ea881d10660f7c3fe802b0d924ff40ad85b328d2047c1bd948d289a16b4932936105fe1b141ce825b00de0e3c06080eb0f6a0cac09192f901861db488692dd1ab60764083820f0d2e0d7c03386cd0aea064c5dd8da31ac60e54332872521aa0b2c7f541938eb61f9c4ab890710d61e348d4884a824704ac9968039020e044405980d104be12e47368123177636646c78da3048a35f2091c75b0f1a300c49e8bb929222eaa075c193177901be1bd802b28d25134a4693fd103a4d84362839d04b620cc1ef87fd0d92054408f85ad24ca0bfc1dd832b00de4be401c8107022202cc068825f097206440758bb517860c1c5df40eb809e03ac0918b37167a2d1c1ae8b3e81d739b414f8bc108e62eda037d3fd02b616cc93282ff0256030c3b692dd1ab6043410784b90d9a03ac0378c3d0eb6064442593bd167903ae2c1819110962e9c5df87111f4a4c8a061c01b07e602d424380d12692041a037c58327fa056c2d992650eda4b746ad810d041e12e436680c30eb601ba061c191173e2f045d48ca1287d0286396877480df01bc3da87e712ae241c3c68191109501be18581911d0217145ba402b86f6463435f802a809f17142e185a280570dec9b093d900560c841928839105a1b24027806f0a52163c3a993532422315443b86290082103403a89bb0336259a037c0eb05f62ef45a08a9d16d22ec4061806f0ec2028449242fb81d64f240cd8a8f05f6218a075c3c71521013e01586c9105a20e419093d906f64d8411e804f0b1e1d4c9a9921118aa0fcc3148041081a01d40c88ce680eb1adc87e91b92665013e0c685cf15362b4428d819116262bb45968add02a61ed4097857d0ec20d2432e88af116a46ec3a1887911a2255ca44804f13b500ae9ec9361005601ac18f86c9262601d4075931b03362ef419f834390c60f92075ca91154622144318a8e80eb063413f402ba7b21b240158075262640245b288330b22115c0758fa910960d0c1ac8ec51d6a28641e087ff08562e941fd8bb286872a8c5458aa1153e2a5c54d838b152901d601586c927b20bfc03a8343177a2eec5dc8ba316820cfc3ad82890cc6162426c921686870bfc9ec86c90056066c03a429f8eb63a0203aca9d15462a2c5508a9f152e0bec3ad866309aa4ef2015c18d27b24d8417f83fd0bb24c4c8048b6510661b2454d85750b22115c25c80eb1f520f840158aad296629d2015c075165e00ac1d2407580ea1d141cc4075853e0d0c3ff8b19161e049403a8ebe8687300c1a143e195e62bc457783e115d10ff69ec86c904ff064413f8b2a87ab13541ea43e582f22da46658cc9195e0f863ff806c875f458c0c9427f910a09fc54e438f9a0a0e3c1d743d58b8a48121e3c19b16f50f169948bb4875f341c5bd806d19dd0d263da82990ec20d2432e43a9831a2df21d3c4fd00f50e9654d8b17161a0a7c4364399962a2c2c333807502cd0e3e68387ff1a110e2e3ff94388617077c1854349915e22e41a443538d3227d21a8c041253107860f083511ffe37720f0c3511cf2078474243519d2a3ffc7e043478afa14d2060c0c11681048e0918c0a86872f74551433f97764f2c5de430b8cce2f92183c0cb175d0bee54f8805154505fe05a899f02fe2f1216dc4cb1a5d0a8e3d08912853f4dac9e7429da8da041a14ac767244d0a4e26d86611d010a3e25f88ba82cf171c73440bf897602fa055c7ff0155025e0b38096851b206444b41ed926e18da065c8050e2902a605480ca838b07b40e241b78ec606da141c02f189d09b6017817484771ee43744235805e512a10dc3670a91083e5e2898883f3175c52941f5858a2f1a0e2c70b0c5d06ee3978bfe8347071449c40d581b602d406a4187a55a239a000c7fd0001061640c87db0d721acc19f414b900a2e420a2c4cf15e9050e51f880b1489030e1c9839516d102062848081018505060c78ba28227278c4f0913c81ef30046028bee814f193c39340a3833a06445c840818a120202022c58f0f4900de0c889ac805f0dfc3ec9329006e0e040bd8379005e1f640228113226250640a08143028a36d40518b011a72346c6a18d53024a03da051c12f1b6a173c00483190146052c6a985e7260e045c25c83830d9a06146958d1519b2314c47194592376029c64e41858632162409785cf024a1d1407288ef224206141fd8661222e10b20c2c5c719a622a4203414b86322bd454d81dd09a219842e38125283e154466240a386322bfc69b80a31a32354c3a2842d1a5e1dec4e6414595262e345c78b89223e354c3a28b83170e19844e64143a8322bdc5c28d270b46)) (q (ReplayFast.packedGroup 6 0x1dc44cd8089065207220c5c7fd031502ee3fe80bb03174ca4096417fa62604b205dc2e10c0e182c30786010bf23d440bf80bb14f220049ec8a8682ff02d41fb860b0a46183c1fa85f906160c343db8a410dc2062c0bf8248825b04b413d819f041206344c04209831e04b613d8691104204b410482e1138a26bc4dc89ab0836272213dc37f0d220084009802b000e17e48b08186848300ac00386070bf21b2c4188240833f181c2fc829f033e00ac2d686ca833f0a7c410820908de067a096c31d060e08249f0812d053e067e190827a825b1edc05a85d30a460fdc2e093e1063a0c1c009801b033e04b4a19432186420424412432185c206444e24241848233da13dc2e114fa09ec4de431d85c2445411a430785c20c72104c3070ffa02d4970830b061a4f84183830b061a02d435d819f04110c36170833a86171a440098025004217e400d802b06fe38ac8b0887c860f1ff417083070616296434886c91442026418680bb063f0dfc1b58000861b295c05a430b8c02183c30585f90c0e3d4405a87fd0616295c1708a5b101a28b2185c0b50c0e17e401585e709d21b2a183c7fd05c202d4303860b0c1e18042fc847906163d44434868f1aa60c7c183830c863f1804307860b0bf2181c7a880b50ffa354c170880d11650c36009801b01120b841f98a47146628a44c0866107f6273a185c47906161ff405a8a7914e621a452883fb0bf21804170868f15061ff405a83f30026006c6a98997011201c475a87830cb23a6c935819914850c2e17086070bf2176405d830780561b2a170c2e107020c1c14f830b0c0e17e4365430b860e0fd448b80b4860f44c49f58307124e2602183d3eb03321e4a124ce93098e25aa120c24104923c42170c3f326a647d40ba42cd805e05c2154c3cf00010a8e1c0809885273ecc7df82bb1e9d067e149896b033e26f2149c3e90fc10a2e1e880008413260443d8a3a8177181c305860f0c0217e405d40998552001e1458007013208240cd8ace84135044104428b854608261048099033a30e2104c00726fe02620bdc5d519f9044e166810680df0c8c96a40698f6e205c33f400784121f7c170828b000e4bec04c8191169605ec5ad875b134626941458007022601bc034837f0b5a4fb45ac831910c62d241838b510b8a0a4c2998b4e860f02640c8817b16b6044c03783190516001c2d68b59134626941bf93ed0eb610040ba8b4f2542047c26d857f10924bcc962417b851605ec00342098132066c0c8828b000e01a4546815907420dcc1048aba8227044c154c0070517067404c42898eb647020bdca0102f5044e183817b0226476c1448a8c822705ec8ed8113169e268c034837f14020aa45ad907516a105ee9b0817a8513066c04c417b813205ec185817b0fbe0c1c1708b4882f7219c04c837f02f62af40ca918d169505ee3ef809905c206445a54113a5f60a2408980990b8601a40bd911d121245ec186922f157a470c145430d81320c2e55d819523862d22144d1db022605ec2948307073e0a24458806b20cd0a2654680990b8601a488e890f12620a243328716851706545a54113822602642e1806902f644743ef82e106720dfc48586730a520264034882d26c20fac035832106ae0a548df841d1ef9044e04c85c300d205ec3ad829305fe0dfc1f180990b8601a40bd911d121a241c3ad829305fe1e1439d874101be136c1dd857707064d3490291810f661b441cf839b022630944508945061a0a2a0bdc09900d205ec3ad820e82f705ec04c806906160c7c41b832502b20e840cd8abb10c60dd455e43259f0a026218fc30b236e0262185c5ad02f50c1e0c8809882f702648e18c70813305ec04c42fba27e035429e420990c62af20ecc02f2319026617d8b57031e001c0ec8209186201a4431809884130bec5ab818f000e2804640830718620bec5ab818f000e0824564806900da319c97d8c3f13d60dfc2d683a318fe320c8a282a918b50c1e17d8b57031e001c03492fb187e04bc2c4875d0722455432e8c83115a4aa449e850285f7082456482a38b4e0b820f0c2a303c1082610480df2939082610491db112108266189361187e01a44318c83282222420ecd3d91905048e7e882cb214103ae1ca8209233901ee74b93ec80df01bc0bd8c7680df06445aa819b0a822a6a027c02f1e9500ae07585ad00560bec015830728c201ec027837d00560fac932881d0d924ecc037407b805620cc9f4404f86fa03ac0158f5b07d620b4a3083e306164ecc1c1948d0ffa49943648191009e0cdc4318b6c809f05c40ad875b063201ec107804f25f24fb416692f3021a212c0ec407b82e2056c03d84b924da0c7c027c04f02462d9a0ecc4b903b10c7e97c93ed059a1062185c37d00560f8ca3083eb103a20b49d983830ffa4994364858303222f0c5e08b8116de2ea49758bcd263d0c1e41693e885f71ff49f442cd81a235ca154ca61074d0a7e1f9919b01690a56a4591d1054109fe7c48f7b05523e020c9caa716c903ae1be81930ffa03aa107c5c308d5064e1be802b164a00ac608819306fa46341be802b27660df40158db301d620741b886c900dd064e0cd819283b31d6c2c08e810b3e48ca0c9c193005607644ec8c11153907660ec8193005636cc1be93b313b20dc41f186c9151e2a8454f8aa315220e0c54b875d0b02) (q (ReplayFast.packedGroup 6 0x2a7c5e08bbf17662e6c2e6875b06321d140928071085a04cc0bc8a71109644ca075c0012135006e84c8272800f0c14015800706fe0dd4682836b000208a48e19339177236941ca8153003620b46d180eb20ae090c7904229860a0dfc015800706ea34141b580010706000c416881d1b4636948ce895511720dec1be8229050a054c8e18bb886fb0dfc01588e7000d0dee1bf802b13c90dd697d830486e31b1403a43059a7a378c182813e86c34ff404c4305860a0dc41b0435f871a442a182c30506e246345dc430586be05e468282991a7a0e14180836506e22ee40ac8133060a36943b090f9115e229c45c83410452066459494a7023605b408f82d103622932182cd3d02f20d7c6828385047a0c041b88bb90f3e0edc6d18329060a1f14a45913916b90d7e1b88bb91a7a0eb46b2835e86e3063c69e4361a3ee2ee21afc19916510d7619f87aa82f708f44f2403182f60dfc0158031000d0a7e5f0835882f70dfc14f4013802605ea063c013018d01ee009807a8173004c05c4075802601d2040c01301010616009818483d3004c0f4405d80260172026c01300990a36009828c86b7004c2774359802613aa1a4c01319550d1600988608687004c619433f802646e2087c013021d0cee009923a818b004c062433980261f0a19bc0130a7d0cd6009924c8657004c95e43258026356a116c01304590c860098960863f004c3b6431d8026517209cc01302710c3600986828137004c04d430b80264fb2183c0130d090c0e009851e85fb004c37742e1802648fa16fc0131d210b6600991f08587004c88642c1802643fa15ec01321f90aae0098610804f004c01342a79072013c4e59313005e00ac49a429f80561dca141d04920a60b2c7da427b862a2772061d36101850926214869282470b0c09182c1057a3fb2120c5f11a2e34b42628d3c84130c641888bf8837706ec6de418b9852062c0d741f59c0e37641268e30838700cc71782431bad06ee1218df483170b1c15d818a835f30ac46b41a19b8237c41268e10833f27bc3ed803703ea0b1c5e741939e9a090c766418ba11641020a7c2ab1499050e90f81c3032504b601787dc8177004c0508e90806f06ec5378fbe8047004c00886ae8033004c74b918728b90046011812d0316050c5188577003226b401b89fb0176283c14c8011148a06bc48e8303024a3de4193879f13f604cc1818a0f053206a40d58a490ec20e4c43182df100a22d451f886f0d12196c0a74143825a062c01180bb141e00dc4fd819f1492218c0a1880506d605fc51f419f825a062c0088a450b1e1d4c01b881f0111050e14c85d9035a06a40d7886300020e045268098806f062c0968011148a1da40d581af003226b409e83b105f900660c880228023062c011812d006e062c09680230286062c00c8011025a008c0cf8191286626b405d8777035206bc67c832914aa1f64061419f831604b405d8a0f00461ce40d08037025a062c18c80230b0206b40d5819f14921d6c3da92af1cee24f4366917b0fd20e0c13941a18e7204b40c58319004616043bb81ad035e27ec19484a70532409c49e907b115a1f5c975833520dd050e3bb8801028648dc524418b833a008a0bfc6bf013104fe932809881134844034816b011102ee1bc80ba804704fc011817f0316280c120819f8ee206ac0d783b5027a0bf20c5c13f034204b40bf87b703162874011819f062206bc16c8299041202641c0832920dd082609f817f0f6e062c50e8299035e06b40d48a4c834305fc011813f031e1e7c4dd413f82fe206c09f8234804704b40d0897d146e05fc0c6812d004600444d680b5103629aa0d0c12d146e06840ec89ac834304b451b817f00220a0c0d08a2b1d121ff410441a1805e06840b8419f86ca0d9c05d8a1c83170de41b0417f833e29fc0c58249025a28dc0d681a9002206bc9b0817f143a0e043ec87db0712026407b86db149a200c403829914f629dc50182ef123a39944994249833e04b451b816d02b209060c789ba841301b452241a1805e04fc8e2418b8316067e017817e831704b40d481af146e29fc188818b07021afc4e88a770faa201c1e5418b835a0044130809882ff06b40d4948d11ce0262096c37f025904fe30685fb22624d0a096c02b000e06b40d488e681771ef41b040b5805e3e8a044c5d50f6e14840348753140e1a9c1c08416804b0d6c04c4021802606b4963401b800242da009c08900260094010801b0d2202d4015837f1c5602ec35e8240817717e405a802b0c0e02ec14f86ca8177208405d85d9049102d641080bb016a4f3205dc0b50d22022405d93e103162a0450f82a7147502ee05a80bb137a4fcc51d40bb816a02ec044812d155e05fca4940b58d2202ec09680b5033a04fc50f8345155e062c5108a17169a26aa09fc0bb063616240ce8089016a0fdc0cc818f027e4f849ef87b10316264454091a10aae0e24527849d14f1062e09683f30b160fb49fc413f825a02d44de8bd712d502ee09682e107e602ec53e858b27f205fc52383ed0aa502ee17080bb033a291a05dc2e101764f6454440bb85c21a44512813f1416476c05d413f8112218a05dd3f3138902260c582e101761a44512808900560c7c003408981760b84300860f0c1617e4303818b1ea22a0c05a801307ee0fd400d8a47061a0c4452081a1027e) (ReplayFast.packedGroup 6 0x25a46da85e70b9e14144c184b911a60bda09ac98f107226649898a9b0af600c44ca875d0a3a0fc42e687ff037625a409a806d11ea261c49e8aa50b36260a0ddc839133200c44ca87ff26262a6c2bd851d07e20dcc11c8978835f25ec27c83b482e7100c2728173007622040d741738ab2158c23083cd037616e40b981af073e1a2c346837f005e06a42db85650fe248743ec87f31232070a0dfcdb71ba60aec6e341bb835e06a429285630ab222041ab803b08c21ad418341af8b720a8c0b9803f0b720ef40b9402b86fe06fc01540e7a37a477c0b985b9074900ae1bf802b01ce2b5a0c5c18b185206bc0dd8243208a0ab482941bb83160fac78e41a1834206ec123823f1b8910761ab87db25350fae0c588d7055a3c5a08dc7a30ae60b9c08d41bf883600aa035c62b007e06fa018c83b005e0fac6d6806b0061106e35583c088330d5c20340a78832089c33a86e7014e02da20cc74b0ea20cec3718d76882f17f420b4227844e1f7220bc605067510563db881706061f7205bc767016d0d76008835c8513200c14441c18ffe0702206c0c908c90ea625d896e842f085c1d4437d80560df2203c8e704510ff616185c0839b0e540e641e984b607a21ddc02b0775086e180821a844f1ee419d4047844e200c41791e9106a011a113c199105e47a46c2818f105e432441a91e903b22a5c83a8aa0808f076402340e7870a239a053c649014d0086029802080ef01dc00283fd01ce397a039c073193d021e03b853b01ce021c72f40e1946a0ca4113407781c201da200d33b05550ffe7b282431db10ff60438acb000900b6466802c810f2b2c04343b592f634d210bc21707690fde251847684130c5410443f5833634fa1f9ce431c8a15ca1f6c3030771051e19387a682070b64a0a40f18bae051a076d34926aa24aa073c0f101ce3942070c0ed01c101de765810300ed017638c872100b90a4e14983ed1ed60ae47ba43ed856e3222062c50d018a041a1f4c4d11a2d0d3e1a78c8c87cf09bc609427786960ee2130c26104ed0f964a7845303d905866038516820b20540828912803b175c38e8795003a05846479408828b303426b814485b70f7c16d8afe87c700bc5a0818f17e90f860c88b3e87bf0f7c69684cd15f90f7e27084c915f109060178241031e0f7c0038b9b09862eb21efc02f07be0f542628b9887bf136c2648b9487ab00bc5d5818f1a590e9e0178a9d031e2bf21a6c34d074d0ede017837f14950eb60c8800686b706446914349833a2ec2175c38502d907e63db83b724c20d248d786c303f109d60ce8b7a81eb03d476b426185d609d202fc1290a420c741ac805f06b5060611d802281c32b2c76580e11e1505960b283ad2609048619f866c819b3c6476e82bb1e69031e7bb9047057641b200cc01102b2297c06685570bae05b400c8561027a031c284818113f21f4409041818d620a8c28485ad126608bc1948260818f0044063815902da00640c0810c819b033494643d19f5a3bac1218fba879f0b0c0b8423d8ec61d9c0a1412d86da0dac66e4075905601d204cc12d0131006e11e801a878f4c0404c4187847a061a05cc0b901310a7614e8098805700ac04c4261847a09820f4c1e901310f0611e86228777353c04c4345868a02621dac23d15b50ebe11e8c16875308f461643a7847a2b321d2c23d1b610e8611e92ac873f08f48ad439b847a32e21ccc23d157d0e46a388098871f08f484c438ba45a02621c2c23d22e10e0e11e8cac863f0c7c04c4381a85202621bed39d01310d5e11e835686f708f422342f3847a0bca1bac23d0bc90dc611e913a860b08f489c42bd8d6e02620dcc1b90131095612a8098846f08dc04c41bf847a06fa153c6c101310a16363809884b71b1404c422984b602620a6c6c9013104b63dc87cf06e101d692d858b005e48443a9935318aa03a409680410f76123494c8075082d051e09e90e282870af404c40e98c521d549fc40af815e001c07280e90ffa473c0ec8bbf171a200c5e040e981d2063c6a240e981d22bfc4019131165d03a63fe91cf009e447c9948d530ffa179c25c802f02ea047c07488031b02359c6ce896f1b2103a66928d191a5e25bc69b40e5800e44c4057800701ca2bfc017818f231a2a7a072c007015e03946a181d901d1039601780e5231a042488f802f163626fc5c6831b02862ecc1858b8d26c24bcc5be832f10961a5c1b3909482871d6c18d804f174a447c5e48b9a81cb0424027911f03b203945cd8b8d174a2f0418d904a81cb4ca40ec8bb2815f001c41c82a7005e463407280af165d0396003802f054e4d848c680e507522bba072c143000e03940a3802f054e4c4c5b29009231a15d45988a9b153e146c3ad85cd000e01b409792b5162a255c2748cd111ed050e0a18006828f20cc6da82a702862c2a072c00701ca050e0c6822881cb08a45b290090aea15644198db5262620e4153802b0ba22cc45978a9b16161d6c097851b028e49bc58a8aef0b8e1ed40a98395028623ac07241438b9e20cc439917b11fa05f43f7846701661b340a141478a3604bc3ad85cf097213a49b08b1d15de105467a87b502a60e5447b8865127a234c43a895702fa1fbc24a88fb050a05343c1842d028e14b421d414d829a1e2a142c52b13d908a65b284b9201215d44198db5262620e4153802f03b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f6c3e991f7003a0ca415a41c5805e0ddc3ed858906ca06c41cd8d690769003600682a2837f1da48ab409d87625292016c7d9284a52843fa400d8fb61f641bc83750d56095c1d087d3001a02747bf8301037e17040fa8293069a0adc0168ddb1c0a37d413682e305ca0e3c6f69389038a3802016c24d00590ade6dc8dd5059e36f2149c29318fa09346dc82b71b9106fe38e8c87037e0934149430186fe0de41ba82570742027416a87d3140a00bc8cf89f9233242242eb85d5012a292c086848d07c90aae371833f261a0aaa15ac2b51e0504ae095839700821b7217fc55f2501030619180c085ef00bc0cb82dfa64205d2060c0c105bd00a630a802885e317dc2ff86928523163c14842dd8792052c0c891ea8297052c5c542db8e3209ca07ace6701ea3dc2169c74f0eaa0aaa15dc1cf05750b465588aa522b90aee9d78224818b0314088423f83222e1a11cc297032234d20fec239047d06ce0fd81fd03650ad6017889a855b0b6c1ef800685331da49a9858f24aa222a123c4d507d105960178246805b37941678e2c805310d40b280290e8a00b4428427584ea2dc214bc34917110a261f18191033a2ce2047d397166d0136026808e85030b0c0b6426d84da0b141678de884db37841638dfa843308641cf423f859e256a11cc24d047e0b3c7674193806e0a4c52682b90576064a0b2c4350c7605943374221800e0eb40ce8b8c841f174421b41ef8faa07ba0f8c26304ce33b20f7c011060606ee3db8b270651025608380ef012a063c0dd4131989609bc534403380660a0411f82431b7503e6098809986b62e12025c0990fb9012637e891903de01240f88d471a4e013c02581d901f107c602486fd123207bc4038355009e083a024c6fd123207bc02481f0841f06646cd4049900e076402441f18dfa24640f787fd1a8e4ca46da8d3905e2083c0f88d5305ba34c2107c7fd265234e41fd921f0ac211e40178db50816179c37e80df031a01c42888b8f016a097473a811f095246ac37f8eb683df1bf43bb8919101a1ffc0f789fd03b22e44a2086fd0eee2464017880d0ffe1ff488f8d53265205d41788d331a76047c1d441ef8eee203437e89190ffe07640279442826b04d47f682b51f8d04d616582b1210d04a60f78b01026a2bf40a487b7025220640c885a5152504d6569814912fa04d41168afe841b1a9416c41ef82923a243cf8a4a8293058c10685d904722a4c0a481ee841b08e452541f1841a2c0409485d903b207c2106cb01025205240ec8a9283df44c4106414982c62c0c8648aa515fe2bd48988b010eb616140a48661120e08843c641498ba2058c5818957090a4ad457c8ae508e2486c2ac93e282771a9416f4135826a047c1364135846a1ce440d875d061e04cc6da932915ea2a6c3308599085904a63bb8afd029204d458181ef15a61d741078a9b048e04a44be813a848f476452541ef826a07ba11cc095231907be0aa8b02812f025c9d481ee840f157c2ae892883e3058c10641dd831e2e7a0b1c04b1605034e0b180d30305029604a802f1a7e1af469380a509ae3baa0e1d02d1ed20aec81f4095812a2c0a0ddc095154506d64048bc2836707c41038e6a82cb10d448f8923119a215445f80a50051055e0ab81651bce0b246fb416585660ac46ef41579c6637f415b8dea826b04d45254155837a292a09ad18d012b0de409a809502aa0dfc0ce8ad282ab0554025886282ab02540ce837f15c905169048288826b47dc1bf8095026a0674549413583220256017804b06f22bb41bf83a723ee218c56e404b8fbe04d40158095011a10bc0a28809131626340aa8add071a055c00082a306f24c941808aed18da2a6c3da87610afa04cc2d0804a82af0db40bf4155812a05143ef802b085e05541bc817f06da00020aac02b012a05144048aed06ce00041d3815919f20e9a0a2c02b012a25f43ef842f011a31b401587df012a10bc04687fd153604940aa815702ca4a6c5548315028905963ed815780560254467415580562a6c092809515fa170c2c1897d0fbe10bc04681550e721d2c0c88347152623cc45581570002105c0bf836b15ca0eac0ac92c1078245ca0abc2ff06ca0a8c1bc82d305ae2b9414c81b315a60c8c55441558ffa00ac04a87df011a10bc54d812505fe05140b2404b824a146c2e6876107260a6409988a90cba469c3a3873f115e22d48dd815502ae229c45c886f11a2255c1688341250a1fbc0da869d009618f48d1414595fa25f435c86bd0d661f4c57b833f1cca2bd40a28973109a292c2338bed02b2281458441658ffa00040bf836b23662b9204ad1310bb21f7c0b28095015d059601588070ffe2c0204ac04700560764549812f16021d6c8fc8af50b9a0c643bc8a9b03ba025209ac165032204d20b2c16512fe067409a4165a38625a209ac98f026a44c44cc4135931e04d44bf81c3133a200c2e681bb12ea1d74184802f0a3a0fc40998589047223e44bc88b706be0a5c0c7816512d1070e0dd8777131e258c11a881b0c4e0ce44bc898f026a25fc40d8975005e0ca414a83670c7106ee09a897f031e47dc4b44135931e0fbc28e83f1026a25d441c91db133225a401885cf132a20cc5b283a31b6a12e42c4899d130604bc3ad866119c504d64c783ef0a3a0fc441c8999006226549898a9b0af604d44ce8d03104e) (ReplayFast.packedGroup 6 0x341454019801a065a007c175001b00640178023003a031c1bf82a30fb6246419e93fb0fb2085c1bc838506ae077c006821904160c8c04180ff00660ee47c98ed71f22399c7c78f5d01ea00a2006c01d005e008c063837f05460de400c8881001e0e1400687db03160a941c186050fb224643d383570cf618ac19e8217002205b42de8159091e02541f3802d2156292a016c023018e0074017837f1232006415187d90fb60de4440800f070a00340c582a507060cf40b685bd091e056410b8095016612e40168221005e008c063837f102206440a5402d86fe008c00e80c7005e001c1ea802d0296201c5de402d80460dfc00e802f000e0de40c7812f1a82073466d40238fb2427c15187db0f6e0064440800f004600b446f833d070a151431580110fb222946258c96805b1f64a12802d069644b2011c01905460e143ed8881001e00343ec818b284a44b484f8370803b006400887d905462204315835700761acc00e8185021e0174179808904490076359801905461f6c1ab862b00221f6400e841d0d1220a419f820b06f20c141a186e7016d007635e802f0056031c1bb801905460cf41c287db0a8a06bc04080a506ae008c0468a6503ca0fec00e8083006d0296040802b005e34fc35e82a30032031c18c81c48103031c04180f7101e0202041c01905460e148ec4081831e00bc063801905460e1440191d91779008e06f802b00320a8c1c28164803b0064151833d070a00341ff8f728033008c006801905461f6c0c94019810644bc2fb815b003a057ca50834f05ca0b9c61d811d0102006400680110fb2044408382730e360f9a04ec0b102d9020e011816c810302041db4037806e03e2040c02323b100de063812512f500ce06380f9024a1fda011c37f02d6008c15180190106003401787d3012a00cc0d08a4b0b82044404f894d094a4bf2011c081003a00dc1ee816b0bae00643ec87db013a150c193823b014a034c2b385710d4e008a069c5d7054600640068011030609a4019875704461a9c20040a58ac21e8c0c18269044502761d880368103007404e803786fe175c0b590e90ace1a9c2b88561227e2c8400e87d9027a0de43ca87db0301006600682a3034202041bf80db0106031c017891901a61af435987d3006e155c00c8ca7072d00de01780c701060dfc06d801d05461f6c006803712321ae43e9832f043a0ca406980110fb203b405282ef0e6e1b8c506826081db0dfc040801d01b6003401790eb0e8a031c197821101a6004436d83c901f60c8413840db86fe034c00e80810c42020c00687d902d60de415180db0fb6068435380ed043a0c8c69094a701fe0ee436d40ed8c421f6419381010ed24d3c3d280ed0d0e303a080c0390521036e04080db049608ec1cb811506fe0a8c0b580d30c42003400887db0fa61af41608b35034200dc526894d01420ae41e894a70481036e151808102d6188400693530fa6068424540d386fe020400e8621007200443ec802f0386292c0b5821d0bae09743ed91b505f633e42a1809d0476348473a80a101a6036c16092fc81031f6c1bf816501020a8a07cc02f024a03e469a40fb805e08e207cc18f018e00bc5d88809176d03de0c780c7005e06d45dd4081801a064c041801d018e0044017837902da47642de815b069e0cac05282e505121b6c1e482dd044209c416d84f701021af407c8104814b020c00e82e304ed022600886bd030a0b8c1a580a481070dfc041801d0fb206ea041c2a3001a020c00e88ed07ba00cc0b587d90f6e00441bc80fb01120b540fc87d9189617540178a4b01ee2534098810c81ef170425583f70219020e3ec801d11da0f7415187b718961d942ea800d00220de43ed80fb0202046c1718a0929420d3c1938b35129a005c01b80f703f207f4041824107a1046e15187db001a064a080c01d11da0a8c3db837901f61f6c00683831366064a07dc7d918961a9447685d5002216ac35e8185194e528207bc68d084e046a066c1f703463e62052c5d500221f6415087950bee17fc3028735066e329a026c1b303f601340f38e70809b07fc4a4401d85461f6c00681a1006627bc1bc80c7005e053c01b82c70efe0b141bf87d3033e23fc304846707ae007402680a5123234fc35e85db1a4e0f442848d1b12e60ed400c90ea814b17dc47f86a902d61f640db87a704960444391894d181d01361bc800d029e067c3e287d30fb22c9a00ec00d06f20dfc0cf814f0f8a00bc0aa800d029e0de41bf819f0c1227bc01b82c5006606843e988ff02d6031c1eb80cd07061aa43bf87d902c6007439183d10202029407d8e4f2536013200ec7d9005e1e9c00e90ec819b00343e98033005e1af459a8489055a0f42026c0110fb20132063c37f0546031c00687d90fb640fc79a824320d9031e3ec80c7054607d407b80cd058e2d4c82a40cd8fb207d47bb8243019903de151838501ed07d61bc800d0fb240cc16382c5055e3da47d883af2059031e07b8259054603dc39c833d0a8a031c1bc80f7005e0c141ab82e3064604f452590eb0e8a042414b413da1d204f419440c7801a1f6406340f7801a1f6407b82a2838700440178a4b28ee0a7a066c7d91dba0b1c78f40c78386033412180c6803b00740ac800d0fb20bac07b401d805e02340cc802f011a0fd4017808d03360de43ec86b30d7a)) (q (ReplayFast.packedGroup 6 0x7404e80330b1200740278145153500ce053803b0fbe00742c59235006606640574033a6c20074019809d83322b9a019c04f0022029c01d858b246a398c898801d161a031c18980ab013a0f1c069803301ae0d62053c19d0039027600e80e300cf063c00e404f83320076015801d005a2e0a00ec04f02ee0072027d1310056013c68881d91706346c00487fd031a487c99485e715ea157c2858d1900ce045ca2b808984ca0bdc03140678056013c68881d91706346c0248008809f00ac0ec8b83009e03f2022c02d173900fe0ce803b807600b45cc403b8056063c68b403383b21452018c02b1a2600c40cc8b06806300ac0188d551a26013c89885e11a9235646ab8b4d03b22e52018c02b033a344a017c01118d9009640d85e88037006c0bf835702fe006c012818301da039a012c17f0022009433a8033030100960bf8033003600440c086e7004900a611b8062804b00ac5ec8207028d006e008801b0e36029a00dc6890022006c933929b11121a24359874b0555006e344802500361e742ae930d00220602012c0110ec61d9c19d401b80561a243d28323026e00440bf80330d661d2c19d81d123be027400d401d805600a468b40158b1a0052002c02b0ffa00740028919029a1edc05b802500c60dec007402580561ff400e8919000a1b0c35a801105b243cc132912c803b00140a6817311da3134132817b00c5001600e8025000a202c015803a800b00ac01787fd00621edc05b8627000a31343a583990022050c0c38066806300ac0128191005a052c11040258056001401889190b2a28dc3fe803f00961d4c3a5814306c2009433c842102b604aa01fc12d00631ff401887b7016e189c1cc87fd00561edc05b8627146e1a9416c912d004a099437a80b9014a00fc00640318056011469f87fd000e28dc14d8030808b00ac3fe87b7016e189c2ea87df000e28dc00280010eee23b462680690e9604ec40986a5073232cc033842112be22f41b7833102ae02ec176813f030900160158045005e00ac002880b007700b411040058056001c00e80451a7e28dc00287b70ffa02dc4968627011234d4290810f114a00c601587fd0f6e02dc31385d5007600c41a2408980561edc05b87391a2e19842c28d23048e175429485c707f627344fb8fa921ae391c69688ef2242237421c847f0826119c2e086f900450116015801d000a1ff462680690d9a02246918d351a2e01141188d2c811300ac00e80a9011200b404c40a9805600740168028811300ac0028069003a02240c8808102b22e22044c02b000a1ff4022801d189a1b34118802d047d011662687b7016e189c3a5801105f900169b0802b02e624643fe8011000a022405b82bd0f720c343d38323008a04fc1dc4045805605cc002808912321ff400880b70f720af418687a713d2096c19f8045000202a40828134815300ac48c800501121ff400880b70f7205cc15e830d0f4e0c8c09f80fe811300ac0b9801112321ff43a581430bfa001409f81d101120ee4060832303260be2044c02b000a05cc00889190ffa1d2c0a187670cf61d4c09e80890152074409f814f01fe0c8c0df414f80563ea4869906521a21c2c0ba8168827b00ac48c800502e600443a581430cf61d9c044850c820b06e40064005805600440b989190ffa058c002850d020a0e043a581430ece109437b8654820b187c2fa8173000a1a4c3238361004714342de8161096d001601581630e0e24643fe819f000a0bc40a781b115b21f945e98023027a44bc3cd810503d60804802414f805624643838163033e00140a7879b1fa5053e3fe814f010100160b6881517b600120cfc02b02c61c1c0b989190152067c12d8025073a0d44489935323fd067e30f86930bea191c0b584ae82db05b40f58205202d05b683481f31ff5058e015801102e6246400087fd136a04fc0b1823b02da067c193416d805608ec3d3814303b609ec1dc80ff20e20ac41598fd1260605b20cfc01103b6050a0cbc02b064d058e0b182e50f4e1d2c0c9c893198d05ce000836d025b4d84015812d0001055e29381730e3a04ac0ab412d825a0dac670880519b5062e0158a4a830f1ff43db80b7005607ba0c2c7b70ffa0af400880b70c4e0b648969361005600441f690ea801b003416f40eb801a03aa0abc00d02ad012e006804a81cf003407340a7801a029a0bdc00d02f5060e0068418830300341134175801a0aa20b8c00d2899030e00680c280d30034034416f801a0a0a091c00d024505b6006827e80f7003403d416b801a4b920b2c00d030d058e00682948173003405c4155801a0a720a7c00d238900060068000827b00348f94131801a0f0208ec00d07b1046e00683ba821f003462a4105801a0afa081c00d0c710406006840281f7003457540f9801a0e2a07bc00d079503d600683c281db003412840db801a0df2069c00d0615031e00692f8816f00343ee40a5801a08a204ac5950cf2069a047c315011b084c5f5808e8113109413e40838b7e0206006817080c700342034003801a000a02ec00d00221052018c00d0002202c1b58cda803f00c400f403b82be1a9c081401f83b2007c0a480470115007e0ec8d8b0dd6007c1464037801a0f3a019c00d06f6106c203402fa1d600b6006918c805306445c14015801a0c2c093801500c5008e006816e803b) (q (ReplayFast.packedGroup 6 0x467c008801480970044039804b063e07348bf83c70271012e2c6919f00221484039825b057a013c0cb804b010a01f43e581cd0242045405280268027004c06140a5a236029204bd19f005a1cb2009c07304b6163415e80ad012e02140df911f0002004c7ed80eb059642b2009c01100e6447c0bf801301cd025e0088073063e163429081cd012d027601e80731562457c12a80f900fa0272056c75306b902760d480d28133444400740978f22034a039c17b00e6018a02ccbbf1006033a019c01f015a0634067401b90e645ec3f587e90d9a15542a7817d096623f2002c4ed003900063fe800500364d84000803306d6001402c822d143a03f44078a2280b300cc000805906d606ba02cc03300020da402c408f831e072a046c097013101ce355813080d721a400e405980b2343c68340599006203c684402b809a004406a802a8047008c00c914080ab0044015c1130315008e040806b04b6018c355817f005600cc0168011004602f4026805500b2032406980730236039c076835301dd01ce0158023009a0204035814d02fe16e49b085b300b204440b080c9001e004406980d100c61aac12d8055023a02f4019802d067e01cc97783d3014202ec0f44073811a0bd44498072811b013405981e1011a4f0c61e83e11686032c0c881c4811b04d409681370326032c0ab407380e60234091407380e6023c09140739bfe03340b74059802200ac031808100d64d84355825b0046013402a800f023a00b400f80f303ca03fa02ac2d903e10136083807280470204035825b00c61aac0a6817f0b7216cc0158011001e00e4161805300aa016404e804d05b21e44006917f192604349ac8022813b020400780390586016402a85b302420032026c0810022003c01c82c300d6096c0bf802b006616cc2dc802d26c2046c073804d063e1e4429c800c809b027407f80b101f500ae166806b0056096c02640ef83c603dc0dd404d859a003c01c815b001a29ac2c58e63029a1f540f6919880570b34035815f0266018c0ae81d90bb2003c01580bd023a03bc06f8111020e447c28582672262045c0768697015e03d40268049037503be031801f01de03cc06e8267125e508c8988117184e023208ec15504c601ca05ec7c104be01ce077801e8057002c01586270c5204a2015c011059a01ac0ad800b022604cc2dc815f0b7e07640ae800f14d6007c03185d101de098c07980d904ce1aac0088141017a1fec2c885df029a023400e811d00e60efc0154141a6820c7c07f4133801e00649818843003218c4094d3f9001901ae0af815d001e01ac0b24099828205ca04bc5d9033a0262045ce6305a101960c680a8803f4d84016818b0116007c00880648117017400f4013880a0f1c00980d280cb04a40e8401f803e00b40c5401f8292063c0a4808b0266007c0168a8e803f00b40fa8149226205a418d85890bb2007c0578049012e259c54881e7268a1ed44ac895d038248cc47288c7003a0f6ca118aa50e021c3454c8e0f1dc205140598a9b00ca034a0fac149005a0d9c54841f3a8460072099c1490266022e016808a826700b4099913102d2176400f80af0092455454841ef80fa00720f5c41f0039079e0a4880d15162a8c2a38a9083cb47dc0c541dfa24a00720eec591003904a60ec801f076604a40568169063608d439c81d91036007c406818f022e36d42f382870d9a12e490a416983ba05a40ec8aa082d3063c0b441dd805a4ba20edc26700c5074611a86271036515c10691ae805700ac10141cd8056083a047c02b011d072e0158274838b00ac14b41c38056088204cc02b0131025e0158096829300ac0a4404980560122094c02b025106fe0158208837700ac11540a38056028a0d2c02b034903fe01580fe811b00ac04641b98056087a0dbc02b045d01860158060836b00ac0e540b1805602c20d9c02b070d06be015824e834700ac6674009805600220d0c02b273d067e0158a3e832700ac5fa4187805626b20c2c02b146d060e0158d28830300ac5c241758056349a0b9c02b1a4505b60158a2a82d300ac5804163805634c20acc02b1a65055e0158bf0829f00ac66b414b80562e1a0a3c02b1a5904fe0158cd8827b00ac69a413b805634e209bc02b17ed04d60158bf2825b00ac5fd412b8056337a087c02b191504260158cd4820b00ac66d40fd8056283a076c02b065d039e015883c81c700ac87540e180562e3a06bc02b1715033e0158b8c818300ac5b040ab80562e22054c02b16e1029e0158b90813b00ac196407b80560ee2033c02b1a7d017e0158d40809f00ac1944045a33e0f1c02f403f8aee493a01dc45f003900ce0bf8004806349f400ec01d00ce01149b08b72803b00ac198803f006200cc00e80a700763a2419483d306ce040a01fc01d007e00cc03381d916c500c600e803103ba011605381d9007500ce018803300ce00b45cf4033a8b2029c01d40318056007401980df0fbe029c01d85e1015e201c8989361008a284c675810916e6033c03d803104a63392022c02b014e00ec019801d01be1f7c2f080af100e44c4022875b02124d144ab8907009e26c418d945b0156195c425836102b60cac089801901c1013e02280a7007600cc06f87df0bc202bc00e813f062602aa022c0a7007644c403380448067029c01d91310066013c5864033a6c2) (ReplayFast.packedGroup 6 0x5619882a080271bf4073400b808a004a003c057003a09cc00388d904f2008c00a8223007a008400b8058800f18a402b801d04e6236413c8237000e02c40078041063a165c9a8809d003d001e0168057003a09cc11b827911b200ec003802b011602a401d86290a6e12bc065800b004d001e00a802d00ae00741c8804704e608dc13c803b0c5200d404f9351013a00a415380410ada191c0038e7b049247343fd84df00de0ccc07f821520c900d601d8057003a09e446c802b9cc6031c069801700a600aa014c09f013a472c00580ca803b007402d8629007a009e0228410803b016c01e8015005200ec3148011002e009c022934b006a0074011405b802a018c01d826300b5015e00a803b00ae00f4031825f00b5015e0d5803b002a018c12f80990502015c02dc08700b5026600a80290356008c0e7831d00b1025e05e80ba807700ec04b8015013202f40314099802a00ec04b80990177088c011403b801e0104314803a816b02bc379807680b302a4007401d80b207bc0e7801c802f005c0938280802b011400a40438086001a04ac0450199007e04a801e81530104006403b891a00d200ec01d0076088c0448ab08137021400f408f81720322032c1eb0122026a023c04701aa067406f4047a26201940168189005a019404780470152001c0328823033202ea054c065031e011c05482350e72206c032880d008a00b45ba8199265201a43c78b788153036c032c0470256019405a80bf0152037c0368045021102fe02381bd00c902d605a813f0ffa000471c80a90ee2011487981090d9a487c2f381dd017e053c062c18d018502d63fe93290001019603980df008604ac02380d5016a077494e80d5025603140ec8064816b001c087830f0eba039406281c7031a047c05a80a881cb001c33080fd0ffa08d402280770e72042437c86f5029e03944e6813e808f03a406a804701bd03a6023812b01d2001c02480eb03b202a2075c073031a03162ec802d0152003c0b5806d018a0422074c1d9105e02a40c680ba808f03ac0008049000e076402380e8817702ec2f340eb833a03540758199005a01cc0c4800f02d6031408f8069005a011c003831b0eb6063c8f08b75120e12042428b7916ee030c73140eb805a03a60c78b8081cb206c07480ae81bf00b40c880a881bb02c402640db805a023a06ac02d011e041205bc8170f6e02da068c03900f2009a062c0c51cc6178c24781dd050a010404e4007805a001a049c0df0125033e06f8798819b037c28940cb81be037200fc111003d0326086801e812b025400f40918122007a042c085003d0316280801e818713d400f40bb8a16007a03fc07f003d02e6068801e80f301e400f40b18192007a01fc5c3007d02be03980b8815b01cc08d40a580e60af2050c07304b5027e2148408813b10a4207401d88c6007204dc45d00390266226801c812f113c00e409589fa0072048c4f10039022e221801c810b021400e40898b1a007202cc423003900ce2ca801c800f001c0198059032202ba02cc059033e070c40d81d12652022403b403381be00ca03dc425255501660c7800780b2001c0ce80ce80b301cc0a68ba500b22ecc2e3807a80b301643ef8b1b265101ee02c936116fa033c03d945902f101ee11a8739024a086a02ccbc100f61ff400091cf00b101ee0678199033a039203bc073068901d600c80d7000206a40d8800f023e01cc9b0808100ea2dec161836700ee0b5c453893f02fe001c18b92f3168101de040815b002a01cc00c81a90e721d140bf8bb12282121c19580c480eb007c0cc80d680d3007488f801e808b01cc0a6404380e605fa017c7390469005600980730352010c28c8ab122be011444584e3041600543a99211047a0a649b087c5047601f42108655005e099c026402f8416138c2108655012a1d4c14c92110f8a00bc0d4807500d2163403b80a1011600b404b807b0819022e77a804c80fb01cc0a14077885201cc2b585690ba6068406d94b50a2638346d783f301be289c6e74015808a2ac48af809900e605fc02781a908da01dc2d785b10b66005203bc073063e0f1c192404b815216243da8e76808b2ac4025915f008a222c0d480730cfa1d3c0a1404b808a08cc021863122be2ac40d4801300e6222c93a868b0cfa02e415e807700fa0b64025407d8086222c93a915f0d1618c455881a900e619f405c81a305c211b42c6851908a2024408a8027013e0ff2025c08b01cd011655886310352004c039804b0172026405b85b1156211b48af858d0a3206a4445822503aa19440eb8653008a1cb2025c099035218c4558915f0b1a01f4009804b05fe06a403982bd02fe0c7c16c80e70a0e007c0db81c88097004c0218ab122be11b43e581a90b1a01f4039817f0346012c039858d0352069c23181e908460464013815d13f2027c03bc07700b7042c00f404b80e605fc558804308da06a48af858d00fa11048bf81150136016c02580268137004c026407d80e61d4c11e87aa8097026c04f8015816e068c4fc401399821114227803d00e60d8c15e809d2696004400987d522221d4c169925b0002005402581b700f9012e92d80010b1a1484078804b010a06fc03ec0eb1fb60b247c3404ba4b6062a00ac7d524b601cc15e801105a61d4c2c6852101da013c04280f10315004e009804b0b1a)))) (q (q (ReplayFast.packedGroup 5 0x34024800b002600b401085c70a3602040a8801d0f6a03d4004875b029603340f94021803e04ec00480aa8027007c3ef800d0092002c009806720ea04f2009c01f0fbe0034024809500164cb4991890b0ce600b4040800f015a064408f8739267a02aa006c01f001605c48988001005a00743da804102020034013839500421da406b857d024a0254991803f18a224241fc803301e2052c0ef8139001e00e40098064801b44c4018800b027a00b400e80d7024a04bc007800d00b200e4009801f000203ac0a3804711d6502c04b404782a621cc0be80b3009900c600f9131005a002c00e87b5000202542c1932303222424055812522f603c462887eb02961b340b58013006101060c28191030d00ae0c880c08027066c025400b80a2002c898819b031a00b406b400b80160144008817102d6003c050831d0026398c994803b0faa0102009c01f0fbe0124049801312a602bc01580d900f5002e028801102e2002c9a9802d003a003c08f831d00da1f7c0248e6327f209ac39c8759031a03840dc804701de0324002814a80a300440b8800f063a014403c802280a305c4008800f01ba0c7200fc02d011a007c028809d00fe02fc0e88117012209bc026407f803e014403491310152007401680f30179014602881d9003e01fa028c051003f00b40ce818f0162007c89880ba803f063c0ce80b1010e0c6c0cc8069003a022c00f80c7846a277c08b873909721b3406a401f818e007c068c7b501d9027e048804c812f00cc0324091859a003c011815d02b6034203fc19b013d01460c680bc808346649fc8041011100c60488030806f0144011807f00f206b401b405180a2195c04b4075a39e0122022c08905a6466200fc389003e031a021c04500e901060228041008500f60218045007900d60218045006900ae0158042811b011404640498092010a07ac8e1008503ce174804281e30a3c02140ef838e010a030c04500c103b60e08042803f011400f40eb848a010a074c4ad0085039e423804281cb1ebc02140df8b36010a06dc78f0085035690a8042819f120402140cd83a6010a065c045194d03263698042818f01145d440bf808a060a05ec045030102ee0228ba6816301145d140a9808a05d204fc04502e50276022816c813712fc021409989a2010a04ac4d50085024e26c80428117198402140138026010a043c80d008501be016806d8336015a02dc09b0045015e06b8053808a00040b9806d00cd012e0c680d6808f0cc402540418dfa033a01ec6fd274100d637e809280571bf404a402986620f4a013c3310349008619881b4803f0cc40d9401da6c2011a00bc3311125) (q (ReplayFast.packedGroup 4 0x1c05c804c800f01e401c83fc800b00040bb800d0012015c4d480128003000401680e08003007c0028001001a00240168057014e171404a85c90f6e2434483926d0156459c0398009014e030487880df0e7202248cc86f9000d001600485d9000a00b40094005800a1ff4994800d0032076407040198ffa01ac00c807100360764055401b803e022c04c802f02cd006606185e6800b007c0ec80e1000a162c0ee8021005e036a002c01f001a03840c38235103600940508739000a02d406d8020801b00340ec800d0bb200240099307214e277c08b81dd04de00d4008809e80270124030400d801200b402b800d0322029a006c02d01c600b402b800d0056007c037802d00ae025400085c50b92243448380110f6e175400680df220a195c01b8063009e02040b58023002600642dc82bb07f9004e37885d50f6e032c0118085009a015400c81da801b00340c88052801b00240068159037a052a006c01f0002026c01680d701c2066c006803d0076061c00480a70f0e1bc437a926d008a02aa006c01f0136000406b85c50b9224249008009014e11a41d9805b01ce008a005c7fd00ea0002004c01f0fbe1734005800d0092004c0168081003a003c01081510f6a047c28d85c701ea00240708163072a07cca0588eb018a006a004c01f0fbe) (ReplayFast.packedGroup 3 0x7401687b7004a0cd40108009009e00540818b688023005c00e87b700220284052807d05b21cdc3ea80038042000a00bc0290ee20074016800f002e02dc01280091776006c03181f1000d006e00d8042805300a400e40238166001e04085b30b7205ac041800f0022008c003804c80670044048401f8752007a018c231003d00be074801e80030394000402b819e007a013c31b000100960ce800080430d9c000401b8622000200cc3890001004e0438000801b00140474009831e0002002c1990003001402e8000800b0004898800900be002401680a28003003c000800d0ba6008c002816b010602042dc8011032a))) (q (ReplayFast.packedGroup 2 0x1e00c80d08003000c0029131001e047c03480011036277c99480c3176a007c5d74001800600148988bc3000644c400e8007002202cc5d7802f23ce0002001c02d001200740128003177a001400a8bab000225644728023005d005600280118172001a001c005003a004440b80028023004430185ff0be6) (q (ReplayFast.packedGroup 1 0x240098e89138601dc3668baf00620f12003c003000a01a2000c00900060014034800f023e00740008027011600ac0638007138e2edc069803301b9) (ReplayFast.packedGroup 0 0x5a00040058003000e003400280c2800f000c00380010ffa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34621 : (runProg 6 (evenMask 217) (s34621,get4 s34621 0) p34621).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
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
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 63] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 24] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6529 := (m.poolC false [24, 63] [40] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h26 h70 h76 h78 h87 h88 h90 h118 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s34621 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3270,Z7520,(R u1 Z3 1)⟩,⟨Z1006,Z4488,Z1006,Z1006⟩,⟨Z1768,Z5384,Z1768,Z1768⟩,⟨(R u113 Z2513 113),Z6332,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z180,Z3491,Z7702,Z180⟩,⟨Z1215,Z4708,Z1215,Z1215⟩,⟨Z1965,Z5500,Z1965,Z1965⟩,⟨Z2667,Z6800,Z2667,Z2667⟩⟩,⟨⟨(R u16 Z371 16),Z3733,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u26 Z1414 26),Z4865,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2090,Z5740,Z2090,Z2090⟩,⟨Z2847,(R Z6970 u70 70),Z2847,Z2847⟩⟩,⟨⟨Z767,Z4012,Z767,Z767⟩,⟨(R u126 (R u78 Z1565 78) 126),Z5267,(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u43 Z2248 43),Z5832,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3067,Z7249,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3297,(R Z7572 u88 88),(R u65 Z30 65)⟩,⟨(R Z1037 u88 88),Z4540,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u107 Z1818 107),Z5414,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2550 113),Z6438,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3547,Z7746,(R u65 Z237 65)⟩,⟨(R Z1302 u90 90),Z4781,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2022,Z5668,Z2022,Z2022⟩,⟨(R u49 Z2700 49),Z6846,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u12 Z463 12),Z3795,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1446,Z4889,Z1446,Z1446⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5762,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u118 Z2877 118),(R Z7001 u70 70),(R u118 Z2877 118),(R u118 Z2877 118)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4192,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1604,Z5286,Z1604,Z1604⟩,⟨(R u45 Z2301 45),Z5861,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3096,Z7410,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3318,(R Z7633 u88 88),(R u65 Z70 65)⟩,⟨Z1097,Z4575,Z1097,Z1097⟩,⟨Z1864,Z5460,Z1864,Z1864⟩,⟨(R u49 Z2591 49),Z6600,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z328,Z3614,Z7782,Z328⟩,⟨(R u26 Z1320 26),Z4804,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2053,Z5694,Z2053,Z2053⟩,⟨(R u118 Z2776 118),Z6873,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z559 u76 76),Z3860,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1487,Z5203,Z1487,Z1487⟩,⟨(R Z2204 u110 110),Z5782,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2960,(R Z7112 u88 88),Z2960,Z2960⟩⟩,⟨⟨(R Z933 u90 90),Z4240,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1630,Z5309,Z1630,Z1630⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6052 u70 70),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u109 Z3145 109),(R Z7433 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3382,(R Z7658 u88 88),(R u65 Z128 65)⟩,⟨(R u87 Z1187 87),Z4656,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1887,Z5480,Z1887,Z1887⟩,⟨Z2645,Z6739,Z2645,Z2645⟩⟩,⟨⟨Z354,Z3682,Z354,Z354⟩,⟨Z1385,Z4846,Z1385,Z1385⟩,⟨Z2069,Z5716,Z2069,Z2069⟩,⟨Z2815,(R (R Z6934 u70 70) u88 88),Z2815,Z2815⟩⟩,⟨⟨(R u109 Z657 109),Z3892,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1517,Z5248,Z1517,Z1517⟩,⟨(R u107 Z2230 107),Z5807,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3018 43),Z7216,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z990,Z4325,Z990,Z990⟩,⟨Z1664,Z5360,Z1664,Z1664⟩,⟨(R Z2482 u110 110),Z6176,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3216,Z7455,Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3274,Z7530,(R u1 Z18 1)⟩,⟨Z1014,Z4500,Z1014,Z1014⟩,⟨Z1778,Z5392,Z1778,Z1778⟩,⟨(R u113 Z2517 113),Z6350,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3500,Z7725,(R Z189 u76 76)⟩,⟨Z1220,Z4728,Z1220,Z1220⟩,⟨(R u118 Z1972 118),Z5507,(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨Z2672,Z6812,Z2672,Z2672⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3758,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1420,Z4870,Z1420,Z1420⟩,⟨Z2094,Z5746,Z2094,Z2094⟩,⟨Z2857,(R (R Z6974 u70 70) u88 88),Z2857,Z2857⟩⟩,⟨⟨(R Z775 u80 80),Z4020,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1576,Z5271,Z1576,Z1576⟩,⟨(R u43 (R u12 Z2252 12) 43),Z5840,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3075,Z7257,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u126 Z3301 126),Z7579,(R u1 Z36 1)⟩,⟨Z1042,Z4556,Z1042,Z1042⟩,⟨Z1837,Z5445,Z1837,Z1837⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6458 u88 88),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R Z269 u14 14),Z3569,Z7758,(R Z269 u14 14)⟩,⟨(R u26 Z1308 26),Z4789,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2032,Z5676,Z2032,Z2032⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6850,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u78 Z503 78),Z3818,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1462 u76 76) u90 90),Z4894,(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨Z2155,Z5767,Z2155,Z2155⟩,⟨Z2893,(R Z7006 u70 70),Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4208,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1608,Z5291,Z1608,Z1608⟩,⟨(R u45 Z2309 45),Z5870,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3101,Z7414,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3335,(R Z7643 u88 88),(R u1 Z91 1)⟩,⟨Z1103,Z4586,Z1103,Z1103⟩,⟨Z1870,Z5466,Z1870,Z1870⟩,⟨(R u113 Z2605 113),Z6685,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3620,Z7789,(R u87 Z332 87)⟩,⟨(R u26 Z1324 26),Z4808,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2057,Z5699,Z2057,Z2057⟩,⟨(R u126 (R u118 Z2780 118) 126),(R Z6892 u70 70),(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z3864,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨Z1492,Z5210,Z1492,Z1492⟩,⟨(R u43 Z2213 43),Z5789,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2967 u62 62),Z7144,(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨(R Z958 u23 23),Z4252,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u16 Z1635 16),Z5317,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6060 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u126 Z3185 126),Z7441,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3433,(R Z7673 u88 88),(R u12 Z149 12)⟩,⟨(R u87 Z1191 87),Z4664,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u45 Z1892 45),Z5484,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2649,Z6758,Z2649,Z2649⟩⟩,⟨⟨(R u16 Z358 16),Z3694,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1390,Z4851,Z1390,Z1390⟩,⟨Z2077,Z5721,Z2077,Z2077⟩,⟨Z2821,(R Z6938 u70 70),Z2821,Z2821⟩⟩,⟨⟨(R u109 Z664 109),Z3983,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1521,Z5253,Z1521,Z1521⟩,⟨(R u107 Z2235 107),Z5813,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3035 107),Z7226,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z994,Z4349,Z994,Z994⟩,⟨(R (R Z1676 u80 80) u88 88),Z5370,(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R Z2486 u80 80),Z6196,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3234,Z7460,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3284,Z7534,(R u65 Z22 65)⟩,⟨Z1023,Z4516,Z1023,Z1023⟩,⟨Z1782,Z5403,Z1782,Z1782⟩,⟨(R u113 Z2521 113),(R Z6404 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3512,Z7734,(R Z193 u76 76)⟩,⟨(R Z1225 u23 23),Z4773,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z1996,Z5658,Z1996,Z1996⟩,⟨Z2676,(R Z6823 u88 88),Z2676,Z2676⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z3762,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u26 (R u12 Z1425 12) 26),Z4877,(R u26 (R u12 Z1425 12) 26),(R u26 (R u12 Z1425 12) 26)⟩,⟨Z2098,Z5753,Z2098,Z2098⟩,⟨(R Z2861 u54 54),(R (R Z6981 u70 70) u88 88),(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z4032,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨Z1584,Z5276,Z1584,Z1584⟩,⟨(R u107 Z2273 107),Z5847,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3080,Z7267,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u126 Z3305 126),Z7595,(R u1 Z42 1)⟩,⟨(R Z1064 u23 23),Z4566,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1849,Z5449,Z1849,Z1849⟩,⟨(R u113 Z2558 113),(R Z6492 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3575,Z7770,(R Z273 u14 14)⟩,⟨(R u26 Z1312 26),Z4793,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2044,Z5683,Z2044,Z2044⟩,⟨(R u113 Z2726 113),Z6857,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z3829,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1466,Z4900,Z1466,Z1466⟩,⟨Z2176,Z5771,Z2176,Z2176⟩,⟨(R u113 Z2928 113),(R Z7021 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z883,Z4218,Z883,Z883⟩,⟨(R u87 Z1615 87),Z5298,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2320 109),Z6006,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3105,Z7422,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3352,(R Z7647 u88 88),(R u1 Z104 1)⟩,⟨Z1112,Z4608,Z1112,Z1112⟩,⟨Z1877,Z5470,Z1877,Z1877⟩,⟨(R u113 Z2616 113),(R (R Z6719 u70 70) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3649,Z7797,(R u87 Z336 87)⟩,⟨(R u26 Z1328 26),Z4838,(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨Z2061,Z5706,Z2061,Z2061⟩,⟨Z2792,(R (R Z6905 u70 70) u88 88),Z2792,Z2792⟩⟩,⟨⟨Z618,Z3880,Z618,Z618⟩,⟨Z1500,Z5214,Z1500,Z1500⟩,⟨(R u43 Z2222 43),Z5793,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 Z2983 126),Z7191,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u87 Z969 87),Z4288,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u16 Z1641 16),Z5321,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6072 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u126 Z3191 126),Z7445,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3439,Z7689,(R u12 Z159 12)⟩,⟨(R (R u87 Z1195 87) u88 88),Z4679,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u109 Z1918 109),Z5489,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2653,Z6783,Z2653,Z2653⟩⟩,⟨⟨Z363,Z3713,Z363,Z363⟩,⟨Z1394,Z4856,Z1394,Z1394⟩,⟨Z2082,Z5729,Z2082,Z2082⟩,⟨(R u87 Z2828 87),(R Z6945 u70 70),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),Z3991,(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110)⟩,⟨Z1547,Z5258,Z1547,Z1547⟩,⟨(R u107 Z2240 107),Z5819,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3044 107),(R Z7230 u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z998,Z4354,Z998,Z998⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5375,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2505 49),Z6300,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3246,Z7474,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u126 Z3292 126),(R Z7567 u88 88),(R u65 Z26 65)⟩,⟨Z1030,Z4528,Z1030,Z1030⟩,⟨(R u43 Z1793 43),Z5408,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2526 49),Z6418,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3524,Z7739,(R u1 Z206 1)⟩,⟨(R u26 Z1255 26),Z4777,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2017,Z5663,Z2017,Z2017⟩,⟨Z2680,Z6839,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z440 65),Z3769,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 (R u12 Z1429 12) 26),Z4882,(R u26 (R u12 Z1429 12) 26),(R u26 (R u12 Z1429 12) 26)⟩,⟨Z2102,Z5757,Z2102,Z2102⟩,⟨(R u118 Z2867 118),(R Z6991 u70 70),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z4039,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨Z1599,Z5280,Z1599,Z1599⟩,⟨(R u45 Z2297 45),Z5854,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3092,Z7401,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3309,Z7600,(R u65 Z63 65)⟩,⟨(R u87 Z1082 87),Z4571,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1858,Z5454,Z1858,Z1858⟩,⟨(R u49 Z2578 49),Z6568,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z318,Z3591,Z7776,Z318⟩,⟨(R u26 Z1316 26),Z4798,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2049,Z5689,Z2049,Z2049⟩,⟨(R u126 (R u118 Z2771 118) 126),Z6868,(R u126 (R u118 Z2771 118) 126),(R u126 (R u118 Z2771 118) 126)⟩⟩,⟨⟨(R u107 Z554 107),Z3842,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1475,Z5198,Z1475,Z1475⟩,⟨Z2197,Z5776,Z2197,Z2197⟩,⟨Z2946,Z7086,Z2946,Z2946⟩⟩,⟨⟨Z921,Z4232,Z921,Z921⟩,⟨Z1621,Z5303,Z1621,Z1621⟩,⟨(R u109 Z2324 109),(R Z6036 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7426 u88 88),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3372,(R Z7653 u88 88),(R u65 Z118 65)⟩,⟨(R u118 Z1139 118),Z4636,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1882,Z5475,Z1882,Z1882⟩,⟨Z2633,(R Z6724 u70 70),Z2633,Z2633⟩⟩,⟨⟨(R u87 Z345 87),Z3656,Z7826,(R u87 Z345 87)⟩,⟨Z1360,Z4842,Z1360,Z1360⟩,⟨Z2065,Z5711,Z2065,Z2065⟩,⟨(R Z2810 u23 23),(R Z6910 u70 70),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3884,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1513,Z5218,Z1513,Z1513⟩,⟨(R u107 Z2226 107),Z5799,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2999,Z7201,Z2999,Z2999⟩⟩,⟨⟨(R u87 Z979 87),Z4302,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u16 Z1645 16),Z5326,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨Z2435,(R Z6100 u70 70),Z2435,Z2435⟩,⟨(R u126 (R u118 Z3199 118) 126),Z7451,(R u126 (R u118 Z3199 118) 126),(R u126 (R u118 Z3199 118) 126)⟩⟩⟩,⟨⟨⟨Z173,Z3465,Z7695,Z173⟩,⟨(R (R u87 Z1199 87) u88 88),Z4696,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z1943,Z5495,Z1943,Z1943⟩,⟨Z2662,Z6792,Z2662,Z2662⟩⟩,⟨⟨(R u16 Z367 16),Z3719,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1410,Z4861,Z1410,Z1410⟩,⟨Z2086,Z5734,Z2086,Z2086⟩,⟨(R u87 Z2833 87),(R Z6961 u70 70),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u16 Z729 16),Z4007,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u126 (R u78 Z1555 78) 126),Z5262,(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨(R u43 Z2244 43),Z5827,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3053,Z7238,Z3053,Z3053⟩⟩,⟨⟨Z1002,Z4472,Z1002,Z1002⟩,⟨Z1731,Z5379,Z1731,Z1731⟩,⟨(R u113 Z2509 113),Z6308,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3262,(R Z7503 u88 88),Z3262,Z3262⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3271,Z7522,(R u1 Z8 1)⟩,⟨Z1007,Z4494,Z1007,Z1007⟩,⟨Z1771,Z5385,Z1771,Z1771⟩,⟨(R u113 Z2514 113),Z6342,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z183,Z3495,Z7703,Z183⟩,⟨Z1216,Z4712,Z1216,Z1216⟩,⟨(R Z1966 u54 54),Z5502,(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨Z2669,Z6801,Z2669,Z2669⟩⟩,⟨⟨Z372,Z3735,Z372,Z372⟩,⟨(R u26 (R u12 Z1416 12) 26),Z4867,(R u26 (R u12 Z1416 12) 26),(R u26 (R u12 Z1416 12) 26)⟩,⟨Z2091,Z5742,Z2091,Z2091⟩,⟨Z2848,(R (R Z6971 u70 70) u88 88),Z2848,Z2848⟩⟩,⟨⟨(R Z772 u80 80),Z4015,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1572,Z5268,Z1572,Z1572⟩,⟨(R u43 (R u12 Z2249 12) 43),Z5834,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3070,Z7252,Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3298,(R Z7576 u88 88),(R u65 Z31 65)⟩,⟨(R Z1038 u88 88),Z4542,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u107 Z1819 107),Z5416,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2551 113),Z6442,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3550,Z7747,(R u65 Z239 65)⟩,⟨(R Z1304 u90 90),Z4783,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2025,Z5669,Z2025,Z2025⟩,⟨(R Z2705 u54 54),Z6847,(R Z2705 u54 54),(R Z2705 u54 54)⟩⟩,⟨⟨(R u12 Z474 12),Z3799,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1448,Z4890,Z1448,Z1448⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5763,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u118 Z2878 118),(R Z7002 u70 70),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4194,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1605,Z5287,Z1605,Z1605⟩,⟨(R u45 Z2306 45),Z5863,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3098,(R Z7411 u88 88),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3320,(R Z7634 u88 88),(R u65 Z71 65)⟩,⟨Z1098,Z4576,Z1098,Z1098⟩,⟨Z1866,Z5463,Z1866,Z1866⟩,⟨(R u113 Z2602 113),Z6610,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3615,Z7784,(R u87 Z329 87)⟩,⟨(R u26 Z1321 26),Z4805,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2054,Z5695,Z2054,Z2054⟩,⟨(R u126 (R u118 Z2777 118) 126),Z6875,(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z3861,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨Z1488,Z5204,Z1488,Z1488⟩,⟨Z2205,Z5783,Z2205,Z2205⟩,⟨(R u26 Z2961 26),Z7138,(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R Z934 u90 90),Z4242,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u16 Z1631 16),Z5311,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u45 Z2330 45),(R (R Z6054 u70 70) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3147 109),Z7434,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3388,(R Z7659 u88 88),(R u65 Z130 65)⟩,⟨(R u87 Z1188 87),Z4660,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1888,Z5481,Z1888,Z1888⟩,⟨Z2646,Z6742,Z2646,Z2646⟩⟩,⟨⟨(R u16 Z355 16),Z3683,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1387,Z4848,Z1387,Z1387⟩,⟨Z2074,Z5718,Z2074,Z2074⟩,⟨(R u87 Z2817 87),(R Z6935 u70 70),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u109 Z659 109),Z3895,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1518,Z5249,Z1518,Z1518⟩,⟨(R u107 Z2232 107),Z5808,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3028 107),Z7217,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z991,Z4327,Z991,Z991⟩,⟨(R (R Z1672 u80 80) u88 88),Z5363,(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R (R Z2483 u80 80) u110 110),Z6182,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3220,Z7456,Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3281,Z7531,(R u65 Z19 65)⟩,⟨Z1017,Z4504,Z1017,Z1017⟩,⟨Z1779,Z5393,Z1779,Z1779⟩,⟨(R u113 Z2518 113),Z6368,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z190,Z3501,Z7726,Z190⟩,⟨(R Z1222 u23 23),Z4768,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u118 Z1975 118),Z5653,(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨Z2673,(R Z6819 u88 88),Z2673,Z2673⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3759,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u12 Z1421 12),Z4872,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2095,Z5747,Z2095,Z2095⟩,⟨Z2858,(R (R Z6976 u70 70) u88 88),Z2858,Z2858⟩⟩,⟨⟨Z776,Z4029,Z776,Z776⟩,⟨Z1578,Z5272,Z1578,Z1578⟩,⟨(R u107 Z2269 107),Z5842,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3076,Z7263,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u126 Z3302 126),Z7586,(R u1 Z38 1)⟩,⟨Z1050,Z4558,Z1050,Z1050⟩,⟨Z1840,Z5446,Z1840,Z1840⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6460 u88 88),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z270,Z3570,Z7762,Z270⟩,⟨(R u26 Z1309 26),Z4790,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2038,Z5677,Z2038,Z2038⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6851,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3825,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1463 u76 76) u90 90),Z4895,(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨Z2172,Z5768,Z2172,Z2172⟩,⟨(R u49 Z2902 49),(R Z7007 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4212,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1610,Z5293,Z1610,Z1610⟩,⟨(R u45 Z2311 45),Z5903,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3102,Z7415,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3337,(R Z7644 u88 88),(R u1 Z92 1)⟩,⟨Z1106,Z4588,Z1106,Z1106⟩,⟨Z1873,Z5467,Z1873,Z1873⟩,⟨(R u113 Z2612 113),Z6708,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z333,Z3632,Z7790,Z333⟩,⟨(R u26 Z1325 26),Z4809,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2058,Z5701,Z2058,Z2058⟩,⟨(R u118 Z2783 118),(R Z6895 u70 70),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u12 Z579 12),Z3866,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1493,Z5211,Z1493,Z1493⟩,⟨(R u43 Z2214 43),Z5790,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z2973 126),Z7165,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z959 u23 23),Z4256,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u16 Z1637 16),Z5318,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6066 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u126 (R u118 Z3186 118) 126),Z7442,(R u126 (R u118 Z3186 118) 126),(R u126 (R u118 Z3186 118) 126)⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3434,(R Z7681 u88 88),(R u12 Z150 12)⟩,⟨(R u87 Z1192 87),Z4672,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u45 Z1898 45),Z5485,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2650,Z6779,Z2650,Z2650⟩⟩,⟨⟨Z359,Z3707,Z359,Z359⟩,⟨Z1391,Z4853,Z1391,Z1391⟩,⟨Z2079,Z5722,Z2079,Z2079⟩,⟨(R u87 Z2822 87),(R Z6940 u70 70),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u78 Z703 78),Z3984,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u26 Z1524 26),Z5254,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2237 107),Z5815,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3037 107),(R Z7227 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z995,Z4350,Z995,Z995⟩,⟨(R (R Z1677 u80 80) u88 88),Z5372,(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R u49 Z2490 49),Z6198,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3235,Z7463,Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3287 u62 62),Z7536,(R u65 Z23 65)⟩,⟨Z1024,Z4518,Z1024,Z1024⟩,⟨Z1784,Z5404,Z1784,Z1784⟩,⟨Z2522,Z6406,Z2522,Z2522⟩⟩,⟨⟨Z194,Z3517,Z7735,Z194⟩,⟨(R Z1226 u23 23),Z4774,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2006,Z5659,Z2006,Z2006⟩,⟨Z2677,(R Z6824 u88 88),Z2677,Z2677⟩⟩,⟨⟨Z429,Z3763,Z429,Z429⟩,⟨(R u26 Z1426 26),Z4878,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨Z2099,Z5754,Z2099,Z2099⟩,⟨(R Z2864 u54 54),(R Z6982 u70 70),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R u16 Z785 16),Z4034,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1585,Z5277,Z1585,Z1585⟩,⟨(R u107 Z2274 107),Z5849,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3082,Z7270,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u126 Z3306 126),Z7596,(R u1 Z43 1)⟩,⟨(R Z1065 u23 23),Z4568,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1850,Z5450,Z1850,Z1850⟩,⟨Z2575,Z6498,Z2575,Z2575⟩⟩,⟨⟨Z300,Z3577,Z7771,Z300⟩,⟨(R u26 Z1313 26),Z4794,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2046,Z5684,Z2046,Z2046⟩,⟨(R u126 (R u118 Z2762 118) 126),Z6863,(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z3830,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1467,Z4902,Z1467,Z1467⟩,⟨Z2177,Z5773,Z2177,Z2177⟩,⟨(R u113 Z2934 113),(R Z7026 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u26 Z894 26),Z4220,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u87 Z1616 87),Z5299,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2321 109),Z6008,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 Z3119 45),(R Z7423 u88 88),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3353,(R Z7650 u88 88),(R u65 Z115 65)⟩,⟨Z1126,Z4612,Z1126,Z1126⟩,⟨Z1878,Z5472,Z1878,Z1878⟩,⟨(R u113 Z2617 113),(R Z6721 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3652,Z7803,(R u87 Z340 87)⟩,⟨(R u26 Z1330 26),Z4839,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2062,Z5708,Z2062,Z2062⟩,⟨Z2795,(R Z6906 u70 70),Z2795,Z2795⟩⟩,⟨⟨(R u45 Z634 45),Z3881,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1506,Z5215,Z1506,Z1506⟩,⟨(R u43 Z2223 43),Z5795,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 Z2984 126),Z7192,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z970,Z4294,Z970,Z970⟩,⟨(R u16 Z1642 16),Z5322,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6094 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u126 (R u118 Z3193 118) 126),Z7447,(R u126 (R u118 Z3193 118) 126),(R u126 (R u118 Z3193 118) 126)⟩⟩⟩,⟨⟨⟨Z160,Z3460,Z7691,Z160⟩,⟨(R (R u87 Z1196 87) u88 88),Z4680,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u109 Z1925 109),Z5491,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2654,Z6784,Z2654,Z2654⟩⟩,⟨⟨(R u16 Z364 16),Z3715,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1397,Z4858,Z1397,Z1397⟩,⟨Z2083,Z5731,Z2083,Z2083⟩,⟨Z2830,(R Z6950 u70 70),Z2830,Z2830⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),Z3992,(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨(R u78 Z1548 78),Z5259,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2241 107),Z5823,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3045 107),(R Z7231 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z999,Z4356,Z999,Z999⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5376,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),(R Z6302 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3258,Z7488,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u126 Z3293 126),(R Z7568 u88 88),(R u65 Z27 65)⟩,⟨Z1031,Z4532,Z1031,Z1031⟩,⟨(R u43 Z1802 43),Z5409,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2531 49),Z6422,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3525,Z7740,(R u65 Z231 65)⟩,⟨(R u26 Z1260 26),Z4778,(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2018,Z5664,Z2018,Z2018⟩,⟨Z2681,Z6841,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z446 65),Z3773,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u12 Z1432 12),Z4883,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5758,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u118 Z2869 118),(R Z6992 u70 70),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z4040,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨(R u87 Z1600 87),Z5281,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2298 45),Z5856,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3093,Z7402,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3310,Z7602,(R u65 Z64 65)⟩,⟨Z1093,Z4572,Z1093,Z1093⟩,⟨Z1859,Z5455,Z1859,Z1859⟩,⟨(R u49 Z2579 49),Z6597,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3598,Z7777,(R Z321 u23 23)⟩,⟨(R u26 Z1317 26),Z4801,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2050,Z5690,Z2050,Z2050⟩,⟨(R u118 Z2772 118),Z6869,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R u107 Z556 107),Z3854,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1477,Z5199,Z1477,Z1477⟩,⟨Z2201,Z5778,Z2201,Z2201⟩,⟨Z2949,Z7096,Z2949,Z2949⟩⟩,⟨⟨(R Z930 u90 90),Z4234,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1625,Z5304,Z1625,Z1625⟩,⟨(R u109 Z2325 109),(R Z6042 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7428 u88 88),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3373,(R Z7654 u88 88),(R u65 Z125 65)⟩,⟨(R (R Z1142 u70 70) u88 88),Z4640,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1884,Z5476,Z1884,Z1884⟩,⟨Z2636,(R Z6725 u70 70),Z2636,Z2636⟩⟩,⟨⟨(R u87 Z346 87),Z3672,Z7834,(R u87 Z346 87)⟩,⟨Z1371,Z4843,Z1371,Z1371⟩,⟨Z2066,Z5712,Z2066,Z2066⟩,⟨(R Z2811 u23 23),(R Z6915 u70 70),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3885,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1514,Z5219,Z1514,Z1514⟩,⟨(R u107 Z2227 107),Z5803,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3005 43),Z7204,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u87 Z980 87),Z4304,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1647,Z5353,Z1647,Z1647⟩,⟨(R u16 Z2455 16),Z6112,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u126 (R u118 Z3202 118) 126),Z7452,(R u126 (R u118 Z3202 118) 126),(R u126 (R u118 Z3202 118) 126)⟩⟩⟩,⟨⟨⟨Z174,Z3467,Z7696,Z174⟩,⟨Z1212,Z4698,Z1212,Z1212⟩,⟨Z1950,Z5496,Z1950,Z1950⟩,⟨Z2663,(R Z6794 u88 88),Z2663,Z2663⟩⟩,⟨⟨(R u16 Z368 16),Z3721,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1411,Z4862,Z1411,Z1411⟩,⟨Z2087,Z5735,Z2087,Z2087⟩,⟨Z2834,(R Z6962 u70 70),Z2834,Z2834⟩⟩,⟨⟨(R u16 Z732 16),Z4008,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u78 Z1559 78),Z5263,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u43 Z2245 43),Z5828,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3057,Z7240,Z3057,Z3057⟩⟩,⟨⟨Z1003,Z4474,Z1003,Z1003⟩,⟨Z1742,Z5381,Z1742,Z1742⟩,⟨(R u113 Z2510 113),Z6312,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3263,(R Z7506 u88 88),Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3272,Z7525,(R u1 Z11 1)⟩,⟨Z1008,Z4496,Z1008,Z1008⟩,⟨Z1772,Z5387,Z1772,Z1772⟩,⟨(R u113 Z2515 113),Z6344,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z186,Z3496,Z7704,Z186⟩,⟨Z1217,Z4718,Z1217,Z1217⟩,⟨(R Z1967 u54 54),Z5503,(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨Z2670,Z6805,Z2670,Z2670⟩⟩,⟨⟨Z386,Z3739,Z386,Z386⟩,⟨(R u26 Z1417 26),Z4868,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨Z2092,Z5743,Z2092,Z2092⟩,⟨Z2849,(R (R Z6972 u70 70) u88 88),Z2849,Z2849⟩⟩,⟨⟨(R Z773 u80 80),Z4016,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1573,Z5269,Z1573,Z1573⟩,⟨(R u43 Z2250 43),Z5836,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3073,Z7255,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3299,(R Z7577 u88 88),(R u65 Z32 65)⟩,⟨(R Z1040 u88 88),Z4544,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u107 Z1827 107),Z5443,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2552 113),Z6446,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z263,Z3563,Z7753,Z263⟩,⟨(R Z1305 u90 90),Z4784,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2026,Z5671,Z2026,Z2026⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6848,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z3800,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨Z1457,Z4891,Z1457,Z1457⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5764,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2883,(R Z7003 u70 70),Z2883,Z2883⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4196,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1606 87),Z5288,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2307 45),Z5865,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3099,Z7412,Z3099,Z3099⟩⟩⟩,⟨⟨⟨Z88,Z3322,(R Z7641 u88 88),Z88⟩,⟨Z1100,Z4578,Z1100,Z1100⟩,⟨Z1867,Z5464,Z1867,Z1867⟩,⟨(R u113 Z2603 113),Z6612,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z330,Z3616,Z7786,Z330⟩,⟨(R u26 Z1322 26),Z4806,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2055,Z5697,Z2055,Z2055⟩,⟨(R u126 (R u118 Z2778 118) 126),Z6877,(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z3862,(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨Z1489,Z5205,Z1489,Z1489⟩,⟨(R Z2206 u110 110),Z5785,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u26 Z2962 26),Z7139,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z936,Z4244,Z936,Z936⟩,⟨(R u16 Z1633 16),Z5315,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u45 Z2331 45),(R (R Z6056 u70 70) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3150 109),Z7435,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z139,Z3403,(R Z7661 u88 88),Z139⟩,⟨(R u87 Z1189 87),Z4661,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1889,Z5482,Z1889,Z1889⟩,⟨Z2647,Z6754,Z2647,Z2647⟩⟩,⟨⟨Z356,Z3684,Z356,Z356⟩,⟨Z1388,Z4849,Z1388,Z1388⟩,⟨Z2075,Z5719,Z2075,Z2075⟩,⟨Z2818,(R Z6936 u70 70),Z2818,Z2818⟩⟩,⟨⟨(R u109 Z660 109),Z3934,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1519,Z5250,Z1519,Z1519⟩,⟨(R u107 Z2233 107),Z5810,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3031 107),Z7220,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z992,Z4330,Z992,Z992⟩,⟨(R Z1673 u88 88),Z5364,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z6188 u88 88),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3229,Z7458,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3282,Z7532,(R u65 Z20 65)⟩,⟨Z1018,Z4512,Z1018,Z1018⟩,⟨Z1780,Z5394,Z1780,Z1780⟩,⟨(R u113 Z2519 113),Z6372,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3505,Z7732,(R Z191 u76 76)⟩,⟨(R Z1223 u23 23),Z4769,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u118 Z1981 118),Z5656,(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨Z2674,(R Z6820 u88 88),Z2674,Z2674⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z3760,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1422,Z4873,Z1422,Z1422⟩,⟨Z2096,Z5749,Z2096,Z2096⟩,⟨Z2859,(R (R Z6977 u70 70) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),Z4030,(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨Z1579,Z5273,Z1579,Z1579⟩,⟨(R u107 Z2270 107),Z5843,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3077,Z7264,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u126 Z3303 126),Z7587,(R u1 Z39 1)⟩,⟨Z1051,Z4560,Z1051,Z1051⟩,⟨Z1841,Z5447,Z1841,Z1841⟩,⟨(R u113 Z2556 113),(R Z6488 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3572,Z7768,(R Z271 u14 14)⟩,⟨(R u26 Z1310 26),Z4791,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2041,Z5679,Z2041,Z2041⟩,⟨(R u113 Z2718 113),Z6853,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z512,Z3826,Z512,Z512⟩,⟨(R Z1464 u76 76),Z4897,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2173,Z5769,Z2173,Z2173⟩,⟨Z2916,(R Z7008 u70 70),Z2916,Z2916⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4214,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1612 87),Z5294,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2312 45),Z5978,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3103,Z7417,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3339,(R Z7645 u88 88),(R u1 Z100 1)⟩,⟨Z1107,Z4592,Z1107,Z1107⟩,⟨Z1875,Z5468,Z1875,Z1875⟩,⟨(R u113 Z2613 113),(R Z6713 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3633,Z7795,(R u87 Z334 87)⟩,⟨(R u26 Z1326 26),Z4810,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2059,Z5702,Z2059,Z2059⟩,⟨Z2787,(R Z6902 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z3868,(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨Z1497,Z5212,Z1497,Z1497⟩,⟨(R u43 Z2216 43),Z5791,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2975,Z7189,Z2975,Z2975⟩⟩,⟨⟨(R u87 Z967 87),Z4276,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u16 Z1639 16),Z5319,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6068 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u126 Z3188 126),Z7443,(R u126 Z3188 126),(R u126 Z3188 126)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3436,(R Z7687 u88 88),(R u12 Z156 12)⟩,⟨(R u87 Z1193 87),Z4676,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u45 Z1899 45),Z5487,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2651,(R Z6781 u88 88),Z2651,Z2651⟩⟩,⟨⟨Z360,Z3708,Z360,Z360⟩,⟨Z1392,Z4854,Z1392,Z1392⟩,⟨Z2080,Z5724,Z2080,Z2080⟩,⟨(R u87 Z2823 87),(R Z6941 u70 70),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),Z3988,(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨(R u26 Z1530 26),Z5255,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u107 Z2238 107),Z5817,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3041 107),(R Z7228 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z996,Z4351,Z996,Z996⟩,⟨Z1678,Z5373,Z1678,Z1678⟩,⟨(R u49 Z2491 49),Z6296,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3236,Z7466,Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3290 u62 62),Z7538,(R u65 Z24 65)⟩,⟨Z1025,Z4520,Z1025,Z1025⟩,⟨(R u43 Z1789 43),Z5405,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2524 49),Z6410,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3519,Z7736,(R u1 Z195 1)⟩,⟨Z1227,Z4775,Z1227,Z1227⟩,⟨Z2012,Z5660,Z2012,Z2012⟩,⟨Z2678,(R Z6828 u88 88),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z434 65),Z3765,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 (R u12 Z1427 12) 26),Z4879,(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨Z2100,Z5755,Z2100,Z2100⟩,⟨Z2865,(R Z6983 u70 70),Z2865,Z2865⟩⟩,⟨⟨(R u16 Z786 16),Z4035,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1588,Z5278,Z1588,Z1588⟩,⟨(R u107 Z2276 107),Z5851,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3083,Z7271,Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3307,Z7598,(R u1 Z44 1)⟩,⟨(R u87 Z1070 87),Z4569,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1853,Z5451,Z1853,Z1853⟩,⟨(R u49 Z2576 49),Z6529,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z309,Z3578,Z7774,Z309⟩,⟨(R u26 Z1314 26),Z4795,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2047,Z5686,Z2047,Z2047⟩,⟨(R u126 (R u118 Z2768 118) 126),Z6864,(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩,⟨⟨(R u43 Z531 43),Z3831,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1468,Z5193,Z1468,Z1468⟩,⟨Z2178,Z5774,Z2178,Z2178⟩,⟨(R u113 Z2937 113),(R Z7036 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u26 Z900 26),Z4224,(R u26 Z900 26),(R u26 Z900 26)⟩,⟨Z1617,Z5300,Z1617,Z1617⟩,⟨(R u109 Z2322 109),Z6027,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3121 45),(R Z7424 u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3357,(R Z7651 u88 88),(R u65 Z116 65)⟩,⟨(R u118 Z1128 118),Z4620,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1879,Z5473,Z1879,Z1879⟩,⟨Z2626,(R Z6722 u70 70),Z2626,Z2626⟩⟩,⟨⟨(R u87 Z343 87),Z3653,Z7810,(R u87 Z343 87)⟩,⟨(R u26 Z1331 26),Z4840,(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨Z2063,Z5709,Z2063,Z2063⟩,⟨Z2801,(R Z6907 u70 70),Z2801,Z2801⟩⟩,⟨⟨(R u45 Z637 45),Z3882,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1507,Z5216,Z1507,Z1507⟩,⟨(R u43 Z2224 43),Z5797,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 Z2989 126),Z7193,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z971,Z4296,Z971,Z971⟩,⟨Z1643,Z5323,Z1643,Z1643⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6096 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u126 (R u118 Z3195 118) 126),Z7448,(R u126 (R u118 Z3195 118) 126),(R u126 (R u118 Z3195 118) 126)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3463,Z7692,(R u12 Z161 12)⟩,⟨(R (R u87 Z1197 87) u88 88),Z4684,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u109 Z1930 109),Z5493,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2659,Z6787,Z2659,Z2659⟩⟩,⟨⟨Z365,Z3716,Z365,Z365⟩,⟨Z1407,Z4859,Z1407,Z1407⟩,⟨Z2084,Z5732,Z2084,Z2084⟩,⟨(R u87 Z2831 87),(R (R Z6959 u70 70) u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),Z4003,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110)⟩,⟨(R u126 Z1549 126),Z5260,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨Z2242,Z5824,Z2242,Z2242⟩,⟨Z3047,(R Z7236 u88 88),Z3047,Z3047⟩⟩,⟨⟨Z1000,Z4366,Z1000,Z1000⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5377,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),(R Z6304 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3260,Z7492,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u126 Z3294 126),(R Z7569 u88 88),(R u65 Z28 65)⟩,⟨Z1035,Z4534,Z1035,Z1035⟩,⟨Z1807,Z5411,Z1807,Z1807⟩,⟨(R u49 Z2532 49),Z6426,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3545,Z7742,(R u65 Z232 65)⟩,⟨Z1299,Z4779,Z1299,Z1299⟩,⟨Z2020,Z5666,Z2020,Z2020⟩,⟨(R u49 Z2694 49),Z6842,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3793,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u12 Z1433 12),Z4885,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5760,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2871,(R Z6999 u70 70),Z2871,Z2871⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z4047,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1602,Z5282,Z1602,Z1602⟩,⟨(R u45 Z2299 45),Z5857,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3094,Z7405,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3315,Z7604,(R u65 Z65 65)⟩,⟨Z1095,Z4573,Z1095,Z1095⟩,⟨Z1862,Z5457,Z1862,Z1862⟩,⟨(R u49 Z2587 49),Z6598,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3599,Z7779,(R Z323 u23 23)⟩,⟨(R u26 Z1318 26),Z4802,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2051,Z5692,Z2051,Z2051⟩,⟨(R u126 (R u118 Z2774 118) 126),Z6871,(R u126 (R u118 Z2774 118) 126),(R u126 (R u118 Z2774 118) 126)⟩⟩,⟨⟨(R u107 Z557 107),Z3858,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1480,Z5200,Z1480,Z1480⟩,⟨(R Z2202 u110 110),Z5779,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u26 Z2950 26),Z7098,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R Z931 u90 90),Z4236,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1627,Z5306,Z1627,Z1627⟩,⟨(R u109 Z2326 109),(R Z6044 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7429 u88 88),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3375,(R Z7655 u88 88),(R u65 Z126 65)⟩,⟨(R u87 Z1185 87),Z4648,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1885,Z5477,Z1885,Z1885⟩,⟨Z2639,(R Z6730 u70 70),Z2639,Z2639⟩⟩,⟨⟨Z348,Z3675,Z7841,Z348⟩,⟨Z1382,Z4844,Z1382,Z1382⟩,⟨Z2067,Z5713,Z2067,Z2067⟩,⟨(R Z2812 u23 23),(R Z6916 u70 70),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3886,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1515,Z5221,Z1515,Z1515⟩,⟨(R u107 Z2228 107),Z5804,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3009 43),Z7207,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z986,Z4310,Z986,Z986⟩,⟨Z1652,Z5358,Z1652,Z1652⟩,⟨Z2456,Z6118,Z2456,Z2456⟩,⟨(R u126 (R Z3207 u110 110) 126),Z7453,(R u126 (R Z3207 u110 110) 126),(R u126 (R Z3207 u110 110) 126)⟩⟩⟩,⟨⟨⟨Z177,Z3488,Z7697,Z177⟩,⟨Z1213,Z4700,Z1213,Z1213⟩,⟨Z1956,Z5498,Z1956,Z1956⟩,⟨Z2664,Z6796,Z2664,Z2664⟩⟩,⟨⟨Z369,Z3722,Z369,Z369⟩,⟨Z1412,Z4863,Z1412,Z1412⟩,⟨Z2088,Z5738,Z2088,Z2088⟩,⟨Z2840,(R Z6963 u70 70),Z2840,Z2840⟩⟩,⟨⟨Z750,Z4010,Z750,Z750⟩,⟨(R u126 Z1560 126),Z5264,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z5829,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3063,Z7247,Z3063,Z3063⟩⟩,⟨⟨Z1004,Z4476,Z1004,Z1004⟩,⟨Z1754,Z5382,Z1754,Z1754⟩,⟨(R u113 Z2511 113),Z6314,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3264,(R Z7507 u88 88),Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3273,Z7526,(R u1 Z14 1)⟩,⟨Z1009,Z4498,Z1009,Z1009⟩,⟨Z1775,Z5389,Z1775,Z1775⟩,⟨(R u113 Z2516 113),Z6348,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3498,Z7710,(R Z188 u76 76)⟩,⟨Z1219,Z4720,Z1219,Z1219⟩,⟨(R Z1969 u54 54),Z5505,(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨Z2671,Z6809,Z2671,Z2671⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z3756,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u12 Z1419 12),Z4869,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2093,Z5744,Z2093,Z2093⟩,⟨Z2850,(R (R Z6973 u70 70) u88 88),Z2850,Z2850⟩⟩,⟨⟨(R Z774 u80 80),Z4019,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1575,Z5270,Z1575,Z1575⟩,⟨(R u43 (R u12 Z2251 12) 43),Z5839,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3074,Z7256,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3300,Z7578,(R u65 Z34 65)⟩,⟨(R Z1041 u88 88),Z4552,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1833,Z5444,Z1833,Z1833⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6449 u88 88),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R Z268 u14 14),Z3564,Z7754,(R Z268 u14 14)⟩,⟨Z1306,Z4788,Z1306,Z1306⟩,⟨Z2029,Z5674,Z2029,Z2029⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6849,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R u78 Z492 78),Z3806,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1460 u76 76) u90 90),Z4893,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5765,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2891 u88 88),(R Z7004 u70 70),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4206,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u87 Z1607 87),Z5289,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2308 45),Z5867,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3100,Z7413,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3325,(R Z7642 u88 88),(R u1 Z89 1)⟩,⟨Z1101,Z4580,Z1101,Z1101⟩,⟨Z1869,Z5465,Z1869,Z1869⟩,⟨(R u113 Z2604 113),Z6634,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z331,Z3619,Z7788,Z331⟩,⟨(R u26 Z1323 26),Z4807,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2056,Z5698,Z2056,Z2056⟩,⟨(R u118 Z2779 118),(R (R Z6889 u70 70) u88 88),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z3863,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨Z1490,Z5207,Z1490,Z1490⟩,⟨(R u43 Z2211 43),Z5787,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u26 Z2966 26),Z7140,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R Z957 u23 23),Z4250,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1634,Z5316,Z1634,Z1634⟩,⟨(R u45 Z2334 45),(R Z6058 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3151 109),Z7436,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z141,Z3432,(R Z7665 u88 88),Z141⟩,⟨(R u87 Z1190 87),Z4663,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1890,Z5483,Z1890,Z1890⟩,⟨Z2648,Z6756,Z2648,Z2648⟩⟩,⟨⟨Z357,Z3686,Z357,Z357⟩,⟨Z1389,Z4850,Z1389,Z1389⟩,⟨Z2076,Z5720,Z2076,Z2076⟩,⟨(R u87 Z2820 87),(R Z6937 u70 70),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u109 Z663 109),Z3982,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u26 Z1520 26),Z5252,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2234 107),Z5811,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3033 107),Z7225,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z993,Z4332,Z993,Z993⟩,⟨(R (R Z1675 u80 80) u88 88),Z5368,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R (R Z2485 u80 80) u110 110),Z6190,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3232,Z7459,Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3283,Z7533,(R u65 Z21 65)⟩,⟨Z1019,Z4514,Z1019,Z1019⟩,⟨Z1781,Z5400,Z1781,Z1781⟩,⟨(R u113 Z2520 113),(R Z6402 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3506,Z7733,(R Z192 u76 76)⟩,⟨(R Z1224 u23 23),Z4772,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R (R Z1991 u70 70) u110 110),Z5657,(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2675,(R Z6821 u88 88),Z2675,Z2675⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3761,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u12 Z1423 12),Z4875,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2097,Z5751,Z2097,Z2097⟩,⟨Z2860,(R (R Z6980 u70 70) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z4031,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨Z1582,Z5274,Z1582,Z1582⟩,⟨(R u107 Z2271 107),Z5844,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3078,Z7265,Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u126 Z3304 126),Z7588,(R u1 Z41 1)⟩,⟨(R Z1063 u23 23),Z4564,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1847,Z5448,Z1847,Z1847⟩,⟨(R u113 Z2557 113),(R Z6490 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3574,Z7769,(R Z272 u14 14)⟩,⟨(R u26 Z1311 26),Z4792,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2043,Z5682,Z2043,Z2043⟩,⟨(R u113 Z2719 113),Z6855,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z3828,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R (R Z1465 u76 76) u90 90),Z4898,(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨Z2175,Z5770,Z2175,Z2175⟩,⟨(R u113 Z2921 113),(R Z7010 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4216,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u87 Z1613 87),Z5295,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2319 109),Z6000,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3104,Z7421,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3351,(R Z7646 u88 88),(R u1 Z101 1)⟩,⟨Z1109,Z4604,Z1109,Z1109⟩,⟨Z1876,Z5469,Z1876,Z1876⟩,⟨(R u113 Z2614 113),(R Z6716 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z335,Z3635,Z7796,Z335⟩,⟨(R u26 Z1327 26),Z4812,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2060,Z5704,Z2060,Z2060⟩,⟨Z2790,(R Z6904 u70 70),Z2790,Z2790⟩⟩,⟨⟨(R u12 Z589 12),Z3875,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1498,Z5213,Z1498,Z1498⟩,⟨(R u43 Z2217 43),Z5792,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u126 Z2978 126),(R Z7190 u88 88),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u87 Z968 87),Z4280,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1640,Z5320,Z1640,Z1640⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6070 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u126 (R u118 Z3189 118) 126),Z7444,(R u126 (R u118 Z3189 118) 126),(R u126 (R u118 Z3189 118) 126)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3437,Z7688,(R u12 Z158 12)⟩,⟨(R u87 Z1194 87),Z4677,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u45 Z1904 45),Z5488,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2652,Z6782,Z2652,Z2652⟩⟩,⟨⟨(R u16 Z361 16),Z3712,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1393,Z4855,Z1393,Z1393⟩,⟨Z2081,Z5727,Z2081,Z2081⟩,⟨Z2827,(R Z6944 u70 70),Z2827,Z2827⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z3989,(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R (R Z1543 u14 14) u62 62),Z5257,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u107 Z2239 107),Z5818,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3042 107),(R Z7229 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z997,Z4352,Z997,Z997⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5374,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2495 49),Z6298,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3237,Z7467,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 Z3291 126),Z7552,(R u65 Z25 65)⟩,⟨Z1029,Z4524,Z1029,Z1029⟩,⟨(R u43 Z1792 43),Z5407,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2525 49),Z6414,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3521,Z7738,(R u1 Z200 1)⟩,⟨Z1254,Z4776,Z1254,Z1254⟩,⟨Z2015,Z5662,Z2015,Z2015⟩,⟨Z2679,Z6833,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z437 65),Z3767,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1428 26),Z4880,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2101,Z5756,Z2101,Z2101⟩,⟨(R Z2866 u54 54),(R Z6990 u70 70),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u16 Z787 16),Z4036,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1591,Z5279,Z1591,Z1591⟩,⟨(R Z2294 u76 76),Z5853,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3087,(R Z7399 u88 88),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3308,Z7599,(R u1 Z45 1)⟩,⟨(R u87 Z1071 87),Z4570,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1856,Z5453,Z1856,Z1856⟩,⟨(R u49 Z2577 49),Z6549,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z315,Z3579,Z7775,Z315⟩,⟨(R u26 Z1315 26),Z4796,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2048,Z5687,Z2048,Z2048⟩,⟨(R u126 (R u118 Z2769 118) 126),Z6866,(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨(R u107 Z551 107),Z3835,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1471,Z5197,Z1471,Z1471⟩,⟨Z2179,Z5775,Z2179,Z2179⟩,⟨Z2942,Z7073,Z2942,Z2942⟩⟩,⟨⟨Z906,Z4228,Z906,Z906⟩,⟨(R u87 Z1618 87),Z5302,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2323 109),(R Z6034 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7425 u88 88),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3359,(R Z7652 u88 88),(R u65 Z117 65)⟩,⟨(R u118 Z1130 118),Z4632,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1880,Z5474,Z1880,Z1880⟩,⟨Z2628,(R Z6723 u70 70),Z2628,Z2628⟩⟩,⟨⟨Z344,Z3654,Z7818,Z344⟩,⟨(R u26 Z1333 26),Z4841,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2064,Z5710,Z2064,Z2064⟩,⟨(R Z2809 u23 23),(R Z6909 u70 70),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u45 Z638 45),Z3883,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1509,Z5217,Z1509,Z1509⟩,⟨(R u43 Z2225 43),Z5798,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2996 u90 90),Z7200,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z972,Z4300,Z972,Z972⟩,⟨(R u16 Z1644 16),Z5324,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6098 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u126 Z3197 126),Z7450,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨Z164,Z3464,Z7694,Z164⟩,⟨(R (R u87 Z1198 87) u88 88),Z4694,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z1939,Z5494,Z1939,Z1939⟩,⟨Z2661,Z6788,Z2661,Z2661⟩⟩,⟨⟨Z366,Z3718,Z366,Z366⟩,⟨Z1408,Z4860,Z1408,Z1408⟩,⟨Z2085,Z5733,Z2085,Z2085⟩,⟨(R u87 Z2832 87),(R Z6960 u70 70),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z724,Z4004,Z724,Z724⟩,⟨(R u78 Z1553 78),Z5261,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u43 Z2243 43),Z5825,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3052,(R Z7237 u88 88),Z3052,Z3052⟩⟩,⟨⟨Z1001,Z4368,Z1001,Z1001⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5378,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2508 113),Z6306,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3261,(R Z7502 u88 88),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3295,(R Z7570 u88 88),(R u65 Z29 65)⟩,⟨(R Z1036 u88 88),Z4536,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u107 Z1815 107),Z5412,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6430,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R u65 Z233 65),Z3546,Z7743,(R u65 Z233 65)⟩,⟨(R Z1301 u90 90),Z4780,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2021,Z5667,Z2021,Z2021⟩,⟨(R u49 Z2699 49),Z6843,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z459,Z3794,Z459,Z459⟩,⟨Z1444,Z4886,Z1444,Z1444⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5761,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2872,(R Z7000 u70 70),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z797 16),Z4048,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u87 Z1603 87),Z5284,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2300 45),Z5859,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3095,Z7406,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3317,Z7632,(R u65 Z69 65)⟩,⟨Z1096,Z4574,Z1096,Z1096⟩,⟨Z1863,Z5459,Z1863,Z1863⟩,⟨(R u49 Z2588 49),Z6599,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z324 u23 23),Z3613,Z7781,(R Z324 u23 23)⟩,⟨(R u26 Z1319 26),Z4803,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2052,Z5693,Z2052,Z2052⟩,⟨(R u126 (R u118 Z2775 118) 126),Z6872,(R u126 (R u118 Z2775 118) 126),(R u126 (R u118 Z2775 118) 126)⟩⟩,⟨⟨(R u107 Z558 107),Z3859,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1483,Z5201,Z1483,Z1483⟩,⟨(R Z2203 u110 110),Z5780,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u26 Z2956 26),(R Z7109 u88 88),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z932,Z4238,Z932,Z932⟩,⟨(R u16 Z1628 16),Z5307,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 Z2327 109),(R Z6050 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3143 109),(R Z7432 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3378,(R Z7657 u88 88),(R u65 Z127 65)⟩,⟨(R u87 Z1186 87),Z4652,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1886,Z5478,Z1886,Z1886⟩,⟨Z2642,(R Z6736 u88 88),Z2642,Z2642⟩⟩,⟨⟨Z353,Z3680,Z7847,Z353⟩,⟨Z1383,Z4845,Z1383,Z1383⟩,⟨Z2068,Z5714,Z2068,Z2068⟩,⟨(R Z2813 u23 23),(R Z6933 u70 70),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3888,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1516,Z5247,Z1516,Z1516⟩,⟨(R u107 Z2229 107),Z5806,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3011 43),(R Z7215 u88 88),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z989,Z4312,Z989,Z989⟩,⟨Z1658,Z5359,Z1658,Z1658⟩,⟨Z2478,Z6174,Z2478,Z2478⟩,⟨Z3211,Z7454,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z179,Z3489,Z7700,Z179⟩,⟨Z1214,Z4706,Z1214,Z1214⟩,⟨(R Z1964 u54 54),Z5499,(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨Z2665,Z6797,Z2665,Z2665⟩⟩,⟨⟨(R u16 Z370 16),Z3724,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1413,Z4864,Z1413,Z1413⟩,⟨Z2089,Z5739,Z2089,Z2089⟩,⟨Z2845,(R Z6969 u70 70),Z2845,Z2845⟩⟩,⟨⟨Z764,Z4011,Z764,Z764⟩,⟨(R u126 (R u78 Z1561 78) 126),Z5265,(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨(R u43 Z2247 43),Z5831,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3065,Z7248,Z3065,Z3065⟩⟩,⟨⟨Z1005,Z4484,Z1005,Z1005⟩,⟨Z1755,Z5383,Z1755,Z1755⟩,⟨(R u113 Z2512 113),Z6316,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3269,(R Z7511 u88 88),Z3269,Z3269⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34621 ok34621)
