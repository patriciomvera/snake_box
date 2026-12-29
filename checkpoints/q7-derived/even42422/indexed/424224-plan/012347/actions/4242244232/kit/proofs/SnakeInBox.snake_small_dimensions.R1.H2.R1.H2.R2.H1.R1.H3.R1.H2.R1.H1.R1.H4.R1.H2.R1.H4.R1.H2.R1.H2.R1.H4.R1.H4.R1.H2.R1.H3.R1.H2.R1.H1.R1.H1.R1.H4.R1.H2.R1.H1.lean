import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s34676 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 33484548789) (lf 13491876431914) (lf 3589)) (node (lf 14864921995400) (lf 47212579) (lf 14864921995400) (lf 14864921995400)) (node (lf 16791892478100) (lf 24204306476) (lf 16791892478100) (lf 16791892478100)) (node (lf 8599858840176788) (lf 15348110221354) (lf 8599858840176788) (lf 8599858840176788))) (node (node (lf 9804456457) (lf 205711) (lf 12942927487014) (lf 9804456457)) (node (lf 30783394469) (lf 6767925729979408) (lf 30783394469) (lf 30783394469)) (node (lf 130753) (lf 7261750335934528) (lf 130753) (lf 130753)) (node (lf 128723) (lf 32002373742) (lf 128723) (lf 128723))) (node (node (lf 14041896524426) (lf 207147) (lf 8390129521055848) (lf 14041896524426)) (node (lf 10492234943190562) (lf 7471614250740760) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 5912387943877871624) (lf 16383591111688) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 30726757) (lf 12943188059144) (lf 30726757) (lf 30726757))) (node (node (lf 13380115) (lf 218459) (lf 13380115) (lf 13380115)) (node (lf 62738063) (lf 58769436) (lf 62738063) (lf 62738063)) (node (lf 6020685853485730830) (lf 16795911120916) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 121453) (lf 8600948529221644) (lf 121453) (lf 121453)))) (node (node (node (lf 75403) (lf 66973367) (lf 13492950173746) (lf 75403)) (node (lf 19528687039508) (lf 50366016) (lf 19528687039508) (lf 19528687039508)) (node (lf 16257413687) (lf 30109909036) (lf 16257413687) (lf 16257413687)) (node (lf 108231) (lf 14523746509872) (lf 108231) (lf 108231))) (node (node (lf 22720877189) (lf 200975) (lf 16243074062378) (lf 22720877189)) (node (lf 44387975) (lf 26881331216) (lf 44387975) (lf 44387975)) (node (lf 50690737) (lf 7262026287585352) (lf 50690737) (lf 50690737)) (node (lf 49759) (lf 16386432490600) (lf 49759) (lf 49759))) (node (node (lf 54338191) (lf 198969) (lf 54338191) (lf 54338191)) (node (lf 6588484109) (lf 27420301336) (lf 6588484109) (lf 6588484109)) (node (lf 8177645701662856) (lf 29967282188) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 8601235784829092) (lf 8599298724896776) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 11416119813) (lf 207213) (lf 11416119813) (lf 11416119813)) (node (lf 50684561) (lf 25005945886) (lf 50684561) (lf 50684561)) (node (lf 10892382737) (lf 31733923948) (lf 10892382737) (lf 10892382737)) (node (lf 29152847) (lf 11291507836948) (lf 29152847) (lf 29152847)))) (node (node (node (lf 18106885) (lf 33484296408) (lf 14319999819844) (lf 18106885)) (node (lf 30241275545) (lf 58803808) (lf 30241275545) (lf 30241275545)) (node (lf 95803) (lf 8740316997789748) (lf 95803) (lf 95803)) (node (lf 25473561) (lf 16797529073712) (lf 25473561) (lf 25473561))) (node (node (lf 11278859) (lf 213273) (lf 8319478382252080) (lf 11278859)) (node (lf 14107824679) (lf 14039194286104) (lf 14107824679) (lf 14107824679)) (node (lf 5840189336935760900) (lf 33340059726) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 15491735330976) (lf 8383519566338056) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 6581131785) (lf 206149) (lf 6581131785) (lf 6581131785)) (node (lf 31856089765) (lf 44060700) (lf 31856089765) (lf 31856089765)) (node (lf 14649952781) (lf 15347297571854) (lf 14649952781) (lf 14649952781)) (node (lf 31773257) (lf 12253578421260) (lf 31773257) (lf 31773257))) (node (node (lf 14592728181380) (lf 213375) (lf 14592728181380) (lf 14592728181380)) (node (lf 25146254995) (lf 8737566608087080) (lf 25146254995) (lf 25146254995)) (node (lf 30253883081) (lf 14527769911332) (lf 30253883081) (lf 30253883081)) (node (lf 56937) (lf 8174888844025876) (lf 56937) (lf 56937)))) (node (node (node (lf 37556871) (lf 65145) (lf 12116654317604) (lf 37556871)) (node (lf 26147) (lf 17061789054992) (lf 26147) (lf 26147)) (node (lf 25953662637) (lf 30112530486) (lf 25953662637) (lf 25953662637)) (node (lf 47643) (lf 28374507576) (lf 47643) (lf 47643))) (node (node (lf 10342375949) (lf 198949) (lf 16245742149688) (lf 10342375949)) (node (lf 31319216807) (lf 8948395816800280) (lf 31319216807) (lf 31319216807)) (node (lf 54366919) (lf 14522125405192) (lf 54366919) (lf 54366919)) (node (lf 120551) (lf 15964429144072) (lf 120551) (lf 120551))) (node (node (lf 28093784719) (lf 216399) (lf 28093784719) (lf 28093784719)) (node (lf 46487183) (lf 48788508) (lf 46487183) (lf 46487183)) (node (lf 31867640517) (lf 15346762271764) (lf 31867640517) (lf 31867640517)) (node (lf 120427) (lf 7330462833860620) (lf 120427) (lf 120427))) (node (node (lf 7656974857) (lf 26216517660) (lf 7656974857) (lf 7656974857)) (node (lf 15718443541) (lf 7261747114709032) (lf 15718443541) (lf 15718443541)) (node (lf 42515) (lf 29974097958) (lf 42515) (lf 42515)) (node (lf 65923827) (lf 14315704852516) (lf 65923827) (lf 65923827))))) (node (node (node (node (lf 9739) (lf 17075377121460) (lf 16378094476330) (lf 9739)) (node (lf 15482395) (lf 13426115510326) (lf 15482395) (lf 15482395)) (node (lf 15986880051) (lf 25009615916) (lf 15986880051) (lf 15986880051)) (node (lf 45591) (lf 28369310762) (lf 45591) (lf 45591))) (node (node (lf 4758336132710927364) (lf 209815) (lf 15965226037286) (lf 4758336132710927364)) (node (lf 8034429471640226) (lf 6768200607888400) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 66942647) (lf 8739768852584512) (lf 66942647) (lf 66942647)) (node (lf 128667) (lf 16246167885892) (lf 128667) (lf 128667))) (node (node (lf 4165213707) (lf 203057) (lf 4165213707) (lf 4165213707)) (node (lf 49109675) (lf 25004373016) (lf 49109675) (lf 49109675)) (node (lf 31327621829) (lf 15344344246284) (lf 31327621829) (lf 31327621829)) (node (lf 30722597) (lf 15961199505416) (lf 30722597) (lf 30722597))) (node (node (lf 47000211) (lf 213345) (lf 47000211) (lf 47000211)) (node (lf 8737020433) (lf 22590017566) (lf 8737020433) (lf 8737020433)) (node (lf 32132402831) (lf 28364587050) (lf 32132402831) (lf 32132402831)) (node (lf 28613165) (lf 11703823127566) (lf 28613165) (lf 28613165)))) (node (node (node (lf 99987) (lf 16271600185) (lf 49365048) (lf 99987)) (node (lf 81439) (lf 52528712) (lf 81439) (lf 81439)) (node (lf 8739121705) (lf 7049405540625460) (lf 8739121705) (lf 8739121705)) (node (lf 126687) (lf 28369313840) (lf 126687) (lf 126687))) (node (node (lf 27017945737) (lf 213265) (lf 12943198544944) (lf 27017945737)) (node (lf 60649127) (lf 27418204176) (lf 60649127) (lf 60649127)) (node (lf 25953394848) (lf 28506630216) (lf 25953394848) (lf 25953394848)) (node (lf 115423) (lf 16799283079276) (lf 115423) (lf 115423))) (node (node (lf 41754247) (lf 215355) (lf 41754247) (lf 41754247)) (node (lf 23801976485) (lf 28494047256) (lf 23801976485) (lf 23801976485)) (node (lf 20747787) (lf 15972885909516) (lf 20747787) (lf 20747787)) (node (lf 29150759) (lf 12938357251084) (lf 29150759) (lf 29150759))) (node (node (lf 24333593235) (lf 218023) (lf 24333593235) (lf 24333593235)) (node (lf 25950507665) (lf 7894514719031326) (lf 25950507665) (lf 25950507665)) (node (lf 13040392777) (lf 15346766466084) (lf 13040392777) (lf 13040392777)) (node (lf 34288293583) (lf 25274951700) (lf 34288293583) (lf 34288293583)))) (node (node (node (lf 51712645) (lf 32298555) (lf 15970877886544) (lf 51712645)) (node (lf 25946305169) (lf 65111672) (lf 25946305169) (lf 25946305169)) (node (lf 11056284544029722) (lf 8953897133076532) (lf 11056284544029722) (lf 11056284544029722)) (node (lf 59093717) (lf 14526162962482) (lf 59093717) (lf 59093717))) (node (node (lf 37558923) (lf 211229) (lf 25279623218) (lf 37558923)) (node (lf 14105727525) (lf 6766277536267288) (lf 14105727525) (lf 14105727525)) (node (lf 30791801541) (lf 34146942036) (lf 30791801541) (lf 30791801541)) (node (lf 51779) (lf 7328125834763272) (lf 51779) (lf 51779))) (node (node (lf 9575649051678728) (lf 214345) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 25412586125) (lf 13218315528220) (lf 25412586125) (lf 25412586125)) (node (lf 5984586550283113484) (lf 29967806478) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 33481412297) (lf 15964430192652) (lf 33481412297) (lf 33481412297))) (node (node (lf 14429715) (lf 221567) (lf 14429715) (lf 14429715)) (node (lf 8527149196461202) (lf 8738116363905064) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 28105347729) (lf 16246159497252) (lf 28105347729) (lf 28105347729)) (node (lf 29139505) (lf 14313536385044) (lf 29139505) (lf 29139505)))) (node (node (node (lf 43851399) (lf 65089) (lf 12943195399204) (lf 43851399)) (node (lf 91811) (lf 6766963657297936) (lf 91811) (lf 91811)) (node (lf 25819444404) (lf 7190831030108218) (lf 25819444404) (lf 25819444404)) (node (lf 38427) (lf 31733897272) (lf 38427) (lf 38427))) (node (node (lf 4830535838627795972) (lf 207141) (lf 15970885226576) (lf 4830535838627795972)) (node (lf 31317117577) (lf 7470927055968280) (lf 31317117577) (lf 31317117577)) (node (lf 54365831) (lf 14523467587592) (lf 54365831) (lf 54365831)) (node (lf 124651) (lf 12941309003784) (lf 124651) (lf 124651))) (node (node (lf 23798817421) (lf 214357) (lf 23798817421) (lf 23798817421)) (node (lf 62743207) (lf 14594320924700) (lf 62743207) (lf 62743207)) (node (lf 8318658068976836) (lf 15348104454164) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 32298539) (lf 25269661708) (lf 32298539) (lf 32298539))) (node (node (lf 9857679021583368) (lf 26894700572) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 25414690453) (lf 7473128226723880) (lf 25414690453) (lf 25414690453)) (node (lf 108179) (lf 15350793537574) (lf 108179) (lf 108179)) (node (lf 16271074901) (lf 16789606033444) (lf 16271074901) (lf 16271074901))))) (node (node (node (node (lf 71301) (lf 126583) (lf 25279152176) (lf 71301)) (node (lf 49102491) (lf 48842298) (lf 49102491) (lf 49102491)) (node (lf 48064167) (lf 7473128763594796) (lf 48064167) (lf 48064167)) (node (lf 36375) (lf 15352405205034) (lf 36375) (lf 36375))) (node (node (lf 4758337233298133508) (lf 201993) (lf 16243073013798) (lf 4758337233298133508)) (node (lf 85543) (lf 7261194137665552) (lf 85543) (lf 85543)) (node (lf 93855) (lf 27699223616) (lf 93855) (lf 93855)) (node (lf 25475661) (lf 15971293122640) (lf 25475661) (lf 25475661))) (node (node (lf 9501844199707654) (lf 202035) (lf 9501844199707654) (lf 9501844199707654)) (node (lf 8245948021818506) (lf 7894513913724952) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 31329723081) (lf 15346760174604) (lf 31329723081) (lf 31329723081)) (node (lf 61196997) (lf 15968187240456) (lf 61196997) (lf 61196997))) (node (node (lf 7400970914441363) (lf 207203) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 12866065) (lf 23126890526) (lf 12866065) (lf 12866065)) (node (lf 8389164252630158) (lf 55394360) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 31871060172) (lf 12941579013134) (lf 31871060172) (lf 31871060172)))) (node (node (node (lf 5509637) (lf 31773241) (lf 31717382200) (lf 5509637)) (node (lf 19666394950670) (lf 53560908) (lf 19666394950670) (lf 19666394950670)) (node (lf 16255314457) (lf 25011713076) (lf 16255314457) (lf 16255314457)) (node (lf 126615) (lf 14527773057072) (lf 126615) (lf 126615))) (node (node (lf 7047339141565572) (lf 212243) (lf 16241447170096) (lf 7047339141565572)) (node (lf 6587436581) (lf 30102568976) (lf 6587436581) (lf 6587436581)) (node (lf 101059) (lf 34143796296) (lf 101059) (lf 101059)) (node (lf 115297) (lf 5005819820644360) (lf 115297) (lf 115297))) (node (node (lf 7258857692533894) (lf 213313) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 25412589221) (lf 34131213336) (lf 25412589221) (lf 25412589221)) (node (lf 53843595) (lf 16795909023756) (lf 53843595) (lf 53843595)) (node (lf 61197991) (lf 12939162560524) (lf 61197991) (lf 61197991))) (node (node (lf 28628560517) (lf 207221) (lf 28628560517) (lf 28628560517)) (node (lf 7932765715) (lf 27421874206) (lf 7932765715) (lf 7932765715)) (node (lf 21273105) (lf 14523743364132) (lf 21273105) (lf 21273105)) (node (lf 66969319) (lf 16239310198804) (lf 66969319) (lf 66969319)))) (node (node (node (lf 43330181) (lf 65922747) (lf 16799269709932) (lf 43330181)) (node (lf 13215790084240) (lf 6062176698642448) (lf 13215790084240) (lf 13215790084240)) (node (lf 65895099) (lf 8738942876680246) (lf 65895099) (lf 65895099)) (node (lf 59093705) (lf 16246163167282) (lf 59093705) (lf 59093705))) (node (node (lf 40705675) (lf 218397) (lf 26355992632) (lf 40705675)) (node (lf 7663276553) (lf 6344752262828056) (lf 7663276553) (lf 7663276553)) (node (lf 8036082504795268) (lf 28363505190) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 58987) (lf 8313700577454088) (lf 58987) (lf 58987))) (node (node (lf 9575653213214728) (lf 211277) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 6626779844921484) (lf 13218583964700) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 31863445189) (lf 15972886433806) (lf 31863445189) (lf 31863445189)) (node (lf 33481411241) (lf 6203738284902412) (lf 33481411241) (lf 33481411241))) (node (node (lf 40185479) (lf 13426105548816) (lf 40185479) (lf 40185479)) (node (lf 7664330277) (lf 7471616398224424) (lf 7664330277) (lf 7664330277)) (node (lf 7895689420968080) (lf 16795915315236) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 55889) (lf 16792824113172) (lf 55889) (lf 55889)))) (node (node (node (lf 6977933276680327) (lf 31769153) (lf 15964957601828) (lf 6977933276680327)) (node (lf 5263726381306497570) (lf 7892863572529168) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 50689719) (lf 27429214266) (lf 50689719) (lf 50689719)) (node (lf 113363) (lf 32807643192) (lf 113363) (lf 113363))) (node (node (lf 27552717451) (lf 202023) (lf 16386423315560) (lf 27552717451)) (node (lf 8174891678910600) (lf 6415945641256984) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 14114132549) (lf 28369293320) (lf 14114132549) (lf 14114132549)) (node (lf 124579) (lf 12941577440264) (lf 124579) (lf 124579))) (node (node (lf 28093784713) (lf 210263) (lf 28093784713) (lf 28093784713)) (node (lf 87719) (lf 17480549957660) (lf 87719) (lf 87719)) (node (lf 8318657665534092) (lf 28369299476) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 62248651) (lf 13494287108108) (lf 62248651) (lf 62248651))) (node (node (lf 21649239689) (lf 42810398) (lf 21649239689) (lf 21649239689)) (node (lf 32930883221) (lf 27692932136) (lf 32930883221) (lf 32930883221)) (node (lf 6128983214411523140) (lf 15972892725286) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 13096848487663668) (lf 13491339560998) (lf 13096848487663668) (lf 13096848487663668))))) (node (node (node (node (lf 71303) (lf 66974455) (lf 16241460828208) (lf 71303)) (node (lf 3899402765) (lf 14594341644352) (lf 3899402765) (lf 3899402765)) (node (lf 7664855577) (lf 27693980716) (lf 7664855577) (lf 7664855577)) (node (lf 114393) (lf 16247771682858) (lf 114393) (lf 114393))) (node (node (lf 22722974343) (lf 199949) (lf 25277526058) (lf 22722974343)) (node (lf 10351220159693830) (lf 8950044010512400) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 17480565746846) (lf 30115151936) (lf 17480565746846) (lf 17480565746846)) (node (lf 24418845) (lf 16795926849616) (lf 24418845) (lf 24418845))) (node (node (lf 38084235) (lf 210231) (lf 38084235) (lf 38084235)) (node (lf 14642600491) (lf 8739488605966360) (lf 14642600491) (lf 14642600491)) (node (lf 7614145052117128) (lf 15348102357004) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62245541) (lf 8176261622958088) (lf 62245541) (lf 62245541))) (node (node (lf 3898878469) (lf 207209) (lf 3898878469) (lf 3898878469)) (node (lf 50684589) (lf 24469072926) (lf 50684589) (lf 50684589)) (node (lf 13040393805) (lf 29982015556) (lf 13040393805) (lf 13040393805)) (node (lf 16317982808236) (lf 25270185998) (lf 16317982808236) (lf 16317982808236)))) (node (node (node (lf 9705989) (lf 33484826856) (lf 31187877992) (lf 9705989)) (node (lf 42286735) (lf 55658068) (lf 42286735) (lf 42286735)) (node (lf 16255308313) (lf 26890768436) (lf 16255308313) (lf 16255308313)) (node (lf 31765077) (lf 16247773255728) (lf 31765077) (lf 31765077))) (node (node (lf 7048439728771716) (lf 205077) (lf 16243075635248) (lf 7048439728771716)) (node (lf 7663276583) (lf 12389920552984) (lf 7663276583) (lf 7663276583)) (node (lf 11428729413) (lf 33339535436) (lf 11428729413) (lf 11428729413)) (node (lf 15491736383696) (lf 12938087766024) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 10876100109) (lf 198981) (lf 10876100109) (lf 10876100109)) (node (lf 31859235499) (lf 12392068042780) (lf 31859235499) (lf 31859235499)) (node (lf 105037) (lf 15346492262414) (lf 105037) (lf 105037)) (node (lf 64868007) (lf 11291505739788) (lf 64868007) (lf 64868007))) (node (node (lf 14588969297028) (lf 199555) (lf 14588969297028) (lf 14588969297028)) (node (lf 5516420680164066322) (lf 30106239006) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 25469457) (lf 28369307684) (lf 25469457) (lf 25469457)) (node (lf 29153897) (lf 7329639273875476) (lf 29153897) (lf 29153897)))) (node (node (node (lf 69127) (lf 13449173917031518) (lf 8174203796737060) (lf 69127)) (node (lf 15418974875792) (lf 12388846811152) (lf 15418974875792) (lf 15418974875792)) (node (lf 49108635) (lf 27428165686) (lf 49108635) (lf 49108635)) (node (lf 56988313) (lf 55408696) (lf 56988313) (lf 56988313))) (node (node (lf 72205) (lf 215327) (lf 31993158712) (lf 72205)) (node (lf 23800925861) (lf 7189177199251480) (lf 23800925861) (lf 23800925861)) (node (lf 20746823) (lf 14519709476872) (lf 20746823) (lf 20746823)) (node (lf 120549) (lf 12116138418184) (lf 120549) (lf 120549))) (node (node (lf 28089589389) (lf 221517) (lf 28089589389) (lf 28089589389)) (node (lf 8316454338906252) (lf 14592978742300) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 28105345677) (lf 28361959444) (lf 28105345677) (lf 28105345677)) (node (lf 17073763371176) (lf 6204150601765900) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 48049799) (lf 39863832) (lf 48049799) (lf 48049799)) (node (lf 15717393957) (lf 7050091124785192) (lf 15717393957) (lf 15717393957)) (node (lf 15421267873936) (lf 14523475451942) (lf 15421267873936) (lf 15421267873936)) (node (lf 53809) (lf 12254120535076) (lf 53809) (lf 53809)))) (node (node (node (lf 9804452359) (lf 199939) (lf 16380511444004) (lf 9804452359)) (node (lf 24338846373) (lf 6345026066995216) (lf 24338846373) (lf 24338846373)) (node (lf 98999) (lf 30113579066) (lf 98999) (lf 98999)) (node (lf 114379) (lf 31197067368) (lf 114379) (lf 114379))) (node (node (lf 27560057477) (lf 197931) (lf 16799545485422) (lf 27560057477)) (node (lf 87595) (lf 8738114216421400) (lf 87595) (lf 87595)) (node (lf 14114132489) (lf 15352396292104) (lf 14114132489) (lf 14114132489)) (node (lf 28627557) (lf 7330049980126216) (lf 28627557) (lf 28627557))) (node (node (lf 7330463521249416) (lf 221527) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 122539) (lf 53516316) (lf 122539) (lf 122539)) (node (lf 14919441935) (lf 15971277393940) (lf 14919441935) (lf 14919441935)) (node (lf 62772907) (lf 16380505152524) (lf 62772907) (lf 62772907))) (node (node (lf 7610840062175368) (lf 51204136) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 32930876053) (lf 33330098216) (lf 32930876053) (lf 32930876053)) (node (lf 32939281045) (lf 16385209588774) (lf 32939281045) (lf 32939281045)) (node (lf 33484564181) (lf 12117486886954) (lf 33484564181) (lf 33484564181)))))) (node (node (node (node (node (lf 9733) (lf 32943483573) (lf 14316510158890) (lf 9733)) (node (lf 79387) (lf 47269428) (lf 79387) (lf 79387)) (node (lf 16792832788628) (lf 7471616935095340) (lf 16792832788628) (lf 16792832788628)) (node (lf 8600133718083732) (lf 14523744937002) (lf 8600133718083732) (lf 8600133718083732))) (node (node (lf 9808650761) (lf 206083) (lf 8174891259944998) (lf 9808650761)) (node (lf 24338844293) (lf 8738250581634064) (lf 24338844293) (lf 24338844293)) (node (lf 66945695) (lf 26893914176) (lf 66945695) (lf 66945695)) (node (lf 108187) (lf 32804534388) (lf 108187) (lf 108187))) (node (node (lf 14041895736452) (lf 208171) (lf 8601235755161704) (lf 14041895736452)) (node (lf 10492233063875594) (lf 8738251655375896) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 31325523653) (lf 16385201724424) (lf 31325523653) (lf 31325523653)) (node (lf 28625477) (lf 7330599735944200) (lf 28625477) (lf 28625477))) (node (node (lf 4938833749578622995) (lf 221531) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 122511) (lf 65073180) (lf 122511) (lf 122511)) (node (lf 6020685853350202382) (lf 28363014180) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 28628557) (lf 8601223407130636) (lf 28628557) (lf 28628557)))) (node (node (node (lf 83595) (lf 64868023) (lf 14317583900722) (lf 83595)) (node (lf 19528687039500) (lf 51216448) (lf 19528687039500) (lf 19528687039500)) (node (lf 7664849433) (lf 33331146796) (lf 7664849433) (lf 7664849433)) (node (lf 126675) (lf 15348380230704) (lf 126675) (lf 126675))) (node (node (lf 22722974341) (lf 203023) (lf 16380513016874) (lf 22722974341)) (node (lf 60641959) (lf 8950593766330384) (lf 60641959) (lf 60641959)) (node (lf 50690721) (lf 7895344989902920) (lf 50690721) (lf 50690721)) (node (lf 48719) (lf 16798746208360) (lf 48719) (lf 48719))) (node (node (lf 41754251) (lf 205113) (lf 41754251) (lf 41754251)) (node (lf 14642600485) (lf 8950869717981208) (lf 14642600485) (lf 14642600485)) (node (lf 104011) (lf 28369295372) (lf 104011) (lf 104011)) (node (lf 118375) (lf 8319473013542920) (lf 118375) (lf 118375))) (node (node (lf 11422415381) (lf 209261) (lf 11422415381) (lf 11422415381)) (node (lf 25950509737) (lf 8949633572697118) (lf 25950509737) (lf 25950509737)) (node (lf 25469519) (lf 32002359406) (lf 25469519) (lf 25469519)) (node (lf 29150799) (lf 11703824700436) (lf 29150799) (lf 29150799)))) (node (node (node (lf 37032581) (lf 128635) (lf 15969267273796) (lf 37032581)) (node (lf 25946308241) (lf 58769475) (lf 25946308241) (lf 25946308241)) (node (lf 7932237339) (lf 28501387316) (lf 7932237339) (lf 7932237339)) (node (lf 31765065) (lf 28366630962) (lf 31765065) (lf 31765065))) (node (node (lf 19667467) (lf 214297) (lf 8389847126954032) (lf 19667467)) (node (lf 14103629321) (lf 14588952197144) (lf 14103629321) (lf 14103629321)) (node (lf 28642218693) (lf 34145369166) (lf 28642218693) (lf 28642218693)) (node (lf 52837) (lf 11014210853896) (lf 52837) (lf 52837))) (node (node (lf 10876099081) (lf 209221) (lf 10876099081) (lf 10876099081)) (node (lf 25413638797) (lf 12530044393500) (lf 25413638797) (lf 25413638797)) (node (lf 5984586550283113540) (lf 15348102881294) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 31773225) (lf 21511565324) (lf 31773225) (lf 31773225))) (node (node (lf 77335) (lf 215423) (lf 77335) (lf 77335)) (node (lf 32662447763) (lf 23129511976) (lf 32662447763) (lf 32662447763)) (node (lf 28105872017) (lf 15352403632164) (lf 28105872017) (lf 28105872017)) (node (lf 29151793) (lf 12943191204884) (lf 29151793) (lf 29151793)))) (node (node (node (lf 39654023) (lf 33354337) (lf 12942926962724) (lf 39654023)) (node (lf 84643) (lf 37763088) (lf 84643) (lf 84643)) (node (lf 25416264365) (lf 33333768246) (lf 25416264365) (lf 25416264365)) (node (lf 42571) (lf 31193878584) (lf 42571) (lf 42571))) (node (node (lf 10346570253) (lf 199973) (lf 16248963387448) (lf 10346570253)) (node (lf 31317118601) (lf 6345027140737048) (lf 31317118601) (lf 31317118601)) (node (lf 60658375) (lf 15346759126024) (lf 60658375) (lf 60658375)) (node (lf 124647) (lf 16239307053064) (lf 124647) (lf 124647))) (node (node (lf 21647137417) (lf 221519) (lf 21647137417) (lf 21647137417)) (node (lf 62743211) (lf 13769684058140) (lf 62743211) (lf 62743211)) (node (lf 29715958413) (lf 14522665423892) (lf 29715958413) (lf 29715958413)) (node (lf 29153899) (lf 8315625259687948) (lf 29153899) (lf 29153899))) (node (node (lf 9855475836790792) (lf 26220194844) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 15717386773) (lf 8739490753450024) (lf 15717386773) (lf 15717386773)) (node (lf 109267) (lf 28369308710) (lf 109267) (lf 109267)) (node (lf 64349875) (lf 15964972306468) (lf 64349875) (lf 64349875))))) (node (node (node (node (lf 34323) (lf 8742593090398388) (lf 16790411339818) (lf 34323)) (node (lf 15480339) (lf 47793718) (lf 15480339) (lf 15480339)) (node (lf 10915271776429078) (lf 25814925356) (lf 10915271776429078) (lf 10915271776429078)) (node (lf 42567) (lf 14526160865322) (lf 42567) (lf 42567))) (node (node (lf 4758337232222555140) (lf 222127) (lf 13494293923878) (lf 4758337232222555140)) (node (lf 8033879178167428) (lf 25002275856) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 95903) (lf 27430787136) (lf 95903) (lf 95903)) (node (lf 8811378329097370) (lf 16247778498628) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 4165213703) (lf 207153) (lf 4165213703) (lf 4165213703)) (node (lf 45438603) (lf 7050088977301528) (lf 45438603) (lf 45438603)) (node (lf 28104297097) (lf 28361955340) (lf 28104297097) (lf 28104297097)) (node (lf 26511909) (lf 16236078460936) (lf 26511909) (lf 26511909))) (node (node (lf 40709779) (lf 215393) (lf 40709779) (lf 40709779)) (node (lf 12868113) (lf 8948396622106654) (lf 12868113) (lf 12868113)) (node (lf 8389164252632262) (lf 29975199786) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 12814616116631596) (lf 12116139991054) (lf 12814616116631596) (lf 12814616116631596)))) (node (node (node (lf 6836920372497540) (lf 31779433) (lf 26348652600) (lf 6836920372497540)) (node (lf 10069194215795726) (lf 17481641819208) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8739121689) (lf 7190143030029364) (lf 8739121689) (lf 8739121689)) (node (lf 114327) (lf 29979926576) (lf 114327) (lf 114327))) (node (node (lf 27022140041) (lf 215313) (lf 25279098928) (lf 27022140041)) (node (lf 60640903) (lf 8950868644239376) (lf 60640903) (lf 60640903)) (node (lf 99907) (lf 30117249096) (lf 99907) (lf 99907)) (node (lf 114383) (lf 16799286225004) (lf 114383) (lf 114383))) (node (node (lf 27824823943) (lf 219451) (lf 27824823943) (lf 27824823943)) (node (lf 25413638827) (lf 30104666136) (lf 25413638827) (lf 25413638827)) (node (lf 5948486421909898250) (lf 16246153205772) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 62771943) (lf 7328126371634188) (lf 62771943) (lf 62771943))) (node (node (lf 28628560531) (lf 199029) (lf 28628560531) (lf 28628560531)) (node (lf 13217941246096) (lf 8738939655454750) (lf 13217941246096) (lf 13217941246096)) (node (lf 21273161) (lf 14522669618212) (lf 21273161) (lf 21273161)) (node (lf 66969323) (lf 13490531108884) (lf 66969323) (lf 66969323)))) (node (node (node (lf 39131781) (lf 66975475) (lf 16795511613520) (lf 39131781)) (node (lf 30241272465) (lf 66668158) (lf 30241272465) (lf 30241272465)) (node (lf 49641139) (lf 34138553396) (lf 49641139) (lf 49641139)) (node (lf 56994505) (lf 15350796683314) (lf 56994505) (lf 56994505))) (node (node (lf 40704651) (lf 212253) (lf 14317562916914) (lf 40704651)) (node (lf 7661177353) (lf 7047752515075096) (lf 7661177353) (lf 7661177353)) (node (lf 28642216581) (lf 33344778336) (lf 28642216581) (lf 28642216581)) (node (lf 54887) (lf 6906325683415048) (lf 54887) (lf 54887))) (node (node (lf 4902734445166467080) (lf 216393) (lf 4902734445166467080) (lf 4902734445166467080)) (node (lf 31859235493) (lf 17066620905500) (lf 31859235493) (lf 31859235493)) (node (lf 5984586550283110412) (lf 28369296398) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 33481412265) (lf 16239308101644) (lf 33481412265) (lf 33481412265))) (node (node (lf 14433815) (lf 99875) (lf 14433815) (lf 14433815)) (node (lf 8527424074368146) (lf 24203257896) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 30253882001) (lf 16247770109988) (lf 30253882001) (lf 30253882001)) (node (lf 55913) (lf 16787446984724) (lf 55913) (lf 55913)))) (node (node (node (lf 52240007) (lf 33342017) (lf 7330603494040612) (lf 52240007)) (node (lf 84517) (lf 7048438636105744) (lf 84517) (lf 84517)) (node (lf 25819444396) (lf 8738943413551162) (lf 25819444396) (lf 25819444396)) (node (lf 63003) (lf 31999188024) (lf 63003) (lf 63003))) (node (node (lf 4830535840238408708) (lf 208165) (lf 16245763135568) (lf 4830535840238408708)) (node (lf 31319216777) (lf 7893139524179992) (lf 31319216777) (lf 31319216777)) (node (lf 8106588688450694) (lf 15348101308424) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 120515) (lf 7329637663262728) (lf 120515) (lf 120515))) (node (node (lf 28093784717) (lf 217429) (lf 28093784717) (lf 28093784717)) (node (lf 90767) (lf 15418957791260) (lf 90767) (lf 90767)) (node (lf 7754883078391948) (lf 14523739169812) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 28087851) (lf 15961736376332) (lf 28087851) (lf 28087851))) (node (node (lf 9857679021582344) (lf 83484) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 32932981427) (lf 8739765631359016) (lf 32932981427) (lf 32932981427)) (node (lf 109141) (lf 14527770435622) (lf 109141) (lf 109141)) (node (lf 16271067733) (lf 11704633152550) (lf 16271067733) (lf 16271067733))))) (node (node (node (node (lf 75397) (lf 31780407) (lf 13492681738288) (lf 75397)) (node (lf 49100435) (lf 51213370) (lf 49100435) (lf 49100435)) (node (lf 16929599868054) (lf 8739766168229932) (lf 16929599868054) (lf 16929599868054)) (node (lf 60951) (lf 15971283161130) (lf 60951) (lf 60951))) (node (node (lf 20573393543) (lf 206089) (lf 16380511968294) (lf 20573393543)) (node (lf 13838863879) (lf 7894512839983120) (lf 13838863879) (lf 13838863879)) (node (lf 130743) (lf 7895893671979072) (lf 130743) (lf 130743)) (node (lf 25475613) (lf 16246171031632) (lf 25475613) (lf 25475613))) (node (node (lf 9505142734590982) (lf 205107) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 88621) (lf 8738938850148376) (lf 88621) (lf 88621)) (node (lf 31327621769) (lf 14522663326732) (lf 31327621769) (lf 31327621769)) (node (lf 61196965) (lf 16243065149448) (lf 61196965) (lf 61196965))) (node (node (lf 76309) (lf 209251) (lf 76309) (lf 76309)) (node (lf 17064465) (lf 7893690085304350) (lf 17064465) (lf 17064465)) (node (lf 8389164117101710) (lf 55408800) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 31871060140) (lf 12942921195534) (lf 31871060140) (lf 31871060140)))) (node (node (node (lf 9703941) (lf 33485089513) (lf 32791128120) (lf 9703941)) (node (lf 21650814615) (lf 53577292) (lf 21650814615) (lf 21650814615)) (node (lf 8739115545) (lf 8738942608244788) (lf 8739115545) (lf 8739115545)) (node (lf 8670640303869078) (lf 15352406777904) (lf 8670640303869078) (lf 8670640303869078))) (node (node (lf 7048438653193348) (lf 214291) (lf 13494296545328) (lf 7048438653193348)) (node (lf 7661178405) (lf 8952243033784336) (lf 7661178405) (lf 7661178405)) (node (lf 102083) (lf 27702369356) (lf 102083) (lf 102083)) (node (lf 12391577405141072) (lf 5216926054750216) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 74257) (lf 215361) (lf 74257) (lf 74257)) (node (lf 23264578189) (lf 13215362726940) (lf 23264578189) (lf 23264578189)) (node (lf 61710027) (lf 16797519636492) (lf 61710027) (lf 61710027)) (node (lf 64872167) (lf 6906326220285964) (lf 64872167) (lf 64872167))) (node (node (lf 28635902613) (lf 209269) (lf 28635902613) (lf 28635902613)) (node (lf 7933290003) (lf 8950870523287582) (lf 7933290003) (lf 7933290003)) (node (lf 25469513) (lf 15348377084964) (lf 25469513) (lf 25469513)) (node (lf 62770895) (lf 16376749153300) (lf 62770895) (lf 62770895)))) (node (node (node (lf 51718789) (lf 65918651) (lf 6203878945082404) (lf 51718789)) (node (lf 15414813339792) (lf 7188076613873680) (lf 15414813339792) (lf 15414813339792)) (node (lf 25416263339) (lf 25817546806) (lf 25416263339) (lf 25416263339)) (node (lf 65389273) (lf 16247773780018) (lf 65389273) (lf 65389273))) (node (node (lf 44906123) (lf 220445) (lf 27966611512) (lf 44906123)) (node (lf 14107828777) (lf 6415121007530008) (lf 14107828777) (lf 14107828777)) (node (lf 8036632260609156) (lf 28364553770) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 58947) (lf 8384069322156040) (lf 58947) (lf 58947))) (node (node (lf 19499129481) (lf 212301) (lf 19499129481) (lf 19499129481)) (node (lf 8316454742348964) (lf 13768341875740) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 27567950477) (lf 16247764342798) (lf 27567950477) (lf 27567950477)) (node (lf 31332864681) (lf 12941310052364) (lf 31332864681) (lf 31332864681))) (node (node (lf 48050839) (lf 42803216) (lf 48050839) (lf 48050839)) (node (lf 7664330261) (lf 8738253802859560) (lf 7664330261) (lf 7664330261)) (node (lf 14390073069712) (lf 16797525927972) (lf 14390073069712) (lf 14390073069712)) (node (lf 55857) (lf 11429486808100) (lf 55857) (lf 55857)))) (node (node (node (lf 70153) (lf 49729) (lf 14318927126564) (lf 70153)) (node (lf 5263725831013024772) (lf 8737288508952592) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 99003) (lf 8950874281383994) (lf 99003) (lf 99003)) (node (lf 113355) (lf 28371417156) (lf 113355) (lf 113355))) (node (node (lf 27560057483) (lf 204071) (lf 16798740179048) (lf 27560057483)) (node (lf 15965644998792) (lf 6767789364766744) (lf 15965644998792) (lf 15965644998792)) (node (lf 10890807817) (lf 29979906056) (lf 10890807817) (lf 10890807817)) (node (lf 100003) (lf 7329775102217224) (lf 100003) (lf 100003))) (node (node (lf 28097979017) (lf 213335) (lf 28097979017) (lf 28097979017)) (node (lf 44912271) (lf 14595394670620) (lf 44912271) (lf 44912271)) (node (lf 8318658068973708) (lf 14526155098132) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 62248619) (lf 14318920835084) (lf 62248619) (lf 62248619))) (node (node (lf 21649238665) (lf 51199006) (lf 21649238665) (lf 21649238665)) (node (lf 25414683285) (lf 8740315387177000) (lf 25414683285) (lf 25414683285)) (node (lf 6128138514200037396) (lf 16246160021542) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 6705586425683814452) (lf 14315973287974) (lf 6705586425683814452) (lf 6705586425683814452))))) (node (node (node (node (lf 75399) (lf 65400551) (lf 16791216646192) (lf 75399)) (node (lf 12489861645) (lf 14594751899712) (lf 12489861645) (lf 12489861645)) (node (lf 16255315509) (lf 7895890987624492) (lf 16255315509) (lf 16255315509)) (node (lf 111303) (lf 16383600024618) (lf 111303) (lf 111303))) (node (node (lf 27017941639) (lf 203021) (lf 13494294972458) (lf 27017941639)) (node (lf 5299825683971458054) (lf 7191375148781584) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 98881) (lf 33336389696) (lf 98881) (lf 98881)) (node (lf 59095765) (lf 16248990390376) (lf 59095765) (lf 59095765))) (node (node (lf 38084231) (lf 213303) (lf 38084231) (lf 38084231)) (node (lf 6051088909) (lf 26883428376) (lf 6051088909) (lf 6051088909)) (node (lf 8177095005538440) (lf 14523737072652) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 64342725) (lf 8177086256685064) (lf 64342725) (lf 64342725))) (node (node (lf 7121154581) (lf 209257) (lf 7121154581) (lf 7121154581)) (node (lf 46488209) (lf 7471889933956126) (lf 46488209) (lf 46488209)) (node (lf 21274189) (lf 28374548560) (lf 21274189) (lf 21274189)) (node (lf 31869474988) (lf 14318921359374) (lf 31869474988) (lf 31869474988)))) (node (node (node (lf 18094597) (lf 33484826840) (lf 31724748908) (lf 18094597)) (node (lf 7821947101064334) (lf 55674452) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 5622748059043647512) (lf 8739767241971764) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 23374361) (lf 16383601597488) (lf 23374361) (lf 23374361))) (node (node (lf 71179) (lf 206101) (lf 16380514589744) (lf 71179)) (node (lf 6587436553) (lf 12527360030744) (lf 6587436553) (lf 6587436553)) (node (lf 13576213061) (lf 34144844876) (lf 13576213061) (lf 13576213061)) (node (lf 7931769028452512) (lf 7327988395808776) (lf 7931769028452512) (lf 7931769028452512))) (node (node (lf 6581132809) (lf 200005) (lf 6581132809) (lf 6581132809)) (node (lf 31855040141) (lf 12529507520540) (lf 31855040141) (lf 31855040141)) (node (lf 14651005509) (lf 14522126978062) (lf 14651005509) (lf 14651005509)) (node (lf 60657319) (lf 11428944694284) (lf 60657319) (lf 60657319))) (node (node (lf 14592728181394) (lf 201607) (lf 14592728181394) (lf 14592728181394)) (node (lf 5516420955041973266) (lf 33327476766) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 28105874121) (lf 29979920420) (lf 28105874121) (lf 28105874121)) (node (lf 56941) (lf 12941580586004) (lf 56941) (lf 56941)))) (node (node (node (lf 3936775) (lf 66975479) (lf 6204153822991396) (lf 3936775)) (node (lf 18979) (lf 12801165244432) (lf 18979) (lf 18979)) (node (lf 65894059) (lf 8950873744513078) (lf 65894059) (lf 65894059)) (node (lf 65385113) (lf 58554424) (lf 65385113) (lf 65385113))) (node (node (lf 10342373899) (lf 217375) (lf 32798468152) (lf 10342373899)) (node (lf 22726658697) (lf 7470652178059288) (lf 22726658697) (lf 22726658697)) (node (lf 27038279) (lf 28361953288) (lf 27038279) (lf 27038279)) (node (lf 124645) (lf 25274945544) (lf 124645) (lf 124645))) (node (node (lf 21647138441) (lf 210255) (lf 21647138441) (lf 21647138441)) (node (lf 8316454742345868) (lf 17066889341980) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 31867642573) (lf 14521860114452) (lf 31867642573) (lf 31867642573)) (node (lf 16042568028328) (lf 12942115361804) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 6414433838244998) (lf 42807320) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 15717393941) (lf 7894516061208616) (lf 15717393941) (lf 15717393941)) (node (lf 108115) (lf 15348109172774) (lf 108115) (lf 108115)) (node (lf 27566641) (lf 22053679140) (lf 27566641) (lf 27566641)))) (node (node (node (lf 9808646663) (lf 201607) (lf 16792828307492) (lf 9808646663)) (node (lf 23264053893) (lf 23123220496) (lf 23264053893) (lf 23264053893)) (node (lf 50687647) (lf 33334816826) (lf 50687647) (lf 50687647)) (node (lf 128735) (lf 31730792556) (lf 128735) (lf 128735))) (node (node (lf 11839114384516) (lf 199979) (lf 8177094309748804) (lf 11839114384516)) (node (lf 7930664459) (lf 24199063576) (lf 7930664459) (lf 7930664459)) (node (lf 5912387943877872708) (lf 15972884860936) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 30724709) (lf 12112896221192) (lf 30724709) (lf 30724709))) (node (node (lf 7330465535302796) (lf 210267) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 62740111) (lf 54041628) (lf 62740111) (lf 62740111)) (node (lf 6020685853485732934) (lf 16246155302932) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 65918635) (lf 16792822016012) (lf 65918635) (lf 65918635))) (node (node (lf 14864921996436) (lf 45172268) (lf 14864921996436) (lf 14864921996436)) (node (lf 12943601780884) (lf 8953895522463784) (lf 12943601780884) (lf 12943601780884)) (node (lf 8600134121530564) (lf 16795915839526) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 33484564149) (lf 12254925841450) (lf 33484564149) (lf 33484564149)))))) (node (node (node (node (node (lf 5639) (lf 17075377129684) (lf 15965777612842) (lf 5639)) (node (lf 8141339) (lf 47220276) (lf 8141339) (lf 8141339)) (node (lf 93751) (lf 8738254339730476) (lf 93751) (lf 93751)) (node (lf 45639) (lf 28364533802) (lf 45639) (lf 45639))) (node (node (lf 9808654857) (lf 207763) (lf 12943195923494) (lf 9808654857)) (node (lf 30783396517) (lf 24465402896) (lf 30783396517) (lf 30783396517)) (node (lf 95927) (lf 8950600208781376) (lf 95927) (lf 95927)) (node (lf 128715) (lf 14527778299972) (lf 128715) (lf 128715))) (node (node (lf 14041896524420) (lf 198961) (lf 8601373194116200) (lf 14041896524420)) (node (lf 5372024290913567754) (lf 24467500056) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 31327621831) (lf 16795907975176) (lf 31327621831) (lf 31327621831)) (node (lf 28625445) (lf 25268613128) (lf 28625445) (lf 28625445))) (node (node (lf 39660179) (lf 207763) (lf 39660179) (lf 39660179)) (node (lf 16378902432910) (lf 66649116) (lf 16378902432910) (lf 16378902432910)) (node (lf 32132931271) (lf 29973626916) (lf 32132931271) (lf 32132931271)) (node (lf 28625485) (lf 12939163084814) (lf 28625485) (lf 28625485)))) (node (node (node (lf 99979) (lf 8953906156129462) (lf 15966851354674) (lf 99979)) (node (lf 9998687764228108) (lf 14595423774792) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 16255315497) (lf 34136456236) (lf 16255315497) (lf 16255315497)) (node (lf 108183) (lf 28366106672) (lf 108183) (lf 108183))) (node (node (lf 27017941637) (lf 206095) (lf 16792829880362) (lf 27017941637)) (node (lf 24606232199) (lf 7262018771392528) (lf 24606232199) (lf 24606232199)) (node (lf 50684577) (lf 27432884296) (lf 50684577) (lf 50684577)) (node (lf 65119) (lf 16386966215788) (lf 65119) (lf 65119))) (node (node (lf 27824823947) (lf 210235) (lf 27824823947) (lf 27824823947)) (node (lf 14642600461) (lf 27688737816) (lf 14642600461) (lf 14642600461)) (node (lf 20748875) (lf 15350786721804) (lf 20748875) (lf 20748875)) (node (lf 29151847) (lf 11014211902476) (lf 29151847) (lf 29151847))) (node (node (lf 4974933052512019460) (lf 205711) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 23801975441) (lf 7050089782607902) (lf 23801975441) (lf 23801975441)) (node (lf 13040393745) (lf 32804520052) (lf 13040393745) (lf 13040393745)) (node (lf 33349199) (lf 12116141563924) (lf 33349199) (lf 33349199)))) (node (node (node (lf 39129733) (lf 33355323) (lf 16244145182788) (lf 39129733)) (node (lf 30241275537) (lf 58820192) (lf 30241275537) (lf 30241275537)) (node (lf 21594305750042) (lf 30112006196) (lf 21594305750042) (lf 21594305750042)) (node (lf 23368217) (lf 29977243698) (lf 23368217) (lf 23368217))) (node (node (lf 11279883) (lf 217369) (lf 8600953361059888) (lf 11279883)) (node (lf 7663276581) (lf 39860248) (lf 7663276581) (lf 7663276581)) (node (lf 30789702341) (lf 30120394836) (lf 30789702341) (lf 30789702341)) (node (lf 54885) (lf 6202225919532040) (lf 54885) (lf 54885))) (node (node (lf 10884489741) (lf 211273) (lf 10884489741) (lf 10884489741)) (node (lf 31859237549) (lf 45111324) (lf 31859237549) (lf 31859237549)) (node (lf 5984022775292528652) (lf 14523737596942) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 27562537) (lf 25274947596) (lf 27562537) (lf 27562537))) (node (node (lf 8139287) (lf 217471) (lf 8139287) (lf 8139287)) (node (lf 6556824359486610) (lf 7049266491058216) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 30253883025) (lf 15971281588260) (lf 30253883025) (lf 30253883025)) (node (lf 56913) (lf 7330601346556948) (lf 56913) (lf 56913)))) (node (node (node (lf 43848327) (lf 33354305) (lf 8174890991509540) (lf 43848327)) (node (lf 85667) (lf 8736601314180112) (lf 85667) (lf 85667)) (node (lf 25953659565) (lf 8953897401511990) (lf 25953659565) (lf 25953659565)) (node (lf 42523) (lf 31197024312) (lf 42523) (lf 42523))) (node (node (lf 10346576397) (lf 202021) (lf 16244152522820) (lf 10346576397)) (node (lf 23800924809) (lf 6415395885439000) (lf 23800924809) (lf 23800924809)) (node (lf 52792967) (lf 14522662278152) (lf 52792967) (lf 52792967)) (node (lf 118467) (lf 5851894024521736) (lf 118467) (lf 118467))) (node (node (lf 23794621065) (lf 211285) (lf 23794621065) (lf 23794621065)) (node (lf 90791) (lf 14044563013660) (lf 90791) (lf 90791)) (node (lf 31863442061) (lf 15347299144724) (lf 31863442061) (lf 31863442061)) (node (lf 28628523) (lf 8385994004389900) (lf 28628523) (lf 28628523))) (node (node (lf 9857674860046344) (lf 25812566044) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 10844765592773652) (lf 26887622696) (lf 10844765592773652) (lf 10844765592773652)) (node (lf 108227) (lf 29979921446) (lf 108227) (lf 108227)) (node (lf 64874163) (lf 16239850215460) (lf 64874163) (lf 64874163))))) (node (node (node (node (lf 4650039322884967428) (lf 16868812368052) (lf 12255731147824) (lf 4650039322884967428)) (node (lf 41760403) (lf 51211318) (lf 41760403) (lf 41760403)) (node (lf 10915271776422934) (lf 7472853885685804) (lf 10915271776422934) (lf 10915271776422934)) (node (lf 42519) (lf 15350794586154) (lf 42519) (lf 42519))) (node (node (lf 4758337233296296964) (lf 198921) (lf 14318927650854) (lf 4758337233296296964)) (node (lf 8034428933981316) (lf 7050087903559696) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 130747) (lf 7473268886903872) (lf 130747) (lf 130747)) (node (lf 113245) (lf 16383606840388) (lf 113245) (lf 113245))) (node (node (lf 10611335695) (lf 197939) (lf 10611335695) (lf 10611335695)) (node (lf 61692587) (lf 7190826466705432) (lf 61692587) (lf 61692587)) (node (lf 31329718981) (lf 15346491738124) (lf 31329718981) (lf 31329718981)) (node (lf 62247653) (lf 16373517938696) (lf 62247653) (lf 62247653))) (node (node (lf 47001235) (lf 220075) (lf 47001235) (lf 47001235)) (node (lf 8737018385) (lf 7893140329486366) (lf 8737018385) (lf 8737018385)) (node (lf 7825252091006094) (lf 29976772656) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 31871310509) (lf 25274948622) (lf 31871310509) (lf 31871310509)))) (node (node (node (lf 68101) (lf 31779385) (lf 27959271480) (lf 68101)) (node (lf 19666394952726) (lf 14595952257100) (lf 19666394952726) (lf 19666394952726)) (node (lf 16257413685) (lf 8738255413472308) (lf 16257413685) (lf 16257413685)) (node (lf 126663) (lf 14526162438192) (lf 126663) (lf 126663))) (node (node (lf 27022144137) (lf 216337) (lf 14317294481456) (lf 27022144137)) (node (lf 8104935117636742) (lf 27686640656) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 35395) (lf 33338486856) (lf 35395) (lf 35395)) (node (lf 130783) (lf 16799551514734) (lf 130783) (lf 130783))) (node (node (lf 54337159) (lf 209815) (lf 54337159) (lf 54337159)) (node (lf 23801976461) (lf 33325903896) (lf 23801976461) (lf 23801976461)) (node (lf 54368971) (lf 16383592160268) (lf 54368971) (lf 54368971)) (node (lf 64869095) (lf 11015017211916) (lf 64869095) (lf 64869095))) (node (node (lf 28635900563) (lf 202101) (lf 28635900563) (lf 28635900563)) (node (lf 91699) (lf 25811255326) (lf 91699) (lf 91699)) (node (lf 10891858449) (lf 15347303339044) (lf 10891858449) (lf 10891858449)) (node (lf 62772943) (lf 14315164835860) (lf 62772943) (lf 62772943)))) (node (node (node (lf 43326085) (lf 66975467) (lf 16248977021032) (lf 43326085)) (node (lf 30249665177) (lf 66684542) (lf 30249665177) (lf 30249665177)) (node (lf 49641131) (lf 25012237366) (lf 49641131) (lf 49641131)) (node (lf 65385173) (lf 14527773581362) (lf 65385173) (lf 65385173))) (node (node (lf 44898955) (lf 215325) (lf 16380515114034) (lf 44898955)) (node (lf 14107824677) (lf 8736602387921944) (lf 14107824677) (lf 14107824677)) (node (lf 8036632798268098) (lf 34150087776) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 58983) (lf 7328538151626760) (lf 58983) (lf 58983))) (node (node (lf 9575653213215756) (lf 221513) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 31855037069) (lf 47212572) (lf 31855037069) (lf 31855037069)) (node (lf 31864494795) (lf 29979909134) (lf 31864494795) (lf 31864494795)) (node (lf 31333388969) (lf 16789063919628) (lf 31333388969) (lf 31333388969))) (node (node (lf 40185491) (lf 26210220048) (lf 40185491) (lf 40185491)) (node (lf 8527424342803602) (lf 6767928951204904) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 30253879953) (lf 16383598451748) (lf 30253879953) (lf 30253879953)) (node (lf 28627537) (lf 16243068295188) (lf 28627537) (lf 28627537)))) (node (node (node (lf 43855495) (lf 62049) (lf 25275953188) (lf 43855495)) (node (lf 7125357093) (lf 7189176125509648) (lf 7125357093) (lf 7125357093)) (node (lf 25416001708) (lf 25818595386) (lf 25416001708) (lf 25416001708)) (node (lf 6237280849675981850) (lf 32002333752) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 4830535840239196676) (lf 197927) (lf 16383202090064) (lf 4830535840239196676)) (node (lf 12117354301576) (lf 8737564460603416) (lf 12117354301576) (lf 12117354301576)) (node (lf 102985) (lf 14523736024072) (lf 102985) (lf 102985)) (node (lf 120483) (lf 8174062599686152) (lf 120483) (lf 120483))) (node (node (lf 28097979021) (lf 218453) (lf 28097979021) (lf 28097979021)) (node (lf 122545) (lf 17068231524380) (lf 122545) (lf 122545)) (node (lf 8317833031813260) (lf 28358766612) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 62773995) (lf 16236615331852) (lf 62773995) (lf 62773995))) (node (node (lf 21649239701) (lf 99868) (lf 21649239701) (lf 21649239701)) (node (lf 24340417173) (lf 27424495656) (lf 24340417173) (lf 24340417173)) (node (lf 15727897157) (lf 15352404156454) (lf 15727897157) (lf 15727897157)) (node (lf 16271059509) (lf 12116950016038) (lf 16271059509) (lf 16271059509))))) (node (node (node (node (lf 83589) (lf 33353271) (lf 14317315465264) (lf 83589)) (node (lf 49100427) (lf 13770118172736) (lf 49100427) (lf 49100427)) (node (lf 8739122741) (lf 27425544236) (lf 8739122741) (lf 8739122741)) (node (lf 6165082517612825622) (lf 15972893773866) (lf 6165082517612825622) (lf 6165082517612825622))) (node (node (lf 22720877191) (lf 208137) (lf 12942928535594) (lf 22720877191)) (node (lf 10347921624810502) (lf 8738937776406544) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 66940575) (lf 28504533056) (lf 66940575) (lf 66940575)) (node (lf 24422989) (lf 16383609986128) (lf 24422989) (lf 24422989))) (node (node (lf 9505144613639174) (lf 208179) (lf 9505144613639174) (lf 9505144613639174)) (node (lf 6588487205) (lf 25809682456) (lf 6588487205) (lf 6588487205)) (node (lf 31329718921) (lf 15347297047564) (lf 31329718921) (lf 31329718921)) (node (lf 64346853) (lf 16380504103944) (lf 64346853) (lf 64346853))) (node (node (lf 3898878483) (lf 199017) (lf 3898878483) (lf 3898878483)) (node (lf 10700453749739536) (lf 24200636446) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 107089) (lf 58554528) (lf 107089) (lf 107089)) (node (lf 16317982808236) (lf 7330463102296078) (lf 16317982808236) (lf 16317982808236)))) (node (node (node (lf 18092549) (lf 33484559065) (lf 26356039748) (lf 18092549)) (node (lf 42286747) (lf 54085198) (lf 42286747) (lf 42286747)) (node (lf 16257413673) (lf 25817022516) (lf 16257413673) (lf 16257413673)) (node (lf 25473621) (lf 15972895346736) (lf 25473621) (lf 25473621))) (node (node (lf 7048439726935172) (lf 198933) (lf 14318930272304) (lf 7048439726935172)) (node (lf 5513169417) (lf 33323806736) (lf 5513169417) (lf 5513169417)) (node (lf 104131) (lf 28507678796) (lf 104131) (lf 104131)) (node (lf 30257029793) (lf 11013942417416) (lf 30257029793) (lf 30257029793))) (node (node (lf 2285640201) (lf 219457) (lf 2285640201) (lf 2285640201)) (node (lf 31855040165) (lf 13765120637980) (lf 31855040165) (lf 31855040165)) (node (lf 54367883) (lf 29972569102) (lf 54367883) (lf 54367883)) (node (lf 62770887) (lf 8172963624921100) (lf 62770887) (lf 62770887))) (node (node (lf 28635900549) (lf 203659) (lf 28635900549) (lf 28635900549)) (node (lf 5514450355327091730) (lf 27690310686) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 13040390673) (lf 28362960932) (lf 13040390673) (lf 13040390673)) (node (lf 66969295) (lf 16789066016788) (lf 66969295) (lf 66969295)))) (node (node (node (lf 51726981) (lf 17488499299514) (lf 11429459545124) (lf 51726981)) (node (lf 15418974878872) (lf 8736188997316624) (lf 15418974878872) (lf 15418974878872)) (node (lf 25416259227) (lf 26891292726) (lf 25416259227) (lf 25416259227)) (node (lf 59093657) (lf 16383602121778) (lf 59093657) (lf 59093657))) (node (node (lf 53302923) (lf 210207) (lf 31187849272) (lf 53302923)) (node (lf 14105727497) (lf 6766964731039768) (lf 14105727497) (lf 14105727497)) (node (lf 8036632797480068) (lf 15343269451784) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 6381115388755739682) (lf 11291504691208) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 21647138445) (lf 215373) (lf 21647138445) (lf 21647138445)) (node (lf 8315629705185420) (lf 14043220831260) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 31863445133) (lf 16383592684558) (lf 31863445133) (lf 31863445133)) (node (lf 33481396905) (lf 8314800625960972) (lf 33481396905) (lf 33481396905))) (node (node (lf 48049811) (lf 51191824) (lf 48049811) (lf 48049811)) (node (lf 15718443571) (lf 24471694376) (lf 15718443571) (lf 15718443571)) (node (lf 15421268400272) (lf 14522670142502) (lf 15421268400272) (lf 15421268400272)) (node (lf 28615217) (lf 11704364717092) (lf 28615217) (lf 28615217)))) (node (node (node (lf 9802355207) (lf 197891) (lf 15968194580516) (lf 9802355207)) (node (lf 5263726380768838660) (lf 22586347536) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 50689695) (lf 27697650746) (lf 50689695) (lf 50689695)) (node (lf 128733) (lf 28374562896) (lf 128733) (lf 128733))) (node (node (lf 23257750149) (lf 207143) (lf 16386960186476) (lf 23257750149)) (node (lf 15966585310344) (lf 7049264343574552) (lf 15966585310344) (lf 15966585310344)) (node (lf 11964549641) (lf 14526151952392) (lf 11964549641) (lf 11964549641)) (node (lf 8530729332999330) (lf 8174200038640648) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 28097987217) (lf 214359) (lf 28097987217) (lf 28097987217)) (node (lf 62740135) (lf 52465692) (lf 62740135) (lf 62740135)) (node (lf 106063) (lf 15350788818964) (lf 106063) (lf 106063)) (node (lf 65920747) (lf 15968188289036) (lf 65920747) (lf 65920747))) (node (node (lf 29167530633) (lf 13426111840296) (lf 29167530633) (lf 29167530633)) (node (lf 32932981413) (lf 28498241576) (lf 32932981413) (lf 32932981413)) (node (lf 6128983214411523092) (lf 16247770634278) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 13096641922902068) (lf 15965240741926) (lf 13096641922902068) (lf 13096641922902068))))) (node (node (node (node (lf 83591) (lf 65400503) (lf 23932727346) (lf 83591)) (node (lf 19520230533132) (lf 50364451) (lf 19520230533132) (lf 19520230533132)) (node (lf 8739122729) (lf 8740315924047916) (lf 8739122729) (lf 8739122729)) (node (lf 126681) (lf 16385210637354) (lf 126681) (lf 126681))) (node (node (lf 27022135943) (lf 206093) (lf 14318928699434) (lf 27022135943)) (node (lf 10351222038742022) (lf 7261743893483536) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 17068593) (lf 8953898743689280) (lf 17068593) (lf 17068593)) (node (lf 59095757) (lf 16248993536104) (lf 59095757) (lf 59095757))) (node (node (lf 41755279) (lf 214327) (lf 41755279) (lf 41755279)) (node (lf 14641550885) (lf 8950594840072216) (lf 14641550885) (lf 14641550885)) (node (lf 8177644761352328) (lf 15348370793484) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 64342693) (lf 8317823746088968) (lf 64342693) (lf 64342693))) (node (node (lf 11416121877) (lf 199021) (lf 11416121877) (lf 11416121877)) (node (lf 50684585) (lf 7894102402167838) (lf 50684585) (lf 50684585)) (node (lf 10892384785) (lf 29985161296) (lf 10892384785) (lf 10892384785)) (node (lf 122479) (lf 15968188813326) (lf 122479) (lf 122479)))) (node (node (node (lf 9710085) (lf 17144231350488) (lf 31993184366) (lf 9710085)) (node (lf 21650813585) (lf 17483252431956) (lf 21650813585) (lf 21650813585)) (node (lf 5624718383880622104) (lf 27427641396) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 25473609) (lf 16385212210224) (lf 25473609) (lf 25473609))) (node (node (lf 3938827) (lf 208149) (lf 16792831453232) (lf 3938827)) (node (lf 14105727527) (lf 13214557419544) (lf 14105727527) (lf 14105727527)) (node (lf 5840188786643076100) (lf 28508203086) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 15491736383648) (lf 8172413332232200) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 10876100105) (lf 202053) (lf 10876100105) (lf 10876100105)) (node (lf 25413638821) (lf 13216704909340) (lf 25413638821) (lf 25413638821)) (node (lf 10891856397) (lf 15346760698894) (lf 10891856397) (lf 10891856397)) (node (lf 8671741968485542) (lf 11703822603276) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 7471476828873860) (lf 213919) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 25146780339) (lf 34132786206) (lf 25146780339) (lf 25146780339)) (node (lf 30253883085) (lf 14526159292452) (lf 30253883085) (lf 30253883085)) (node (lf 29153873) (lf 12942117458964) (lf 29153873) (lf 29153873)))) (node (node (node (lf 10228231) (lf 66975471) (lf 12942121653284) (lf 10228231)) (node (lf 20003) (lf 13213483677712) (lf 20003) (lf 20003)) (node (lf 8809037429298330) (lf 27696602166) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 47691) (lf 28371355704) (lf 47691) (lf 47691))) (node (node (lf 3896777221) (lf 218399) (lf 16244131530808) (lf 3896777221)) (node (lf 31317118629) (lf 8737289582694424) (lf 31317118629) (lf 31317118629)) (node (lf 19172871) (lf 14521856968712) (lf 19172871) (lf 19172871)) (node (lf 117443) (lf 13490527963144) (lf 117443) (lf 117443))) (node (node (lf 23794622089) (lf 213327) (lf 23794622089) (lf 23794622089)) (node (lf 46487207) (lf 47737884) (lf 46487207) (lf 46487207)) (node (lf 29717011085) (lf 15346493835284) (lf 29717011085) (lf 29717011085)) (node (lf 17073763356840) (lf 8315212942824460) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 78361) (lf 39880216) (lf 78361) (lf 78361)) (node (lf 7664323093) (lf 8738940997632040) (lf 7664323093) (lf 7664323093)) (node (lf 43603) (lf 14523743888422) (lf 43603) (lf 43603)) (node (lf 41521) (lf 25276006436) (lf 41521) (lf 41521)))) (node (node (node (lf 9804452357) (lf 201987) (lf 12942122177574) (lf 9804452357)) (node (lf 30781297317) (lf 24196966416) (lf 30781297317) (lf 30781297317)) (node (lf 66945719) (lf 34140126266) (lf 66945719) (lf 66945719)) (node (lf 114331) (lf 31733938284) (lf 114331) (lf 114331))) (node (node (lf 14038137640068) (lf 203051) (lf 8317831799152708) (lf 14038137640068)) (node (lf 14376785419) (lf 8949220450527256) (lf 14376785419) (lf 14376785419)) (node (lf 5911824443228325896) (lf 16246152157192) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 27576901) (lf 12942919622664) (lf 27576901) (lf 27576901))) (node (node (lf 7330465535301768) (lf 212315) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 85647) (lf 17070915889180) (lf 85647) (lf 85647)) (node (lf 6020121941324106766) (lf 16247765915668) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 61707947) (lf 8316999649232908) (lf 61707947) (lf 61707947))) (node (node (lf 14863981684872) (lf 51206188) (lf 14863981684872) (lf 14863981684872)) (node (lf 16792832795812) (lf 34135407656) (lf 16792832795812) (lf 16792832795812)) (node (lf 7755433910044820) (lf 16797526452262) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 33484557013) (lf 22858985514) (lf 33484557013) (lf 33484557013)))))) (node (node (node (node (node (lf 9735) (lf 17075377129652) (lf 16240655521834) (lf 9735)) (node (lf 15481371) (lf 51210292) (lf 15481371) (lf 15481371)) (node (lf 7664854567) (lf 24472742956) (lf 7664854567) (lf 7664854567)) (node (lf 61017) (lf 29975146538) (lf 61017) (lf 61017))) (node (node (lf 4757210232804084740) (lf 208131) (lf 25276477478) (lf 4757210232804084740)) (node (lf 6345029317903492) (lf 8949356815739920) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 49114783) (lf 7473131447949376) (lf 49114783) (lf 49114783)) (node (lf 104091) (lf 15971289976900) (lf 104091) (lf 104091))) (node (node (lf 73231) (lf 201009) (lf 8601373730987116) (lf 73231)) (node (lf 10492234942923786) (lf 8949357889481752) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 31325523593) (lf 15343538936844) (lf 31325523593) (lf 31325523593)) (node (lf 30722629) (lf 14311925772296) (lf 30722629) (lf 30722629))) (node (node (lf 40708755) (lf 211297) (lf 40708755) (lf 40708755)) (node (lf 90673) (lf 7048440515153950) (lf 90673) (lf 90673)) (node (lf 32132931215) (lf 29974151206) (lf 32132931215) (lf 32132931215)) (node (lf 28625453) (lf 11291506264078) (lf 28625453) (lf 28625453)))) (node (node (node (lf 83603) (lf 127609) (lf 16241729263666) (lf 83603)) (node (lf 19528687036428) (lf 52512328) (lf 19528687036428) (lf 19528687036428)) (node (lf 16255315481) (lf 6767930561817652) (lf 16255315481) (lf 16255315481)) (node (lf 114375) (lf 29976719408) (lf 114375) (lf 114375))) (node (node (lf 22722978441) (lf 211217) (lf 8317828309491754) (lf 22722978441)) (node (lf 48057991) (lf 8739762410133520) (lf 48057991) (lf 48057991)) (node (lf 25953657505) (lf 27701320776) (lf 25953657505) (lf 25953657505)) (node (lf 48671) (lf 16386969361516) (lf 48671) (lf 48671))) (node (node (lf 54337163) (lf 212283) (lf 54337163) (lf 54337163)) (node (lf 14641547789) (lf 8740313239693336) (lf 14641547789) (lf 14641547789)) (node (lf 20223499) (lf 15971275296780) (lf 20223499) (lf 20223499)) (node (lf 27577895) (lf 6202226456402956) (lf 27577895) (lf 27577895))) (node (node (lf 4974933053048890372) (lf 209263) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 25950509713) (lf 7261196016713758) (lf 25950509713) (lf 25950509713)) (node (lf 21274129) (lf 14522132745252) (lf 21274129) (lf 21274129)) (node (lf 12886153764588622) (lf 21513662484) (lf 12886153764588622) (lf 12886153764588622)))) (node (node (node (lf 43324037) (lf 32302651) (lf 16793901000772) (lf 43324037)) (node (lf 30249665183) (lf 17484863044704) (lf 30249665183) (lf 30249665183)) (node (lf 21594305745946) (lf 33333243956) (lf 21594305745946) (lf 21594305745946)) (node (lf 31765017) (lf 28369314866) (lf 31765017) (lf 31765017))) (node (node (lf 19682827) (lf 220441) (lf 8390122004863024) (lf 19682827)) (node (lf 6587435529) (lf 5921852599843864) (lf 6587435529) (lf 6587435529)) (node (lf 28641168005) (lf 33341632596) (lf 28641168005) (lf 28641168005)) (node (lf 58981) (lf 12938356202504) (lf 58981) (lf 58981))) (node (node (lf 10884489737) (lf 213321) (lf 10884489737) (lf 10884489737)) (node (lf 31856089741) (lf 12531118139420) (lf 31856089741) (lf 31856089741)) (node (lf 5984585725245949964) (lf 28357193742) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 6489412817325690920) (lf 13490529011724) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 14430743) (lf 219519) (lf 14430743) (lf 14430743)) (node (lf 8527424343074466) (lf 7471478959269928) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 30253882057) (lf 15972892200996) (lf 30253882057) (lf 30253882057)) (node (lf 56881) (lf 25271758868) (lf 56881) (lf 56881)))) (node (node (node (lf 52236935) (lf 65121) (lf 8315628480913444) (lf 52236935)) (node (lf 87715) (lf 21244165136) (lf 87715) (lf 87715)) (node (lf 13219555535020) (lf 34139077686) (lf 13219555535020) (lf 13219555535020)) (node (lf 63051) (lf 31730751544) (lf 63051) (lf 63051))) (node (node (lf 4829408839209325572) (lf 204069) (lf 16381591477316) (lf 4829408839209325572)) (node (lf 31319216805) (lf 7189452077160472) (lf 31319216805) (lf 31319216805)) (node (lf 60661447) (lf 15347295998984) (lf 60661447) (lf 60661447)) (node (lf 118435) (lf 11288262494216) (lf 118435) (lf 118435))) (node (node (lf 28089588361) (lf 212309) (lf 28089588361) (lf 28089588361)) (node (lf 46485135) (lf 14182002491420) (lf 46485135) (lf 46485135)) (node (lf 31867640461) (lf 14523470733332) (lf 31867640461) (lf 31867640461)) (node (lf 29152811) (lf 12943189107724) (lf 29152811) (lf 29152811))) (node (node (lf 9857679021583380) (lf 26222821404) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 25414690469) (lf 8950596987555880) (lf 25414690469) (lf 25414690469)) (node (lf 124627) (lf 14526159816742) (lf 124627) (lf 124627)) (node (lf 125557) (lf 16377289169956) (lf 125557) (lf 125557))))) (node (node (node (node (lf 69253) (lf 17075373451444) (lf 23664291888) (lf 69253)) (node (lf 41760395) (lf 17480967322678) (lf 41760395) (lf 41760395)) (node (lf 10915271640894486) (lf 26888671276) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 60999) (lf 14527771484202) (lf 60999) (lf 60999))) (node (node (lf 4758337233298133510) (lf 200969) (lf 15968195104806) (lf 4758337233298133510)) (node (lf 8034429470852228) (lf 7190825392963600) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 66942623) (lf 7895481355115584) (lf 66942623) (lf 66942623)) (node (lf 25475669) (lf 15970863195728) (lf 25475669) (lf 25475669))) (node (node (lf 10611334663) (lf 199987) (lf 10611334663) (lf 10611334663)) (node (lf 61691531) (lf 7261195211407384) (lf 61691531) (lf 61691531)) (node (lf 31325522569) (lf 14522126453772) (lf 31325522569) (lf 31325522569)) (node (lf 64344805) (lf 14318919786504) (lf 64344805) (lf 64344805))) (node (node (lf 47003283) (lf 202083) (lf 47003283) (lf 47003283)) (node (lf 17064489) (lf 8737565265909790) (lf 17064489) (lf 17064489)) (node (lf 8389164252632206) (lf 28366684210) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 31869737645) (lf 12941310576654) (lf 31869737645) (lf 31869737645)))) (node (node (node (lf 3412485) (lf 16271069753) (lf 31180509240) (lf 3412485)) (node (lf 19666394952718) (lf 14595960645708) (lf 19666394952718) (lf 19666394952718)) (node (lf 7664325145) (lf 24474840116) (lf 7664325145) (lf 7664325145)) (node (lf 102039) (lf 15350796159024) (lf 102039) (lf 102039))) (node (node (lf 5921439234722948) (lf 220433) (lf 15966568214576) (lf 5921439234722948)) (node (lf 86569) (lf 28491950096) (lf 86569) (lf 86569)) (node (lf 38467) (lf 8953899817431112) (lf 38467) (lf 38467)) (node (lf 114335) (lf 16799554660462) (lf 114335) (lf 114335))) (node (node (lf 54345359) (lf 211265) (lf 54345359) (lf 54345359)) (node (lf 31856089771) (lf 8953893374980120) (lf 31856089771) (lf 31856089771)) (node (lf 61709003) (lf 16385202773004) (lf 61709003) (lf 61709003)) (node (lf 61198023) (lf 5850795049756684) (lf 61198023) (lf 61198023))) (node (node (lf 24333593221) (lf 205173) (lf 24333593221) (lf 24333593221)) (node (lf 7933291059) (lf 26885001246) (lf 7933291059) (lf 7933291059)) (node (lf 25469517) (lf 15348108648484) (lf 25469517) (lf 25469517)) (node (lf 34288291535) (lf 15964432289812) (lf 34288291535) (lf 34288291535)))) (node (node (node (lf 51714693) (lf 66975419) (lf 16798732839016) (lf 51714693)) (node (lf 30249665169) (lf 10464695169040) (lf 30249665169) (lf 30249665169)) (node (lf 49641115) (lf 7190830493237302) (lf 49641115) (lf 49641115)) (node (lf 56994457) (lf 15971285258290) (lf 56994457) (lf 56994457))) (node (node (lf 53287563) (lf 217373) (lf 16792831977522) (lf 53287563)) (node (lf 14103628297) (lf 21246262296) (lf 14103628297) (lf 14103628297)) (node (lf 7473132551373956) (lf 34156379256) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 52803) (lf 8172963088050184) (lf 52803) (lf 52803))) (node (node (lf 9575653213215752) (lf 209227) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 31859235469) (lf 17478939338780) (lf 31859235469) (lf 31859235469)) (node (lf 28105348749) (lf 15352397864974) (lf 28105348749) (lf 28105348749)) (node (lf 33481411273) (lf 5992632050796556) (lf 33481411273) (lf 33481411273))) (node (node (lf 41759383) (lf 13216054804496) (lf 41759383) (lf 41759383)) (node (lf 92725) (lf 7190141419416616) (lf 92725) (lf 92725)) (node (lf 15421268400328) (lf 16385209064484) (lf 15421268400328) (lf 15421268400328)) (node (lf 28627505) (lf 16380507249684) (lf 28627505) (lf 28627505)))) (node (node (node (lf 52252295) (lf 62017) (lf 14315683868708) (lf 52252295)) (node (lf 5262036981152760836) (lf 7259544870211600) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 25819441324) (lf 26892341306) (lf 25819441324) (lf 25819441324)) (node (lf 114397) (lf 32804497464) (lf 114397) (lf 114397))) (node (node (lf 23257750155) (lf 200999) (lf 16248984361064) (lf 23257750155)) (node (lf 15966585310372) (lf 23125317656) (lf 15966585310372) (lf 15966585310372)) (node (lf 9816541705) (lf 28355620872) (lf 9816541705) (lf 9816541705)) (node (lf 124611) (lf 11425701448712) (lf 124611) (lf 124611))) (node (node (lf 23798817417) (lf 221525) (lf 23798817417) (lf 23798817417)) (node (lf 62743183) (lf 50364444) (lf 62743183) (lf 62743183)) (node (lf 8318658068976780) (lf 29969379348) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 65919723) (lf 16786373242892) (lf 65919723) (lf 65919723))) (node (node (lf 20574972553) (lf 34142485532) (lf 20574972553) (lf 20574972553)) (node (lf 32930883237) (lf 7895478133890088) (lf 32930883237) (lf 32930883237)) (node (lf 15725791765) (lf 15971282112550) (lf 15725791765) (lf 15725791765)) (node (lf 15729994293) (lf 25276530726) (lf 15729994293) (lf 15729994293))))) (node (node (node (node (lf 99973) (lf 65400563) (lf 15966582919216) (lf 99973)) (node (lf 12803069781130) (lf 14044996081728) (lf 12803069781130) (lf 12803069781130)) (node (lf 7664855593) (lf 8950872402335788) (lf 7664855593) (lf 7664855593)) (node (lf 111315) (lf 16246161070122) (lf 111315) (lf 111315))) (node (node (lf 27015844487) (lf 198925) (lf 8315629286219818) (lf 27015844487)) (node (lf 10351222039006754) (lf 25807585296) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 130719) (lf 8741143242129472) (lf 130719) (lf 130719)) (node (lf 24422941) (lf 16385220598864) (lf 24422941) (lf 24422941))) (node (node (lf 21378702987) (lf 219445) (lf 21378702987) (lf 21378702987)) (node (lf 6588487181) (lf 8950045084254232) (lf 6588487181) (lf 6588487181)) (node (lf 8177645701663940) (lf 14523468636172) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62245573) (lf 7331836686534664) (lf 62245573) (lf 62245573))) (node (node (lf 11416119827) (lf 201065) (lf 11416119827) (lf 11416119827)) (node (lf 46488233) (lf 7893827524258846) (lf 46488233) (lf 46488233)) (node (lf 10892384841) (lf 28371402820) (lf 10892384841) (lf 10892384841)) (node (lf 31871047852) (lf 12943189632014) (lf 31871047852) (lf 31871047852)))) (node (node (node (lf 5511685) (lf 17144231350488) (lf 27966652496) (lf 5511685)) (node (lf 42286743) (lf 54101582) (lf 42286743) (lf 42286743)) (node (lf 16257413657) (lf 8739492364062772) (lf 16257413657) (lf 16257413657)) (node (lf 23374409) (lf 16246162642992) (lf 23374409) (lf 23374409))) (node (node (lf 7048439728771718) (lf 202005) (lf 15968197726256) (lf 7048439728771718)) (node (lf 14103629349) (lf 34129116176) (lf 14103629349) (lf 14103629349)) (node (lf 100933) (lf 30118297676) (lf 100933) (lf 100933)) (node (lf 30255981217) (lf 6202088480577544) (lf 30255981217) (lf 30255981217))) (node (node (lf 6581132813) (lf 222127) (lf 6581132813) (lf 6581132813)) (node (lf 25412589197) (lf 41434140) (lf 25412589197) (lf 25412589197)) (node (lf 8247326714725514) (lf 14521858541582) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 62770855) (lf 8313701114325004) (lf 62770855) (lf 62770855))) (node (node (lf 12389946041476) (lf 215971) (lf 12389946041476) (lf 12389946041476)) (node (lf 5516420955310679586) (lf 28495620126) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 21271057) (lf 29973573668) (lf 21271057) (lf 21271057)) (node (lf 17486886587598) (lf 12941312149524) (lf 17486886587598) (lf 17486886587598)))) (node (node (node (lf 6907426824589445) (lf 130687) (lf 12941584780324) (lf 6907426824589445)) (node (lf 15418974878864) (lf 20438855696) (lf 15418974878864) (lf 15418974878864)) (node (lf 33738290859) (lf 8950598866604086) (lf 33738290859) (lf 33738290859)) (node (lf 65385161) (lf 16795918985266) (lf 65385161) (lf 65385161))) (node (node (lf 7118946179815563) (lf 213279) (lf 31724722232) (lf 7118946179815563)) (node (lf 14107824649) (lf 7048439709847576) (lf 14107824649) (lf 14107824649)) (node (lf 101959) (lf 15343537888264) (lf 101959) (lf 101959)) (node (lf 118501) (lf 11703821554696) (lf 118501) (lf 118501))) (node (node (lf 23794622093) (lf 216397) (lf 23794622093) (lf 23794622093)) (node (lf 8316454742348940) (lf 14180660309020) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 31864494789) (lf 16385203297294) (lf 31864494789) (lf 31864494789)) (node (lf 17073763371208) (lf 12941578488844) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 48053911) (lf 13426107645976) (lf 48053911) (lf 48053911)) (node (lf 7126927893) (lf 25008567336) (lf 7126927893) (lf 7126927893)) (node (lf 15421268398224) (lf 15347303863334) (lf 15421268398224) (lf 15421268398224)) (node (lf 53841) (lf 12116681580580) (lf 53841) (lf 53841)))) (node (node (node (lf 5509485063) (lf 199555) (lf 16243072489508) (lf 5509485063)) (node (lf 5263726381305709572) (lf 8948394743058448) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 66945723) (lf 28502960186) (lf 66945723) (lf 66945723)) (node (lf 113307) (lf 31193921640) (lf 113307) (lf 113307))) (node (node (lf 27560059533) (lf 208167) (lf 16799277049964) (lf 27560059533)) (node (lf 15966585309320) (lf 7471476811786264) (lf 15966585309320) (lf 15966585309320)) (node (lf 14112033289) (lf 14527762571272) (lf 14112033289) (lf 14112033289)) (node (lf 117349) (lf 12942114313224) (lf 117349) (lf 117349))) (node (node (lf 6203464102779016) (lf 217431) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 87695) (lf 17069842143260) (lf 87695) (lf 87695)) (node (lf 10892383759) (lf 14527765717012) (lf 10892383759) (lf 10892383759)) (node (lf 62772939) (lf 16243066198028) (lf 62772939) (lf 62772939))) (node (node (lf 11015690987656) (lf 44123688) (lf 11015690987656) (lf 11015690987656)) (node (lf 32932981397) (lf 30108860456) (lf 32932981397) (lf 32932981397)) (node (lf 32941386389) (lf 16383598976038) (lf 32941386389) (lf 32941386389)) (node (lf 13096848483985460) (lf 16240118650918) (lf 13096848483985460) (lf 13096848483985460))))) (node (node (node (node (lf 99975) (lf 66973415) (lf 25279676466) (lf 99975)) (node (lf 9998687764228108) (lf 50415168) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 8739122713) (lf 28499290156) (lf 8739122713) (lf 8739122713)) (node (lf 111255) (lf 16795916888106) (lf 111255) (lf 111255))) (node (node (lf 20573393541) (lf 208141) (lf 15968196153386) (lf 20573393541)) (node (lf 48059047) (lf 8739487532224528) (lf 48059047) (lf 48059047)) (node (lf 42966741040) (lf 34141699136) (lf 42966741040) (lf 42966741040)) (node (lf 58043085) (lf 16386429344872) (lf 58043085) (lf 58043085))) (node (node (lf 27824824975) (lf 219447) (lf 27824824975) (lf 27824824975)) (node (lf 14641550861) (lf 7473126079240216) (lf 14641550861) (lf 14641550861)) (node (lf 8177645701663880) (lf 28356669452) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 60132005) (lf 8388192490790920) (lf 60132005) (lf 60132005))) (node (node (lf 11422413333) (lf 203117) (lf 11422413333) (lf 11422413333)) (node (lf 46486161) (lf 8738527338591262) (lf 46486161) (lf 46486161)) (node (lf 21274185) (lf 31193907304) (lf 21274185) (lf 21274185)) (node (lf 33349227) (lf 16243066722318) (lf 33349227) (lf 33349227)))) (node (node (node (lf 18098693) (lf 33484820696) (lf 32798490740) (lf 18098693)) (node (lf 25946308249) (lf 58769443) (lf 25946308249) (lf 25946308249)) (node (lf 5624718865319612440) (lf 27696077876) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 31769177) (lf 16795918460976) (lf 31769177) (lf 31769177))) (node (node (lf 7084555) (lf 211225) (lf 8176266991667248) (lf 7084555)) (node (lf 7661178377) (lf 13764315330584) (lf 7661178377) (lf 7661178377)) (node (lf 5840189336398889988) (lf 30118821966) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 15491736379552) (lf 8313150821636104) (lf 15491736379552) (lf 15491736379552))) (node (node (lf 10884489743) (lf 204101) (lf 10884489743) (lf 10884489743)) (node (lf 23801973389) (lf 17065010286620) (lf 23801973389) (lf 23801973389)) (node (lf 14651005453) (lf 14522663851022) (lf 14651005453) (lf 14651005453)) (node (lf 119401) (lf 12116139466764) (lf 119401) (lf 119401))) (node (node (lf 14592727393412) (lf 211867) (lf 14592727393412) (lf 14592727393412)) (node (lf 24609384083) (lf 7470929203451944) (lf 24609384083) (lf 24609384083)) (node (lf 28105874065) (lf 15350793013284) (lf 28105874065) (lf 28105874065)) (node (lf 29153841) (lf 12942922768404) (lf 29153841) (lf 29153841)))) (node (node (node (lf 10231303) (lf 17557085609182) (lf 8315216164049956) (lf 10231303)) (node (lf 22051) (lf 13763241588752) (lf 22051) (lf 22051)) (node (lf 25953662645) (lf 28501911606) (lf 25953662645) (lf 25953662645)) (node (lf 63069) (lf 29981968440) (lf 63069) (lf 63069))) (node (node (lf 6047408653) (lf 220447) (lf 15970863194168) (lf 6047408653)) (node (lf 23800925833) (lf 22588444696) (lf 23800925833) (lf 23800925833)) (node (lf 27041351) (lf 15346490689544) (lf 27041351) (lf 27041351)) (node (lf 117411) (lf 14315161690120) (lf 117411) (lf 117411))) (node (node (lf 28089589385) (lf 215375) (lf 28089589385) (lf 28089589385)) (node (lf 90795) (lf 13219120837660) (lf 90795) (lf 90795)) (node (lf 31864494733) (lf 14522128550932) (lf 31864494733) (lf 31864494733)) (node (lf 17073762832552) (lf 12942920671244) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 7656975881) (lf 51195928) (lf 7656975881) (lf 7656975881)) (node (lf 15718443557) (lf 25813876776) (lf 15718443557) (lf 15718443557)) (node (lf 58963) (lf 28363485222) (lf 58963) (lf 58963)) (node (lf 30729779) (lf 13491071125540) (lf 30729779) (lf 30729779)))) (node (node (node (lf 5509489161) (lf 203659) (lf 12116922753062) (lf 5509489161)) (node (lf 24337795717) (lf 8949219376785424) (lf 24337795717) (lf 24337795717)) (node (lf 98975) (lf 7191381591232576) (lf 98975) (lf 98975)) (node (lf 108235) (lf 31999228014) (lf 108235) (lf 108235))) (node (node (lf 7189451020506244) (lf 204075) (lf 8319482677219408) (lf 7189451020506244)) (node (lf 10488934528992266) (lf 6767926803721240) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 5912387943877872648) (lf 16247762769928) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 27576869) (lf 7330462296989704) (lf 27576869) (lf 27576869))) (node (node (lf 75283) (lf 217435) (lf 75283) (lf 75283)) (node (lf 122535) (lf 55617564) (lf 122535) (lf 122535)) (node (lf 6020685853485732878) (lf 16383594257428) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 8812479994762410) (lf 8388193027661836) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 14864921996424) (lf 13426114986036) (lf 14864921996424) (lf 14864921996424)) (node (lf 16792832795796) (lf 7190004517333036) (lf 16792832795796) (lf 16792832795796)) (node (lf 8600134121530516) (lf 14523476500522) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 33484556981) (lf 25277579306) (lf 33484556981) (lf 33484556981)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc0a2fa7908fbe1309e0e29088ce198869677c9e3a3b2818218191fa43f92221dc880e8cb9de58cdcfe621383498cbc6fe88862972339dfe8a5a32d8ccc4c60268692143632f8be9e422c49e2e383895a131851214686621a4869601680a277c9d7678e9d9a12f81823b28a822f7860626091f24dc92718cad37648362fb38e84c68be85121fa9e1d8c5e31678e534744493458c9d3724764b1313180aa38f8519290ca427819e0e8be8b11478d0fe478532736a91124c96323026851d2c4c79e13187a61ea9d9a79080a238e851d035c9660358b1239a89d58a5ce2638ca29678d631f3b28601290ca428c6c89678763171a59e1d8c4cf228c3cede3b88d158c2cfa678e62bf18988ce8af9dfd290ca42766879e7878312131878a028836e0df83a632783fe25188d18c1c66278763030269d7600888ce77f84c61929e1e78ea2db229a2d98bfc4c638e8fc614780261e44a438be8a418afe2be1809d763b2869a78e62fb2339e1e1a59e3a3e99dfd290de0e1f09e1e2909e418afc18218b85fd290c79e131a2f9233c4c68af9e0e2909d9a233879e1e987c27819e1e790a2fb38e851e00988968ad62f7477a2f34dd91f5233c6ca23352270c0876945dd10248948cf45d9e4238e9de612e8a42766a2be78384c678787ea2508512233855e17388822259e367818e4e0c0880e1da921e43d91de14b62ef4869372490629377c98573b98f2545ddde68af985678191762029e1e13187ce8a462eb25880aa38f89a18b9cdd23c962df25880aa38f89a58b6cee6188517777998567818a42766a2be13191762f79e2e02a8e3e8b5851d45ddde645d85ce78d8e4e783905e15784ba8b7a2d98b8cc9a30062db37d93563fb51772909d9a8af9e0e8ac9e2e3838bde8b69e36417a2e23fb510b44291758b8c58239384ba4d5a2df43b91da14b62db8af985678184c638985128b5c7ce78762d34dc91f18b3cee63ca585712e8a42766a2be78383023ef880e1dc921a43b9356615a2b278b8e0e2f7a2c74168fe5615de0e20384ba3ef8a4276683021dc921e43d91de15785ce78d8e4e14b4a438af84c60288a4278e8e32145851e173879e1f687f278d9e067908df661562c34778ae74dd921d290c0a28af9e0e1318ae61e787da1fc9e067908fbe38098561458e2678d905e3f8935643b91da4868a428a7c6ca779629b130800e02c87722028559290c4c2160880e29058573ef84c28b39e0d2b9cae675d80a28af9e0e131851e1438db637b8e2638e85b278d9e42779985677ca29a1ea9e067878312886837e0db83a632783fe25388dd8a6de42417855e8a681f60b49dbd8a6ce4e0108192764a20e47690ee4d5837e2f58fed615e2be13180a21438ae675d873e2864ae73c080a28af84c606c8ae677ca2c2147850e8a78db63898e3e38e85b278b8ada7878a828a69e427839e3641798767799e06203a2c661562cf15785b21739de678d880e4178fe24d590ee476921a290ca428b2c00e1dc62c740e882630f90792b9c63e2b9a2c31f99e1d2b9c1b23c080a28af9e0e131851e36d8e3e38e9e2e7908a827878ada5ff87aa781831222587952b6cae63398ad98afc67a78753434d08f1544ed30a44e62bb44d927b4da92794ced33a3c562b73f187958acc4c602a8e3e14562af2f795d18aad36a47262a7382807a13b62a33be81aa188629f8a79d9a78387a61f09e1e7819e422298e3a3f18796009851d8a7c0a21478db638e9e0e79087aa7879e068a6c8a60c487958a5cf9e78e531f43f931e36a6293225878a1e3802636d851d3cbcf2e36c8f35883c4be02f8531882d14e881d37e46a61ff3888ead54ecc2a46c936e4ba553754e8b6e2d5953554ee1fe54d8b3654e61ff2d88b4e65055a721a884221b95a5791c84a21c95fd78cde328838f768815e33883a20975ecb563a0a1fd552de327918a8275e55375528b3e54d628f02e8e4e14c620f3e58f82883628b3f18e1e40252974d492953afcd523288b9a35d4ebb3af8dae3ae62873548bc63248c658a0cd523298d79286c19a19681f5281ca1a2818c65871dc5e7168c65858e1623ed8faa87161638578f9a85850a789e8f6d428d0a64288de9290ce4e14d4a372908c3628d627f2588bf238d89a989eceee3ba8d1589dccb20fe627332c83fd89bd37a4b3626b34b8be6899c43e898d2d2897d36e466625b2928a8929aca6a2c962573568c6642d8d15894c49a599624f3288d522e0a2463398d71892cd562708a5a2dd8b192c8cd522e089c22c862472708d522e08b19890cd522e38d3a35c623f0f4a23b46a937e45f538f32d83fd22bd1ba4c6938d22ac40e222440322a862222b8d150fbc40230f83ed22ac8aa069862188dce1e3ab62331c98b62070829988bcd4e102a22588ac82a619c75e205585b2568b662d78979581d60661698a220c9865581d626581882a57c585b215883e61662270e58459888de3e78e8f7e77f621f065819e345621b0c48791885c4b6139621302581f9) (ReplayFast.packedGroup 6 0x7879e0e0d39dd676f9dfe162a3664875dbf8c69dbe787629f0698d15082de0e0d39dd6159a29d080c20200882098dacdc23c9632332d83f92a8ce163829e2e78e80a62a8a27d487c34e77584b613884de384921e7905dbf8c89dbd8d8cfca41d5dbf8d89dbd8d9c34e77584b61f587d27909d9a384807a13a636325388d58b9cdb68b9635f783834e77587ba1ef9d9a8d29e418c8de1e1959df21a19d76060834e77580721a29e3a3b28e0a1899e0e12d86ca77985668c884e58d2c4d28d2635b38d900d44ccece44c635378f9d9247dcece8d14d8702f84b647d85323618d96138a2d68d151f712d91da47793724dd91c247d84e2362a3458d2c3121f8a2b58d1c18a181513339491318c8d1c24dc91f2181631734d8bfd8c2ccae3aa90798b6c95a2a089818b5e2d247052834c292818b2e32647062c32aa8ace34562bf025836d888ceca3c55e37272805553cc95a2f7897d4d9c4d20d39dd6189864218a864675d9df278e819a8b6521f0d39dd6016808201e9e2e7668bf20c4837d26ace2a0d39dd6016808201e807278b9d9a75d89622fc89a9444c17a09b81cd43dd1f2476860217f8d960028531420cc96319507377f858a7834d9f3878eb5290c0a62fc837d233c7a278340df037855917ed1124d9452741c8c3a42044033b68f250d3c4022339dfe8d1834d10ac42a1098055100de362339de677c84be0d3855e78385ea389852617e9e06203852e47790f647d921e7878d9e78d9df212f840229084c68a49d9a0c087723688fbe1819e4206087ea8c89d75367de3677ca3520609e1e1a49d7517ec34e23385ea38984c617e8d9e78787ce147870602694f144cc4be47691f214c800a18145fb17e8d9f78f88ce3e39dfd17ede3677c84be367a2be44c85fa8b5513378d9df212f8d9e8c550ff4dd9131367c34e1499e367799df215791f643d91de883a349149de0e78d9de677c84be3658d9e3949e3e888a2ca202880e1499e068b591fa43f90fa78786928b09d760bf8312060801a01b9d998b5de3677c84be100a3598b2e2222339e3677c9dfe8b2818275d869a8c262cb0d39de63949e3e3659e3677c84be100855e18191f643d91de14a80be8d262237798e5278f834e888809a13f870653c6223366834e23385ea3899e367799df212f855e29084c6147a2d678787ce8a49e06766a2ca0c0800a888635b181818a8d262d72339e0e131834e17a8e261479de6203a2d678163578d29e3d8b2de367799df212f84020d3855e2908d96366860647d91fa43d90fe78391de488880e8b285298d4de3677c84be8c5c4021818eca8c5634f47e91e2883634b1c19d918b0c34e13c84c62258789888c7728b0852943ad0ea0065e3723386f278da2218c1c26e1ca5e370d39e36140a3066155e378c188ce1319e36389851e02694f21bd985688854f375d840229088ce77f9d920bc826e53c5e370d388ce77f9e3617a86ea3e19e3d8d1c5ba3ec9e351dbc4ba203876d2a9c0be2a985318d0d20a1ca50f343c80193cdce323c94ac312e853202f86ee76444032339dfe1008e3278e9e1e18c9df236c8626131864a75d819a22686212a9ce521bc9e3d100de1e18988ce77fa2927668aa6016806e01f9d7678b8ac278e86321009df12b0caca3cd440323384c667b99f206682062b284012a9c6268a49d9a2339dfe1318ac278e864a18c9d7677c809a066851e08187ce78187ea7909e0e06688ce13199ee67ca3422f78aa58d0ca7278e8e020668a4223384c667b99f2440a3362a9de2e100cac62a984023bca2212b0c6268a49d9a29084c62b09d76026851e1fa87ce7909e06783a3423cd8a722b29e2e38391028cd63432f58bde78ba33f25889ab2b289a98cdc95a3838bde260629313180a21f9851d2b0c6262339dfe18ba2912a8cac22a88d158c0c626256a3350d3ca422339dfe131834e189a2b278b895a8cf8516144805a02680a275d9d9a18b864a77c9e3a787a3023b987ea7819e42783a3373cc8e0e2f7a3358cfc34e189a2b278b895a29088ce77f8dee38c8e3a78e9e42192863275d9df2787809a8cc819a1f987ce7669e0678382062f7807e8cdca724408981486d372486518f0f49117445918d442d10a4d8632f488936a47e434f0d39e1d8bec96226a62970378c655e0ce563ad577f3958eb14d7d27e43bd34a4d7434f8be9e422339dfe13199ee8a587e67669e0e0d3809a1a485168ac8e2678b9e362f785a6417977e8b897810d3e29678387ce78187e6766a2fa7908a4275d806e8cba2b278b895a3838bde440898229c834e2a09e3a38ca2cd0d3dd768cba2b278ba2fa7908e0e8a587e6766806e2568bde29087ce7819e0e44089820c08fbe2339dfe77ca33643b916a48293560d2834e3f981c221c886e1ca6337060a2961f99d9a1f39e060c0a2fa7908fbe1309e0e29091f248686061dc8ece2039e3e1bf9de5440c3023ef84c249c927e43b910248691724d7a3361dc633b2138fe58cbe2961f99d9a1f39e06)) (q (ReplayFast.packedGroup 6 0x40f63c3354a3c1922ccb6922639b134a3998cdc07e8cd51f712f91f58adc4d28ad62ff1f7a2fd29acd5629a451f131851d146c4c6146499b2588999269c96226943232f48321144c4c614445171318515143c4c6143455b132855935fcd5235f4d7b3548d7935dcd5235d4d733548d71301cbc63014bfb2f18bf9300cbc63004a6f25a8a6d267c96226749a325889a12c6cd562c64d833548d81275c966275462313386212c7cd562c74b173558b152c9cd562c950bf35690bd775c34e775479713487951e6c4d21e6479313487911e2c4d21e2478f134878d886c4d288664d30e9938d11dcd5e11d64b3328a4b18cac4ce8ca62a3133a2a1890cca289064cf1158cd22be64cb2968add931c0860575dbf0b8816d206c38e206503f40f9dbd930c7c21f1a0d992fe40246b64bb0fd83fe0d5a4118c6cd5e8c664b72838c6571fcbde71f64b33548d3a2e38d7592bd03241f528f4a392a592ace263ad64a70e983f9928de2e27d649f8e483c5926ca5a925cd3a2de8ad1924cb96128648f353838a11663cf34b833a8e55293131a3cd49ad36e4a451bb46e926a24f526f91e893d469d26e4695e0f497893d488d36a488524f783924d922d03a41f648742288a9920d2b64a24be72ee8be591fc1c2111647b4659261455d2924db915591dc9b227f64734ad914d908cd329084ebf1258ebd77ccd2e77c646f32d907591ad07e3978c65919c34677c646340c9075917c97227d645b0d18441912c7fa91287fd441c01a4c29105915c38a0f3645303f83d1913cbba0c98be9912c0a2145644705483ed889cd4e889644346591514b6d31a4b6515f49b915d4add37e4ad643f3958f6d0f5c08607d43c70f58c120f163fb35484828fe643b2ee8c720d18fda34b8be92fdcbc62fd64370708b3a0a64e772f18e7590ccc3e31890758facc768fa422f0e78d5e11e84760ff83f608b8352904642f0ce84412ffcbc62ff625f8e383cd461cd320709186897843d0d6c36a0d6805590ace8227f642710383361106423070843d907c34634b8fda77c641b354a3f9905c15289c641304f8126015640f104a40b205a407222923748da4034de924d8ffcbba25c8be148cd37e48c63fb32a8d798fdc9b24b8d37e4b88c298fcc75a205538b4e292c34d492c18fbc1020f463eb0ce83cd8f9c1c27a55867409883661948ab1d788a92ffc3662ff63e308fa2498f7ce623ad63db88780558f5d03a41d63d304083c98f3ce2614463cb31e8b6a35963172f1a31546fd26e46f63c7814a07e1ef9fb98f0cd3a2e58d7548ed36e48e63bf4db91858eed03640b8de98edcc2a45f937e4b8535b4da93598d5c38e8ed51ab8d591a98edcc8235084128e184598ecd09a4258de98ebc0960db804208162e32f1a2e18eacbc634f8bfd8e9cbc62ff4bf72618bf58e8ce1a3c9639f2f18bf58e6c3121e2639710384418e4c4428e3d196460638b102838a47c84598e1e23a0f341730e29e3d05bc16e00781718e0ce568dfce1a3ad637b3d58f6237a63773fd8ffe37a63730ce9df32ee9df18dbc75e46e88aa4c692558d9ccb60fd635f20c88158d5d37e4c3635332d9d918c6c41e08b84754b3c8564b35e0731d8bba781526b4c692694b3cbba31d838a0cf83ce45f91824df937a46a92ce1168cc22fa627f09a843d790c9c228f5e3f35384121165e3b2809e2f4b3928f4de928d4b4d36e4b45e0f4de9381781cbea0f39dff4b3937a4605df32fa9de74b4936e466844176fce5642f5d930e983f575dcbc63fea27a37a53674c691b9465d37a465521f102a22e47cc442476d1aa4df9191472d03244cd00243dcc9a41d44e702084e539dcd3e2618bf939cce7639c8c65037c4ca39d80dd41cc0960814ac306681f52a9d21a4704aa33868eb126ac65e61548cf1898f25226ce2a3c9460f0ab81f5082c60e0d39dd641c820a183caa6781834e77584b61839de61b286e21bf86fa77f9df278f9d9218a91f647e936a472921d183caa6781834e775889a77c860e78e863a233460f787889a77c834e77584b62b0888226a862a77f86d61b69d9278f818a3b38e528d3860d26ade1e2b088a222788822269df22a99e060d39dd612d913243d87ae1ec93727669e424708aa226a84e52b0caa6781834e7758ac2233c8ce44cc89a77c834e77591f236191c276493721c1913278f4ac32269df20d39dd6189862a77f8942235489b0d39dd613386be1bc9dfe78f8e522b091da4dc91c24d986421919d767879e3a226a3294d9caa6781834e775921f23391f30d39dd612d84de138805a020807a01c8e0a3849e2e7669d7678e9e422b2a27d2a9c34e77584b67839dbe77f858a8c6a35e4d9921e470937247691f2779a35277c86ee2a99d918d4d1f2779a31a8d7936648791c24dc9e0e0d39dd676f9dfe1629132361a35547ce31a8d7936648791c24dc91f20d39dd612d86e21bf86fa8d49df14d9ddbe77f9366787632b3b9819a19d862167ce32a4714aa30d39dd667b99f22a8521f) (ReplayFast.packedGroup 6 0x1028c760ce8d2e93c8bea4b292de88191a689f84559a7d81623e98499a6c40a31d833a34b8ca640e90763f38bea4b2a206923666331ba521946d5de123849e8e28c760ce8d2e53d9722603840a0e2902a88b91ae46c91968ef843e0f281c2946982a890981d994d196110638b24098495c6e23a88b401b4a18019575c09a07d4487998983e577a38a605848657588f65c655d760590ce61289065c844878e295d65a298420ce8d2e605980e5c8838e12194f62dc8d1e4c4931689ba3be2fa83ca3f381029948cae607638b8e2a6613cdcee63cd666399898418e2d83e5a295d657798168e288fa9a466970ba8ad58e2d8168e288ee9a4d84a43398418e2d80e610838a8e2a5a6604638b0ce8d2e46b91b2881a26e8ef930e2fa8be60f2a3ea9388fce25b80e621197862d9a38a607668f9598b019a2cce635c668720c83cd914c872914668348c917d931c0ca931667f25a8d1599ec1060a74d1f3478d6599dcea21496673881a5a599bce563878de999ae3b242f6667881a225998d0da611665f026851d3a9ce9a3a98de9996ce2a995ceda37a665361090da43398469189849968c21a9688afd993ceaa41f664b086845560dd27a25e55d757595d23209835575cc7631a95d5991d2864754f5f3d78f5237a664338b89a198fc9720d1934998ac346928441f42f8f3a98a8b01092c056107824a11d663b102845998dc9d631966332f8a51e2a5662f34aa25a9478be198ad2c646f845d989d19288192b696ae5aa115662390d8f7e2a4661f881845d946cbba353839688991ae94691b1986ce1e88d8dc6403661738d8999984c3a2059660f06481f5982ce5e88d66070e983fd980c9c22c565ff102844197ec1320e8a32197dca4a49665f3027899d97bcc620fd65eb0278e3626965e7086845d978c9b293942532698e2e2b74247091825201565df417a061976d1aa35965d705383ed974d03242f65cf05383fd972c46a34565c730d8c5e0fe4a572958019970cea237a65bf38fa2f996ec15a89d628b1fda28a20165b731883fd96cc39e0ff65af4c48d6596acc222be65a7104a225968ccd2115659f3b68f298a3cc928a3659b03285dd965d19610f659334ea281963c38e213a3e978ec97234a9e3a2f9658b0e2821a0f2a5878ef937527fc9b208689fe4dd64f393c8be927fd26a27f65833288d7995fcd0a2b8657b4ab919d95dceaa3a889a195cc0c2058656f05880360db656b42f8f3a1188afe959d2c246d65632af81fd913cfce913655f02581f577fddfe0f1655b2978de9955cc2a4a589fd954c08a058654f010836d944ca0278bde2e2f843ab0eaa5114ddd1b24af9375952cc2227e65472708b19950ca622b543d30e3884e0f4653f26c8af994ec092267653738a907994cca5e345652f064820594acca635c65270e2840a115652325c8be62a1a51f4ab92d5928cd2a25ca4a22f9528f27d928e2a1642b26ca4294e1d1664e190b1946e26e45989de2f9651739f9079944c77e0c8650f38d89a1407ca5a2c550134078db6404650b3298d81941ccd22be646734c833a8fa897291965034418da993fcca235c64fb38889a193dcf722bd64f377f83c993bcd363248d7193ac0aa38f851d939ca4a2bd64e3349a4d5937e39e8e9836a26864db316907d933c0a626864bb2968b19919ddfe2f963cb43a92418e2ccae3aa8a3a8dccc5a41e6347102a48d8c7ca9a345630334e8d718b6cf4a2bd4a373aa8a358a9ce22266629b43e91358a3cd3635e626b02280922fe62530338c65791c9928e75d772a18af64ad92a14dfc7aa8c0537b3fc9d754ddcd469335373327a4b94dbcd2e919536b353a3894d4cd2e8dc51031ea91014d3c4ca8a6534b2eea2694b3cd4e4b35337350a3c9139ce16139532312ea3454c6ce068b6530b21a9e45489c4c24895307161a28d4c0c4be8c752ff12da2a54bbc482894445f353845d14ac4ba14a477313087711ddc4c21dd476b130876914cc4ba14c453b12e853914bc4ba14b460712f860517fc4be17f460b12f8609180c4be180497b256897925fc95a25f49832568981138c4b613844ef12d84ed2becd462be4beb2ee8be92f8cbba2f844573538455118cd4e11850b335290b12c1cd462c14b033518b012bdcd462bd4aff3518afd13ac4b613a44df12d84dd4bad31a4bb51a34c691a143ed36a43e516f4da916d448d36a44850f34dd90f149dd37649d51c74dd91c54abd3524ab515b4d49159459d36e45943074db83054b9d37a4b9510f4de910d4a9d37a4a9525b4df92e9492d37e4924a574968a554bed25a4d352f749693354a1d25a4a1514b4c29149449d30a44952474d2924545cd34a45c50eb4dc90e936ad32236a4cdb4c18cd94bcd2fe33652ef4c08cd94bad2f633652e74be8cd930ad2ee30a529f4bc8c29459d2ea30a51634b98c29295d29e29543074598305443d1620c1401b443801943ed0fa006453712e8535116cd4e11664d73208d673508d652fdcc9634f8bf540fcd5a))) (q (q (ReplayFast.packedGroup 6 0x13891c28c986eba0486ea6886813393853202f86f6683680f66a9cfa3b167d70b19b456facd563568ef21ba8f6e1bd8e463959d3a3e79aa690f9be974edbe290f9aa173ecd563569cfa7408f9e3bc8f6e3959cf169ec6e26f253473829345699cece1815a4b0a9a7d54d1d34674e59ab3e38ec53c5c4de1388e126998dfe6948e16692806601e99aa3c59a113b1dc561af879e1969c566e391c28b486263b1a81269e8d861b686d66ab5a7ba039a79a04c6da70e680f189818a1818eca9f4868e9f34ec76e391c28b4a3261898ec63b391f6181800a9fe9a7b1b586ca69e680ba029c7a1bf87066ed8d866a1680b3b391f61819a8600286faa01e7fa6ed6803470a3261bb86e21bc9a866ed9c7a745c0be9fe5b8f12d862613984de138806601e8dfe3848e0a6e393461a39a4a66a9a123c59a654d1d9fe6be9d567458f172fca7b13b1c7361898d563549a2a1a39c323828ec613891d64d18f1629c8f7a2ea9c2190fc0be14c5b8f74e868e694465b9f8865a6e3a43e6e7a8021b69b5da00e7fe6e5cfa66e567ff3958d563568eda3db643f1899b5a90f8f8e6d7643f1b2a43e3949b519fece5214c5b8f9f89b8e686a7fa3ec9b5d9fedb8e1a38f966e567f73c68de99fcc19209867ef3548d5e12b9b099fac93a6db643f1b286da1b59b526e79a72883a2f647d465b9f89a1a19d865a6e59b5e186a7ea3558d5a3dfa43e6e767eb1969b5e19d9b963e79b8d537cd5635494de2d194e19f7ccfa33da7dd9f8c4f29f890ce9f9cd525fb61bf400a1bd9f8cd5a5fe4d1f31a8d1d9f7c77a22e67db413887d9f5c0c209854db3558d5253894de2cc94d99f4da321b69a5d9f3dd4e1bf9be99f2c07213767c78b58605732cd52357826612b9b4571adc6a7329c4e1649b6d9f0ccb641f67bf1eea0f571ae7be71a859a6d767bf16285a66e366d332b8cb605a43df0f7a6d19eeca168ba674b045a3c34a19129865c182181523720c9235517ccaa125a3c1516d45e5168055837ccaa12683f5835cc621bf90bd7e4cfc61e45f737dc9f9283787ae8655f8b02182a69d25f737dc9f8a1eea0d57dcc7a21e99f71650cb5e65059472cd8b3e65159432d18b6665067b73b68f219ecca1e388809226961bf32d83668eaa1be30067af2faa262908658b31ba58994dce1a94d61c37afa0c6193a1711dbcfbe1db61bf40e83a641e83fa856c0923888a1e2685e13870a15a3e7a1bd77acee638c866a3ca4207199809a0815ddb77aa0e282c857e7765deb78485661659de9784de1215aa1115e2ce825e267ab84fa0ea18aa16d9e9e0e618d9ee59e8c8060c487999e7cbde5f9676f9e7a76e7ad863a7a9676f18fa76d9e7deee83b8636850679b00880420dc679700780360dc679315b857a831678f2af8ba99e2c3e60576787023a78338c85159dfe5a646acc6a46a677b07082a19ddcb7a35c677338e85119dbc64e82e676b026850d9a7e69e46b6767460919610e65af465a5ad9d8c63a7d8675f172850d897c38e320a25d9d6c0420df4cc338c8511113cd32072844910ec43a330844d9d5cafe32e8d659d4c176015674f027a74b06481f99d1c19a07e67430288c059cfc0a202a8bf9331ccc62bd673b46d92c246c8d4e08689b24598cc62be659796591ad9ccd1ae0708d32965672f26c91650f3cc8e0f3621b3248d369cb8fc6886a7319cacc9234da39e9caa3a59cdc71679f67334038e362fe672f8e9a39e0c4a72b029836d39dcc9639d67272d881c27b067233708ead9c7c0960278bf908dd2c230a414308c8236015412b050812a01566b3026a6b19c6cc3e3178a399c5e4be222671399189791f2e43a0d1875e1f2670f582875e584670b4499331897c336349a25e90967072c38ba99c0c08607e66e32928afd948d0c2559523f9b8923e96962db2d58a4a26ca2d993dcb56292a4f694866eb34ea6e99bfc1c279663870ce8c76102a385901c75e901a6e19becb8a35f66f7430956d8fdcd468fd66f349a905627d66ef3288b9a360655735189b295566eb2e58d7d9b9cc8e04083d19b8c396619668f29b8d1548fd36648f66339a38455962cd2a25ca6318e1c3968e1a22548bc9b296247cb48b87c99b5e6d69b9a6e284a66e718a86427ad66e318d9ebd9b5e0c69b5a0b99b7c62a191a1419b6c63a85c66d718b9ea59b4c30a0ed66cf028a6cb38e851d5d1d0c25d1666799992c9923c38a8e1a48d9b1cd2a292a4a23e5a5214e1cf4a26c9385962c102962559b0e5838e5664a2334a8be9282ca222828c659b0ce5e3968c659aee6ba2c666bf2d59e399aec7062c566b70e2a3859acce321a6851d9abc38e0f366ab25c8be59a9cfda53e52db1d186b548bd2da48b5e4b3f6965148dc38e1d7902a92192362055d877929d860a09f159a1c3369a1669f4658445468d1a249551ab46a8d1d0e0c0fe0f143770e080260dd4487121983d946c022058448757798165a28486946848e9a79722430a51a12794f6611a27e3f3a6a3329a3d589fc38a) (ReplayFast.packedGroup 6 0x82c4e208281b22d48732485a7e21a853475fe90ce5fb52172d4873208286261e792164d19b5ea00a7c94d1c79e24d86ee1bc8f8e6e79aae9f299f28c152172d4873219a86f24859c7a3dd9c71485cfa63e39d4d484ccde30c87da1f7a3a52d4cb52189879e48487362e89b0a1b586be1b29a6a6c58d866c352132d484e208281b2189879e1a886f21bb9d026dd9a9a69ea7ca8b29d15432d0ce64f4f173848fbe3f84ba33548d5e12b41273548c563578c3212a84ae04983f92d4c4f25ef84e23548d5e6ca84ae1cd86e772d893a71545330ada41218581ad138c8ca231853213887ce196cc523568c5635789321be8825138c53213886d66d787063e39b9d14cc4e2232865a14c9b0a3548d5e1cd84ad14cc20a138865a23188ca189879e3568d5e6d78532650800601b9aba9fa87ee1f4872a6e99b664848fbe48887722028931196c8ca13c87ea9f997be30c8c5243890765fc453314c84e2232820a1898d523579a726d799be05e99429fa872a48390fe6c284aa12b82e2054814e6e197b25ed8b520744533138820a18980e6196817a09a8532447912643f921607486e66d7a7ea1ca46e729c88ca0828d523158d5e3378c32141850a1a587ea1f983fa8e984aa8be9b422a09b31196c4e22328d523158d5e30c9a721f983fa12a9a6914cc0e613888ca08281b23568d5235780b609a810e0ee84aa0bb9b0a13c94d253890d653b44e3232820a06c86261e784d601ca7ca47491263c586e613885321aa8f0219699ae6a1453313886e63c5879e189820a9f291d2449913a01c88ca3558d52357868a14c81821cd84ae69a80b609a811607489da29c8ba21cb94da6ce45331898d563549c326a0817a02d826a074811629c8a7e2768b9e70844e31b586e6189820a13581b21aa90ca1388531432c79e9f291c28b4a32643246e73c5879e189820a9f291d244991c28c9807223286564d186f271e99aa6ed99ae1b99a8566bcd5235780b609a810e0ee84aa6c659ab02ea7f94d1cfa61964f174d18fa63c559433548d5e65059473548d5e0749943099826e12b9a693c5c20a23280721e786269f291d244e93466519942470a3263558c4e3148d523158c326759c0266a8f1629c8a7e2a09c668718a162e882e26c64f173548d5e3c581d166ac00a05e9a861bd86e6a019c79650c65667399426c55947189a7ca470a2d23b2a1954d1c8ca196934671c99fe6d099433548d5e0b784ad4d1c20a1968ec6060879e189a7ca474913a01c88ca3138c523548c563578c321a299d64d181d229c9b1a12a84ae04f81520b89c6629ea64287153473548d5e3c5c26612b9b193b1cec619c868a7004ec771c865670c465b1e78626082a7ca13581b21c384e214c865a1aa46eb12b9b41196d1c28c98f8e6fa9d4d14cc67214c8f8e70e45339ff8fb270a44e308281b2135870e17c86aa060879e189a7ca474913a470a2d28c9807223188ca3568d5235789322028f8e1818ec2365852e138826673284ae1bf9b0d138cd5635681d229c8f2236b8e1a3db8fb2750420b189879e9f8865a08286ea14c86861a7866e13891c28c9a2d24328fa667f9c3266b9aa636191f69f344e312d84e613784e201e8dfe384934514cc6266509a323c591c28c98ec614c9a293b1da3217c8ec5650c6566e39a2a470a2d2537c70e18999411bac20a19686261e7806613791c28b486ea5379a321959a2a650e7d247d86d668354df1ba879e196862601984de470a2d28c9820a1a1866e432e80a70046eb1e7865a189806613791c648391c28c9820a232a7e23568d521ba90ca537872a5f7d0e64349999537cd563548d5e099827612b9a6a06487061be82626d19b0e02ca7f9432c70e3b1c6aa3e39a5e9ff8fb269446eb19b853319c9bea3e39a5d082c65a9f886261e78ec61c399aa082806613791c2471a3268b4920e14c90ca1ad9a5e9ff86ea69450cb1898ec666a820a1e7865a01984de470a326471920e9f8a2d214c867673e460302e8535178cd5a35490ca438999914cc0e61c384b618986a61a899c668186029ff85e214c8eda9ff8d563568d523db8e4674e93063ed9bda2af9b0e0b58ba914ce7fe0398d563138d5230c99f614c81ee0aa82b228f9b3a65099465f74533537853167dc2660a385333578d56064826202c8eda3568d523db8e4614c9bda2afa705180cd563568d523579bf202e852a14c880a3658602220893224d872a099828e67d5a071bf9d01671dc3a9ff9c2a4c186fe6eb420b66a8ec61c3865a9f8879ea0386a61a886260829c3a681a7d618999ae6ab8d866fc80863558d526719d423ed99f79e39d2d671c0ca17181662899d2e09f94dd66bcd563579a49082cd56357a7fe0829c2a67d99ae6929aa166be7fe36186fe6f8420b6a799ce08299ae36186fe671420b3548fb60828abe0aca7056a7cd5635786fea049a9e692c19269268133558d522af82ce2ea5a9f3ed9c226a78d866f6680f66a865a189879ea038676697a7fe6948dfe)) (q (ReplayFast.packedGroup 6 0x38d9351314c5be3145aeb34ea7750f7c0c60f7420706682056b7c08e9d744e7329a46112dc4b6139531b01d9319516cc925165ad31fca6cd6b2c3a68375ac3126a28d420cbc64205abb2929d756abc8061fd8fc64025aa711e839e0ffa31a9045aa32f2896632d90323195a9f86b9ed22a0a1a16a6cc3a2095a934fe8f125195a87258896a9255a833248d368e75a7b25a89662e282422c65a7325889663728dba3288b9a28b8a320558eb169ac74e697c8ca2545a5334e8d79692cf4a98c5a432588dde36e8c9e2fea39e0d9900d68ed0aa3455a33172851568ae71a89c5a239e9a139686c8b234559f731b936d410cd5a2f2896641099f5684c5ce9125a0f1738af167cc40e4bf594365090e637a99f25115a073268bf967fccb62f2896640e99f70e98c6567cd0ce2409499679c39e8d951ab46a8459675c33a4da59cf13c874617b59c732ba64d66fc34634b921d651ccb691859435228de95ecd0da522542f50b897250d54df9ed8f223b790bd536c9b234c8c8a25c833a2f9a4a24b292b693d545b34d8bf94d4cbf226953073a5a5c14bfcc764d448af09d88ad485c8e68ca52130278e2e8cf50d714f88253cad0ce63e4ec71bf85e933ecefe37a4cf712e930533cc5420384aa72a98775314c2ca9314c33133862237580552e8c09a9e04af338988bb02685151dfe2d69f246eb3ef87751b9ce26174866f0238515196c5c667146573708f29153c5d61d5400700187321538d5a35497dd153cd5a354853343299310ead0c65c242333558d5228982be2eb420b0798055049ca2605940070828006049855e7159cb616985a215c9cf267999c66f2412723c80066ca94da00186e6082800604986563568d5e196893214c8c523158c3220984ca15383aa0fe835208c43ab3158c52209854e1328cfa0f983aa08cd44608c45330828c5630c84d2208877e67592121f787da5ec83fa435a7b214c9cbe15c9bd1196c00671545332f7943614c46577159cb61699cf114cc5322e84617211a385178ce6215641270018d52357812612a9b2914ec0ca0308709049ccf60018cfa18488ba1e084d29f7820a1578c523548c563578c3214e87de1f683f60fe84ae04982b614c82c637286ae156870a9ff907a178453b33d800633e861222ea7de082855e3148c5630c9c6a1a999f23868e6215680ca0fe87e25ed423333e8cf23548c563578c3212a84ae14c83fa0d78056185823207781ad14cccfa33c82c614c400723188ca082879e3568d5e24c880a001865619e86861a287361b586ca196a7ee382853a6eb8566703465b3548d5e1ba453b1898eca14e8072060a7c613b453b1c394de9f49a2268391fa39480be4788539001c8c63578d5a232893208286261e7865a2bc8ec66d79a321a7866e71c9c02382921667c880a1be86fe2089a8671e800671152172bc9a3219b9c021a79c721969b5e2318d5e35688ca24c820a189879e5169c821be86fe1fb9a8671e9ad24bf91f53b1caf22318d5e35688ca24c820a189879e3b1858a485945a1be86e21bf9c0e7389a426a49cda1fb869e47d9ade73492ff47ea2aa4bf5217082858a19688c63578d5a2328932189879e6758e1220286fa1b886fe2089c0e7229a9273680073ef91f647ea2aa48884ee00187713b1caf21969a1a1a79b952bcc65a2318d5e35688ca24c880a082862635499ce2bc945a1be86e21bf882271a8ec66509b6e6e99a726d69b9e16887ee06291f666f9aba480806e44e994629ca15a6c29b7e12b8a7a485594308286261e780721629c8a7389a927369c0e1fb91f66509add3b1c6261e79b5e7119c823b19a8671e80721fb91f66b4994347e83028aa922213b8d8e1dc4af319688c63578d5a2328932082879e202855e1898d563549c6a67c86fa1b886fe208855267d994267f9a726e79b666db9b5a0628fbe16891f666f91fa480922244e914a4d3877208980062bc99466e18a722898b9d67fc072384858a13b9c0e6a49cda470a2d247d59f76d79c026a19c7a01c8e1247da2d613b59f36759c4e6d785666ed59d76759b521629bc1675c5721589b6d673c1b219688c63578d5a23289320828c5230c8f021aa86e25168fce41d85e1516cc5231588261f597b2720465b2318d5e35688ca24c880a189879e33e8cf23148c563378c32131850619886961f387ea1f98692209865a0c8a3a61bf854e06b80562588ae26739c726b49c8268c945a71759cf3378c328e999ce7558f7e75759cf3378cf22b88cfa06b8c560c899ce6b29c3268a9c1a516cbde2a09459673d9f26739a3a6849a5e6759a0d67cdca67539afa6a999d73ef830247da32e1dc59cf0608eca18191fa480922244e99ce01d8a8265159cf7259aea3ef83021dc59c739880ca15659af3b28605435dade15c9ac1178cd5a35499ae178999e435999566bcd5a354993e64c90c664d57b741d8eb15ecdce215c9bf9536cd5235784a9534db7671585626f252170b89b852d4c26a22bc0b604344e322b90b1) (ReplayFast.packedGroup 6 0x969c296e5c3a640e9b95a21c82a24f67573a78e928ec667b4ada206968471b1c6a679302d1b69d592c23028b01a20d30641f5e473fe8c9a7914cf304e8cf1343c48a3435b5b31b9b596dfc2a66df537f01d937d692c39669267af34ba7ad9b1cb3e9b1673b2d0a73998acc6e98a651331ba511919cc76919663f31ba63d93ccc7693c54db2cd94d9307cc1e42c687f3aa8a39a1ec7dea1dcfc640664db30da4d99f3d0e643395312bfc21a9f38afd271ce922718a2da1cd0e664a686f2158832629686b0eda635a19ce3a406686339d9961a17c64a7a9685b40d907da15d30617b6853028851da13ce9241f5f2b38a9019264e6ca264851d795de560a09f29539d4e604097c5a12cbd22f38791a11d0ce62568434339661597d0ce597683f4339985a0ed0ce6675c2b2969c29640cb6664063ab326a3a9941d2b6881821a613c4621178c2294155e761395e620d95fd70ec09a70e667f2f2a67da0dcb662dc9519a0cc3a6435682f04ca4a56f8c4d26f85b9f04da275150c5426e749972658bf9293ca4e940682b49d932d968c21a9688c222c04b772968b769806827292a5ab086a5a99d5d1b688192c24c3a755640cb4664063db31283a28f668231cd981596dcc3a96d681f3d296cd2fac33a2fa42fb06c82f9a06c02a013836da05e3a63018c968ba58ff2d98b5e63f62fb38ba2f9a04c63a7ff680f0198e0a13a680b028837da01c1ea0bb4e370298e35a00ce3e269650f2fea50e8e943230d4832102bccb20d880ad0bec2ee0be820e2ca8af99fbc5061a867eb15d99a99f9e20678f67e326c8b2e27e67df3a0a567292a5659f5ce2e38aa39d9f4c0960dc67cf4b191be11567c713c861223186a592ecb7e92e64bf92f888d9efc0c201567a717c87099e8c38a0e596099e3c1c225c93499e2d6fe5ba89725bc4427557954225c95510c8c4260c842530948ad59e0ccba1116777051835e0fb65f32aca5f19d7cd320728445882e20a117671b36e80559c1d006264c99230166db37f84ed9b3c77636384ed979c41297966bf06f84459aac9b227d4be325c8be2978498f9c781f902bc98e89aa71e9cf80ad978cb2e9784d772de8d759a1c9926a0661f987925d8d6cbfa8d6a3a5989c21a292a62611155e346992c521bc842216886e578631b210886e5824be38c68be1990d15e4b74be331c8d2a2f865ff28485e970ec66670e61f787da5ef38b8999970c3a696e645f2d5a45d4accb6207192b2912659b3c49e953becca29014a6f3be8a6d961e31a2f8656726c928d43fd0fe0436547039a4c593ecc4642f64f73c494f58c5cc928c564c732889c22e08a3178dc96678d52b30a6915e4ac584f218884e61364a3453829d925d14e0a6647f324a71e740645326ca58543fd0fe447644b2d881c63c48a91882e20a0a650471cb9815305cd4e292821a2ce90461158c164b991ad901cb8235c633f3868ead14fc53e6f04af73078af58cbc80638a9aad47ad10647a632b0558a3d8c6d2c24b562cb29292b64968c1693961c736f8de240361970269c31858e0da86487ae7e360df39c855972fcdae72f504b3728dde4129bad68ecdde375896a68e60639b08ead790c6e21775e3b02aa5bd08de2da26c823578bc99e266a2ea0248e2217b5e13218884e6175d770288519757ca263ae5d5712f84c22245d4f13c8805750e7a21fe5d3b36c8db642a5d2f0c48795740cc928c5a50e5165cfb285a26a26850833c487160719ec5272c9ca4205cf33b986212a5c4c613386a12a3ca8e32e8a95738c4f21a85cdb17b85da398a23572ddcb621c884e5e852db13c92d95e2ce865e25cd3284a4f9732cee63c85cbf3708f2172dd5b62129601729cfc242a5c97272813a28e5c8b0868af9720c0c20575c6b71aa06171ecdb2374900971cce3a19f88b971adf620f09dc5208c8221e65c670e2a649717cdb63748f21713c9ca28f5c4738c851d70ec19a07f5c3338e851970ac9d22c94e4b392931d708c2422c75c1b3c0a5896fedbfa17b5c0f79295f5700d9ce13c9bfb96681616fcc4560838b256facb1e2c989c22ec5be313187f56f6c71e1c994e96f4cca22e09e41411ca4a08684569598af9273d046273a2856f2dd363e19d496f0c4f21765bb71888db21475baf2598bca31941eb07781ea01546572a88e1a19547832748b9d0c8c7820e683216e9cc3a97b5b9f0e880e133cc9ca33c5b9713484ca2095b8f3118bce1e588256a6c3a66a683fd6e1e16685e8bde7df5b7f030808605941232ee8d2a4b9411f78b89f5000c11e000812125dcb563c289762a15b770e9a5cd6dbc8061fd8fc61e64a6b0938a696d9d3e24f980556d7c2422e1a545343cb8a35d8c3630f8b1a34384756d6cd2a9aa5b538589e116d1c4129015b4334ca47d6cec38e9a15b33323a4516cacc6e9af5b1b31b9e39153c2e61535b1718ba1956c3c08a9e2476f1ea876d6bec7c29ef5aa318aa6d90f4cc8e0f44bc3349a5fd0c1cbc20c1510f2f0910d4d4cd5a6a84e37)))) (q (q (q (ReplayFast.packedGroup 6 0x417a07d977e2923898e329776a07189863ea82a0168a48e26a8165df828a5de8266a0f81daa0b18f9ffd819ea0a81990628276a0b41690568176a077fe954f417a009530d54e07294c1a62e98aa80c6263cb69ff1898201a62c62680c82029dd67831faa6c980ce032192863e7fc6033803862e80c677779f9e9618c9e7990dc14e4e35153086840a06f87120a68353453915290d91969e0424b0e7a776a6283fe0fd8ba604c8352092668b3288b829a2a601613d2ba46b984d993ccae40ea64d991ce1625fa64612d69efa7b9b599d0c0aa9d0638720fa385675cd2e67569fb40e8cb69228d9e41d42fb26c8a4a0bea259a5cc39640aa971a7dd08a6185bb37129c422039bb174fcf7e3e79d3da7cc33a2f969ef4b292b697869eb127a281a79cd2e2fa69e30daa9cd9ebc33a31da7ad901cd36324a405a77d0028ea69db34e8b7a2b569d734b833a10f69d340ca309a73dcd214969cb0d6a3a5a71e20698e422f32d822da70c496a3f69bf0fb9ba6289a7c16c6c52691b8e7e6c669bb4008bfda6dce1ea6ce6c23ad69af039a321989c40a0708b3a98969ab32c9191a69c0e613c9cd9a68cff23fea379a67c14e0fe699b0e2886688f4b772dd8706892699732b907d9d3ca5a89289c22b582a628c620f32b8a3d75dcab29d35aa738e9d75317cdfa6a94c4f8c9a2d28838d964c84a0f3138c363178c429b085d62838eb56f4ca4a6f48af9a64ce1a3c862ef1eaa2eda63d03a32da48a41d8e1ea1d698b056a271a61c39a0d4a365a60e6d61a89815a5fd0da64d5b1b6e9a5b60c980e66c6697b06581f9a5be96e5ca69773ae85d60fb69739ce8455a5bd7763f6976da5ade7e09a9db18aee2ba07569670e8a25182dc63e82d636b36ba369a58dc7a22666a755aa6a655766df13284ce1c263db0e6a3d9945cc8a9ab60bb40e91314a5c9b23518c8a2ee833a34ba4f20f28fce45f918a4b89296408a51691d529f469929d6ddccaa1259b75281ce5a9b08a062698c9a3ae5aa382ea6de6a8a12982ee0c683b863282e623f03f8c7688f8171a57c57e76d61e7418a1e5a56c59615fa0ad930e11a159a0e57e3df8e930a1b51ecc7b21ea87be83447b383687b286469571739291879d05a87969531738eb5944cb5a25ca511a53c9b22d0a633086a6319f9cc129f99191916cd2e91640d732d90320e78d5e120a41a3388cea33b8c6697480d611d694b120a8fd8bbc87a8bba8d1a51c06237d89ee2f7897ea0ae82a3a3694319e9add35dcd3a35d693f8d4a4d2022837d6b2ccb60e9903a354a6a21269aca78da8fe9f0a4d28d28ce22828e1e9b088261718eb5a4ec1660fe69370df83f9a4cd306177653394c8de9a4bc6ae1f986a992bcca692b692b4419201a49cca640c906d46ec82a46ea225a48cc4a30b83f9a47e26a943691b34da26a74069173ffa9133868525a43c1e607c80558d3c8e61884d8b8d393212a9cd8a3688aa613b4cfb2f28bce33f8d0233e690b7d4a07e1f0a051a41ce22269690329d89e625e68ff32a8d814d7cbde53c935e3f968fb0b68201a3dd22a17e8fe19b3d1fa8aa92229b368f3398a8e9a3bc5fa3f968eb037855a0368c65a39de5a4429e81a38cb262e968df00c8022059652319a86e5867e0221589fdd1f1c7c67dba0f61eda0d11f1c7c67e187b27e847c71f187ae867565f436965d431e522431956da36c032008815da35c3020d268d33ef8771384ce121f1807a13a422706291f6089914a48068cf37f84e9a32c80ea2d682715984e97e2e74e7e28a319abc83e9ab6543122a6ed93fcb9a93f63ef125a419468cc8a8fb444b4688449925c21a99ea49578dc49a9065dff77f9b5932cd2b6881840aa094b072e28b0502bc15232c8d3e2618e762e480ae28c835678d81e295066130fda6120fb68c71a48af1442c3022f78fbe0d2910a3fa68c3012802e07f4a6732b8ca62ec478b2998b250fcc78a8e6831a0fc430f0c3842da2fc4c613285d9a2ecd3265b657b2a4a57a11265af31f8d2696b8bc1911c49291168b78c9921a1808d9a1dc63c337e89ee000a3c225e671b131a71a14668b3023a8af3898519a2acbd22f1837da29dcc64169d45a28cfc61e35d771fc9d7533dcdfa33d897a49d91dda17e43a0d192de4698439870e1c2a174bff3278bfda26cef61885bb7867a0f61e8a1b5403d01a681900d229c7ce19888a6a2687960109bb5830e0c2838857a82a61c3a28a1c21909eeda28c64e1919ebda17e0eea17a1c196adfd27d08bde7ef4e7339ca63521bc93621b960591cc3364da64374ada20696a5bd391ca435343c30e0db4cd72f18bce4064c273aa815a6f44b0708f8d0e1228ce633b8b1a3178475118c4621178c223098cd23358b064e2d38a42c66232928b3a0868d32070840a1158afe46b91b64a9915a988689f42790bda26c02600888a619886223748795a25c05e37c8a826a9c9ee25e536f0d19e61106c40e4db422f08b841a6a968930cea48da23c2028f95bf30e18c5e6fc688b) (ReplayFast.packedGroup 6 0xc08c5138dc79e02a8e3e2698bd638d87de7d19ff601883c20c0a8d6a32916937bcf0207f9faa16f85fa41c855e173a00a37c85b27f58e4e7ff9dae27b806a25b9ffa1898c5e447a0163c5905e0288dee3a39e7a4cb899349d8991317c7e61fa9f468058c5e53c507317e85be76b81fe7ea8f02189a2b28008e0601a90728028e26a558af2145aa0e79e80a21fa8a827d1a016317a33541cc5be76b81fe7ea86268aca00227b9ffa16b97c93c5df4676b9ffa0fb83c21f095e9317c7ea8058bde1f39ff64409ff917ec5be76b81fe7ea8f02189a0327fca7760269ffe17ea8c68ac850e802a0021f989ee16a9f467fe83ee0f095ad17ec62607f9faa7fc9ffe17ea2922fbce26298cf9e802499301a89ee25f8c5e2f58a720df804241c45fb157862607f9faa3c0a0329dd809a7ffa7828058e0216f9dae7d18062298a0028baa8022b18bd6264879e1f39ff67fe83023ef83c20d2916a45ea8ca17e9fd63f985ba5534a63018855e18981fe7ea8f0280ca7760269ffe9e0a0163808bde298928644a9ffa0f091027fb9ff627b87ce8028e269974a63018862607f9faa3c0a0329dd809a7ffa7828058e0253c89ee8028e261479ffa1e787ce0f0910a7fd45bf07f9faa18986e680285be3e79ff116fc1fe7ea86261b9a00a37c808e3c09ade68c85ca38e8e3e805a00216faa0e79e87ce1f9aa1516fc2ca81341ff191863a7fc864e79e8a6276b82ca0218f0218981fe020aa2208081f62aca00616f8bed314c80e8bb45bf1758a1ea3741ff7ed879e1359c6a191863a7fc864e79e8a6276b82ca0218e0a18981f607fa00a175a8de2899dc68019282474a8267f586d23dea01107fcf02a049fb618e81fe7d187ee82887d27fd879e1359c6a382859a41784ea47390ee3c541ff7ed879e1359c6a18e8a6276b864e79e86467fc8e0a3c086260c98c5247091d28c9928207faa1e16685be276863a2989dae3828f023c48f9a25ea006285aa2116fc5be822633b0589f1300c81f516fc5be7f58e4e0b2808607d819290f9f1189cc80a1e6608b0b28086813e8de07d41ff382863a1919ff21939e7a2989dae1359c6a7ed879e31491d24a082ca0218f0217581fe771a61232da975771c63a2989dae38284d63c089da2878a26771a00629d897907fc086189816ea3689da28781fe7718a7225e4c530b2808613aa826157859a7f5a00a19680ca31483a60598a2a0fd5fb7191863a7fc8f02a0486265bb4bef3e6aa1d298c63a1939e7a1919ff23828f02135862603980668139dc671a859689c9fb67d180968cea006a4089e64a0a08a474820207d84ea0108a621ef837e2b48bee805633b02582da08081f629c8aba010837e0db8bd632789820ffa39e4a083a64749f9213a87a27fd62731359c6a1658f028139dc601980e618e864e79e86467fc8e0aa0486261e7a80e47091d28c99282a40a0060b6a27225e898231789da2f5a00a8ce9f4602587ee1f481f69839ff60109f120dc80b696da7621709fd620385299d8e46e3ae633b1e7a3368058e1e1f59ff60c0a8ca7f5a2c7170a3dd89cc626826ca72080608b09982ae0b69f1280180b69d2a901813cf0218ea896813a08a9d883c27fe46eb0c086e9822cf02a04864618e864e79ea896813809e01980e67fc8e0a135aa1213a91c247390ee71aa08a80587ee89c608b48683ba82287d27fda09a2f583720bfa8ca1b29fd5826cfbe8b1608b0ee83760db8bd60bf83127fd8fbe8cea8d1813c63a1939e7a027806603986467fc8e0a3c086268269f46822aa1213a91d2449a04e0436a131e7a27282887be7fe62730278bf238d837e0dd839a89c609b18e864e79e86467fc8e0a826879e7ed609b0278066189a09a13a68971659ff9826d1d2449a04e043a08b099809e080a60e2ac9f1209ea005813c0b67c4860f064860d7edc4d67ed5fef046800202d82669839f117eddc6a0f087ba0c980e60fb95f5771ea227ef5c6b7ed863a7fe511f189a7726b48e3a9b2a65e157805a02a808e447a032771a95616ca8968039f62822aa128269c6a7fb84be060895a39380ba046911a8c990ea1808302202a2fe813689718f9f46800a00a7fe9fd627ba8960f080baa89d28644a8119447c55e1899e5a9dd9e967a39d6aa5585b23819e9279d9e8627b80ba0f0811a44792763c48979a83ea0e7a260a3805863a8286a23822863a80067639d89f45a87e00a18ea099a04e81281d6a1b2f58fe5a85df467fd9ffa9c2cbde01d91024c65dc7771863e76b5a330239a31977cdd240655833a3a70a0464def1899ad28a487e637b8e32977549f56081c6072949d560d4a606f9581a82ca822f7963d977c626a55805e028a5de143855e16ca82a18fa09a822aa127fb8e4e02e8e8e4cb933249d912625e81c6045682b803a00a8009fd6a2589ee393a8295bbc94223754c353081be07196eda81ea06a829551a84e09a27ba089a82c1ca5316a0706f81c65bc65df18980a2a81a5dea838e3214585ce814a072)) (q (ReplayFast.packedGroup 5 0x1a8e0625b8f027f08ad2279827aa408d3e4a1837244a83ba0445073025806a38182660b69fc2279a90249f928643b912a04481160ee8872a8683713c5c2660b681122799fc1264c06a381a90226489810abc4be06280b643a401b01a8e0625684be01082fe07d82ae0b69f0e7f0818a02d801aa404def2fb806a3e585fa38185be18f86321898f1680b9e92817809a9e0a09e37ba2921f98db68cc855e16c9fea41ca04a1ea880e44283768eb836e2f58a720bf8982a2d9271442dfea817a04a203a09e1ea80e625b9a2a6a69852279a0920b6820207d8aba0108df20df50732259d2d37bc626026a782827a05e01a80e625b9f5e0fb83c21f08bde41ca04a1f3a06637b507338191093c5cbee01a85fa38185be18f86323c08626389a2923c5a7767a19e5aa5583c21e787ea1f3a8e67a64f171898e268a4806a381809a2bca65e9e085ce1e787ce8079f4a80da01a0f091092fbcf9617e85be18f86321898f162fb9db275a9a0e7704bef18986e6023a02e7a4a05e9e0a9420b2a09e1f987ce7d78bee8124f1707f9daa07f8f967f1862616f86327eb863e79c8f162898fef3e89fc13c5c5d68224e3708081f62ae80420df836e37ccc9e8e74c073018d3e0804def57ca2e257b4bef2f7807e3818626298d1028268981264ca72a3e9fc117ec5be18c81fe7eea02217e85ca17385b276da0727f789ee01a8f1233d45fb3c081fe7eeaa0e1898af23e5a07116fdffa17ea00238185be27681fe7ea8f0218989922fba0167ff8a621438512028808e3899f4676b9a2a80287c216b83c25684bef189911e38e8a62145809aa8349937ff855e17ea00238185be27681fe7ea8f021898a622fb911ea55a94216ca0168029dae7f5905e393a82a3a3a94679e932e7d1809a2644bef07f9faa17ea00238185be2768a623c0862680c9ff29dd8bee9974c5f01f94f1298cc5e1f9807e7d145fb07f9faa1898e3e17e9dae1b99a3229845fb17e9ff9314d11a04645fb07f9faa189a2b217e9fd616c85ba298ca627fc45fb07f9faa02a862638f851e1e7a2b215785be27680ba17e9f4601883c2046911a1809ff61f39ffd180c302a3245fb07f9faa1898e3e8a49ffd16fc1fe7ea8f0218985be76b85fa41c855e17385b28029fd67fe8df23938dee8008e3e02a89a61478bd61e78e36805905e31487da7fd880e3fb86028c99355314c0aa1898e3e1478e36805905e269a2ea34f8bfe7d1a3aa0f0963227ca0062acaa0e1f39ff6) (ReplayFast.packedGroup 4 0x18f9a3217385b21da89920449d6a7a19e927a69e5a7a088a279d4993824a05a811a0967759f5a7f988a3203905e0f083028bb476b189a2b216c85ce38f9a3202a851e1f3879e157a2923e69f5e8129dc28179fea0f0806218080ba446810e2db811917ec01a16f86323c08626a83a06a808a2b2173a0720448f9a81b45f70f0806204641130b68ab2080401b2fb80e63e585fa16f863207f8dee7eb9c6a7f1801a0fb81127e986d23dd9fcd044c1127d083c218f9e7218c9fae01a8e0625b895a02e857e17d9fc2279aa26a4045f77d083c218982da17d9fb21da9fd296a8c061f095ed1dace1e0808fc62ae900d17dc57e0c087a617d41137d0863e79c86327eb806a381895a189879e04487d63879fb20c088a249ca9027f082da0808a7225e89da8b19fa615f85f712f80ba203852a4778ae643c85f61da48a30ab9f0e1b39fa615fa8c9044c63e79c86327eb896e189a5aa264896e96a879e7d083c218f9e7218c9fae01a862649f928645c912a0d2800e5948f16301401b07f8dee71a85be18c9fae2fb85fa18996ee1f487ee7f4879e18986327eb863e79c80961839f0e02d801a6c29b067ec8fbe41c820207d819e0448aba887894222888d5044c0b6))) (q (ReplayFast.packedGroup 3 0x2649f562fb87ce81083023ef87c23808c06a3d8771301c80e1b29fe12fbe056189809a9e0a08e0b689927d587c2683a086417a94276e83ee0f0852657c4993026a7821f98e35228c62618ca02618f9e8e6838f9a821476b17e85be18f863207f862638f80aa8aca292147a782157879e1f3876a79fa01e80d9f4a8068e023ef8302228a02a3e6a02e17485ba76c9fda0f0806218080ba446916a046834a2768bd6a0048a302a862638f851e1e7a2b21578ab2734a2ea96fa7baa62a02e2768bd676c82664178fe60f0800244993611dac0aa1898e3e14787ce8ac855e9e0a292) (ReplayFast.packedGroup 2 0x8a3303a409226cd22359476b1c991b917ec7aaa3445bf3b6889907fcab2734401b07f85be18f85fa79c801a7ef86327eb86260448fed17ec01a16f863e18c862617e876a8099e8e815809a9e0a08e683a08641788a282082da))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9293627408785417),(1,58550957),(6,22859012653),(43,7508385767961233),(53,8989156283858585),(55,26757124263),(68,14388858017933),(71,548755403131451269745732),(72,7516303142908367898),(73,4204719950711295108),(74,3500750621911618697),(80,6836920374337156),(91,13766483845257),(92,38401752601),(122,3500891359399975558),(127,16039741299332),(128,27425579149),(129,27425327757),(130,1894292158914627964036),(137,2002345645007969798),(139,4492423457056567953),(140,16041623494281),(141,600830597680124061323798),(145,6836922119429764),(146,267901344633604298373859193488),(148,2032968233056112547972),(171,7009926146103710212),(190,212109072629964040055840321081924),(193,14816060118673427),(195,12803069782666),(200,25146241683),(211,14315832778760),(212,2519424499641710289420),(214,3843905110712587398),(221,28501422229),(224,9855477985060881),(234,34123072028),(241,19248976242696),(243,9859946764315668),(244,19257708261896),(245,11839114384521),(247,12528190827145),(251,21515020424),(252,1995605454032688198280),(256,32140282028),(262,4087445900257821),(263,1206513730503194565161998),(265,7473132537416208),(266,6838640511356036),(270,38125447180),(274,11089403298981900),(275,9997659120350228),(277,19657937923086),(278,38394410006),(279,38394409998),(280,10071472575626766),(285,11016497343630),(289,7470928281763884),(301,20075359784997),(311,10277415978813956),(312,19739567516782),(313,34290919649),(314,10280715587439108),(315,10280715588487684),(323,12392635386500),(324,15692245061797),(325,15691170269828),(326,15692244011652),(327,15692245060228),(329,65399016),(330,20210784423430),(331,20217230544935),(332,34150121536),(333,10351222039006726),(334,16378902418055),(335,6451201985303176),(336,6978139837763719),(339,8212346883627145),(342,15829951401606),(367,32946117292),(376,16036109831814),(381,4758338403678032390),(382,10774465702553106),(383,20486200251914),(384,3588920376148969138697),(385,20492642702858),(386,10492234943190538),(387,12186470390404),(389,2994456709839385),(392,16105367230090),(405,8742042120313000),(406,31320526473),(411,15691170269833),(441,31317904009),(442,10774465836246549),(454,4902736169602916878),(474,2290770878673937),(475,10774465837557287),(476,10774259140945426),(477,10774259677816338),(479,10523706583435789),(480,7895689151483527),(482,16386830994574),(483,16655125670067),(484,16654588274322),(485,16655125145234),(486,16655125669522),(492,12943195433525),(497,8597929985124405),(498,1118120681420135098909),(518,10915271776422937),(520,16655124876946),(539,8738255421866553),(550,24202298040397),(552,1126856749697265579030),(553,16655527532197),(554,11056284545346077),(555,4757527992739828228),(558,15691170269837),(563,31871060013),(605,11688164568896585),(606,11406618723912196),(607,11406619797654020),(608,11406619798702596),(611,3970782161124006538),(613,7755433908709509),(614,15696548434117),(615,14595962014340),(616,15695473642116),(617,15696547383940),(618,31869461163),(625,8776811894903492),(626,8670639898832007),(627,8143080477519510),(629,15833181032070),(639,491939214894153164399112),(641,1102446104557389128739972),(642,4439755275993715350),(643,16042291978889),(646,12186336434820),(648,11970669802986004),(653,8775229330510472),(656,16862759955090),(659,141381939357399861166017612804),(661,256661320673644413977103364),(664,213274524327747433504459991556),(665,17140329846928),(666,31998184587),(667,14183645927050),(675,11688643994617868),(677,12942929381004),(680,17074301029544),(681,987947476154968187908),(688,11842739051140),(694,16245767637132),(697,201523),(700,16034767653517),(701,11759772680363594),(702,11757088458443790),(703,1016014860589587770385),(704,11759150178274318),(705,30253334161),(708,26488164517),(709,16383207118022),(710,14321487285390),(711,16383207117966),(712,16385488818830),(713,16383071587470),(724,4757210232670917124),(733,54368969),(744,16309645560461),(752,19529358653972),(760,2183831177381321289),(761,11969020535539732),(762,6128983214411495961),(765,32805067465),(766,15147331848340),(767,16797136153241),(768,16796599290004),(770,10105486972067342),(773,1126911498020117294097),(775,26267917802567),(777,8776398368232089),(778,7642263195390348310),(780,3356741605425482884),(787,13689750181400079),(788,6992122648472062980),(791,11407790176242197),(812,7442766773364734481),(816,16310720352421),(817,11759150581194310),(821,32943220404),(822,7786519121491432474),(828,13835337014407),(829,1894190812847936004),(830,4295746193206367394),(835,12390349482628),(839,47270111824),(857,24202299093072),(860,30256771280),(861,15490927663776),(862,30256771232),(863,30256767136),(864,30255718560),(865,938299795181423119),(866,1913118077396995599),(871,16867604926632),(874,7281835314229838882),(892,16797136160921),(900,20081801185813),(914,3663736252825112445986),(924,1163753641891093769170054),(925,28642218644),(937,4367733621030212258),(942,33347178664),(943,15491462935185),(945,16455139676808),(958,30256766665),(970,34140111418),(971,62232748),(973,31854778021),(983,4602202692574348450),(1027,4422057950488651924),(1028,33350330548),(1031,16383207119558),(1039,34291176167),(1040,17552508808857),(1041,13217940406316),(1042,4584398230452530326),(1056,8315625251559953),(1064,8847113526539938),(1065,2347050046295766572186),(1068,26267917806702),(1071,34291182830),(1073,17484849672720),(1074,34141684288),(1077,16929599869590),(1082,7009925527627107332),(1083,204661),(1084,7081983121665035268),(1085,33484826837),(1086,7154040715702963204),(1087,4847282225351494660),(1088,2999707120820720249348),(1089,7298155903778819076),(1091,14675322630318099),(1092,4829585862192536068),(1093,221977),(1096,203529),(1097,207625),(1100,33484810933),(1102,207629),(1106,207631),(1108,1443935918967503377),(1109,168721),(1110,217873),(1111,221969),(1112,7498148007314492438),(1113,7588219999861902358),(1115,203541),(1116,204565),(1117,204595),(1121,9892103855810577),(1123,15240887951174664),(1125,213789),(1128,9856648229432337),(1129,221981),(1130,3418735993697302),(1134,2290770883132954),(1135,221983),(1137,201509),(1138,34290903733),(1142,147229),(1144,203559),(1146,5316572067735800836),(1148,19734845469716),(1149,20493313791503),(1156,31865277069),(1157,31860283021),(1158,199475),(1159,6329581976084),(1160,203571),(1161,10770410850248213),(1163,813100675710062962705),(1164,211767),(1165,4472477100292633),(1166,215863),(1167,8322989976095),(1169,204601),(1170,211771),(1171,196411),(1174,7444245549811274778),(1178,215881),(1179,38269120560),(1182,203589),(1184,207685),(1185,208709),(1187,261619953289292855430646852),(1188,16035842445477),(1189,603065874758944771600034824),(1191,5138261802572352534),(1193,213837),(1195,217933),(1196,1660038951218717198),(1197,211791),(1200,217935),(1203,4087237055888921),(1204,215893),(1206,4258201575651365516),(1208,7444104811786046486),(1209,7516303143849202714),(1210,7732475925962986522),(1211,7927568107846684),(1212,7642403933415576602),(1213,208745),(1214,208751),(1215,7982875423769),(1216,20493049026603),(1217,4494115958587740834),(1218,6767926818665001),(1222,22279762250253),(1223,7155734524663464994),(1224,10492233063878159),(1225,7335878509758284834),(1229,24202299085329),(1230,13659041046763564),(1232,14221991000184876),(1233,34150109224),(1234,1588262417285523468),(1235,2826501077400720270855),(1236,17556937978518),(1238,203637),(1239,567765169637493801232900),(1241,219935),(1242,6326360224276),(1243,3391923839000918540),(1244,1968078748044876128906),(1245,7568867561991580686),(1246,603204246493442935081223322),(1247,574137977293266399830223373),(1249,600867923725354660565526),(1250,23038102400110),(1251,17132664728712),(1291,3826243522003241536),(1302,30254925972),(1303,30252806801),(1319,7188076605747213),(1328,8739762410117645),(1332,7859057903355945),(1334,2996110820129305),(1335,17556546373836),(1337,2291005065728112996873),(1357,14183645126737),(1358,5174290599591316502),(1362,2180902046927863978504),(1376,290638987776135951605304324),(1382,8736602387934743),(1385,6415121025106489),(1397,11841933744778),(1400,171805),(1401,3465180459479367737),(1409,4474338760936452153),(1431,17488072983064),(1478,37729615389),(1489,8949633571386398),(1503,17074569463976),(1504,16455287541928),(1506,7049266503930420),(1516,58820217),(1517,4440143062690279592),(1527,66699329),(1549,13975077886396932),(1555,28598060465678),(1557,31869458603),(1558,11406621544843780),(1561,10915478337514006),(1599,7191381596742208),(1600,7261750340919872),(1616,8530729333014690),(1617,34290919577),(1642,20218434833929),(1643,20493045356042),(1647,5848551407133),(1649,33484804777),(1651,8176061522465416),(1653,11416648217),(1657,17132666303124),(1660,7982883289625),(1661,4087238129629722),(1663,17140997254809),(1665,17140733544596),(1667,16035439790733),(1668,591058217684359614479551138),(1670,4511425704497870507),(1672,3753621256284446765),(1676,15691842407049),(1678,4583483298533962906),(1680,17072014067353),(1682,1172812184944463590414),(1684,30255717024),(1687,13287198644896),(1689,20493313791498),(1690,13287197851793),(1692,17072682010257),(1694,30253352593),(1696,32808217284),(1697,16248049867459),(1700,27431622765),(1703,8317006100077112),(1704,8316454741559341),(1705,32927468181),(1707,4475607460997318804),(1710,1016519721563463126084),(1712,30254924441),(1714,8776396485258905),(1716,32928516757),(1719,12393307523721),(1722,30255718093),(1726,8597928077978133),(1731,5922058382938758),(1733,20492644013581),(1734,2301020790438196451913),(1738,3665026206672904),(1740,9859944751049745),(1742,9857678894709273),(1744,19526673773585),(1745,4300816384813599),(1748,16248989638712),(1750,23376050819604),(1751,27836125841),(1753,5569182390880286),(1755,3393263744272378002),(1757,15486488490641),(1759,13766481484425),(1761,4402422316165802544),(1763,3807594978576247954),(1765,33468270233),(1767,13833189533831),(1769,33193800340),(1771,16934844335766),(1772,7436158243466800),(1773,8597929985108021),(1776,6380489240038536),(1778,8390129547532337),(1780,739295614444095414798),(1782,22586360369),(1784,25280464532),(1786,4295322396969738382),(1788,5160506106352254490),(1790,2143431396337335214212),(1792,561887836975375469974200452),(1795,7471476821518872),(1798,4273499685822697996),(1800,16383207117969),(1802,16383072345223),(1804,16860475116164),(1806,14041767813261),(1809,16310720350852),(1811,8177645701632135),(1815,63822540),(1817,10068163423646225),(1820,16860072462989),(1822,33350342356),(1823,4402949244878872597),(1824,5921439236297348),(1826,6019629290723229201),(1829,8177644760814215),(1833,17488500085946),(1837,3825467605035296825),(1839,62246604),(1842,31869474987),(1844,16039743163012),(1846,4476204769075349640),(1848,3393087409022915212),(1852,16311525660298),(1854,2106899606564699736713),(1856,7931148401453188),(1861,20218434833935),(1867,16655125145237),(1870,34157218490),(1871,16386429344305),(1872,4404040798633028260),(1875,8597930390147732),(1877,21594305742362),(1879,17073757835401),(1885,14388849352333),(1886,4259575132482214473),(1889,3176173414194881038),(1892,14868010840724),(1903,7367300252774537),(1910,8174203805159465),(1913,23445697213460),(1914,31863166629),(1916,4087445892379668),(1919,1533938094001367048),(1921,2092913038010362900),(1923,55314772016),(1924,12531135705625),(1931,7473132551364777),(1932,16799558127732),(1933,30256759449),(1934,28507736741),(1935,38401752598),(1936,15966585836196),(1937,17141943347917),(1938,7469548514339352),(1941,1921636923615767436297),(1988,11839114382980),(1994,16868814727348),(2012,7330603511881781),(2018,1996002546301737705101),(2019,8597928101834805),(2020,16860746704530),(2072,2291601657314299973782),(2073,32810025081),(2093,1626381703966952278029),(2094,33476144821),(2096,4185544333147001380),(2101,34291142295),(2103,2051487103507484191878),(2134,31326309001),(2136,6626916070092853),(2149,16860475116173),(2151,6626778902712869),(2159,17139786148505),(2160,8316454739974189),(2161,33350314147),(2169,16798740181561),(2173,1121344505137535272394820),(2175,17073763356869),(2177,211743),(2178,1442842864416726028),(2179,8776879538801800),(2180,14038809516682),(2181,10280714513697284),(2182,4475501975794968216),(2183,8811378329066123),(2184,12814615305017387),(2185,38400704026),(2186,5588619768545176086),(2187,38400704029),(2188,9575449339634190),(2189,17075374771400),(2190,147225),(2191,785051445791218215953),(2192,59087561),(2193,15489718391438),(2194,27836912270),(2195,30253355662),(2196,4439367835568378503),(2197,2355930651352679134358),(2198,5984022775561750540),(2199,1749476389059574297),(2200,174877),(2201,12004196973291532),(2202,15147331818117),(2203,213845),(2204,16655124866103),(2205,13833189533832),(2206,8425243860378778),(2207,4087232486191633),(2208,33479309472),(2209,16935246204054),(2210,4475783382857762964),(2211,59091616),(2212,15693453019797),(2213,4439367835572841607),(2214,4848197706489269252),(2215,4511425704497862283),(2216,27295045803),(2217,16040145817797),(2218,203557),(2219,1958458704430852222997),(2220,26486067365),(2221,16861283575442),(2222,5857356555278881796),(2223,12389946041485),(2224,4511953607518925965),(2226,1951464593711159725300250),(2227,16317171194027),(2228,199467),(2229,153381),(2230,22969371630153),(2231,28506688165),(2233,63822508),(2234,27432946341),(2236,201515),(2237,153383),(2238,16315023723140),(2239,16860746438821),(2240,30255718605),(2241,5478632319866641933),(2242,17144231334569),(2243,8354875116201114),(2244,4277449768890374298),(2245,32808217236),(2246,12527377613369),(2247,2310120247737570400922),(2248,17131724417160),(2249,199463),(2250,4186954599251923601),(2251,4475924120346118292),(2253,22280833894933),(2254,3608941878620525188),(2255,17074301029576),(2256,13655941005201424),(2257,38394411545),(2258,32932193941),(2259,16106306754186),(2260,17135753573012),(2261,1749476389053805076),(2262,4476100595728869524),(2263,5588619080543777302),(2264,17143962644659),(2265,17132664728724),(2266,62246572),(2267,10106306498947613),(2268,17143959761095),(2269,4494221511301360290),(2270,8988677133927586),(2271,16317849112744),(2272,16455825723560),(2273,2995145783654937),(2274,25949174828),(2275,146201),(2276,19322528609300),(2277,19528694905364),(2278,12806297577109),(2279,16797136956100),(2280,31871062700),(2281,16797136956052),(2282,17143954774676),(2284,8989294401258658),(2285,5066204208534424598),(2286,8777913827689634),(2287,215833),(2288,969825588630150713860),(2289,16792828330037),(2290,5640831240906476548),(2291,19527755381273),(2292,5047132827281795089),(2293,33484288183),(2294,1182643179314186465122948),(2295,16042292236455),(2296,14252499091089),(2297,4257037183014418961),(2298,9857472864203286),(2299,30256738961),(2300,10919471986273814),(2301,7444104398663094806),(2302,30256742041),(2303,6128983214411520585),(2304,213819),(2305,30254931657),(2307,1127379167254040559126),(2308,3500503712831706249),(2309,13834129845393),(2310,30256742553),(2311,4263367759116826),(2312,9997656972077073),(2313,9998691797842457),(2314,5912986078204957192),(2315,9998695281210393),(2316,65398935),(2317,8772543756709009),(2318,23380884744733),(2319,20217226874383),(2320,146193),(2321,13838559029393),(2322,11687544079538705),(2323,11979542804607061),(2324,5064866169576238094),(2325,9857679023157780),(2326,19527753808410),(2327,5912387944550011462),(2328,34290919640),(2329,1533938094002418198),(2330,4494256488447059094),(2331,33484826777),(2332,6329313540633),(2333,5912387943879447048),(2334,164637),(2335,4060994891174455437),(2336,171849),(2337,11056628142729757),(2338,33481125529),(2339,3100077202092564),(2340,4060607311704833176),(2341,1984404021099373068),(2342,16248049867460),(2343,1659296984070367240),(2344,14501465305652232),(2345,14868009003144),(2346,16042560671909),(2347,34290913505),(2348,30252831392),(2349,2273154701721233337481),(2350,14252498297486),(2351,19738879874074),(2352,3753620981390799401),(2353,15489718126728),(2354,8318658069502604),(2355,15695473642133),(2356,17135753573000),(2357,24202299088921),(2358,65392839),(2359,2254617815286635663541),(2360,24202295917081),(2361,11759150178277958),(2362,26488166565),(2363,59091664),(2364,2092913033848825864),(2365,11839105964560),(2366,34291178707),(2367,30256763537),(2368,276136600307031751799606276),(2369,28391902035473),(2370,33479303328),(2371,3970782161138690180),(2372,1071787896533881725448),(2373,9856649445257748),(2374,7047339142091398),(2375,174925),(2376,16317833628297),(2377,19657938711054),(2378,33479309520),(2379,14041896262276),(2380,310071218169265385156247110810),(2381,17144229513944),(2382,14595962014345),(2383,11757088458445326),(2384,30251761297),(2385,15489718126601),(2386,5911824443227778568),(2387,12389946037892),(2388,7047339814490758),(2389,558200063828146558086152),(2390,4367592540483716258),(2391,11839786261130),(2392,4276777819628180612),(2393,510976471268150377484868),(2394,1206513730503195102030862),(2395,3609223354269110916),(2396,7047339143139972),(2397,8776947720344196),(2398,510865574243478872270860),(2399,8847524772546700),(2400,30256763552),(2401,11794748480203332),(2402,2093475991198667276),(2403,9859950664497689),(2404,33479301792),(2405,10104240880494604),(2406,8314525739932172),(2407,16455824414892),(2408,6026879402484973073),(2409,38401764895),(2411,4263985557551636),(2412,14864923570824),(2413,33193800328),(2414,13835337804948),(2416,13837221048980),(2417,26749511816),(2418,4511425704497857183),(2419,7611459477777553),(2420,34291184366),(2421,11635106588817),(2422,19735533105232),(2423,16867872843956),(2424,22967089928777),(2425,19664389029393),(2426,16864778488461),(2427,16315023724741),(2428,14596633102989),(2429,3811453721503374023194),(2430,17133872687239),(2431,3772094908675214472),(2432,16383207118025),(2433,14868010840712),(2434,17075374756039),(2435,11839114910340),(2437,16864779538629),(2438,17075374756020),(2439,43092030478),(2440,2784860963089425),(2441,3242401413741073),(2442,960764735757185739293),(2443,1071499419523797518348),(2444,1016014860314709863441),(2445,1163827537165161588665478),(2446,38394411542),(2447,1533938093599765516),(2448,174865),(2449,1515747497146862084),(2450,10068163423644689),(2451,33472999081),(2452,28668377445396),(2453,4367909821669803170),(2454,4422058708693517474),(2455,15692245060237),(2456,997784500822728020500),(2457,45782679066),(2458,4602343361617167522),(2459,4422058708291650722),(2460,55447416351),(2461,33484294825),(2462,14538715573272081),(2463,17209723291290),(2464,159513),(2465,16798347274957),(2466,32002907849),(2467,1182753896725525078029450),(2468,34150111276),(2469,2032841920538472686220),(2470,4493514299661892121),(2471,19734845469708),(2472,33484292791),(2473,8740317004098064),(2474,5912387943879447108),(2475,9857680237408788),(2476,31856872077),(2477,10103969627779604),(2478,27971654854),(2479,9998689912501265),(2480,8213862748890262),(2481,1588263179654564884),(2482,16860476164740),(2483,2758834907231085143044),(2484,8775843361131652),(2485,6626779440683053),(2486,10281059185871364),(2487,31990040206),(2488,11759150178277902),(2489,9859949053882897),(2490,30252810385),(2491,30251761809),(2492,3885223492365112872004),(2493,34129113616),(2494,15491464511633),(2495,2887520679655385105),(2496,14038137640073),(2497,8072368135432852),(2498,1081101620936058874381),(2499,6556820568303128),(2500,10315903189158404),(2501,19738879878170),(2502,3248514064563375236),(2503,15147331820165),(2504,17074032593096),(2505,3753196970533992977),(2506,8600477307580562),(2507,3885168639929296392726),(2508,10103210088343569),(2509,6203463406199308),(2510,2649236575264828042257),(2511,15147331832453),(2512,16797136145029),(2513,14041762306692),(2514,5857215541300956164),(2515,2033040290787992373393),(2516,6836920371447819),(2517,4602520039787431074),(2518,14592727389828),(2519,19526677969434),(2521,37722793996),(2522,12392635386509),(2523,8316453934667821),(2524,16860476166309),(2526,4902736442195976712),(2527,3418736001052191),(2528,16861684124292),(2529,16309645560457),(2530,14595961948700),(2531,813190677333598021649),(2532,6626778619859495),(2533,28494080647),(2534,28494080651),(2535,2291221236860564295701),(2536,24467488279),(2537,16378901371947),(2538,4185967233640484909),(2539,2092666194026312209),(2540,31328406153),(2541,32140282060),(2543,3500503231390880388),(2544,33484820633),(2545,8316386694748841),(2546,10277415978813965),(2547,17480554693136),(2548,14588969297037),(2549,16317309628629),(2550,5629257649319071768),(2551,572404129033603184366148),(2552,5911824375046506504),(2553,38275413535),(2554,20218437193225),(2555,3393087409022900357),(2556,7258857692535430),(2557,2236333553466789681826),(2558,20218434833926),(2559,32140284639),(2561,469895953078795663832584326),(2562,14592731589266),(2563,10281334062729737),(2564,8316453933570597),(2565,8600133716494996),(2566,24201998485),(2567,7261191864614940),(2568,13217934114860),(2569,5263726725977360900),(2571,7612422758410375),(2572,16929599869593),(2573,7050087910122048),(2574,34156376161),(2575,34145354318),(2576,34131198488),(2577,34138538548),(2578,28367743155),(2579,17144227934409),(2580,15692245060245),(2581,1178105532474597271749768),(2582,33481150168),(2583,8326479100428),(2584,8951495312604232),(2585,16868808157349),(2586,156206287822143549185753293595782),(2587,13218582129177),(2588,28504539732),(2589,16866929109171),(2590,16866929108645),(2591,4493198892473602696),(2592,2301059709937616769698),(2593,21998971152944),(2594,31998188167),(2595,1116363161968707930176017),(2596,1588261592921027609),(2598,17273598334602),(2599,34290130107),(2600,16861284100275),(2601,16798746210920),(2602,28367202948),(2603,16035841395332),(2604,16035841395337),(2606,15420568418845),(2607,23666706056),(2608,14044990873741),(2609,16037049354893),(2611,10281059184822788),(2612,10774465299375634),(2613,4974933056136686084),(2614,11565311006345),(2616,2198934745580054323342),(2618,2273100658525699920039),(2619,7336090373515683892),(2620,2273154701721228365991),(2623,30253596825),(2625,16040144767620),(2626,16792827275317),(2627,3699789372880132742),(2628,33484298981),(2629,33482459829),(2630,4060854153686100105),(2631,3970782161138690185),(2632,28360124552),(2633,17556950864097),(2634,5388629661773728772),(2635,4257778537478040204),(2636,1178105532474597272275106),(2637,1996073756165868687492),(2638,1021878866519700667436164),(2639,4493056915609301650),(2641,1108916030425909963273),(2642,30253596313),(2643,1984368422127414289),(2644,8213794830508709),(2645,16035843758245),(2646,6626091412509193),(2647,6625675337552423),(2648,17075375810732),(2649,4439367835569164935),(2650,3176173276195987983),(2651,8740317007768094),(2652,600553625773413312766478),(2654,14039614823044),(2655,33336377920),(2656,3465391293261224000),(2657,17135485137555),(2658,7189729393057837),(2659,8775501788309145),(2660,31871062732),(2661,33484820681),(2662,1533514917451936273),(2663,7611458537466001),(2664,4602449396973798562),(2665,2291816842111118299657),(2666,5136923764151040529),(2667,17131724417033),(2668,2153160793249573589142),(2669,2263931329684378308758),(2670,17140733536921),(2671,8775298040541844),(2672,30253593233),(2673,55440062998),(2674,1154290462286006700283014),(2675,8777704307526276),(2676,17556950848169),(2677,9998206727893516),(2678,7930736219359372),(2679,17139791915668),(2680,2301022659074210491029),(2681,11970669802961433),(2682,17141406466705),(2683,3876132708717076),(2684,6128138514196347417),(2685,12806015219252),(2686,8776741021372569),(2687,27418237485),(2688,62232621),(2689,27418188301),(2690,1003026004576527825512973),(2691,8316453933619245)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34676,get4 s34676 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34676 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3468c164ea4c1f56b8452127a6ee4e598524ef8c1e4eb53973298d524e553af4f7947a5369455307ca4a1048d4605c91ae46d81224b0a2da5124c170e28c15255c41211483ae220946e307821a5199bd24eb838a2d3a64a46d92c2456a2422555bd334e8ca63548bca014804a10b9a3a4e5d03223e954d307d4663298d3a3079e8e4e84c1f34ea28212793a9255d42a26c81022c08f8e0a7489b46f939246d92c23d28c1e2c043af0eb93be2269ff635499fe506489b51b83ae2268b327fd93be6f483963298d52104888225593964f6946688b945e34ea2428c091ae46d93aa44794522caa402456821a1c99152421a94e223888a882829e3d0876606081ba03a9dc16f4e00a8fba9c22e6941e4f68cea514a22e97491b63ce9bd1802c3964f6a6224ea5e8f2e58d71614d08a526489b0eb889a4ef548f11e9e8d226c89a507d0d25264b3300f804a00b80526d9489b0e793510ebcdde3798dba3758dca22699420ee95ae0eb94763299ffa61443af35883860e3a00a40c90d20eb489b0ee93e622695ae4f699d651d489b05ca2064c3838a51b948a320889a51993da6758d2677f947691c8326a77940d226cb3222643af523941e0eba01580ae0264bf585350693da20f9851809cfce13955af258802e014945a56b9a81807c40a806e392915601740ea009804cc9a4008c0160ad00260a5a4334d9a414b6c8ca4b6582b3279829802cd523299bad801c5d2a2c6003a049fb97fed03a35783ae6eb5ff73779ff33798dba3758dca6505fef102a73298e5feb2328bed7f9e73ea2b5edf7b790627c05fe30b582017f6d2fa4815fd702887e61435fd337d89ee3175fcf38ea8797f1c65268c5fc33b29b157efcece3d35fb749696897eccfce6c65fab2de8d7d75ac26e75a528b4ab8a89458c40e3228972070833a4d24c2b1fa9c310becd462cb89b22ee8d2a25c91624b88c2a4a9928a4b082f97d1c4ba39493257c3ddd215da0ad7a3c39e90d5bd34b0a5e1612c83e21095d9611c9b298a583f159a15d60cc38e1d7a35d60ac366300581f0d9a9dd5c8d0028c5538f056938d308c21a1c9a6223089bd15a2d2a22a452970809e8d380c102321838a27f90627c342fb9f880e60be4bef2fb90c238098492fbcbee611929623f9fa92fbd8462fb9721577cfce98b54f7086a9712fbd83e60a929660f90d2605968a1029f462fb8ca634ea2426ba8d72a7a981e2ca94f657798327ebc9b23d2a631577c38a5775fa7040821a27f937639f907e4088ccb9ce9166332a6497d1d2962fb982a4348d3a78d981560fcbee7d19fa6605968a34c94f6a7a849e7eb8d36942a6ee2e28bee9428b2a4a5983e607983225c8c6e6c6a2da3f3a5857ebd68a2fba9ea1278d36942a6ee2e295de60f981e53698317e9d0d24a55f475a29f460e2840a7e991ae98e5fa74659b417d1c2664a59f467e990d260595de2fb8b822ca849aa6f83265a29832102a9aa9085fa74a58bee93ba50a7e9849a7ead0d26055fa712889361215f47607826629c82025a281c27d15f57083a2097d1d29643498165778a722fb849a6b0899e7a3897260f5f43322a3d1380d0ae4a5890238098157c3c21a0e28b6e91491a1267c99e94e83ed7a6c38a9195e9334e9e35604cb4227f580f2e2a9c1600e73e9b253fb34ba42d4fdcd32070840a9a7a2254a5d68a61298028e28bee329982a34ea2426ba8d722ca8b9660c981e26c891a604840e4fd8bee1398ca640c907e4fe981653d872660c892e249972260392960868ff63c5841e20e909a4c1978539ce29639c411f31b89722cb89b204758038e29e926128a7260598023e9893a2468f2e235a1ad600cbee1398d3253d9802472891a60f8fce29c8bee60488d610392fe57784969bb981e985897281a58032fb98161398ca640c907e3878cd6246892e6008bee354972291c929657783a66dda9c2282a9b17a4e38a6128a7209981c260587267a48bee1398ca640c907e38782027a68ff64fd93fa29c8f2e0998202070891a8de88d67bc8f767bb5e9b237901a3f0a5d21b69ebd7a4cbee13982024008f2e2379eee7af8f761b69ef179fc33a0409b5a990a77979ec266a235e7710292fd79cc02aa069d01796e4ee6a08e222848eb577fc40a2f091da1165dd72898bb1493d02a422a48649390b1771e34a2095dc3a4a860576ec7ea9dc4bef2fba69176ce38e0f25daf20ca25d684da121fe5dab022a56d1f2cfda20d87c92fbcbee240981571acd26102a5da8895b0b20f9a296a6e6f24af5a2b0e398538f398438e3a3e95bbc49297355af400836d553c03e01483b66eb54f3326907d4d8d03232ba75641f5357844859283f532fa569de1304c4564c38c1235952976039802604968a5c8840e46e499f029899d49fc33e77f52771028c76a24512b4d9a5a5447c04a014842e99f510b34aa51141cc0fe9274fef88e81713c5e61e24f4e37127a6f9380d0de6114def34ca625348c1024a54c071d7a40d2fbd0e66104993102a48d) (ReplayFast.packedGroup 6 0x3c69e2d5ffdbfe1359c2e19186aa57155f32f1809ea4181fe2768eff707828e0004a4370f8c4630b9c2641e905e57c41131ef8c2e1f88c4a03983fa6b183c216595a201e805a6ea84d68329c2ea0391d24498a426898efe69f80b6046810e09e82767079bfe1a185c20449c2627b9c153bfc0e61328d0233f87023bf86ce2f38bca2f185eea15a0a9290c7be165a0ca70ba80e47491261f89ac60f0805a6ea84d606c864e2d48bee2909a7d1f8c7be2f18bd28449a2601c837e0dd808a02983ba6729c161658e1613a91d24498b5269f97fe83287e270f57ff70587be689805a6ea84d633f8ce270b8ae21938a825ff8a431b386a91f8c7be2f183760ee8c4a30b8bd20df808a0ff99ca16580a67058e168449a2601c84ea473924629091d2449913a1f888dd290c936416887d1f8cb5269f8bc6189868a6ff8282043800200289e60749c1e25ca15d1efc79e1ee87be1e89ac670f9c066e39c26166a1126898bd229087e2705a0a66726113025a8a9829e0ca70b9b8e70989ee193a0a56e3ce1e335405b148805a1e787a28619b8e7048896701405b016880e7018bce2028bd21e68896704405b01691c28c9856614b852a39480be70d870669f47e32f18bd202287e20df487b4138879810cbc68cd8bde29e955e0b89c1d076cbc62f4808a84441877078bc607381da05e81862a0a04269fa15f0b0955d016c05a1598bc63858e0a37f9c1670b9c264849a269f286263cba05e2ab9c363e29c1d016e826016806601e99ca6b1a15e6c461871e787a2a129c05860c0862f28bd2064a7bd857cbc62f4a1130f98371841cbc62f4a7d183fdae20f099e1838d9c20f09abd82fdace0f099d17aec6024465eab85c9ebe18fa1297a7de9e190864a18ba0bd7a7de9e7aa862a7ae5e9f18c86467a75b93190864a6e460cb38a8cd5830cfc62095fa331ba3fd7e3d0d26675afb7e39afa7db87be7e85bb7641897264a47b31ec9bb582cd88e437986982ace1e40560a72a08081828cd3a9ed5a1b3b39a19827cece0609a1b66aa2f618148b722d9a19826def283c864e87a60970c48371824df3684ea11a361a0e5823e08e8618f96863608f3dd8f828605a731c59a71822cd2e91c4cf701a8cf5811c06a8f044b726ca045020c08212d4b530178b51047cd2a047522f322922d150c1321506087020a645820cc76a7c6067324a9196e3cbd26e36033385a031786c6327864f3719a8f351bac7b61ba605f3b6a3a175dc2b275d605b31da9e5317ce0e317604f349a8b969eda7a0eb5a0f19f9a0d2e8c69a2e84a6f06a8a6d791cd3e7915a876a183ad700c74670052b31c592b1812cd468b2604731ba6c56e3cc4a6e3604334aa66180dcd3691f60330208981476d1da6d0602f23c8659805d036398a7c15a7cdae37190363a594f353c9019305cd2630555fb57e833a5a7600b87086b62fb5ffb0f081194d0ceca4a0934112dce169c484b5786c18a66b5a53838858682a499734f899560fcba66948bad4d5d35660fa0c215c858283253577869356162859a8415e1b82aa0a6169a0b160fc56215b983d785de163dd9e197d3cdb2977537313c8eb532fc72e9f140f307480f28a649930df80560e89371228c75e104839620ca4722648cbe2285e8f34b81ba0d0843d770c4f28a25c670e5916646ca22d48bcb4248b5a7306f8299507e39e1fc8bf9048e5e24ae92a634c8a4a3518972a7b812210c8a890ebc3ae239941d614c49e9bb541f50794450ebc3ae509541f0eb941e5094beb31d8d2e46ba26e8098be9507c91a50757b3102845d138d02a138a22d51dccae28e546f3a2a475304cd3e6814c0b0cea6ad2d2cd261028b4a0868c0a99e8c11337c49e8a343af0eb8cde52453af127a6e9410cd2690b4cdf61483ae51b97b233793da2589042516a28e93b83264ef848e1278b2a32393e64ea838a988922e519a242514504300b80520dc90c23778dba4ef949a402947632389060ce93e6410849e4eaa27e4eb905a9ad50437da905a7d34cdf3778dca36e849a32a9ac278d900a34e8cde43093da51993e65269042506839698893aa8199a723ab504b070a9d5337ccde24188f64125bd30e2a23d14fc74a055853d11ec47a0e7a41568edb4251958530eb9852511504b0e79049614d0de524547b5169ad26a05457040945632b9429515c96225980e6040a87e50a544b4ef810251453df4008bf5226c21a4228b4e22653af1049c654e5c9623778dba1fd900d4e0e76e2fb4c1f3758dba3c94c17976a6392ccc14e0548eb5255c95652243af0eb9ff5255cd264f643af0eb94462559e3634e946625588fe35499fe51b8d462928c1624098524f6840e04891ae2cca5a65064c176b09475255d5ae51d895600b8052012803e6d9946e0eb944630593da32989066149ffa2928d4610381224e0949a5068f4a40a90b1305c3ae51188825198d3a8a0848e6f449570eb946e25594464ef8c1e3548c161149395305c04a0148452220842e1048bca6149a3a)) (q (ReplayFast.packedGroup 6 0x1c49ac60f08c2e31283fa0469bfe16884c633f8bce2f28bc63388e260189a2604385ba39895b637a87d21fa9c3e2f79c1678ea2de8ac8a123c68add1f4da26704800a6d58cfe33892922c486967058ae270b8a8256c47132f18bd202887e60df410f6ea80ba017811a6ff82821689c120f0810e44687121ef9c061e986011efcbce2f488961e547130469bfe1689c120029b561e787ce1809c05018c00a6d58e26672811a6ff85a27048c463128c2e0268692a31851e8a485ba1e787ce6b183fa6ea882670180620f0860202e880e4469242572810e1c488751cace621bf8cf91c0c4f22fb45370ad81ad13acbc62f48c4a30ba9350efcbc63108c2e28e8a3e2ac9e39061cbc62f4a809046c00a6d583be0029b56046818676e9c11061c186672800a6d5811a6b49ac6018855e16c85ce6ea9c0a70980ba39384ea70589ee7fe911a8c98536202880e8bf9c0513ac0ba0029b566b49ac60188bc68b7a4ea276879e1f79ffa7ae9c05046c1860029b563118c2e70f84ea1c0855e16c85ce6ea9c0a709907a37d905e0468e3e8a49c11046dc2639399ca02e800a6d58c4230b9c1628e806a27b8e8e4ca93328c9912614d811a20c880e61b87da70147030029b560289c3e6728c423118c2e8ac85167059c0a3899c2641e8a3a41785ae21e44eb70281866729ac6018800a6d58bc63128c2e0f083fa13a855e16c85ce6ea9c2602e8e4e37d905ea519c168b789da56044eb06199ca0f0800a6d58bc68ac9c162f795b615f8e11061c00a6d585ca06184ea7f59c1113ac00a0ef9b55061c00a6d581860efc67a70441876b19c0a0029b561728bc63118c2e68c86e68ac8e3a7099c1670f907a2f7905e5f98582384417f393a43d016ce5601641132f18185034cbde2a0982101ec9ee33d400b702800a704405b2f38bca386a655004c6a22fb400b5689b126ff858a1ef805a6ea8bc6002801203281da02182c66b1807a0348626191820270b8a722af92127079c1638584ea474928225e89da27881661719c25034c2c60169baa02180ca1628bc6034811270985c69ec97860599c161a78a260209c2e29d9c1d044c1123ed9c1d044c17e16540d30769ac601e87be16284de47392460169baa03280860b189da059816217183ba57140130029bfe16287be2f199ca03480127098112061c9da27b89f2705a5f2707411301987be16284de47491260169baa3e1811270d870269f40d30198bc6189864670b921205f9c167078e1627984ea4749282449897a0448a7269f82aa0804013672806616287be0169baa1328bca2f484de474928244980120449a7e034819201580966b181860f08efd061cbca2f484ca034819201580966b18e6205f9c2e3829d761c09c1633e897e3878bde70f411302d8276045401367280661ef858a13791d2449805a6ea8bc627680126b1a10602583baa419c162799c1e05f9c2e3df9c361c088ae69f401367280661ef858a13791d2449805a6ea81121328c4a30b83260f083fa57c9c162799c1e004827669f870270d817e3df9c2d05fc69e2af9fe1004c9e670782d62f28bc62f4810e55794a202d89722329a7e52984a207c8245002dbfe16281121ef805a6ea8bc6689807219084de47091d2471921a44e912648387e229099ca0a0872a27680127058e22a41899a0298a726b181d20f0800a04340130169baa39880721ef84de47491264a0913a47390ee45c91c2486811238580120f0810e002800e07489720d2401327989da6698bb66b181861fb87d270f9c063ef80123f9931a413a33e70b401327789ea2f68972074800a004817e043a8d211083be204929d1cac28200081160f0800e6b187ee1f49c3e701a8d220f8729290ce626ff9a2619084d62f185c69ec978670586aa3868eb62768a260208a7a70747e368980721ef9bfe162864213791ce4919c264189c266ff858a04484d62f18bd23108c4630b83ba1f899ca17b83c26b187ee0dc9c3e41e80a64179c1628e887b27b97c51f8c3ba689805a6ea84ca3418cfe2f28bc62f480ca21e87e2705809201581ae0ada5725578a160a29c1d1f8da2616286420169baa2f1a0862789c1e0b8955e09b87e269f487b0769ac60ce80721ef858a19084de474913a4449a7e0169baa1f8cf861c09c35044c7be0169baa2f18c4630b87e26b18112672887a5689bfe16295ee7098a4270f907a41798820ce9695290c7e26b1887a5689bfe16287be0169baa04499ca57b8a4270956731aa8bed57bcbc6171978e0ce967121ec11267287e26b1807a1ef805a6ea8bce2f195a26ff858a57b85c69ec865a5e39c162028e162f784ea70f91ce387924621e901557bc7e25689bfe1629ac601e87be709a8ce47392466ff95c77099063418893a21f55a30168e131b29ba9290e0ca165cf9e70b41131f89ac61ef805a6ea84ca2f38bca2f18c4a30b80e616583c20fe95a257b811270f8e122f791d270591262908e621708e226ff95f237a97fe6898282190800257189da) (ReplayFast.packedGroup 6 0x6b3a0be8ab40ef1a5868271440d3043806203481b2338896e33f8ae20028bc63128c2e04483fa03b811a7129c6e82faa09046c67a0464113043806203487e60ef40ef0449af5034ce261318c4a30b85165e180a20fe80d203b9ada6b3857e6af871339886d233e40ef06c8ce225b8cfe2b88bc62f795d260883c22a09ccd034c1b2338896e33f8ae22f199fa03499b1018c10e25b81b2389800a33f8bc6338870e18b80ee2b887121ca99fa2a0806214598220288bde66c406367e8a8206c807600281821aba92e1f399b201899d91cac1b2002862e1c38bc63128c2e0a0872a1aba92e1f383fa1f485a221d9af62f783c256d487718b80760608a82074912e1f8e2d266b47d301d81827339ada7218a82018cbde018472b06c8ce225b8cfe2b88bc6145978602885a26b680d2733471300284f2045c62e2fb40ef002862e0438e0e25681821318bc63128c2e01680ee15785ba13c81161c483262f783fa57483c28389a0266d8e52699848647e883e478852d1c4c5ba157800a18b81821c487e66bf99b26869abd1c4c5ba157800a18b818273f8ece69992061c499b267087da7d18fbe676471318b81826869bc5045d9de7359a1a6ef40ef131805a002862e04380ee1659cb2043800a18b84c601680ee16581161f69ae1045c10e131805a00280ee18b85961c499e20a08076060879e73f9c8e6999a1a3ef91fa6f192224488e624d3a37e27681151c4c4c6016862e38381821e78e26168857268099b26709a661f68e6247e99da3ac935a3ef904e3f845971f986966b699b2168978503bc62e01d895a0608bc63128c2e0c98bde0fe85961f38696574978603b85a2219848666d40ef12f99de7219cd603b8302a4a9a65165c32630b8c4a0fe8bc672c99e283f85a256d410f00284c61b985d2189810e165805a1c4872a29c8a7a1f49ce91cac1828cd92728b49a6673f4713165810e383895a1c48a7a1b986261748fce002818212f872a3b39a6647e9ae273a87da2899c8e8df8fbe391931d1f4ca2672fa37d1efc0561be81ad1cac4c601685d23118c2e74a9076757471316586e604385d201d800a06084c60168626383895a38984be6b89cfe1f68ece72386063ef91fa49e931e25e8e462768eb5165c10e1b985d20efc00a046dcf6044ca821898e0e3f380763118c2e4d0897a27690763ae410f17486e625b81b233f8bc6338867a1f987ce1a588ca2b881120439c867289ad66ee9c422a08bde15c97d1043cc46312811220981b2338896e33f8ae2174810e2f79ada6b39af62a09abe15c880e5e7411338984c61ca410f06c8ce225b8cfe2b886e618985d201d800a0608bc604397d264380621c79acd043c5d22f18c463128a7a2a09c6e7499cce289810e2099be615c880e5e8410f1748e268f74063383a33649c91028b499ae733400b2f1800a6d59c12018810e1b9a0069ec86921a587ea1f987ce7059a2670b9c3e7029ac67018e0e9c2410f0029b5670480621659c3e0ef810e705811268980767098dfa702811a1c487e61f39ac67018bde440a0426c4411b0029b56704859670f9c26702905e0469bfe1698c2e311907a0449a260439c1633f8ce238c9c2e2b8864a2a097d613e98251c4c00a6d59c12018859670f9c26702905e30b8c4641e8112689810e705808e33f8ce2147869670b8ae21ef8a8270187aa61d45972f38bc63118c2e38e87ea1c443bf0029b562f38bc63118c2e16583be70f87c338e871341f90150efc10e70580626c481da6b18bde3f385967098bc63118c2e702907a0ef45970189c120469bfe0449a266c481da6b1810e70580767098dfa0029b562f18c4630b87ea1f39c3e702907a7018bde169905e44097e68cd84f20719839044dc260439c1637e800a6d580620239c121a4a78270f85961f987ce0449c0a6b19c060998bde01f8a61165c00a6d580620239c121a4a78270f810e7059c262f18c4630ba1126b19c0a41e8bde0efc7c24179881044c00a6d580620239c121a4a78270f9c260439c1637e8bc61e787e61f39c0a6b19c064178bde01f8fbe557935e0b389e2707410f709800a6d580620239c120469bfe1318bc63118c4a30ba2de38f8a1670781121a4a18299785169e09a7e1f385b60559c3e41e827e04341132f1800a6d5a2de0188a167078e3e78e9c260239c120469bfe33f8c463128ce230b9a262b7828a1a5a4ea145a7821f385b60559c3e41e810f7029c062099baa417880e541406370299ca704800a6d58c4a30b87126b183fa0f08062709810e1659a2602686920ef81129e095ea1f09c3d165c10e0189c260029b56704811a6ff87d293a869616547d30469bfe67282820438062709800a6d59c121c49ac60f08c2e31283fa1688c427058a3a81189ee2a095ea70b87c28329c3d043c06270999ca0029b5670487126b183c230b8c4a0fe811a6ff85a22f18c4231187ea70f907a417964e56e8bde13c9c165769e3a8b783be28f9a262ab864a70b4063672800a6d59c12))) (q (q (ReplayFast.packedGroup 6 0x731459703b80161659cd619e87066a3467b19e872b1589bbd19ec62e1e78d866ef459716580ef0058072135875a18b81821e78bce2f28bc63118c2e044880247091d28c9a2d244e9a6603b84ca66b86063b086fe7528e2a4028dea398907d182ce6e59c811b2f38bca99640ef060862e69999ae1818d961829bee6f98e2a03b826e1c19a7503bc62e06081d229ca7b5005c79e04680166ad830203b9b4e20387d245d87723688d9a6c5a2f618240ef0059ab601b811a1d6880203b862e060879e2f186fe6e69a6647e9202448916e44e867a66e828216883c200081d2a3589da29c89729859b7919ec06e18b8182699920244e9b061328fce22185f206c8d0633f8bca2f18bd203286fa06b9a6e015826e44480920749b7a29c8a7a6e082e255784264bf814a52b4017005872a19e86fe73f467b005872a1e787ea1dd86fe09b862e0608bc66bf9d5a01b8fbe19e860647e92024d6913a0748a7278e9d1a3838bde3fa467b3b2867a7524777005872a1be86fe6aa476f73b8f9e73d472b046875a3118c4a20980161e7872a15c880e1db87761f49176a34800e0c0852a6bd91de8bc9fc11f4d1e647f87bf1828d966c547771db880e15c84c603b888618b85f21c381b21e78d0633f8bca2f18bd231087761ef87ea1ab96865e198064bf84fe1c195ca06b854201547bf2039b0275483027f091fa48891e21dc8d9a182476f20384c61d6862e1e78bce2f28e321db87763b68dea391860a4778ae68bc9b1636887720c09ae21fa9b011dddcfe1fa9d591dbc4c63f387fe1a5876e01686e66bfa92268083c2572476f3f38c4630b907a602905ea29472b18b810e6f1872a17c8bc63ea8f9e6f59bde0189bce284a2dd005c11a18b818269991fa47880161db9bc619e8f7e6f9476f15c880e394852d182c572203852d17ec50a3ce84c617c8c423118e7a17e869633e4017060862e69992023ce801614285061828e6217e86963e18f7e74d460b131818217c84be06c8d0633f8bce2f28bc62f48dea33e8f1a1a5a2fa6b89ce601b8302256910602c87bd005c016060862e699920247e8ece17c97868ac85a6168860a1b999e267a87ea0349a09182c18212f879e6bc9cee743806e0c087ea1829d45005c5ba13c85b6a4880161fa85fb3e19ced005c62e0609a661db91fa3b384be3118c2e41e984a0058f8675140174888fbe17e80160c09af237d8e491dbcbc61218f866cf411b18b818212f879e0469b6a1658ece69991fa4809ada72c806e0c087ea73787021829cba8ac86961bacf7e733460b3ef92222568e0e441931e391934d165c6fe73543bf340a4f9046db6a03b88821d6862e0608c463129cb22099bbe04699ae19e9ccd046dcb218b818247e9202478914a6c8894604689320ef9cd69fa99de3e18f7e7319cce1a586e50efc4c62f38bca8de82231428bed046c45211c9a8e09b80be08840ef18b818203b83be6da9ada72c87ea0469cdd0efc0ee18b81821e780720ef83026b643bf2a9a6ce18240f71418bed03bc62e060879e03b83be470811216580f61ba922620386fe043472b6f9867b1a58bed165c79e18b818203b83be47081126b89ab61fa80f66c0876e1bf9abd0efe2d217f40ef03b862e060879e6bf9cfe0c083be6e68112470a2d2486860a36887750efc62e06087ea756811b1ba80f745d91fe17f40ef18b818217c81b21e78cfe2f18ce269991fa8b4a2aa488920a24e80f603b9ae20449ab61fa9b02018876e6b99abe78ea2de9ec8a1216e85962b7411301c858a13740ef488a2aa18b818212f879e01b83021ba92261dd880a2038d8e36984ee43e80b203b855e178810f6f19bf61fa9b4d03be30603b9a6e1be9b4d03dc62e0609a663e191fa488a2aa1e780f66bc9cee751806e0c087ea1dd9b8a363858a88540f71ba8f866bc40ef03b85ba13c84fe6f1a7826fd40ef5e185e21419bc630a9bf5034ce26043806203485ce16e84f203ba29271440ef7128bc63118c4a30b83fa7149ace82f87ce2f79bb22099601034c0620438fce002818238984be3118c2e034862614580a203d80ee39597b503dcc2e31283fa3838076256879e2f199d27129c526b383c21f38bde56d9c420c09102a358c5e45a80f643a40ef30b8c4a389862614580a20fe8e0e01d896e256818206c879e33f8bc633880ee2f781121f39cb283f958606f81ca6c9955e9a5963d044cc2e3128e2614580a20fe8bc631186ca20981126efa0e26ee9cb6a358fbea3b9179044c4be04499de7359c8602e8ece3948fbe0c0a501044c4be044857e68099da3b38e523ef8302203932648a85f9044cbc656d97a20f0880e67640ef389851602899b26b69afe6b88ece1f39ad63ef86ca6af80ba203857e7d191ee14a40d3018810e3f3896e38980d203b85165e180a2044811a2f799b26b6857e1b29abd046cc2e31283fa2f18c42574811a677810a03f981a6c8955e0ba8a31046cc2e31283fa2f195d2311887241d9839044cc2e31283fa2f19c4a) (ReplayFast.packedGroup 6 0x73c0be47a41171929cf5034c0d274d40836bd9d522f79d1101bc08201b80620459bc9034dd524179ccd020c0d201bc082018800200281b21e78cfe2f38c4a3388c2e04581122b8843619888a61fa86e60fe806e192978616e81ce3df9afd073cc46312882613599ea7249cba0739bcd135cbc62a098225738bde1a583c2682406f30b8c4a0fe81b20448bc66bd99fa7449ca27549cce01b8bde0f0a8d656d916a16e86026f94437045806273d84333df9cfd073c3c220395c9045c002043cf360024083000800a043811604a808105fc6722fb4083020856215c9b69045c08215c80621ba9cd5043c08215c864a7338626020857615885721579b6a9e199dd020c08215780020028bce6af8116135817e189864a8ac9bc60439be66f388a63b98e326ee937e6ef417f020817e6f980623df9bed05fc116000800a04ac66a2fb41170209b4e1629bbd044ccfe2f18ce278ea2de2848add03bc4ce2f38bca3b98e3237a40d30189d3d020c0021b8800901cc57a05f406300086f200240172f38bca99b400f17793565e14003034800200380161e780621f3807202080ee134805a1f381123ec9b89044c4d201687ce18b81821c3879e2f38bd2044858a47091d28c9a2d244e85fe18188823658ed23b5879a202852e7fa811619e85de5ef41172ed8726073843610c888a49592ea19e99a103bc00201887ce18b85f21c381b259c408318b9ab604491c28b480827f09af5020c4d2020406300084d2003862e17c870e06c806203b80830168fb26bc406302081b2034806200084d200385f21c387de04584f21ab805a30b8c4641e8bc6741812a73b9ce641785a69e7412b2f19e3a8b78aae284876d034c00204a84de134800e17c870e06c811603486ad137c7ce6da412b18b8bee1358002134800e17c870e06c86aa034c05a3ec9cc5020c62e17c8081018c00218b85f21c381b201887ce034967101cc07201b9ab5034c00201887d61f384d2003862e06085f206c879e33f8bce2f28bc63118ce230b8eda016907a137806e1659d226e09cc274c84ee164a6da41791d2475913a4a092f66cd812a0a099ee14d9d0a38b80d20248dea0948e462768e8d14de3362f781c25be412b748806e06c8d0633f8bca2f18bd20748a720349d0a2f79fd255797e667b853604a40d32f18c4230b80d1165c4d2016862e0608bc63108c2e0a28fb66e29cc604491d244e81d229c8a7a0349d0d13bcdfe37d9ba1137daee3ed9af1034e2fa97b809228f406318b85f21c381b203b806273a40831c381b20044063000800e134805a3ed9ced000c00e0059ad6723806e18b818217c80026d880d2474913a018911207581ce6a28a72099828a0a09c9a6768b0e2e98a263ec9c9d018c62e01b85f206080026d880d2474913a2f18c4230b80620209c9a0a281d229c8a7e728a2fa97b802a024805a28f40d31e78112721408301885f2060862e00081b202080d238ba7b5034c5f21c39671020c62e17c870e06c8aae59c406310c85f2060862e0009b6201b81b21e78cfe2f38bc63389c9238584ee47091ce474924644e9282449806272b9c8616284de4bf80d202081d227682660a2826e7269a8a2c38ba62b88e2a402893a9f640d329c8a8203444df80c931a29c80d37288e2a9ed40632569b1e01b8bc62f7a3360708a7a5579c9a0b882c26769a8a16382ae0ca8b51000cbc63118c2e1fa9c8672b800272480d22f7907a72785a641797e613c9839000c06e2f19e3a8b78a722768062074913644884de67685a20f08001137cbc69ec8a167278fb672640630a282827268a16676400f005862e060879e2f18c4a16584de01887ce1fa9caa6b59bba7219cae3b39a6601b8e5215c91fa6868d8a478916e6769a8a9fe800e6c789460ad847212883ba0d28bde724a2de9eca5ba17e9785018c0160188f8e72a406313785961f7862e06085f22f19bc673f9d0672c85721829a1a73b99e2018a7b273946977378bde72e44df165801618b85f21c381b21e7869613780111a5c62e0609caa6ee9b6269985621df44df18b81821e78bce2f484de6e69b6a6d39a6615c8e5247e91e214b880a2258799137c62e01c869647081121ca84dd1a5c62e0608bce2f4a3268b49a667359bee1629b1617f8d96220a27214b4597005859618b81821e786961dc87be1f59d5a73787766e847bf18b818273f9cb26dc8777699a2d604447731f787ce7414697005859613285f22f38bca2f18fb21a587ce73b8e6216e8e260188cfa37a9ce678e8f1a8ac46970058fce165880619ecbce2f48896208460b3e19cfd165c62e06085f21e79caa7239a6647ea2aa72181126d885961fa9cae1328e6216e8e260188cfa72486968ac45973e19c9d03bc6ae2fb401703b8016135875a18b818217c870e06c879e6b6880204491c28c9a2d26999afe1ef9abe132860903bc01601c862e06084be1e7830203b859669991fa480a2aa48884de13b855e16485623638d921dc910620280b26ef85e2)) (q (ReplayFast.packedGroup 6 0xa2b51037989f9a18f9f7918ac62a83950ef124a5d542ec2c625450b718ba13d18ae13a18aa16941cdfba7ff862a8084b17259896a2c583ad3dccf722fb506330da371405d6aa5a996ae04796b13fac19a8d34fe734a9fa1013c02a01383726f84fe3102838a610a9d53f2e17a7bd862e8524f938559f7e1e9a1513dcdeaa3dc8f9218b9eed3e4e1423dcc64a18c9eb5228c3362284eff80b88253b5c19a30c4ed30d18d2e899a4393accb5625c8a8d2f6de9e2f64e8f600a39d2f6cbda3a3864e82d4e8f7a8863a7ac4e6f0568eaa17b4e4f42284129c58171392c04200981f5391c0229d64e13104a4be9694e0b38ea65d37fc70e0a38276795431700d831698d4dfb2218d0e9a34df72308bed369d032a654da321c9275366c38a3208c150fdc3f60e69b6d365c1025c34d934198a09363df627d98f727d74d8b3a097c9350e28e0df4a7b3628a7a8f1a34a3504a7b29e8d8b814a03e1e887aa1e9a07e7ee9aa67d44d438149fba1ee9f5129ecd42a42a2b60098a79350c0a274b8db61464cf743097f131fcb7271a413f124813e0fb4c7b0e89b9d317cd0a42e8b2530fcd3e326a39d300d1da88b49a32688c0130ac78ea288fca91b4c1b0ce91868fa4c0f3299ae92f6de9e833a12e18d9ec52f0ce722094bbf49ba6bd2edc37682587f92c7d67621a96b52becc4689ea3b92bbda82933a3152b9c4826794aa78989b5929ec7de70c4a63381807625e4a4329095aa56995b9290ca425e6884e5ee4a4320f95a65e949f338c868268c8aae1a0a2de8ac85ce28f49ef0069e9680386367f249e33268c65277ce26a54499b32b8a3125fd0068e946ab2e29c21003c6aa003497781d8f7681e48af0cd885e41c48a707b8add225e1523e3a199198daa61984887008a54d21ec5f206c8636a08a98121de97e64b47d3326885a3fe906d19cc83201b46033daa68917fc8620cf8fda7e544d730f867290c432b135832a24096dd135c92e1f485fe0ca860221d890221e944650f909e6369086135860a629487b180832a17f87d221d890242798da42199366d1882121dccea5d69e365dc46030ca86022409759216ce22387a39d180c9021028d2635087d242e85fe0ca90964278d0a4218cea636943e511860a62984d664d8c7e907992a18083262f0a5ae77f91922ca8c1a881925a5ec8aee0838b1e648480b76b97311f4c90220285fe1f4832a42798da0cd975a228882324998a5202c7d217f832a4278906234892a42798da425878e629a86e01b480324a98a51f4c5fe0ca962a1f4890656747d3427961242188fa18296091f3db9650547bf25893520f69a051dfd0da631477743697751dcc40e34ca04a464a4250f3c8620f3472b43698f51a5c4920e9a41517fc32a2409869137cc7a2d98c150ccd0da623432b137832a43998890cac4de17f94fa33a832a122a2821a5432b13785fe53e909e618969a4218cea5ca8d4e103940a500a3ee93f95f661c99d605c988646b91b693b919690092a64b08b2a2e58b8a223987a61f8d32292a5e226c8f468e584464b98afa25d8ece0ca833205e8bbe087a50117fc4de439988a1a584de5a6909e618840e24b972a249985e88b91ae4659b4261e91b645690b6501940e24d90964268cea8a0a24232998726ba8b6e61f821a1c697964c185fd1bac26a778469724da0b119ed03232984e619cce1e41f466b3569b9667f84d5180cc9e8d645fb93f84a1137c4de4278936234909624985fa81488569c3878e80f45fb4278936234892e18084de42e892640c90964268d123408cea35684aa12885fe32984e635c954e38782ea0b58b960b0901a8c4a6de4c19fe680244df137909642789261e344df1808cb640c909e24d88d219a84de814892620a907e50586725ea44df42784de24b860219a8cb640c8936234907e32d90324258cea17e84c638986727f9901a91b4673425909a42789264c19426506882a01b45fb32d83ba40c904e425909a33a8d5a19c892617e840a19e83e60f69bae4c184ca50585da1c391b919ec7b2858939620a94164c146731ec8e1e32d8d0235693f24fba3b2135a6c25ea83da20aa16119ac60232d892e40c909e24d88d24258d123428d0233a855e214a05224985fe91b8e1e4069fe6858a0da0f983da782a25615a80de84346632c48e3a403460324b84de4278936234908618090de63d8926631860b8dba22d180d776216909e5d09096249878e01b973117fd07e9f08ca612a45fb4f893e65dd959e4c1a7c1165c6a2162e6d62fb45871a99aa22fb453738c8e2a6be44fb13e86a21a98f1e07e452f6ce8c0e60c44ef43998c1137c9265ae84de24b966d137d09e5b0875e4218412222912a49544d7425909a3408d5a0e98cb692293624c1a6c2a7e443777e858685b417f32da3d501bc75e86440630188f7e3ea9d29018dd4a3e49d25000c0020188f8e73f400301b8002002817e3e980623e39d4901bc06e000800a1899b9210d8e1a615443701b80621909b9a3e19b89) (ReplayFast.packedGroup 6 0x27fcb2a2d3a302659468b1c984e63fd8cb619e80d624d8d2e249868a1028bbe97489fe00e8046505921e88b832646ba2066f8919649788d66d0893e518883a6ba93ee098872e9b749ff32d8cea35c8b2a4268d0240c907e39f84e63fd8fce19e8d5a308941a8ec93064d8a6c25ea98aa0e1810631b89fe44298ba6ba98b1308c40a3538cb688b839646b91b28819196900925e30883ae6ba9a39308d09a421903232d907e1398ff64c193622ee9b4224f883a5f697ae5f29aea2228c6e5f888129cb4bbf1028f3a3da9396505946a0e58b4e308a94e518a242513468b249872640c8cb641f867a35693e25d097324f99396103a5d233a8d02426a3b24d8a2824c1a6c25d797120f8883a0418bbe77d9e16782868a2fb53973da83ae8de538b0358b321398ff640c8cb641f867a4e2466b19aa5d14e2c92653393aa4e9950a8dea22e974a206426925e4c194ea6f6883a24f4b3340c8cb641f867a13984968fba6ee33a903e2cc8eb60fb83fe1fca0d61cf85d9035ccb640c8d5a0e780d6a52a3fa3388c66282a4d9480e3b297449bf43989bd441cf564e249bf26f91064804f9b73a9cee3e69cf5480c926246956263c988a63087263c2510724989be24b91064e584ee5dc97ee480a22d441c9be06d892e34b84ee157893612b8cb640c97724878326441a3654ecc72e2fb53971c9871e538538b8dda46d4dfccee11d534f05f8fce36ac40a34b84429f99df126fc1b626f90e624b8daa249934e63099be622534f24b8daa249891a5ce972e5c98f0b1038d8136ac92632d903241d907e3ff8ff636a840a13ba2263c29203881883a78349bf06d90e624989be1c78cb640c8d2e13b99be48797ee6228326a67910741d907e1358ff63c2d032520948a8de90be5fb8cdb426930526fc92e36a41b706d89be336892e24d84a28a08cea97486da1c18f6a3c29f1656794ae08696493c2c72652b4cdb24b938926fccda26f4d83916a47aa214cdb4398cda675977106dcd2e06d8f0a2478ca61228b06950821e360a2822ca8cea9748f3a441964a58d964297889b231b89724af9aba49a8f9627d51078a08cea9748f3a0ce9396424d8ea637a9ee6384f0b06d90e63c2508f32b906d3c2d656336d0e624a891e63c9b0a630423f08fa4b906dc1b63368ca60879762329821e6759641336ccda36ad0e65dc4cdb67589bf4399655087cb968c041b74e2959e4e290e65958ca640c8d5a249954e4399656249891a1028d4e29c903234b8bba58493b64ee93b29e8960a4df9e3e66f8a4a2cd921e46b91b646f95f6336832e0d091964b0908642390924ba934e974a56a06d8f3a3d88f561bc821e978a4e68dd910658d89bea4992022e68daaa6486063c2a14d4e2d9d643997724e297424e5c40e80a538b67590e65dc89120ce8d2e5cc838e20fa026781537f595964a1aacf6a1aa8d0a974535f0408b420a7535b9dea4426d053530408b5a9de534f103844517ec5fa960533347a93314d0cb369b8533364a90de663518f323810290a513744d810a463929947ad6fe23991e94b6c4f24b692279d186a50d7cf122fb413f0d7813d482c49269a51eb23f976e489996a4d0934e55790ce42b920a47a998a4cc9aca30098bd4d3d8ee4d0908a47a8492489996a4d3a6ee4d4a50a6b28b8a65e995262f8f4a8b6902a4e2535342b93314d3d0ce6625343240999147ad1ea5bf4cb30708d322928cb25a252472e08d81488cbee3cb82023c4a3e547ac8e623f91ea59498ee5db838a489996a491955e0708b62988997a2409992488817246d915a23c98be1388f3a3e3a68a0a88102654524734c849e23c924646b91964baa4262fb9a6a621531b40c92f794d94dd482c40a10397350e0c85e0e051eb47a920a662521b6fa8ba947ad6fe63b9652662921a24191e9486d98a486922665a9246881930e2d7a4e14bac40e9d7522748992ea7a499894bad6524ba92f6964931a5db89064cc531b4bd92ea9ba955e34e8d7e2dea592890931a65452f74bd92ea89099514c9c52640b90194bdd3264bd92ea30388ee4ccd98e43099914c9d2ea123976e4ba8d3a4cca52a2ca8ca6127955e65e932659453334ba848e5db96524ba849e557931b4c699794cac89a97953270e28c8a35389b27e9441f08689b22d0841d4c6ce0266352f74ba849e557848e890890263b96525db995266484120e28b6e4309fae6638c0e65e52eb48999894a4c3367d0526f91082a1357cd5e6e599fe08b525b49288a9491d8be969976d48ac40e9af5227a1c890247a52234229991486c8fa47a414713f8146176520f2c983ad07cc1f29fb520b23b91e947fcf1a18686ad47ad0ce66451e72ac86b5380cb4238051d75c683d1473d8669a083cd461c21a941a4a1362cd8a5fc517b877a0ea1939ee945dc56e77751731ad86a29f59cc945ad14a4019cfa736514b8ba941d44ecd36324a61a2168aed44dcc8a042946d44bca6e345512b00a803a32d8cae058512751691232aca4ed444c09a)))) (q (q (q (ReplayFast.packedGroup 6 0x48796520cd9885384d8be1398ffe3fd93de24da22e881925e594883e24f98ee1c394723298d5240c954e41f93969748cea421a3b235e8d723848e6212882c29e953df24d8ca6500903213998be3ff93dd500cd1a34c8d7a35ca49265a53df102a22e46ba206465925e11181b2594883e24f870e1c9955e087996a537a75e2fb88c61ad9e3a6a7536b40c8ca694da0a1487d21e4da96014d6c0d6003976d0fbccb64008366607982a0fb9ba651b452f400852d498d0e649852670d88995498d2624d697de40c832a42f97de5229482326a9a291852634d691ca5f7452f90c9469035d402003852e120a28e035949914bd426245852e5055233525a4dd14bc92224b94a243498fa59898ce103872620f838e24f925e498926648c91968ef852e6d091a262599764f79961528c92e34854170039415526d0d266454174349415525c85a149548f3269002a72546b400946951be15a41e535b003935951ad81e0d9982a8c8a15a14950a3428a531509d0d250954633268bc640e8c66993a46a2755427500848a8a39425513cbc69f5a311509c00e505c92e664540324b97dd4eed0e665b535b24da872662534f2c683ad271cb92271526f8c38f25455cd2e50541b7070a63d003d0d200381b66674ebf2d69e7d36ac346367cf4aa7b4d83053a5b1357cd4697d4c0b30287f933bc40a103973d32fcb2665f4a030708a012a9c64e7a24a872d681069de4a032a9843927de1d2839856e84648133f3a58911eca9e080447749b9229082c6e2176400f2a1800e06d847a348820a434840e1c98ca611d98ce0e989225de817e3f38daa0c983fa03988122d89359204d9766ba998627f918511dd49a525840e1c98ca6360989611d977a88b83964fd91ae46da20665da4024b0925e6baa24224f998627f88126584477329839e1208ae68fea5b2a61808a33b824611d420b06d820a27d447b06d8d22434966211e99d663389225de49f743498f9262cf1e2b68ade262a5591c6c1921c2420b27d8a8600381b64348209184cb6231b81063a289729de9156280420b0829896245977a66f890a633420b3488916242977a1028ca634b98ce88b91ae46592a69af8bee184820a5fe461388b91b645683961c986122d8a62288ca77a661820e8938106658461365d9aea890998627f99620868719082c612231840a0c8949a5258d2e32f872e13c8f021a881b210f832697e8d5e65d81f20824d5f2ce8eb26618c266584d23434956d302e44e1fd4bc32de901d2cdc72e73849f706d942606d90d26338916500447b3029182465838e0ce8ca610e81c265d9aea890998627f8d22658423b34e86b22b88ade2e3a2dd08bc34657e400f06d8bd64ee8d9e2a1945e125800e0e99b768d4a4d208ba4160c980e6518934e63897ae27d98dd003c00e24d8931003d0d2003839e5238b06125945e65d99865fe98962cd823a11d8cee3af99623a2984508bc4963548479003c39e2c184965179a7a32d822e96c8dce1328dda0038f6e11da6de33b82e635f447b2c1839e32d903a357a352a4f847a2f483122f04d9f43493ba06d98fa59899d68f3977a466a3be302892263342bb41d8d9e41f400f5238cb608b847a96c8dbe37384c61338dda0ae9b7e3c88eb62f6800d4eec1b62a18ca64ee944e0e9945e1259b760ffa35290580e60c990d265d97fa27d9961518d7625c489f65d7544f06d93ba509c90e43496626759779505dde66d653bb2a18ca606d821e50293ba125980e9bb90d2505541f40a8d4a71954172f59976661996212d89720c9a5d65fe883a267a055502d0d263353bb502a542434997659893ba658540b4349403598a3865de4c0b31d8c094eec38e20fa4652a1d7de06dc92606d49f73a29b2906dc1b6631891a2a193ba32a81b627d940255a98f65dd8726103a22e0e591ae46da206465a4024b0925e6d0893e65ca2428c09aea6568b2a660881331b89b29ce9c8a2048cce22254032a181b60e784828fe8cee34e847608398f655a99721039b42910a23127dd3ba2a181b65178496603a3eea70a6ee33b8b2a5008d2e5dd9972660995a88b8a4a31b897226c91ae27d91b1500c49632a839e11d82be96c53f331ba78d3c7cf1e9fd53bb06d93b743999952a1c1b659681b64f9892a4ed49f74a9926a27d8f962a153b706d965a4ed81b64ee53b706d891e4ed53ef34e8b7a93253e767597754eed7768e198c54edd8c620f98c668a98f5444df5281a8bde81f4cb38928f212cecb3a32c4f0b1a991121ab4bbf00d839a98d468b1a2a05126fc6a686586ad1a2c93a80841b706d89be2ef891a1a280d63c2538b3e8a1693c2c936234872640c832a42f89261c186da3da9f263c2821a61f99be62e4f0b5d0972a3c297312efc1b626f891a24d868a234938a40c832a42f89261b68f562ef945e125a0223ec8fa681ca99281d538b40c868a0ca90be0358f6a533972a5da945e12583465d8a6ee12d975d308c34612d4bbf53e99be542468b2cc891a1a29389) (ReplayFast.packedGroup 6 0x877569f5a785255a9c4c68dda1955a2c01a2fb55db7c79f2e1eb9f09570d5c2787827e76355a35769f19502d40a17b4a7f2a08a7e85995a285a4bc32f08c366ba568702680aa2b84c070e58c0530ecc3630e8e7a99a4ccf1208ccd59dc00269143ab5c183aa5c056735b296c65b3811e2cc4f7378e8a1293b42830a09d7209b9d8d1abc6ae3dc50c743195690a0c2760a09e51593c28278a54f3149a5d240c909653c563f059816e32da965580cca641f45ab16a857684755fb15c9e0957cc5a284355ef04097c957add067398bde6b855e30409959576c27676d55d35749e22168a1a9574c5aa1699e09573c64687755cb15ca0d9163c58e77485aa83a458f164858e78855c77c3858e1589de1483c96648355c30a382767cd55b356ca17256dcf7685d55b33e98f8e87a4a1f2878ad9563c0c256355a72899585568ca128ba51472899145049c0860b38125566ce321a09a31565c0768ae8979563c2be059558739585d292a51470b98bb10becc6e0be5143a0796e13b3cece4519142478a2f29fe860615795831898755491cca24914ccf0e78ccd365cd9656581065634d9703f8d95288cc76288551f32ba3d54bdd4ba08696cd299d03229992f5538cbee528cf125bc549b06f81ca55454971fa87e6a0554733bd90a951bc00e34c9915455da82261896e6418b6e0408c8a49aa3be455546b3db8e5617a54633c49eed006c01a81d4aa781d8aa67ee5427021a339505c6260358c9234da4ee8a3821e0b582ea499540b0219bf9500c1ca7bb53e318988d94f7e016a7e526718992654edcf1259053a779296594dfcdee646535b3c499154d5c00e06f81ca547534383c9ef218da145499e1c29b5a7d68b34a7b3cb8f1229e51f347ca525498e2da5788441136cbc61364eff0e9903a981a98e3bfa489487d52e28099052a1c7222a151bb3d2934145ac3260cea3aa47a51579529f41454c33a280430f0c38d15272ddfa09a9f251e0cbc62728782319506f13c85dd2f8cbe26a6a5e13d3cd2e34c99693c5e26e25b8b85360c33a4554ccf4dfa3f9315ddaa8194bff040810657048873248d369c781fa221a03514cd7de14c4a632a08a61135cc621354b8734ba0812ccd1ea5b44af7327926507fc09e07f424b36082492bbcb4e7eb4a7b29c9e79281cdae28149a3a2fa855265cc568f641232cb81211f3cb869d347bf761a96a09d9d691dacd3632486b61a9819a26344db887898d003d0de00340d793a947901bcc92087400f01b800e035933101bc7ce03587be136a28e01b848233b849693b8b2a34d8c9224d98c655a97764fd99726ba876a82c8bfe26580d61ef98c688ba206497893e20e89361daa0b213693f665ca24203587be631a22e46d915a66097f2454821a2fb829e1cba9a5265c0d61c9956901bc936136a28e01b826612880d624b9f8d01bc0d61f384da8a3a4ee34d8c922f187be354893663d98c655a848a2e58b9a0ba959a5dd9e3e46b919601b914a65c8d328e58326516a316943916a00780263ae83b683793565fc406f234a21a581806e82c47cf24687cd216d0069a142a30408b420a848532168ead1f4c36a26547cf0359f8d1efc0d62499f8d1d2d1ae4aea5a1152c96625a920d136c0d64ed43f31d2a805054c3ee32d878ea2883f28e68db6054a3aa26840d743492622bd87be15287ce2498ff286f80d61f4840a34d8936625890a2348aee19897fa29e871e2148496836a1563c5956e13686be1b686ca086a13286ca10e47d8ece3949fda3d34aef4988af61ef854a1f3890a0e9903a329a8328d2a4a6a0ba5c22bba0651f3c7be05f854b03592622bd87be15290d224990021f4840a34d893662596620cd88568a3a4ee17e84a22e5996265d8c8a34ca019152caf649880d61f387bd0ecc3b215288252bbcca63549aea51847d32498b311f3d03a32989368c59a82029a28e93b906e1288b9673447bf4988af603587d22bb8cce5028d36a6e90320caa2821ef84e642f87cea684ccf333840a34da9ba384921e46e90d21c9956d487d0d26254e1334da3ed333c40a34da9ba40c832a8a087be13990be8fb8e1246e8ccd384c7264e9a9a1333d406a684aef2bb8b3343497792bbc4e640c8d36a6e832a42fa2821ef93e2a6847d34988af60358cce2cc8d361f4940a24da22e46ca3be43485fa62596620cd8e111f4d5ae34d8ca624d90320caa2821f485fa42f84a20879e722bb4e13598a5166584ccf2cc8af649895ae34d8ca603589368a385fa128821e79c90d25de90320ca87d242f8aefa688aed2cccaf649880d6400a3160da9a8232989368a3a4ee128821ea734af70038af624994992bdd262035800e384949a5db8b3262f90320ca90be3ce840a0e5a22e46b91b246da40248e92c22468f6a63b988665e91ba22aa22a3ee8cce2bd4b335db90322cc955e139a7c219e8ff662f8ca688b93f6881996a4979aea0eb94724e5a5d242693061c9893e20e97e9384d26232980d600389364d6949a3849402)) (q (ReplayFast.packedGroup 6 0x83155f392d963d563c2e656395c910dc43615e857678855cb84095f2778558f0b98f5b3d6857657e4f5b77e857e8554e470b98562572a0c5158c566158a155142d5c65e6a0c50b9c2e624085090b9d7ca4d1850a3918f5a0b987322ea4fa302395a62898bae059958e70a4bab68c86e6287ce3a14942e72ea8e4614293465ff8f5a0b997ca1ac8a7e2878a2632d8bae29696b21b186c22c94f5b3e898023dd98061b18f5a18f87322fb580b44491e95ffd7ca4d18baa14297fe60291461498e3a1cc9a31602c50a500c94a5005807849a1b215f9e29500d4024d158038489e2615fa1ad5ffd1f64518a7d500dfdea57a0513e8deae7b4857e75c4c5f2c98bad2eac50a2528fa125ddfba7f78566814450b5ff850a6018baa4c085323918c5e438450b4c085325ff84c61d590e2425832a142892e4e58975438c6da9744c5f33aa57d2eac5324c0903239198022ea97a24388c5e42fc7362fb4c5f003935a5004bab2ec8baa3da89c231790bd601c7368ac58031b68fc13e8e06e3e8a0754cbc2ea4cb57ff391968b1af86b13d6e0fa84c857e77b4e471af8e460b48f5a1d396893d6ce460b282d23d6867e4cb97e53d6cf5a391ce461cc85321b6892e25dc4ae25d57f312b932d391ce4668397c71b697c55fac9024d14e472fb8e461d544ef13b98a55f9d7be43997ed5f7ce265e04a1f29f91f605b8a2628757d3a1096555f2d7caa0e99955f2d0c243699995f1d4f65a956d383f9cb15accc5a39782b95a9e1de3dda1e1483cea25a98dde25a939648356a73a58ea21b69201561c57e78854f73e08f9687a5383930a1a53dccf72787532f7f79db615a9fb94c8d56a43695614c0d6d266590de64c52ef50f90e65204c5f1b58c5d47dd1f64cba10d47dd1f615aa95a83651f7774856678251e3849a0f215a9e293f0cfc28768f768754fc33e28fa287a4e47252a00129fca7e391a1aa159a0e93dce0e615aa11918ee0f218ea1452a7de1e75c827276349eb2a79e2915bc9ea3dc82727ce856e7c74f737a9856e7ba4bfb2fea1dd3d6c2d25a24eef7749e2618e9ded1e8c7a283487a67db47a31e887ba7e14e473918a7d17dc5f68754e47160856e836464f7cf9e521939f1d2fee0ea18ea13d2a7ddee47d9d8d278cbc62784a7f847a0ae166a10d1acc6b24e049eb7ab82727c84983252801917de13a18ea0e514ae0ae18ea0f90c3cbfa85c978e3f0852a34e85f63298d7a6baa3028909a865e78bfa7149c565ab95b23958e260c390321bca3b21aba21e0c5ca9e345831611a891a10b430f2fe979e56c8e263f0852a8909782855958677e8e5634e85f63298d7a6ba821e8c09c5285c9c563db90a63748ef23bb8eea101a12a1ab809a07fa21e07da16618984f201a830e406907640e96ea53196f65ae969a5c289ea040882a53d92ee562430f3818d3a29c8bd6449898234392728fe830e8b488824c045f73f0852a8908bfa85c95b25e38e565f2452b2fea1725e38bfa85c8fc25e796ae56c85f629f852a80882d64e24a7f5e78bfa85c9ebe29f96f114ace5602681fa012852a3da8e463aa84e63d596a514ac09a07e8192081a12a3b2819e012a97a39594e21899c52715852a429938a35aa021391cba654da16914adf2684a8ca63898e5689195865e09dfa15785ba02da156840932247e8f5a4788dea8ee852a5ce90762039fce85445f75e78e2656c8e562fea1723f094e218997ba3ab96b22768f7215785ba17484f613ca166855a10277e832a39197c617d4e4785c8e067af86ae29f95961bd817a7c945f702e9c52715820607ea12a064a21e7c98d363138e4644685f55f2e23685e9706416a1555f1cb9a4e257bb5c197b743097094eed0d258a4fc32fea1725e395b239583aa3f090322fea1722408f6a3d583ae3e8a16a5ed97361bc892e1ab93ba5a9a46d5edcf6a24090323aa8b9e2eb86f224b97361ab93ba07b82d691b9ad297557a35c090e65b74fc32fea1725e38fc256c8bfa85c96823e8a16a5cd95a677ea15615f97a13f0d5b239583aa3aa8ea20ea8bfa714a17271596ae56c85324f68fa285a89521bc88fe16186ae02682d61298bae2ec8cb63d68b0a2ae8dea8ee90763198fc226557b385ba15616097a31bfa1014eec4aa80850e34ee991517dc5f67df43ab0ea8902438579f5cd95b15e6c56a77e578f3e5a16d272c9ca7af578785b8582855577f16d8ec51ebc27a7c943eb1eb9f7d0f8c3ea0f88c655abc4c613385852fed6ae56c8bfa25486f21ab82d65ad56af5ab94c61c896815abd5b21bc87065ab85855cfcfa686b573b3fc90f55cdc6f2161572f8a390195abd4c63e996aa7cf85d25ab4bfb3e9a1ae24e96dd0c3cbc63278bfa887830d5c9d0de7e350e35b797064389701164c592158857a83a459382b8592847571b3958e6641f450f2bc850e1458ffe14956fb02384c65be85268dd9c315bec08e131a8ae5618a2a8dda4615b4d0e6a5f56b73e98fba87556b3389977d5abc27678956ab3e98fb2) (ReplayFast.packedGroup 6 0x16a85d2254870a03082b60598a2615942ff26089c9093c24e24085a9093c24e0bf843617a93450bfc5aa1ce824e4d198063e08561093c5aa29f8952093870a0b08565093c57a1578a7e02f801a09386261a68a2a18e8f8e21e424f16a8a7e25d857a3aa855e00680be38c84c62fba2e63cb8f2637585e61598bae2ab8aea1c288f2096824e2398a2a1c5a10284aa17677e9ebe85984ba39499aa02e8182017895a47791ee43c92fa0bf9fbe015879a43380a213f8f9262245e71798f2d15eca7e15e934529fc5aa02f85ce5004a2b55b8a0f433956118ee10284aa17677ea09e7af45ab25d801a02f8e321318a0e16a808e1c2853214e8d5a0ef903297494de33a8d0a344926e1a6863a174a00628a82be2c58ad69d5a7b2a6e816918ed03218e8283023828128ae5d202384c617481663e88b164d841931a6819295845ab00680be38c897614ca5d233a83be3568d1249b8ede28385aa10d97e613c832916ac53242584c616a8e9665045ab15e97e510dc43616aa101283c97602f801a14c868238c8d5a0efa5d233a8d1249b49eb59d9c51272e1763e0a16d260cf8e3eca1e116ac43616a49771ba97c921ed64e7bc47af0b8895116ac5aa77846377989ee22f79ef515ecf5a572457315c8579158e1aa561a11d0a9c59607b87ad02fc636158859602f870a0a985d91ebd0722fb46eb240930118dc56216580be006870a06485da9c085e72af85671598f8a3eea175159e16a3e3a1d9158c0be1cf86d6159854a02f873a00685e64bb920e15845e702f85931ce8531159c56602f456b3b89219159c73a4c0456340c85e608a907e44a8c390b7cabe299422b38aa91102fc0be08a97e908ce0ea7ba863684f422b08c822a3e3856108cc23247d82de25d423329f801a47d856608a897608c8f8a4e0454f0dd980908cce1a283854e28982321eba37e39683e1159dbc66dc856672c41278679fb902fd7e602f85961c2819200694d20b2850a386808614e81262c582a66df9c8228a92ee14ca182015839a9b092022a84563158a101142c592840a79285b42cb14295c684040bf1b597e602f9f227c785667cc40bf0b280bd153ce1a28386e90b2c00e5e840bf29f80be08ae12683c856686c40bf00682ca09987563868f8a02f8a0e1ba938102fc01a1a3854e02f856a09a9ea502fc01a1a3854e39480be189826677b89ea0628ece48192fa21e89822ba822a11497f1260d91e086853224b975121ed0ce7ef821a14c892e5d646eb4518a262a68c5d153c6ea7ab42cb54b854e478a0f285182ca21e9ef1153d52e1cd8bee3e28982153932d260cf720b29a211ebca2676f463b13c94f1019d0ba14a401b00686fe019460f9f084a5163d5d285ba15616b9df914ac58e8319dfa167a16d019c06656c44eb57087ae77e430f18e8a9d0b9cf7678a42839b4907d09dc01e7c440671b2801b0198e46019801a13a41ff0a089c9006c0660b9801a14a80665e7401b00680660b98982254830e00396ae15785da17a8e263a58eaa1838a7256c938a07f82d62ae8bae1698d562c388fe1298afa189827685ca12a7c9a1663b28c4e38193392bed5d6997804a0658afa91b9ad28dda92289e460f00682e62608066176809a17a89520c3800e157820695d938a0b5860d260c01a1eec9025f2460f07e82022ec819218989da23f84a60ee860e09dcfa68509e267cf8276313a341183ddfa02ea12a8599f2601a8c4e31445a70668666575452b17485a5006c01a01984eb1ab86f256c401b01982e600695b216985d25cd401b4c0806613a95b24e282d614a81ee2fb86f2006452b0b980661698eaa56c938a2e78f6a14c44eb4c080660c3800e0b995b2169938a3aa8bae3558b0a2c385da026952e18384b212b8cb60e783fa14aa46e31987f213a47af1eba1690fae1520faa0c5183d5a2808452b40c85310f0c3c2782406701997c50f0c80e78040670b980660f0a1221b18f7684943c3173a12214a93b1019c2e601985ce5a240670b993b20b985d60f09e26173a0ee019a1ae1578626260860e02780968729f9a38587baa0991c28c986de66aa1e9260c3c226082d281d49830f09f3e18982e61759e26173a0ee019a1ae1578f0e2608eed3c3c6c60668a1a87aa55e0279d167e6a1ca47787ba38591c6a094eef0f095b681d43c30b983c24ec463b18e9ee609a9f3518ec28609e9e510f0c2e617383c21ac8f761b1a0990f0c2e61738f760f086c21b786390f0c2e617385d63dd8eee3c38f12189855e57c84ce1b1819a3f0854a83ca1b20b681fe11e8066957a1ce7e783c21eea80e474928225ea336276a1f22eb8e1e2c98e5e982a5c648097d157cc2e61738f761b686393bbceee1b19e2956dc4ae24b8531563c0c6894538b5ad9389169d6aa5e3a1710b9c2e65fa97e515ee11e169a10d0b9c2e615e8e478408fa6848457b0b98e465e1857315e857286a4e4739185725cf4e470b9958e391a1724e295a656d538b4e2a17141ad06641a95f1158c562))) (q (ReplayFast.packedGroup 6 0x4c0854a01785c6170801a3868e6201984ca3aa920212e809207f40b301786e2240805e17085ba16597ca01785c617080660068eaa28a809313a8abe2ec406702c806601786d20b682d281b8f8a81e406702480b201980be15286ea01780be0068ba2240a5d25f986e202e852a03280860b1a6d20a9931902ec4ca3988e1a9d58eb5019c01a02480b22e8805e02e85325f293463cb8abe2b280663988e1a3ad88f280b80de26640bb006809202c8ba201781ee14c934672f88f215680ca14a80ba05a40b301786ca006805e02f80b203686e2165854a02484ca4c097e605d90321558e620a0858d036c53202cc0be152809201784ca00686e223c89021658e3202c80da5f2934605e80ca19682823c6a3b905ec2f21638b928f740db165851600785e20bf40b3006805e1b8859638c809223c80de2398902254849202f82660748dc23748ec21e2855a007803602c80ca0368516146879a0bc86260018b9e5f2934632b858e284824e419864222584c20ab9f2684aa176859a17a05e8606089895a3838fbe47e8f464c742af3e39e2a168a1b1093c782282a79627a41d3006805e1b8859216540931cf80be1528092017801a13285461ba817708a9201024c53202480be05ac9520b5856502fc6fe017409301780921b88595024c05e02485ba0bf409316e977d017c16a024801a0c7805e4bb93025f981d205d80be0b287561a386823da8f6243886de15b83ae42589f63c78a6502fc0921b6809200681d20c7930205a80be0b782ad02fc092006805e8e0831e07481761c180be28981fd074c1d209382cb05a831e4c0903201797e600680923b6850a10d828200f8f625be41d300680928178736024801a017a3823b6a9922e4831e02e816a4c08e563b68f6a1c186f20eb82f25be8595017c31e00680923b6930201781d21a385a9074c01a05a831e4c0805e07482de02482af1c1831e05d816a24b84ae18e41d3017831e4c0801a0248eda07481ee16a41d319d930102ecedaa6481ee817405f01786d6017831e4c0801a02480ba1cf81760c385d6149872e16f40bb024816a0c79302017801a4bb80b905dd52e439956102ec73e3da872e4838bae16f82c9017c57a017831e02f80ba05a892e12b868a54b40bb017816a0c782f20bd814e24b84a9017c05e02e816a0c793020248f6a0fa40bb05a831e4c080923aa8f6a2eb405f02e82e2017857102ec5ea017c26605a831e4c090324bb855e356801a0248eda3868e56a64a05e0168eaa29c8ab62df8a9a2ab86260eb93068ec892e24686f22cd8926345859680184ee13d82ee5ce84aa0ee8cb62ef8c2a10b837e158817602ea0fa7c89de28459f768428b52017895a0c082ae44640bb0f0805e02e90fe074463b81b865e808460f67591e9179ce4a10b45df6f8a375164ce323c843eb3698bad0c7c90205a42cb40c908d05ac5320fa831e164816a25485ea0b882c90fac31e164816a024801a14c89520fa82c617943eb0c7859205a801a02486f23b68e563db8242386859617482f22df8f210c7c5925f2816a00680923b6853208a89521c188fe1bc831e16583ea17a85263c98f2228a8b3602f969e2ad8aae3dba24a18e900e40b860d0fac5d207f8a290c7c01a5f2816a08a85920248eda0c785de1a68f250c7c01a024816a16485e60c78abe775431f00680923b68e563db816a5f2859214c85e61748eaa9ff808625488e61bc88fe1c1855e19d8aaa9ae8c363168c42033907605883e681786260799ca68b0842e0c783ea3ee9f72824467708a8f21179cec6176869a817459316481690fae1027c9a0c684a83ea361416b05a857b1c1809115ce0723eca0210b2c2ca3ee8fae85b42cb85a8fb2874416b4d182ca093816a02442cb00680923b68e1a395a38232c8f6d093c6da02440bf02f857a25d416b15c97b1049c96625a934d02fc87a7944093093890202f801a3cd80be1bb824e179801a02f8ee6133854a02493029749096a4c409315285e609383be356801a02f8ee613397e64c0850aa6482ca40ca5d2386a3a29d58cea342a3b219d8e5e2c989820498e5e0bd8ad60f8809228180c605a498358f80922eb8ad525ddf2609ca169179c6be02f424f00680be3cd85e609385de09385e6142934521edebe09f9ee5197c27e7c645e702f801a1978ee65f285ab08a8f2512ee7ce54990d2559426f00ca519093c0be0068f360068e1a02f8ee613384ba14c824e48585e61bb895215285aa5f28eaa3a5930609b82e2159426f02f86ee152801a3b984ce5f2a3ba25485662a68bae2c98c3641da3763f1863a28a864209b87afa119889190debe3e39ef118ec3e676a426f3e4826e57645e712e853209385e61eb824e15945e700680be12e824e16a85662898a9a2eba37e39786ee2c945ab0068e1a73280bd15ec28a09b9f35158deae7b4880e7b341270b8812512ec24e176824e0b293450addb727148642691424f0068e1a26a80bf02f801a093959a0bf80be006824e566808e) (ReplayFast.packedGroup 2 0x6700680920178e622a88e1a01984ca23c85e2196803e02c920202e84ea28a40bb01784ca0068e1a39880922a888f2178803e02c9202196806628a81fe2af856a3c840b3178803e3988aa23868eb632b84ca3b6805a9ffa3baa3a409302c80be))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,14524141822477),(2,55399466),(3,33309),(4,6626779440683052),(5,8636626584839842),(6,61980860),(19,14593809532568),(22,16455825729186),(23,58816678),(24,16386966265905),(25,8213377812881550),(27,30254930577),(28,20217631886863),(30,7225763712521),(32,4403831274281687125),(36,16041752220302),(52,8601235780072044),(53,15490517915813),(59,16317441463973),(60,48261252217846910037893564600836),(61,24336730668),(67,31864998442),(68,8319551822711436),(69,8318036868356621),(70,8636626986706594),(71,4088545417140809),(72,2201632750865519133),(73,54625934),(74,31854512684),(79,13287192601221),(81,6380488702374533),(84,1177837189572392510628484),(93,4602448915673482402),(95,33484271257),(97,28367211157),(100,4276777338592369284),(109,1533938093599765521),(115,2722085075703178204164),(118,28362222217),(124,3699578818289554565),(127,6626775676293137),(130,12117623523464),(135,30255717009),(136,30783392300),(138,65395429),(139,4582000870678608405),(140,4185966820512026669),(142,1116557574944715496051852),(143,14252498304657),(146,523244813737508395261443737),(155,13764334261897),(157,23123270279),(168,4902700982944932364),(173,7436845437753389),(174,8777844568199336),(185,16380504103432),(190,832614856756345882055190),(191,32004733104),(197,21734619243697480304093370579741770586762),(202,66975412),(204,33333232180),(215,45144653),(224,9855271826630673),(234,65126428),(235,105667),(236,16929599869575),(239,66968787),(243,9859946361662484),(248,4439367421643797129),(251,17139785613465),(252,469881749085858907477840006),(253,1021768511336910826844820),(263,2356472129819516875793),(268,16383604742705),(285,435196650728413934655496),(286,14389661999245),(301,5851778945556),(309,65391255),(310,2309849961116707397773),(311,6675595278870),(312,4476813809827357),(314,7331292315717649),(318,1083159095152816523646084),(323,8772750992022148),(331,33476143769),(332,66699456),(333,16317301205045),(335,7084658792944273),(336,13629179370631),(338,62490254),(339,2254328738901644099736),(353,16243075667108),(354,6626779710703756),(357,12942928595084),(361,22994559117),(375,2301041413786298313364),(377,3356740713281821322),(381,4258729339753898029),(382,7931629033045144),(383,8595173534886425),(384,34284609225),(386,4296555239849501),(387,14594441230873),(388,1533938092931824145),(394,3753621669412905005),(397,4402422312405608972),(403,4258023999280273934),(408,8636830850306213),(410,17556949266073),(412,6626901952850457),(414,34290911969),(421,13838566896273),(426,17556945870481),(427,16243075667084),(428,16243074091148),(448,24337795628),(452,2180921192110883425954),(454,8385998045649547),(458,33334805050),(466,14644268689538577),(474,1116557592922965950154896),(475,16248990431281),(476,577144725770896227449369),(477,33327464990),(479,33333756470),(488,6626916070093365),(491,34150115380),(492,16792832002101),(494,65126593),(495,6203463699599377),(496,2273371579291108731045),(498,4263158111562269),(499,3970781748956334225),(500,14872049183365),(504,26746517739018),(512,17549278085174),(514,1681503402617730513433),(516,4417333398921843212),(520,34275885110),(532,4475784624112511688),(534,15767015103157),(541,17072545394752),(545,2079102966554844799117),(550,10106652781723153),(552,2079664646142489),(553,4259152931316128401),(555,1659192255990739473),(557,7826077127374507),(597,58820189),(607,8072368540183188),(610,586208273880610171956577420),(612,469914741051359855680754820),(613,2309813013807095421572),(614,8775229331048584),(615,7473132551356569),(616,2300987368114447796360),(623,2263984174132784092328),(625,4493727689787934865),(631,16042560676517),(632,8777843493670038),(634,7436846111991948),(635,8315216177731629),(636,2189837756013632381605),(639,7931354797086737),(640,2995972832765969),(643,30102584848),(647,33481149093),(648,11970669398209044),(650,34150096912),(656,4474338759325807144),(664,22279759104525),(667,27702433451),(670,3681000013396458001),(673,9575450416527889),(681,8316453128312877),(697,17141390455444),(699,2290613196788608017),(701,28642194053),(709,62496963),(711,4473985939682913308),(716,28476211228),(717,6627123442307724),(718,3805351367162385),(722,3876957330356753),(737,23376048437785),(744,31853726349),(746,17134951418505),(749,4402985264509692548),(751,1163827537165161588667027),(752,32002907853),(758,8315629300946989),(760,293080321850639226738347076),(762,5179121528474974745),(763,88108),(766,4259573764684042285),(767,4581578658210390537),(768,2712980390425617),(769,2201912436043049503),(770,3139339580075857195093),(771,33479302861),(772,17139791923348),(773,3418942152129046),(774,785375704139084082193),(775,62228140),(776,2996110820141597),(778,8773714947696281),(783,17143954774724),(789,2079102966554844799113),(798,27017947271),(799,3418938796685841),(815,4295322052551295054),(818,1018473647945519507741355025),(819,30240748174),(822,2356490260993934971554),(823,30254924433),(827,8738527338576411),(829,33330101800),(840,34129084944),(848,7928874739770500),(855,7444245411029359130),(864,2995972832769049),(866,17069317870120),(867,8390129534183444),(868,2301041378054323409558),(869,3608801554493612553),(870,6676534802969),(871,4474267034227220),(872,4263155689339417),(874,2290824721524353565),(891,5439181568529),(893,25953662508),(894,310051837503216046058445548164),(895,7328126363509257),(896,4262747667444241),(898,16860476164749),(900,30254903953),(909,15491464528529),(914,23124058253),(915,8735305514521),(923,8774744931649689),(924,2272956331818542517910),(931,3970782160059717797),(940,11688644665709068),(943,1533938092928676369),(948,4263157299426316),(949,3356741605426269316),(959,2300518219629238239385),(962,2180919782605562664104),(965,28682484988441),(967,4367838968524921506),(973,62215845),(979,28507683357),(998,16248990441660),(1000,2153088277497137930377),(1010,4402140015747983405),(1016,2994524086612492),(1017,23380213668425),(1018,16106306754189),(1019,37730663961),(1029,1003045390994649762524188),(1040,9999038878594073),(1042,5119085143619285521),(1048,33484296391),(1050,603204191008669731530019460),(1051,8175236217655974),(1060,1903696626559044842516),(1064,300138674135202012910626620570),(1069,4185966812435077645),(1071,46473772),(1073,17488091881488),(1080,34291184305),(1083,13285581990033),(1088,4258024412402440724),(1089,1206504512735866195887257),(1090,2093335253306581512),(1092,8598481082067029),(1095,8811378325157022),(1096,15490524482189),(1097,15490524457101),(1099,2309849960703451027098),(1101,813100675713422602774),(1102,4475784279572451508),(1104,8951012521705500),(1106,3970782161138707109),(1108,2995972832768529),(1109,1019069876640339132393203729),(1112,1533938094405071377),(1114,4494184329055056405),(1116,1040916718848719933753484),(1117,2995182450250107400),(1118,4259573763872444461),(1121,2820185056354824),(1123,5912985528313328145),(1134,22969371630094),(1139,2181821884291886100),(1141,4261092762333704),(1142,19732832203793),(1145,2180488036345503111844),(1146,55673428),(1148,1658417374768146446),(1149,12941584830505),(1151,8282440212765324),(1152,4602448914733434018),(1154,13287197848209),(1159,1848138244285863574036),(1160,3681000022397434385),(1161,1116363450764034433948292),(1162,9998691795745297),(1163,2784586084132881),(1164,2301022905847061254325),(1169,30253355680),(1171,4475982331013661),(1174,14539537382140445),(1176,1173028358210029106196),(1177,1040916718848719931381805),(1179,4277449768890357914),(1181,5848679856665),(1183,1533938094008709640),(1186,7659361836674353164),(1188,5046603687848586257),(1189,3681845274126354444),(1196,3242263575798286),(1206,571578133124500900079280260),(1210,19526681647645),(1211,58818723),(1213,3717731396597069839),(1216,65126592),(1222,17556949020876),(1224,33344790544),(1225,8777913559263412),(1226,8737992228369),(1228,65120340),(1232,4294053211568921645),(1236,4902630614201807377),(1237,7190825384819213),(1238,14044571664429),(1239,4902700982944932366),(1240,8989296944317602),(1242,8989158172639965),(1244,4205462953221511845),(1247,1003045170733257942907409),(1251,8774743989760662),(1253,17556010027170),(1257,8740313238891032),(1259,30252827281),(1260,46486060),(1261,14039202945560),(1262,25809714712),(1271,8774677151436441),(1272,25416001581),(1273,8736598083779097),(1275,16248049867404),(1276,1533938090377750545),(1277,5298789825041),(1278,19527747515417),(1282,2143431396337335214221),(1285,7931146248725037),(1287,2290930479854796317),(1289,7048714606680713),(1298,13770107658761),(1299,4277238524682803354),(1301,2300139211907817284105),(1304,8316449885280780),(1306,2347050185927826951304),(1307,27430795805),(1308,17488499274923),(1309,8776878598490248),(1310,15490522110117),(1315,2300590312476094567558),(1317,7755226538142373),(1318,14038112418317),(1320,27409013276),(1336,27425561116),(1341,32005781609),(1351,33484280503),(1363,4439367833563511960),(1376,13217940185133),(1379,8670640303837831),(1381,923708835994545429002),(1382,31856085641),(1385,16455282543241),(1387,17141404632728),(1395,4259573755795495461),(1399,2261314412278063597580),(1400,8739484286067209),(1402,8599512955299925),(1403,7048424665129481),(1408,33484820705),(1423,1178142210354561658458756),(1436,1003045390995336957296668),(1441,8318657665518213),(1449,16386971760744),(1451,31724757155),(1460,14525081391129),(1467,7613109953178769),(1478,33482985176),(1480,17141404625556),(1481,66711617),(1483,8636831935850656),(1485,16455679697060),(1486,33484826325),(1512,58818588),(1517,66646556),(1518,66711580),(1522,66711776),(1524,34150101016),(1527,16455280185509),(1539,30253331089),(1540,960818743487814443528),(1543,17139791915673),(1546,17139789556377),(1548,10915272179083801),(1551,7614214443188368),(1556,30251778705),(1667,31319214733),(1668,1154410581414764872030370),(1670,2001149307240846345),(1680,17072685155993),(1684,4185192337487710217),(1692,9575652813709838),(1694,59082385),(1697,31734471363),(1726,16792828323893),(1773,7472856568203840),(1780,1533303605060973073),(1792,1097437181592323515031684),(1898,7049264363806857),(1900,10033596720490504),(1904,2291601092023177007764),(1905,4440175010922441877),(1919,6669957606420),(1926,20493046666767),(1937,33480354509),(1942,8601029356923560),(1949,7982875949593),(1955,9998206727889413),(1956,30252827289),(1958,1533938094002944537),(1975,8600948530538508),(2000,9856644067895313),(2003,32945055924),(2005,2578877039325487628),(2026,15491464534688),(2028,2299507332198894180937),(2029,295488784223306193956254732),(2033,15691842144905),(2042,25953659436),(2043,2711330852710417),(2044,63553731),(2045,114883),(2048,8316453934678061),(2049,31320001161),(2050,16243075664012),(2052,17139789556372),(2055,1660424740075221524),(2057,34290909813),(2061,7931148401453197),(2067,30118296093),(2070,23380213643801),(2082,5848277203481),(2083,16386971754544),(2085,14592593963652),(2088,16455824425693),(2095,3807240723739467801),(2096,8672224468618390),(2144,14521590422153)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40e83a61f5882643593dd1a3d8d664e932a5d546770b7800e34e82a27a4a3ee54b82a232a9aea7a485aa0b7865e102800e16f8d3a0a88caa35c8b2a7a4a242086835260588c664d8676641868b26c993e69298a519dc2a232a9aea0eb8d3a8908d52922817e40e83a66e5889e3878cd69b08e7283090a1118c00e5d642df16f82a232a9aea0eb8d3a35c8b2a7a4a3ee890865e0b786765b694ba4f296c65b392f640c84625af84121079096426832a249a4aea6e96a239f93062cc839659e8c6e0419811118c91242784625a846770a88d3a8fb94c60a88caa6ba96f634e82a232a8d722ca82de19787267a49aea0eb85be19d85ee40c918689088d292b84e63fd93d65ba96c204184125a08cda107467724682dd118c3961078cd295a42df1978d3a0a88caa35c8b2a6ba9e928fba2420b796c65b392f65b8914226c8b024b191be118465f34e82a28fe9e92164465b3538396409953a96945bf16f800e34e82a27a4a3ee54b865e19685be0038d3a0a88caa6ba9e9289099220038caa35c8b2a086990618e8821197c5be00382a234ea3fa7a497590d4c21a10281be0d49a71196c5be0a89e920038643430993d18ec9b23218d4e0e59026332937516fd0de0a89e925b742a316f82a29ba849e183d58a17fc00e58a45bf0a8821e329a6ea12785be17bd706175c00e64d45bf0a8a6ea127848a0878ca62e5a4ee4cc859216f9e76170d0de5b745bf4cc90de416828a5b745ab5bd800e64845935d6800e59b458f61c8e0261f4427109965912ac21a941914e4d742a334e82a23298d7a25184a915ec89a63744ab34e82a23298d7a128892e12a457300394c515bc00e5ba456b351856d12ac56a12a88d234e82a23298d7a1288d722ca9aea89084f6243800e648993e64198a661a8d463d289b2322856f0e3902a6ce917e4ad8cc64b844ab12a856b562800e159d3ba58b44ab34e82a23298d7a12884f60038d3a3298d722ca9aea890952e648993e6418f4a26c8c8a04084aa64aa9de400a0ba0c9913214998a6455902239f838e4af8cc695544ab003952e641810214284aa62998160e388c605a8435142c00e40e890e41d98da3f399f113dd6de0b7d0d25c242a334e84f60a88b7a2518d7d0a8c2a259682de0a894ad0b7c4f614a82a214284f647a856615a837623e901257d9c0e0b783467e5456b13d8566241850a47a8d2e0a8a24222f88ca58d964a56796122fb8b4248aa50646445670a8842743096610a8c50a13d82a2241842615994ca14a860d159c4f614a850a13d91ea0ce84260a88906890995a660922e5dd442713d842614ac9468a3442713d850a0a8842647a89068908bba323955a55094ce35189b21029e7649d838a4fe90524a7442714a91ea89084260dd901217f987d109cd2e22f88ca6538b6e109452b47a833a241a242159852a232837640488fa7da8fda15a452b14a8bed159d1ea241a242159837640488fa17f856b5ca9e1249d45670ce8936232848614ac1be10e919a467926a4568b4e4639a72086975d0a8c52a0a89981158c40a0e284350a8c52a14284f689082a255aa28e123995a5dd999e102838a2bb42a314a956a14284f647a852a89082a215888ea63d999e623923623d98c5158c33a15842a347a833a2328bee06f843a467915a65687160a8456315892de46993fa10e840a33b81be230971d158c33a816a96e48b995914ac50a14a855b4309985109cbee65398ea1c58102109452b14aa6f5151d9d6533452b13d8546380852a47aa28e1238557430977914acb42040833a14a919a4fe843a10381be23f8df63809745151e242430996114ac33a323926a8ef92d291d83c6417a059142d58a1429705146ce8a767450b13d850a5ee94c65bd8906380966d142e2425ba44f713284f63da8bc113dc4f6890850a128a28e4cc962a146952e0ce9922641922e5d6451b5b1957a52e96da5b38e02599450b13d962a13d993613284f6890952e64899062db918e4a691169b9880113dc00e13bd0de5c144cb5c9993e5c990c264d44ab58a952e64198a604084a9031cc9289a80c605844c363a98ee3d29091033d08a22340c703180ce8a144ab0e381be12a44bb07098d112acc760ce9db210e447731d833a0f2443731d93fa0ce9db1109c1be11d43eb34da9b90f0d51200394b50dfd74a00396690c7d51a00394bd0b7de120b7430f0dd85fd0bfd3e659642f726784267be42ef64f992a641992236799150b7d5f620d96090b6d5e658142cb0ee930a21198a10abcdb29c842a72e5952d0a2d62a49d97590a1da8217b85da2848e6287f42830cea7668fa424f4098819089d96692c994d02fc48202f41d309f828a758417b0a19e4d05ac40e63640df4c28a41036c87206f8fe102fccaa96c40bb02e80fe041963102ed53e04294a902cd4e656e40932ff97cd019c8ee5f2405f318a321006c05e1be8066006805e1bf82fd006c01a019c6ca017401b00680920178e622a88e1a13280661bf854a4808531) (ReplayFast.packedGroup 6 0x1a788c223282ee37ba47261f42ef5da8f4a5d082ee5ca469f0808f2e4208bed1a1c0be61494c603a80be1a2a282346a50a2ca92460d4850a1a1448b538848a2fb468759b96f60e28a4a0868f4a1a18afd1a3c22a828468b25180bd1a1c4124ac8df65b043530b7850a02f803a0d48efa8938d1a34d820e47a833a5d8867710291f10d4c0be0b7985214280ea329803a55499665d889fe08683529498bee22688c2638465f0719ef9190d6f262c987a48d98e1181d2d6334928915ec33a9bf82021a786867d88fa67d2450b23f80bd122de9607194c50fac2be48a42ff3c4a5790bbd08a1dc40bf13d800e02f993d0afd1920e5a9c508dcb9aa70414b400860615e40bf00e84f651b800e03a80be234814a645986a0af82ee156a3eea70980e34d8b9a08d42ef00393ba0cd848a64aa4ee2e68b8a0038592641992210292610afc00e645859224282bd0a0d37e557414b02f891623440bf00e84f600380ea05282820fa80be0bb8496603a6ee64582375d6992a0038bba3529906629992231b902a0e582350bbc4f6052828202f803a0f084620afc40a003952e30098a502fc0ea00ea94a33380be0bf82be0978ba50a0d3ba03a84f60a0800e0bb850a64a857b4008579142c00e93f8d3664a42ef13d82ee122d9d616442ef13d803a0a08b06950848a8a393ba003992a003833a0bb43c300399150a0d3ba00e84f600380ea0f08282142992a15ecca600e8d3648c450b00e80ea13d83c20a0833a14285790f0c00e3f390020f099290a0c4f600380ea0a0992a181e4ee6a085bf28485250a0c14a13d80ea15e85be00382821498eaa175d7be21198a516fc1c2112428300382820e398a515ec4f612ec00e00e99150f0e05a4b791a60ce800e4bf843a103935660588c612e83c1142c00e487414b03a8ca6354903a41f90761f587ee142855a0e9a4a620985c61b28a260528d723389069142d3ba03a84f6142903a32990763f3a0ba003992a0039e765d6450b03a8ca613d93ba82e800e14299290d0c34255c882a55d455b8fb8ce2125a6ee3298d52922817e0e99b76a6d434b5bd96ea9e28f4a0d2444705f83a611187eea6b42ffa5280be0bf8ae514ae6168a98525112cd2254b444740e907e41d8e7e3f391090d0c83e215968d0c3d08a5b042ff1fb8a2614940eb112830e5ee82fe33791ea61480ea0d08446596980e667995a6238daa66044470d0844a00e97ba0c382fe3378f4e47a985203a88be2328bba667965a65698f62fb980e25c840e42281ca11799810d0c44a0c397ba0bf8cde47a849e61480ea0ce84460ee8376667995a0d08b8a2d59f59111c44a5ee830e0bf8cde47a985203a88be2328bee656844610398f5112c03a03a99710bfc0ea0bf95690c3d7ba003993603ad7ba00e80ea112985233791ea3d390c20c3a9c26038b2a1568c7265d9962292897226c8e8298a928e6258f127fa430f430803a5ee80ea1128cde47a985265d9962598852a404830e625452b22f88ca63e8bee1038445117cb2e35792a2896444b0bfa6f5111c9720ce8b86898844d0a1dcda0a143435968342663434b26c9ab90d0d88e0cf998236799590bfc4ca14a8342132803a5c18f4e47a82fe126999e65ca8fe070834a6238346111977623a88f663d98c6103844a92144470708dee102a63e6608b82656434b00e9972070849a09988ca0808bee250a7350bfc4ca0d0970647a803a3d382fe47a8f4e5969972623833a31d81c210e919a8ef92d26cea05a2f998c625b834a23da96d0d2c33a280995a37b856295199810bfcbba132803a22f88ca596999e65c82fe63d8bee4ba848e422840e45891926568d5e49199810d0c4ca47a97b60d081c20d290c26258ed2102840e5de88ea63e434b132834a5ed8342126803a2328a7a2fb434b0d097b607093320d2a85e0f8d0c2625434b5ed933231c834207084ca099803a22f88ca0808bee430966263e833a1039df23c4905a3cb9ed90d0c03a43099750b7c03a5bc42a33a08c860708d3225c8a029178fe63ac8a8a0d0832e26d89ba3f58fd23c18a4d06ec3e6a4740eb5c9864100ecd3a0a8a3ee7a4803a0b7800e54b403b0a882de0039e9232a9aea64885d615e82de00382a232a9aea34e8d722caa41a7a4a24216f9032197840a0d4981619d841e0caa4ae13987ea1a2840a40c841e0ca879e4269096340a50646483ae32a83ba35480ea00e8dce27582ba0f8872e26840eb19e8e7e4218d020d4821a1028d528eca6c2613845e0e1a40246da94e222888e75592c23d0a53e32e895e2948446110860606e830247e916e43e834a03a8c6e604468b00398d919dc2de003a2420a89e9264145d7246857916fc2a27a485be17582dd15ec2de00385be0a88caa6ba8d3a8fe9e928fba24219d857a533952254c952a0f08f4a42284e254086ca234457b0b7800e0a88caa6ba9e92648a2420a89e9234ea3fa32a8d722ca85be0b78676003868e197821a102800e23486ca117868a15e99091b2c17e)) (q (ReplayFast.packedGroup 6 0x3a48e9e02f903291b93d64f6814b8dd8f56480412359b80eb24b80bd030c5c217b40bf00e80ea02f80c2048868a942a28e47a814a080997606d8b8a6258c2266141b7048803a02f80c21a2814a08099768a391ea0a4840a55b81b6625429314280c25de420305280be03a868a8a391ea048a50a2ca80c214288ca0808b8a0a4977a122897231b99862fb966207282fd0a4c03a0309975080c0c255b81221a280be8a391ea052820225c89da070830d080c0be23288be052803a048868a8a38f4e03a91ea030850a5d995560be98e660b964648a9aca464a67262d414b02f80c2052803a048868a030850a65d977a55b8dee6619246658414b6149961048d70a030c2920d280be03a82ee8a391ea08080c2122840a9428b2a05282be32982f62e2835e2fb88c2048987e59298ea0d18efe4229b5a62e925a4b241233d284b60488346a7d435f25c81ca3c48a8e4a892aa4ad92d28b69b5a0d1987d0bfd5de6c642f752b94fa3bf83465429b5a4b292de49291a6921844e37d9515030c0ea0bba50a03082920af834a05280be8a391ea080840a5508b8a2ca8d32329803a65398722928f4a0d182f62fb88c2130a47249396363bf98a90bdcd3207282fd080c0be03a82ee8a391ea9428292052834a030850a5d782022e2972a30897690bbc2920bd80be127849a052834a34c82be0bb94ad0bdc0be12782030af850a533414b0d282be0a480c203a80be22f88ca05291ea2ee868a9428b2a0d7840a121848a0808b8a25c8bba34c8bee07282f66c68fce3c4a5890bdd64a1179611080c2920d280be03a814a47a835e00e80c20af88be2328bba1a2848612282023cb94ae2fb949a93d82f5122c40a360445f422845d121c40a9428b2a34c8bee07295422e28d4a65398de3c48a4a4229fb50d7c0ea1a2a50a2ca80be05291ea03088ca0d282be0a4850a5d7835e5678bee6c68f1207288110d7c9722e192ca4ad94ce2e2a2da5da434b0af829203a80be00e834a151835e5548cde47a99d633791ea31b8bba127a50a32996423bf88e6121435f0a485460d282be03a80be00e88be05291ea2ee8c6e0d7a50a67596426b28487352955262c98e22e2902a0e5908a4e199650d7c49a12799d652942bf0a480ea02f848a0af81c22d6835e1029b4246692d2121868a8a391ea4548fe67eca63e57d44870a482be0d7840a6d0919e4ab848a2d681c209980c203a80be24d803a232814a47a8972454830e2a3849a4ed84850d7c48a0af8b5a0a481c209980c214280ea02f8ca61a2a28e47a8972454835e567972a6c68efe3f397329628f123dd8bee49388c25d0435f03a80be00e88ca14a8f2e080835e7be42bf122829203a80be329803a1a2a28e47a82fa151855a102964261e8efe0afa459156c292151848a02f80ea1a2a28e47a82fa00e8f4e22f88ca59098e22fb9aca48a82bf0af98b1151c50a00e9761122c29203080ea02f8ca6122a28e47a834a151840a30098aa8f58fce89f96368d487ee3bf4547030850a5d7448b0a480c214280be126894e0d2975e1029b42464a20658d817209980be00e869e23098dd0d2c0c200e99490c3e28e03a80be00e88ca14a92950bec50a00e810215897610a4c0c214280ea02f803a0a4830e12296ea5bca282346a28e47aa50a2ca94c6562966e2e2855a5bd834a5ae94e240a83961d382f9122c48a00e80ea02f80c20a4830e5bca282346a28e47aa50a2ca94c62e296f60d28f4a538a9ee232833e5a6448b03096e90c3c29202f849e53142930b7829202f80ea1a2a28e47aa50a2ca80c2142803a5ba958a59ba78a2679b1a3f38fe64b2924a12288c2232830e5b09aca5a68412222875e5ae448b09982023cb8bee538865d0a4c2de03a80be1a2a282346a28e47a8266030850a00e96ea59b81020e2822623088ca5b0969a393833e49f87aa93c42270808f2e12240c3151924603aa28e942829208980c202f985232994ae5568f4a0d494fa3bf950a49388e6545454708980c202f985212694ad0a4c22602f985253142270a480c214280ea02f803a1a2924608985461028dee300964a62e890a6b24547142868a491829203a803a02f80c2089a28e9429852329959e5da8f4a0d4972a3bf9732493974223089421a742278a38f4e9428b2a49189da5d89642089840aa6f8f4a0c9a6521d24353a6f87ee1499076289a5b50a4c0c2352850a03a80be00e96f20a4a50a8a3a2824918b2a47a8d1a59b96f62ee8a4a0868f4a9b892ba4b092a69128bee230830e5b084124bc429302f849a56240c30a480be1a180c28a391ea0d483ba614803a151837615e454702f80c20d48686614803a2329221030c0c20a4c0be1a183526148d3214294ce0a482ef91c94f90a4c50a03a80be052854647a40c302f86860d4985203a8ca600e81c20bb8efa893a68a2708b8234d820e1a39f8a47a833a10e919a46792d24568b8625ba4c628b80e60308eaa0a49b0e29d9e6d0bbc3522d880be253868634c9852142803a) (ReplayFast.packedGroup 6 0xd7c0ce236435b03388dd0d4c0ce234434b0339be10c3e8aa37e4307264836d0bfc0ce4b642fb76483f50bdc0ce77042ef0339a110b7c722184423b0338c0900ec03a08e42bf2f48bbd0a8d03691a4293033a32d0a2c0ce6ab428727c9e390a0c00e0a4424709783ae09141e3033850620180961a8416b43398cd050d93e0039709033c0be0a880ce63c88be0a040cf02f816a14c80be05a97ca02f82a20a196560a298c22328bee5c088fe5dc852e6628d2e0fa956212480be0a88286595a98614b998a2ee8cb60a298c205a999a2328bee5c088fe5dc839640a840e522948204f87420b781426558c6e03381e25bb82be97541e302f82a2655816a4d18e8a07840cf2208d4a02f85f28a886f2033925245989ae26c8cbd078ccb60788c620e884d60bb907d078c0be0a89956a618cb652294828d983fe0c987ee1f980e6904a46e1499b2a40d8eb665ba9160788bd90a2c0be0a88286595816a0a297c90a1c0be05a97ca02f82a25c088ca2fb816a666908a52294820bd98c223f9772675a5a6138828647a91ae3ce8f4a44c919665f8c5a4ba8a6a65ba3aaa2283590bdc0be0a8970240e88f65dc99d644c91e90bbc5e25e087090b8c7660c142df124a44690582bf1fba4310a8c16a02f853205a80be5f288fe0a8816a14b828a47a8c6a433970a5de98ce0e59dfe30583262dc8b6655ba44665842a305a80be5f288ca2fb88be05a82be433970a59898fa5de8d260a182a246491968819312969a4d66338b668f58cae65842bf2328bee22f816a433970a59898fa34982860a891964c4a4d62dc8b662d78b4655b996265da3e2a0f42a310392ea110916a65d428b0e9817e1fb89468d942873f3900267c91e908fcffe99d416b05a800e24d80be5e8416b24080be64c80be4bb9446a5f903205aa7c208f8e56a5f9032441816908fe97e40c816a32d892e356a46e14ba5d20ef8ffe4d8a3b291a83866418b665b7859264a840a46a4227a1c992505ac90202f828605a822664b962208f97525b580be675a0ba649428705a823ea5f962a5b7859282e99d664a423f24a816b02f993258a82a208f85d662996de0e391ca64a828a0a1891e05a42a308980be21d423f249890208f80be64c423f240823e24698d908fe97e08f962a47280be0af91ca02fa9d2629a8725e8838e0a8840e10d9192466919688192d24c4a5a62e18d1e279974908fe97e58a91ca02f823e0afcfce5e8840e4bfa87108fd1ca02fa462a74a8725e88c360a891964c48d1ea0d990208f98fd0a8c40e41042830a09931089d04e08942878faa38e41042830039701080c366080422724080be4c0420334fa705030ce8a04740bf02f8902030414b00395925db974e536837d030c0be030820103ac00e61a992a0d18281030c28602f80ea03084968fb823633a85ee92ba5d2139867a5e087ee97540c303a8caa0a180c200380be00e8d520a8845210282be40ca4ae47284e619e8ff60f0814a0b7955e089943650c9b423d791920efa5d2480a2063429bf291a42df1398fce102800e54b800e6d0919a4b48fe6641414b19e84e63a4860200383ae0b7939e05242df37b85a90afc40a003991254a9b42464a2062468926635a5a662842a303a80c200380be0a884e61fb8ae65d642a30a180c200380be24b975503ac2a203080ea0a1800e02f82be58aa02679d42bf00399d658942a30a180c200380be17b91ca64a4287030904e0a893328a3a4ee2ca8d3600e949603a800e0af849693f8b8a0ba82e20a1962a64185aa5ef8c8e0e2887244d42bf030904e0a893328a38d36324a4ee03a845202f803a1288366516897e73ea4a60af840a003952e6299b42464a206246a5a663642a30b780c200382be0a8980e08da9c22ca8c722f585aa06d99063dd81210a8c2be03a80c202f840a003943a510952e37b9b422d885aa466919e49a92d24ab82a218099050b7c0c203a800e675962903ac0c200380ea5d642bf12e80c10a0c00e16aa9ee64142275db800e0a040c302f890202f80c2080c91a23441b764a9bb6641992234aa7dd048c97231b89b22f840c306da28e0b780be048a6ee030a28292ba50a33a8e7e2e2a5d23ce96fe5ba96f631b89b2978a48291740c30b781b68a380c247a8d2a00e88ca5388f2e048a6ee02f97065baa78a31c8b563a0820295996f5080cb5638d8b8a33a82be87e903e87f412300e812223281b608982dd048d6de08081b604880be00e84ee329a28292ba50a33aa5d20bb83523da8ba50bbe28233aa5d29428ca68a38f6a60f8eaa5b096fe531958aa6696810afce822d5a1f675e42932c7883a210967d06dc12202f803a06d849e125829292b91ca08088d60af8ca64c687365b7958a5b096ba05c883e881925e24f8fa61c796823aa9e2e9e2a1b90afc92602f429306d849e03041b725181b604884520b780be1288caa0309032472a46e3f3820253196ea5b096fe1118fe6104a6665ae420324680bd06dc946048845202f84a2030a4ae))) (q (q (ReplayFast.packedGroup 6 0xe9a60676485c677142ff08484f20fd83ea175a5520bfa0950e0c6a23c7a7010bfc21213c874612e8bf671782fd084c8f2084872a5a094ea5ea8382126848e56f9712102890223997fa5eb8cf688b868e22691ae5e597e2465877e30391ea41297d90e0d7ee1f39345084c8f2239872a084848e12687aa240852e1cc84e218580fe0e097325de97421c8838e21192361039df65ca816e1dfa2421a1438303f80be0e2a34646ca3be11d91ea1df863a0e0985e211872285546175339516542868a1858781138c4461d9865e0e2840a8d186761b691b242298c68ef889a21184e246899823cea68a656452f123849a10994ae584960a5679662969889a42284e246d964a3ce915a303a68a5908a8658d42131ca82120a7c8fe12942171d284a5084c8f22408a2a5f2872a11f87aa23980ae63c999a630977251f9486103908a1c88d4a88b84e222691ae46c91b63ce8f3e3e2997e465a40245688aa622852e47a8bba34b9e8e0b892e6291821204199562dd996e6fa81c27d542130a7a77a085821229547cf23b80ad1eac8f21ca875e123849a240873256294c65c2966e5ae80fe21187222399df65b0816e05c889a6f496f690191e91e2cc0e4c6478347a877f40091321499036796477740d8caea1347679bd95691cfc942006472b1cc87261ca86fa230873d1cac72a23c87651dcc7565c047671d786fa03388c202b98c262298f220b890223f999a1a797711d7d702240875743397091d3c8fa5ee474b24197c91cfd7ee02b96811cdc9025ee472b02f86f91c9c0be25446fb1cc89511bad77202d966d1b6c38a6cca23a11646d361c996248d98a91b2e3f645f469f422902a301468f48d88a25c543830cd8fee0e0468b55b950a52b923653e463b5459612618989a0cd838245fa20688b86391a1d1ea306976119dd99e63396620e39b3245fa20696988fe5de465f584989a63d80fe475863b23f9741141c50600880be3248d361f4822d182d8f266698c26229236595457b33d97f5158e45688ea525155c31235045432ab91e5142c21a18e44df57b94e9111c5565dd422f2639171080e97a513416b5e297923a2986d02bd0da02b90ce240999d02bc90202b415361e88a259040af3ca80b602b88f2197815214b8c2a103a84605aa5a6182820246b908a55b91966d09975054c65e23c8152a11816a228a841054c65e23c80b6358900244c857a11090222fb84ba13ca7a2358816aa109346969884646ca35648e8326142881502bc0ae08b872902bc22e150815202b80b634f86027918446356832a974911e3ce8b4a50898ea2dc8f5e3668ff26519611111c22e3ca43330e2929108bc902150815202b80b6349a84623c816a9698396182a20677f908a4c383264cda861054c0ce358801904fe0ba1a140af02b8d622408a2902bcd6204f822e02d8602054833202b872a5f2877623e877e48f83961379959054c22e04f849202d8af6240a84623c81523ca820318085621248d6205a875e0e5a03a77f882e0c990ee4d1413f02d822e3278d6260782020d9813e4c8422f111822e2408d26a11a472a10444708b80b635884464c891ca28a444702d8d6215e8bee19d86864368d3e5968d9a2d18b66660844665646870018bc63269e464008bf6149844290ca6c24dc84b919de0ba0bec8fa5f2422f180974208b82fa23e856108bc0b6180822e472856102bcbf687180ad111cc9626187cd0e4c9862fd84462e48ff226242e30e482e10cbc32e44340b724088f215080b647a8c6a31f8169150c6022408561096c25a15045d7023808a0fd40b723980b5158d0ce5de42fb180972a202959d08bc6021dd413f033813e124920a43b85160be40b72408f2a47a86863498d6243390da19780b643198920d1a396464919688193129698d1e1758b66657869605c965d02dc65e4338c6a34980b6a118346106a3963f39192465817e90ca2064c4a5a6347950e2d9849290598ad02dc65e4338c6a349822ea11841a8e58fce3f79192466919688192d24c4a5a62f98d1e2d9868a807856219d885e01a80b69d298591a2d60e5479639197d0ce1974687358857a2fb8d62433865e5f28d621a1920a28a468747a8c6a358868632b97d20cea346366838a79d91ae46c8b2a3f3a26e8ef90762e183ca316896e03989991a1d0cea108d9a2d99961197c6025de45432748541184e3ca21f460323f800e24b90c90d2c3660d245f30d9900260a981e8ba83f5179c4d213183e9178d2261ad45d743390da63245c32dca4d515ec48a006455b0d48019151c00e64a450f00399050b8c32e0b8450b1d6843506ecc9e06e41232cb8121065c19617944ef026850d135cc6e91744c32f593a512ec0ce75044170339b6d0b8c4160b843430038341093c84e09342cb21982c90b6c86e0b641930ac8191122c0ce4f8448702f9415117c0ce753444f0338b35111ccae271404f033804d07cc0ce07c444340b973910dc0ce1ff43f703388050fac0ce1fe436f03387f5) (ReplayFast.packedGroup 6 0x1bd86de3c886ad080c3ae258896aa7641ef32d83ae00b804a07d81fa001820207b820b37784827fc420300b804a32d81fa0eb8d767fd41ef6ba84ad078cabe8c0418f93b9722400a9e1054cd3a7ea414f3e38fa6880414785f9f822f7a18904ce1c22b09aa103ee4ea3a340f31b186c2152409302494ed001c006099862604c80be03388c224081e2051999a5dc9702520948a622947e52198f2102814e5f4908a91c83de5f283368d1838a34ca04e47a91ae46c8e4e0639196900a3be1d8995610e888e32281820f280fa03c414f240813202f97ca05380061a583a612481322308151078c8f6053418f07b8d3e0e441538d4a43640e83a64f79dc605f414f23f890204c88c203380be001814666697725c08542520948a62298c263c924e1a784923d2882e5f2997e4d18242096814e90d839a0fc4147240813223080be182413f102a5968d1413300186fa127801902bcc9e2c4a73e70c8df1019e73e9c786b5013ce8a656400723c800602b88e6084815213c8746013813e080404f23980ae084874600187261238152019823e329861613c80ce013820a078a7969e68ff60bfa552022a2420dc85e201483823c840af019821205487460a79a5d019c006413824e084815213c879e1d1855e24d83ba39b8cb617c91ea02d8bba34b84ba6309956558947e521806631b98f21039a5e08f861611f86ea353839688991ae46c9196900a26e48e82e27a3823a1d680ae666908a40a941e4b9889220589ba063861102bd48a5209032651a3b210792028dd8f5265f406700188ee08481520c888ea09384f21d18e6e17c91ea34b8bba02d83ba413879e157893663099561ba9482558948a51f94866668c6e102839688b902a50791ae46c89ba465a26e48e9e8e08e875a205881e0cb887e14892420519bc243a81329d4400723c806608481521d180061239a5d001c21205488e602b824e033874600191ea0a289020788fce1d9844689f8425001c8e602b8066084815213c80061d18c9234d836a080850625f844d02bc2121d1815208b80670be8212054874601982166974067093821205484f20018746697847e01980ae63c99966309772409839696991ae46ca26e48e82f62f18c9e0d9845e0db8416401875a0e6881e96e8522818906d0bdd02613c874647a8d2e31c823a1d6881e148906e6f083e60bd424f05482124f588e609383320ea832623c82090eac2121d1824e0cc8726126958a123966e23996c2054817246ca3be46ba26e0e294c613c9f425baa2423aa96f2080852647a8fce28843330cc88fa1dc43335c0824e23994c605482121d196ba0cc9a5e12989061d543335b084f21d18e6e17c96ea47a8b6a697847e9df966d093c74e0ea970623996c2084815213c87465ae9026093958a323884e0e39a5e123966e104817292391b20c9923a8fc836d093c52e0ea422f1269a5d054c2121d183ea23984e20938726126848e08b94fa24088f26189896422972a57da34646f9392329985e40a90b23ce985e62591b645695f62268f8e61f9aea9a281524d486d108bc8f20fa82121d1824e1c9848e1268ca623980be08b8332567973219c97410ccc2121d183ea1c9849a13888e6102a7a219d845a46b91b28ef83ce0cd83327fb8902197864289086d263743cf90082121d183ea1c9849a13888e658296129218902598424f23c84fa13888e60fa82121d183ce57d985e62394fa618824e23f9729093c40e323884e969927646ca48e47aa3be48e83269b983d2093945a61c80e6148a5fe93b43cf0f380be254848e56797325dd97420cd838e47343cf9e8867698e91b28ef86860cd83327fb83ce18e4687582965a48f961119dd4ae54288a254544e323983ea0848746531969a5b084e256287361c9848e59b838a05c91b28ef923a19d88f25ae467720c9832468902267196e9138c0be138465f98e91b28ef956e59883360cc9fee658a24265d45630cd8c8e218856118ed972890995912ec0be12e44fb14b83eb08484fa18e83ea19d9702622956263c9656197a64e655868623d97711a1c17288e8331197c65e5f24677197863a19d43eb18e84fa084865e00697ca40e817e32d83e919dc0ae1d5465f23e84f918ec8e213e460b02b8771150c60a5c044fb24088e61d780ae62298c263c999a92192564d9a22e23f97710f7d70282296550e0cee60e0436b0da82121d19a5e123a4ee3248bc613c80be3548202890885a1509a8213c8746700a0620f79cd9113cbc613c836e1058e760c6a06270042ff3fd8ca613c80be354874667385da41986e2553844e1a98f1e884420b329861608f874602f84f20db84161e18042009805237a861a11386a63c781f9078e79608484f21d182fe2ed820a078428b13c84160a282f6010802679084f908bc78ea28a361080cd3632480be080802208b46173a5a859175d32641f420334d80be354876a0809171171c9662588a2d04ec13a713452f02f8212138c74612ec49a25443eb9228946)) (q (ReplayFast.packedGroup 6 0xc1c0520c143931748fa10bbc5e60bb434f03383910c4c00e24d85ee21a96810b2cd3602f945a80d9d028baa1c2019428f0029c5218c9cf5037ca420a080de0b29625089c50e5ba40e30388055036d72a5e595f653e80da62341d702f9afa1ec83760c4a729074db7273d8646714417b05e834e0748226762417b075817909fc00641197bd074c1d237f834d074cdfe074427b39583a909ccd5a89ea5d109ac3e612c422709f827275b41d709e826905ede560a3817901dc076001a3362f7928644f81d600382251a2cab68c741c7071868a03398691a2c00e033969909acdfe795826a7b04687389854214786ad1a0ce3223343430d0957a5a488325a8440338c840119fce0688846272b68ad638c8a5e233457f15fa1010f7c3de2fb40bb18980b9100c62610041f718981f519dc6269da466f1898ed5199c8a62fb40670198bed03ec62603e4133189813100bc02e2fb40070018bed197c6265094657189a3690f5c6260f542771898275194c62619b464b18988b9065c626065447b1898479190c626a1444ef18984ed18ec62695740d718980d5117c45e2fb403b00e8bed0dbc36e2fb4637189926d188cf0a2fb461b26f8bed14fc53e2fb461347f8bed07cc1f22fb460b189947917cc62638245e318995d5177c62639245c7189a3a1170c62673c458b189a59d157c62668c454b189a4e90bbc6260bb4543189a95514bc6269dc4523189a961147c626997451b189a34d145c626a2645131899c4507ac1ea2fb450718986e513ec6262bc44f3189a60d138c6266b744d31898cc112ec6268ac449f189a2a1124cf1a2fb448b1a68bed11fc6822fb445b189851d113c6922fb443b1998bed10ac67e2fb441f1948bed104c61a2fb41e70798bed0fcc62614443ef18985150fac626188435b1898359077c1de2fb436393ba28e6a0a3161288362a7343df1ab86b21cb9c310f4c36641d425f097a24d0f3cd4a40a838e8ed9f410f2d26645c8bed02eceba890865502cc0ba02c407b7999e5e759807a79a43c73f29b8618d862e7de8bde84d43af6e186361929f9a8728bde87b43ab3bc828900bc02ea43417700b81750e4c02e177438300b92010dbc02e3c7436b00b948d0d9c02e8ee430700b83050d7c02e4d8424b00b82490d4c02ea68433300b89950cbc02e9d541eb00b81e90c8c02e4c142ff00b84290bec02e3a942f700ba3750b8c02e4de429f00ba3b10a2c02e37a405700b8055096cf82788424f1d08241013cd8a3a1804d090c49e1c9423f83a95ce85b423b00f895108bc0063fa421700f835224680be00f8531084ccb641e420b7169c7e6b3420343da46e0dd41f700ba36a3c98dda3b6920107bc0062a98bed071c0062fb848a23b80ce02f87ad057c0063cb4053014812750f800e4f540f307e86b1017c4ce1318a961624053014803f001803d014c01a5018de21318dbe1348052252972e1ec40530018bee37684ce131802a0118dbe9b59aa20178f31012c02ea20403f239835d00bc05252480f201483ae258802e375804a3728dba00f9ff6324a4ee34d9aea2e28b822149a423c894664ea945207e81625128e8255240f3080944600181267fd8dd636e80f1049c15e4ea812651180062fb8dde0148dba4028dd63cc9466a3081c66a49f05057c1265119ff602f8dde0148dba402849e81f412751180062fb9ff602f83ae00b8dd636e815e2e28e3612781262c58d3a94b86f63ccaa0d057d3aa51180062fb80525249ff63758dba3c99a866a49466a3081c64169ed903ccf266a1405f4eb81f5014dff669e805e4ef80f205780524f68326258800e0ce833650da0124ff415f4e6800e4e8405303c805e0eb896200b80523728dba00f820a05781ee4f393c221980fe0f1a3be4c5821256ba4c60dc93d23ad8519084d48a25585c107bc03e00b805e082815e03c8dd63778de63728dba00393ea03f81ed082c0f201783ae355802e2f2896600f820a039816232b8eaa1718b2a2e0948a2558c8235993168ef83ca0e1838e319903a4f1800e504420b03c8dd63778de63728dba4f6800e51581ef65080f201783ae258802e01495ae931837250a9d962db942e2de9d9903cc00600b804a07d8bee36e820a08481ee1ce80f1084c006307420b00f8052001804a00b88e630c40f314580f225389ed07bc0062fb802e36e86ae2f680ce147405f07b805e08282120018cb60eb8dd63728dba02f8d761c98f3249180f22ea89de96da7c1084c20a0018bee01781ee0eb8d5667f802e3778052012803e4f6948a4ea941a02d860206f83ee6d99e861e4940e0e59e821e99dfd082d446080c00e4f6405f082805e1269ff5017c05e12b40f32fb86b203ca1c1017c1ee0808dd636e8f220eb81ee0848b8202f8cb600b80520128dca00f821603c86b2277822e017a71a41f852631887f20fe405f00b8dba1cb85269f0851e1fc805d08bc02e00f85ca059421707b80be1ab83ae25a89661bb86f22c9421308080be3758dba0498b16) (ReplayFast.packedGroup 6 0x1cc02e152843612e803e1c380aa2f19e3a2f48c4230b92122ab807600280ee3a68a3e056837101ac02e12e870e02a8bc678e8e3e1318bce2f48c2e0a381166958ab2066805604e806309e806100fc02e00f9c522f18c4230b828673d403f2f1802e78e8e3e3108c2e00f854a01a8136157821228f406b00b84ba3c080aa2f19e3a38f84c62f38bd230b828e0459a2e2ac819a718805604e827a3de9c7500fc0063c0802e2f19e3a33f8c4630b9c5210a841e044803a01a402f00f80ce00b9c5200f80ce01c807e1c09cb20018156060d7be0039681055c5a267881da6c940830339c526919bc66789cfe0608576686402f00f807e08880721f680ce00b89da131842a107847e00280821c49cf60018c4631288267399cb27239a466f18e060608a822039596003989d034c28217b80cb5ef884a629408300f80721fc80ce01f847e10a870200b80ca02080d1032cc4230b8a3a01c807e341841e10a80a21318cfe2f480ca01586ce06b40833118c2e41e9ce67419cb273b9a466f18a8241785825f5407f00f80721f687f23108c2e020813628e959a0208c2e310803e01c87f21f6813628e85ca311907a033802e01f815618f9ce67419cb273b800a2a0905e1ae97d61609bc5055c03e0339cf504dce260bb40d300f807273387da7289be62038c4631288261fc8c4230b8a3a41e80d274d85ca1a697a501fc03e033807e691408301f807200f80ce020869204bc11669140833118c2e00f80721fc808241e8c4228e80ce01f807600287da00b850205585b604d811609a80ed045c116714408300f80ce01f807202884c62f3850638983ee16e82fa01d800a020861e038408301d86ee002407f01c80a200f80ce00b84c63108c2e01f80820a39c3a066812e0ac82ce0388a3a16e84f9020c02e3108c2e6838a3a28b82cea7f407f01c8c4230b869201f85ce5668a3901fc07200b8c4230b807e28e8a2e07682ce70ea98901fc0721a4802e1318c4230b850601685ba28c9dea064870901cc07e00f8c4a020a27630b8c4228c8072033802e71485d20ba9b2501fc03e01c80ce2769ce6714842a107847e691800a01f9cf5020c07200f80ce020959a714408301c808238e803e03381861579c51061c07200f808238e80ce2769ce67149cf610a9fc6691800a01fca6206087e249c407300f80821f780ce27684c60818186002820a86080720628a266b89ce66a59cf673a807e3819e1a29d983647e418b1db8073131a18212f848a2e8850616d9ae27399cee7239a966f1807e256830206281ce01c420b00f870e0434187081803e000808238e802e3108c46061820a69580ee04aa52219485b609ac58a39e420b2f38c4230b820a28b827a3df9a59082ca263e79a4d081c03e1c38206061810d081c03e0208c2e3108a3228e80021c38e3a03384c669182060a3864a016819216e8709081c0ce6789cb216896d2312a276001870224e95a907acfa673d412f1318bd23108c2e28c8a2e141812d061c02e081412f04b81e9043c0ce27a408300f80ce02095ea2f196fd020cbc657a91ea2f1854500fc21600fa0062f38bc63118c2e1f0818600fa0062f18c4630b907a57a933100fcc2e3108a3a3898cd60618c4a89d82162f195ea5b4965100bc4c62f18bd23108c2e1b48b922e3802e09a803e026a6b217c86761478e2628e9c96138815a015837a066800a02091ea12c8359020c08218c820900fc26a00b86d22e38cfe3108ce230b8ae214484d20238a3a1508eaa043803e4c0410f01d810d0e4dcf610c9c5109ac0ce1b482132e3801907cc07600241373118c4a2099a6268f9a2e68d9a1e693880e41787165414077691862e714406b41e930100bc1360618cfe338802e2b88bc62f381367ca806a04a800a1b48b8e29c8bc66859b2e6d29ab2060807504dc06a33f8ce200b8ae211f812a00186d22e38b9231281f204d93028d986d904dcbc62f48c463128c2e0dc87f20ff8392084930101accfe338802e2b884c62f3836e00186d22e38b923108c2e01a826a28e8e924c0406b1b48b920018b8e12b8cfe338802e2b8847e2f3812a0858bc62f4806a7ca81365a689161e59ae274187b67234137003860264c406b00184ae12c84c63418cfe2f481f231e805611c81ad00bca7227684c62f4802e1b9813610e800a113848a73d9ce6381867e4cf927a25e806a67846e700186d22e38b921b6c4b20859b251b4ccfe3108ce230b8ad22b58a3228b8506122435b0d69b251add7065ae884e56246a77ba8f867bc46a316580069d080aa02883c647a462b18a8fae9ea469f1f69d2d1a6dcce1609be5145c51634540e33128c422f480e11a5e002001469338c80a20fb468fa7f8aa5179c5e67c0905a7b545e74159edd174e9fe69196d2527458f879a1aa415a1b5146cee60f9450f57d94fa5ca858e623450b6d6a51e3ac40c734d80c509cd09a09c44ef2d0850912ac4ee001427b1338279064c09a06443e714680050d2c34a01443ab2d084a9)))) (q (q (q (ReplayFast.packedGroup 6 0x9748eda0bd835235c8076356931a1a284061c180be07f8ca64c6a24224080661398fce55794fa0c799f653140ab33a936a974407f0969e2901dcca6139802a0ef971a0464073329903294d81f5019c076019824201c4067329821e4c6807613980be3568d3693b900293fa3ee01f8b8a0ca84860b286ae97480663bc830d01cc92e329821e4c6807602f8072802858601f8cea020c6f2974407f329a2820b58d7101cc6aa329821e1398fce00a90323568e3a01f86f297483be0e08cea93fa3ee41f82a21858e7e0e180820038071020c5aa5bc96fe047822501fc4e638e8926329821e4c6807600a903202f8d5a1ab807e3fd939641fa5d20ef83823a5a8f233a870a8a082c235c407f02686aa13990323298d5aa19a19617c8dc6077807e125823697582be0c1407f24980be01f8b9a0b580820d0a05101fc4e68658ca60879e3a24986aa3f3903202fa50a0b18a36020907e39f807d020c9261aa8ca6087800e02080aa0e5838a57f407f59c83425a6807e869a1a22799e0902ac00e98e85fe2fa992901cc072020a63a2fa8545020c14a5d8407f0df96e64b3957d01dcca601f807635c407f0baa28201dccea438407359495aa5869616030961d017cef23b68585011cd967688f76769402b32980be13184ce011a2424c686b2161802a0b4a6ed011c4ce1318ca602f80460178586018c1e24c6404732980be018812500ac4ce131802a011931a03c40630148dda13384c60118dce36f9032001a46207d82ba0d386b21d48639016d4d65c3821a5f0403f0f096c900bc59264a96de648822658a833a48b400b00290ae112400b42b800a00b8765002c00a52b402f001802e0718a0e00f848e964805900fca0e00b8ca653194fa533803e93ba0ba4008b2a5429a82149a22e25b818e2618e7e46c9aea550926a5568c8a9aa403f5318ca65578bba31d803e6baa242556954226c941e9a6950900fd4c6557833a34b8006a81813d00bd0ae28a8006018802e1e7800a02f94ce123803d018c02e283a59212394cd00bc02e018a592283406300b800a00190ae28a879e02f803f8a3955e0dda9fe531aa064db402f114800a00184a602f8ca600b94c66ba949a057a9fe00f402f114800a12980be001955a00b9542890805b057a9fea81803f518955100bcf4a5318c8a2cf89b215a88f2542400b0029ac2283400b0028006558849a7a4815ea7faa069669551002c0b653140030858bc600b9e3a38f84c62f38c4a000805a9ec8a12002800600f901a40287f23a4a3220db81ea018400b00b8e3e2f384ba01d85ce002827a0e4405b0008bc600b8e3e2f38c4630b907e402403f2f19e3a33f8c423388c2e0a1842a2b740032f1802e78e8c423118c2e00f8002016907a01c808200180aa01f8a3d02ac05a01c802e2858f99020c02e2f19e3a38f8c4230b854a12e87da1de808202a828e1578a3e2e3873e15640ab00b854a16986be04340730168bc600b9e3a3108c4630b82862ab8a3e01c84ba00285b603b86f239e40732f1802e78e800630b805a311907a8909301016c00200f8bc600b8bce2f48c4230b805a1a7879601c8286484810d01dcc422f18c2e00b828612e800a3a680ed01ccbd200f8002016802e02a8c4a044807210e84ba19b86ee33c407300b81126838ce230b803e2f380020168bc69ec869e9298a1278e8cfe0a380061999cf60188faa24884a26cd4063712a0be183405b00b8a122f19e3a3118c2e1de854a2c480068c2a3024c0400300f8bc600b8c423128c2ea1287da016a7b289d8062001870200080ca0a1842a04440032f1802e78e87020018c4a9eca2761318bce0008072484836e68f8e92037407300b80722f19e3a1c08a129ec80aa38f84c604481e601d40cb712a0be56f960a20e962901dc0763a48cfa1c186fe038407700180de7308faa733407310e812a044406300fa84a1f68c4a00b8bc6016a7b289d8a122f48bce1e68e3e31184ba8c28e9a1739cb201c800a03b8061002cbc6002828e484807501ce0be596a31a2398069016c03ea1287da00b8c463128c2e41e805a12ea5ba01c9cb1020cc4230b8b928ca407300b8bc678e86b64cc807217b80b6890999501cc02e2f19e3a8c6806a02d80720cea24259540736c0905e6bc406b629884e58a405b3118c2e41e803ea1280061c085ee0168312032405b2f1802e78e8c2e00fa84a1f68c420169c4a0a1842a033405b2f1870e0009a3e4848ab26d4403f2f1802e78e803e1c3806a01c8aae01680827318fb673040833108c2e00b8bc678e80722ab803e1c3806a045805a28f8c4641e800603480061c0815a0b6405b04a800a2f1802e78e84c62f3836e12492129ec805a0be8e620208b11045cbc600b9e3a01a80721318bce0db8c46312855220940cf733802e0448f9673140732f1802e78e806a0018cfe3118ce230b80720448ade41e807f2e3930101ccbc600b9e3a2ac803e01f9cf501ac03e1c3802e2f19e3a01c811601a9a462ac807f3ea9ce9) (ReplayFast.packedGroup 6 0x339800e64fa24264581c22d88266132846210280c210f85aa4678c26891915a5ef820e0268299034c00e64fa2426458b628fe8efa11880c216a40cb0d184ca329800e280991634e9aea8fe846264f807f16a807e4ca98d9031c1c234c93f26d6897218140a70708ebe3e98509014d3423e08231013cd361328ca6013a39e93ba28e02f805293f821e0ba82d68ba83c9014c4ca3298d36013a3a68e780a693b80526baa9cd014c00e8a384ca01380521188482159952e34d8ca68e7a3a60c9a4ee02bc96e2ca8ca616a80ae16f822502bc00e322810226c89fa41d929a40e9116629838e7d0405334d8ca68e7a3a693ba28e2f180be354800e11484a20d8817e0d2a9ba61a83560f6a2427918ab208084420a885261e483663ad87b217380fa184404f34d800e01398da014a3fa8fb952e050859201f991624293f6629407f10284ca329800e8909aea64185aa2bb839602b4053050800e132900261a85660cd804e636805293b8d368a38ca6354807e16a8efa2e29aea641952e12899162218c560408422070944e7599d7e2fc8f763e5954a7608e560b8407f1329002003856601398da61aa4ee2ca8f4a01f990632289b215a80af24298a501fc00e01398da34d891617e404f00384ca4008d3632980be22080ca54b804e3be9aea641807e1598886315810275c81c2645407f1328ca66ba8d363be88824008ff23fea28e8fe81ba034807e273903a01983fa3ad9d2e435407f2208931013c00e132900261a888203280523fc8ffa93b8d368a38bc632980be354807e8fe80c603a83220a280ae1dda6c22e983a60f68af601340eb3708d3601fa3fa13290022208ff23fea4ee2f18ca635480c641980ea36489e23ad82be27587960ec893103ac88234da3fa034c3a624c40c7132a48a24c407f00384ca22080ca3fc8ffa93ba28e2f18d5212880d203a807e3b6a7b63db8e6a399868a119a28501fc4ca3fc888203a856654b90020148ffa93ba28e2f18ca602f8d5203b83663c8828a890868a64180c611981029b0807d03bcd368a38bc6354846a8c340eb3b790a9034c00e1328566400986a22080ca54b840e3fc80be03490aa3ba80ea890946e22b94f65a98eaa5ef40eb03484ca3fc888242a8eea51c800e400986a1598336032952e93b8d3632980be6418ba604080de76aa26a44991020f740df0b99e25034c00e13285664008882032952e0148ff23fea4ee02f80d203799062e9810229783660a280c67898f763e59e2a3959e21037cff24008d3632980be354a2421368a6e1ac86ae03e93b219840d31328882032a28e1288d362f18d5297240cf8af9125032cff2400a4ee34da28e2f18ca602f8d528fba4fe0878b8a0ba82d60f2a2ea9cf9a06343944e1ab947244b40c30708f4a2ce8fa692540b7890a49a2dea4ee97a40ab816a262a75409b1c7872254b40934d6800e5284073024807255180fe58e40730248bfe04294ad019d03a58040633898a1d013dafa004a8767e48e7600d831aa4e404b177841500fc58216b9dc900ee9fe001402b0139e21005de92a7f40032408001004c7a285840030008066139802a32990e233a8d0234290960ca80128a08d724008ffe560939624b86d61af806271c847e00e8071004d032425909a0124003139802a0008cea97480123fd8ffe4e540130008cea974801213980be005803e14b86f2186408305e8d6a1ef403f329903241f800234e80661398d3633a80be9748f3a2408fce39f8eaa3da89262e9953600f96de5a6901620aa1a500fc00e03a803d005c0120008cea97480be5cd4003000801202f80165cd400300580028a08ca62408066139802a974892e01840778238fb205340739748d0a019802a40c8ca619e907e0d78382397a8e1018d09a40ca89e356832a0bd80c20a84017329903241f84e638e80028a08ca635c8012019802a40c80be35680163a58eaa0e0829e1bc86ae026a21e01883162e940636ba81f9005c0161398e3a00a801202f866214b862237186f20e040171398e3a00a80023298d728a08012240806602f90023fd87f2005828a40f8e563978776342a2de01886ee2c98ba61698ae1018c4e600a8e3a3fd80be329806624080128a08d7200087f2005828a395892e356a6c239886ae02684a20e8839a1c68055005cdc242682720e0846a569827a1ab809a12883320fe400300484e600a80be2f383be92b8e1e005827a335805e0a3870200097dd004c0720048ca601840733298789004c0be01c80b6004807632980aa35ca28240c8902019802a356907e0208ba62a686f222da5d205da6c211b80c30ca84a219a839a0f68415020c02a329903241f832e02040b701d8ca602aa28201c903294d890201984e600a80be356907e02d9096426829e0d78322398a6c21989aa611b80f658f84a292980c25ef952e1c89dfa15fa155030c00e6f685725a0800e030883a5ae40c377d810608940b702a8ca640c907e35ca5d256980aa00a8ca640c907e40f84e6)) (q (ReplayFast.packedGroup 6 0xfc845a008851e15291ea02f873a001851a0eb407b004800601883f2116851e152849a47a890209380be0218d3a1898d6e01e86a21ab9f4e1a0407b147854a29c845a02383f20dd854216c85d610987665ee833a06f8079021c15e1ce86ad018c94a004800602f80860248086057a242018800602f81e22af8ca6986921618a4087018849a1238012093800602f8d520748132802801e009a9fe02da2424069012371902e32988f2a1a4063123824e00180be0188132802808a0078086027a9fe34ea49a9fc80ba94a84ea9a940bb001824e02fa00aa7f8d3a04c80260088586074848e354847a02e8ef634588b210b40bb02fa00a08b8585018c01200180be05780622af80930118595018c15e8908d3a126824e00180be94a8062165862a19780ba3ab8e62176406300180473b988cd004c00600480d601180621268375018c00600480d601180a202f8d42254830a138837632a83fd011c04602f801238e8e2600180d6093809247aa9fe01840930248902011801238e8e32389800615280d636c8dae9269e923db9e3247a80da037c3e262340db130833e3634093240804602f801238e8e32389800615280d636c8dae093848e12691ea036a9fe926a2423db865e02440db001801203591ea126848e240804602f8e3a38c8e261528db236b824e0eb84e2018a49a8908f6e024de329a980de14384c23f695e1018c062623aa06179406316394c24db9705011c062004c01208a801238a815e9a18e1a38b9e92011837647a848e8908d3a36c824e02f8536024873a03a409300180da6fe940a0244047004815e38a9e9207580120578e2a386a59202f858e623401336d8db236b8902093800602f80123888e1e6a091ea03b848e126837603c81b2177a9fe890a49a1978f6e03da6a23a887921f1969a57d833a03f80fa01140ff00294fd03ecd2e0ce813d03dd1ea240824e11184261d997ba89f8fe241681d662340f302f80ee252a00903bc0be09380061a38d3a35e8c2e03b401336c8902001824e03ea9fe36b80f602d8f6e03c849a890865e177a2be02f94f62fe823e1ce86ba23c9dda7e480125e540f700180be39080f6093800602f809ea7f81322868ab217d8fae2fe40f3093800603c8e4203ea9fe2b18ab235f40fb00180be03d40f300180be03c80f745e80be1aca00a1b194f503ce28e0938006a7fa59240440ef00180be35480c280040db05a80da051871652c40eb126901207580be47a848e0938006171858e0369695034ca5e5a140cb3d98bc1031c8b614540c336c83e606981aa22d8d162409d3902bdeea42da16d029c6a618b8f86851409b3048c3e400a2bd024c02214686a1022e1ee83d864685e403f776859a00f407f00085ee022a4ee01f9929022c00217b832a5b780be354808a01f8b8a2de8b8264a952e645990644e8d3632481c23a084da7ba408b61a85aa022992a00085ee5b7a43a4b283462ca8092164809a941952d026cb962e6991612d9905024c91e63687ca200408b00085ee34d808a8fe800217b891a636986a164923e208408b413986a5b7962a0cd8c8e218808a24a8592807809251b8b7a16a40932188c8e0cda01e158946e08682a5022d86a5b7962a0cd80be629a21a19c98da2478592807946e924a05101fc07e41384c901fcc7261a8fda5b7891a10698d9013c53200bc00e1328ca6013992a00b952e087991601f82362e6a5421598462102838a024820e8d191ae46c91968efa9d611d81b20728089024c00e00b952e1328ca6087807e024a5421188236159991694991b64b0993e46e85a9024e4fe3399b5d01fc00e1328ca600b952e0879916013992a6418c6e25c807e6038b8a2c18566118833a2e1840a0e292ca4b7934a881911606c81ca9498476083808b03990be0bc407f003804e64a84ca329802e54b821e6458d2e05089722d585aa8b689b23d292be6ae926a3e584d500bc00e013992a2ee84ca329807e159833a31d8142022990602999166ba802e16a89b20f38922629408b050800e013992a01f856609984ca89099162d8808a16a80c211880923f3a7ae1038916636409316a8a4a0ce8d2e003809202684760e3a6a2629409b0708b62460918a4a9915a2a48fa69de409300380e603f97be3aa906288380ae51d408b491825e128407f05084ca003804e64a80ca0998ca6049809a01f84828fe8ae6a528cce96c8d3a022983e0928256059407f003809a6418b6e04984ca013992a032826632980be01f991614a81c225c80c60b783265ef8616024827e1c0845e0348fce7068585024ea02024a9fe7be40d311784120bd407f00384621328ca66ba807d026c126003804e64a80ca09984ca329a24203499163398b6203a846203085aa309a2462e089c29a297be7e286de026a72503acca61208ae6333a5b2a61808a09140cb003986a032990689099160708b620d18d2e09984ca329993e03a84820e78cce097938e08385aa5ef91ba02692c64578296039a5b103ac0d2) (ReplayFast.packedGroup 6 0x15804649d8da2009853e0074057001800e002804e0058069002c00a8908006003804207080560028ca224b805a24980520e5840a099a6222d8805e3da8b822708b22980820e7e28a461159efe46b91b64a9915a2a48f7e0a6400b001800e249805224b805a102800a010891a00c91da969400b001800e24b8926014805a000803a00a84ee0178f6a3a08b6e3218d3a0328b7a4078c3626b891a00c865a2ee9d1e2149331001c01a00290de00e8002001404f15c8065005cd3693f8015001c006013406b001807d019c00654b406300181b5017c00616a405b0018591015c00651b405300198a5012c00664c40470019929010c006645403f2e28d3a29681528c08c362c6820e0aaa5262b58f1646b403b00185ed00dc00658a403300198d900bcd62006402b15b800664140170018c9234da28e128806e4528015009c00601a4023001802d007c00606040173248d3693ba28e01c82ea03440130019bb5002d6de001c01a093801a005800a001809e25280160028096001c00a0058006004a9fe0248016004800a001a9fe25280bd004c01e0668012002800618e88e623c8049007e2427a48016002800602f93ee1c386ba1ce86c223f816e03980e201695be53a97e20ea9711005c00a007801a354815e34e80220018656240a2427a4873a8df801603b80523eb8eda3db8b7a02e401789086568df816e3b980621ae801603c803e15e402300180f602d80c2011401f006815e0028abe2b380060049e9294aa4ee0a485de9f4401708a88cd002c03225288e600280060058e260fb802200c801a123801e12e850600e83e63708eb69318262146890200984fa00d401700e802a00280163cd80061498e3a0fb80220108ef201d403b006803a00a800a0018e320fb802600886561a0815e00c8d521238ca634ea2420ae8c468c388e610b403b00a800a12a803225280cd00ac032001800a12e87ba126803a2e884fa178a9fe021819e34e8ad22e3806600a403b1ee800600284ba18291ea00e805612e80ce1a48522036403b002800612e87ba18280321268f3625291ea00184ba00e800638e9c7a0fb802201040572528031010c3e6033403b03580ce028a79a0fb8db20f9403300c8016001800a12e808a1a4801a001808a057860a96491ea14880dd00cc6be08e40170018032005801900cc01a002800613e84aa019803a890816e00a400b017873a00c815e03386f20018902a81800a1c59ec63dd9ec900dc0ce1278d5210b80c6020800900cc05e239801a00484fe140873a08e849a354890223f88f20018d3a89080fe03a8d6e040810602986e217a804200c803610b808d010c8e600689028908d3a0048d5223f84c60018f360268ae28b7805601083ea0da82ad015c0560ed861e818807a0f440a700188e61ce88fe240801a354823a126801213f805e34ea24203f80ea35b8102041850203e80ce04280ae010826202986fe3b6946902bc73a033800603e84fe14084c601586360688402029c70a16e80ae0298f8202c410b00c803610b8635041c26e058803610b80c603e80ce14e958e8c38e663db40c7170809a03141032a6849e03340eb006a24234e801213f8502001a4ee2698625017c8e6006801213f85021ce823a1268d5224088fe23c800606584f21788276177a9fe06783b634ea2421978102269805e8c08ad230b8635017e9fe34e85a63548d6e2af8b7a03a810616ea6c20178709041c5ea1bf8075040d12218240ff34e9aea2de8a5a3248251029c2160294053085805103ec21607c40af08580ad03dc2160ad40f3085858d00ac21600a40ef085823103ac2160a340e7085864d038c21647d40df0859111036c2160f140d708583ad034c2160f240cf08586ad02fc21680240bb0859a2102dc21616540b3085a175027c216161409b085812d025c2161a5408f13380c61bb80e1017c21609d96ae4298f6e06582fe034805d01ccd720b58d79019c072019803a890808d01cc0160014067001a9fe240a24201c80663298095019c0061778276240a24201c80e601980974308095019e3022aca2420048d5212a809a9f483f63ff809e41f806600f8c62311a0dd027c2163ad8e6247d409700e9e9289080b1024c2162a9401b0858019023c4de56f408b085aa0d021e8da0f5403f00f9dda021917677340871679a51013c04e13d407b0fa9ca6127a29d002c00a55b406338a8045004c0be093806201ea5920048006a7f815e07b4013018807a964815e329a28e004800602f86420218686175407b01e8902037407b004800601e808a1ce83f1022c0628a3901202f8062022815e34e8d7e2ab9e928a3854d022c0be01880062a9808a0018012147806202f87b26be8096155408b018a28e404407b1c980630018062035801202f808a01e8046252859501ec06234d80060358c9209380be2528079022c062126824e00185de033a9fd01ec1329c7a009018c49a0dd806201e80870218012001845a0089f4e0f940870048006))) (ReplayFast.packedGroup 3 0x1800e00b804a008801a24b800a0138006003806a0008e120054003001800e007802a00f80422d5892e016800200e8c86002804e01180120098036603805e0188f76048402700380460ee9e9a2e180264b28912881817200c403f007892e001800e002804e00a800200e806a2498052409805a001800e51780360e28c8600580462ee803e96386ca017401f002804e328821e002804e9508006003800a013800200e806a08d801e001805a003803610280160118fe241680a9007c0060038042072805a002804e000803a01a8036)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z689:=zu 13 0 [9,5,45] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z751:=zu 14 1 [15,12,10] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z956:=zu 18 0 [26,2,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1062:=zu 20 0 [28,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2172:=zu 41 0 [45,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2747:=zu 53 0 [55,49,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  intro h16 h30 h56 h62 h64 h78 h87 h92 h95 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u31 := (R u95 (m.sepC 30 (by decide)) 95)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34676 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zu 57 1 [59,41,25] (by decide)),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk1.1.1.1.1.2.1⟩,⟨(R Z617 u92 92),(R (R (zp true [25,61] [16] 0 0 (by decide)) u62 62) u126 126),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1357 u92 92),(R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2205,(zp false [20,23] [46] 0 1 (by decide)),Z2205,Z2205⟩⟩,⟨⟨Z159,(m.conC 3 (by decide)),(R (zp false [18,23,29] [] 0 0 (by decide)) u30 30),Z159⟩,⟨Z924,(zp true [7,26,31] [] 0 0 (by decide)),Z924,Z924⟩,⟨(R u95 (R u87 Z1607 87) 95),(zp true [31,35,38] [] 0 0 (by decide)),(R u95 (R u87 Z1607 87) 95),(R u95 (R u87 Z1607 87) 95)⟩,⟨bk109.1.2.2.1.1,(R (zp false [29,54] [46] 0 1 (by decide)) u30 30),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨(R Z297 u78 78),(zb 20 4 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),(R Z297 u78 78)⟩,⟨(R Z1064 u23 23),(zp true [11,26,41] [] 0 0 (by decide)),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1863,(zp false [3,54] [40] 1 0 (by decide)),Z1863,Z1863⟩,⟨bk49.1.2.2.2.1,(R (zp false [3,24,29] [] 0 0 (by decide)) u30 30),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 44 4 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u87 Z1193 87),(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2021,(zp false [9,57] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨Z2734,(zp false [5,51,57] [] 0 0 (by decide)),Z2734,Z2734⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,bk107.2.2.2.2.2.1,(R (zp false [15,24,33] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.2.1⟩,⟨(R (R Z694 u16 16) u30 30),(R (R (zp true [31,61] [32] 0 0 (by decide)) u62 62) u126 126),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1420,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1420,Z1420⟩,⟨bk107.1.2.2.1.2.1,(zp false [23,24] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩⟩,⟨⟨Z179,(zb 6 1 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u30 30),Z179⟩,⟨(R u87 Z968 87),(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u95 Z1653 95),(zp true [35,37,38] [] 0 0 (by decide)),(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [51,54] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨(R u87 Z336 87),(zb 27 0 (by decide)),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1107,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1107,Z1107⟩,⟨Z1889,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),Z1889,Z1889⟩,⟨Z2574,(zp false [3,39,57] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨Z477,(zb 53 4 (by decide)),Z477,Z477⟩,⟨(R u87 Z1235 87),(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2056,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),Z2056,Z2056⟩,⟨(R u56 Z2790 56),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u128 128),(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),bk1.1.2.1.1.2.1⟩,⟨Z810,(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),Z810,Z810⟩,⟨Z1466,(zp true [25,41,59] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk43.2.1.2.2.1.2,(zp false [23,57] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 11 1 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z998,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z998,Z998⟩,⟨Z1756,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1756,Z1756⟩,⟨(R Z2486 u128 128),(zp false [3,5,54] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z365,(zb 33 4 (by decide)),Z365,Z365⟩,⟨Z1134,(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1134,Z1134⟩,⟨Z1962,(zp false [6,20] [46] 0 1 (by decide)),Z1962,Z1962⟩,⟨(R u56 Z2645 56),(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R Z511 u78 78),(zb 62 1 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1286,(zp true [19,21,59] [] 0 0 (by decide)),Z1286,Z1286⟩,⟨Z2080,(zp false [17,39] [40] 1 0 (by decide)),Z2080,Z2080⟩,⟨(R u64 (R u56 Z2845 56) 64),(zp false [9,23,51] [] 0 0 (by decide)),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R u64 (R u56 (zu 63 0 [62,59,55] (by decide)) 56) 64),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),bk65.2.1.2.1.2.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1547,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1547,Z1547⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩⟩,⟨⟨Z262,(zb 17 0 (by decide)),(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),Z262⟩,⟨Z1022,(zp true [11,19,62] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,18] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z388,(zb 38 3 (by decide)),Z388,Z388⟩,⟨(R u87 Z1177 87),(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1986,(zp false [9,18] [46] 0 1 (by decide)),Z1986,Z1986⟩,⟨Z2681,(zp false [5,23,39] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z579,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),Z579,Z579⟩,⟨Z1323,(zp true [19,35,38] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R (zl 57 1 [56,59,61,41,25] (by decide)) u126 126),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),bk1.1.1.2.2.2.1⟩,⟨bk45.1.1.1.2.2.1,(zp true [26,31] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1364,(R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1364,Z1364⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [20,29] [40] 1 0 (by decide)) u30 30),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩⟩,⟨⟨Z163,(m.conC 5 (by decide)),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z163⟩,⟨Z931,(zp true [7,28,31] [] 0 0 (by decide)),Z931,Z931⟩,⟨(R u95 Z1611 95),(zp true [31,37,59] [] 0 0 (by decide)),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨bk109.2.1.2.1.1,(zp false [33,53] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z302,(zb 23 2 (by decide)),Z302,Z302⟩,⟨(R u87 Z1070 87),(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1875,(zp false [5,9] [46] 0 1 (by decide)),Z1875,Z1875⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 47 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1215,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z1215,Z1215⟩,⟨Z2041,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z2041,Z2041⟩,⟨(R u56 Z2750 56),(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zu 59 0 [58,57,27] (by decide)),(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u30 30) u92 92),bk65.1.2.1.1.1⟩,⟨Z724,(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),Z724,Z724⟩,⟨Z1424,(zp true [25,26,35] [] 0 0 (by decide)),Z1424,Z1424⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [23,29] [40] 1 0 (by decide)) u30 30),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩⟩,⟨⟨Z185,(zb 7 1 (by decide)),(R (zp false [23,24,29] [] 0 0 (by decide)) u30 30),Z185⟩,⟨(R u87 Z980 87),(R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [53,57] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨(R u87 Z343 87),(zb 28 2 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1122,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1122,Z1122⟩,⟨bk45.1.2.1.1.1,(zp false [5,51] [46] 0 1 (by decide)),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u30 30),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z488,(m.conC 9 (by decide)),Z488,Z488⟩,⟨Z1244,(zp true [14,31,47] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨Z2060,(zp false [17,18] [46] 0 1 (by decide)),Z2060,Z2060⟩,⟨Z2827,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u30 30),Z2827,Z2827⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,bk45.2.2.1.2.2.1,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),bk65.1.2.1.2.1.1⟩,⟨Z820,(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),Z820,Z820⟩,⟨(R Z1492 u31 31),(zp true [25,59,62] [] 0 0 (by decide)),(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨bk107.2.1.2.1.2.2,(zp false [24,33] [40] 1 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 13 0 (by decide)),(R (R (zp false [24,27,29] [] 0 0 (by decide)) u30 30) u92 92),bk65.2.2.1.2.1.2⟩,⟨Z1002,(zp true [11,14,31] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1774,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1774,Z1774⟩,⟨bk49.1.1.1.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨(R Z375 u16 16),(zb 35 2 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1138,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Z1138,Z1138⟩,⟨Z1967,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),Z1967,Z1967⟩,⟨Z2662,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z2662,Z2662⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(zb 62 5 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1304,(zp true [19,25,59] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨Z2088,(zp false [17,53] [40] 1 0 (by decide)),Z2088,Z2088⟩,⟨(R u56 Z2850 56),(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R u64 (R u56 (zu 63 0 [62,55,31] (by decide)) 56) 64),(R (zp false [17,24,29] [] 0 0 (by decide)) u30 30),bk65.2.1.1.2.1.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [7,19,31] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R (R Z1568 u78 78) u126 126),(zp true [28,31,37] [] 0 0 (by decide)),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨bk45.1.2.1.2.1,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨Z270,(zb 17 4 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u30 30),Z270⟩,⟨Z1031,(zp true [11,21,41] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,23] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.1.1.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u30 30),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z393,(zb 41 2 (by decide)),Z393,Z393⟩,⟨(R u87 Z1181 87),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1990,(zp false [9,23] [46] 0 1 (by decide)),Z1990,Z1990⟩,⟨bk49.2.1.2.2.2.1,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u30 30) u92 92),bk49.2.1.2.2.2.1,bk49.2.1.2.2.2.1⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1339,(zp true [19,37,41] [] 0 0 (by decide)),Z1339,Z1339⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [18,33] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2949,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z2949,Z2949⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(m.sepC 58 (by decide)),(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u30 30),bk65.1.1.1.2.1⟩,⟨bk109.1.1.1.1.1,(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u95 Z1397 95),(zp true [21,37,41] [] 0 0 (by decide)),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨bk43.1.2.1.2.2.1,(zp false [20,39] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩⟩,⟨⟨Z167,(zb 3 2 (by decide)),(R (zp false [18,29,53] [] 0 0 (by decide)) u30 30),Z167⟩,⟨Z936,(zp true [7,31,38] [] 0 0 (by decide)),Z936,Z936⟩,⟨(R u95 (R u87 Z1615 87) 95),(R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 (R u87 Z1615 87) 95),(R u95 (R u87 Z1615 87) 95)⟩,⟨bk45.2.2.1.1.1,(zp false [39,51] [40] 1 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨(R Z321 u23 23),(zb 24 2 (by decide)),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1093,(zp true [11,31,47] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1880,(zp false [5,18] [46] 0 1 (by decide)),Z1880,Z1880⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [3,29,51] [] 0 0 (by decide)) u30 30),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z455,(zb 48 4 (by decide)),Z455,Z455⟩,⟨(R u56 Z1220 56),(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2047,(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),Z2047,Z2047⟩,⟨(R (R Z2781 u120 120) u126 126),(R (zp false [6,18,29] [] 0 0 (by decide)) u30 30),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R u64 (zu 59 0 [63,51,27] (by decide)) 64),(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),bk1.1.2.1.2.2.1⟩,⟨(R (R Z749 u16 16) u31 31),(R (R (zp true [37,61] [16] 1 0 (by decide)) u62 62) u126 126),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1429,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1429,Z1429⟩,⟨bk107.2.1.1.2.1.2,(zp false [23,39] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨Z189,(zb 8 1 (by decide)),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),Z189⟩,⟨Z990,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z990,Z990⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2435,(zp false [3,5,6] [] 0 0 (by decide)),Z2435,Z2435⟩⟩,⟨⟨Z348,(zb 31 1 (by decide)),Z348,Z348⟩,⟨Z1126,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1126,Z1126⟩,⟨bk109.1.1.2.1.2,(zp false [5,57] [40] 1 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.1.2.1.1,(R (zp false [5,9,29] [] 0 0 (by decide)) u30 30),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z500,(zb 57 4 (by decide)),Z500,Z500⟩,⟨Z1260,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1260,Z1260⟩,⟨(R u56 Z2065 56),(zp false [17,24] [40] 1 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u87 Z2831 87),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,bk109.2.2.1.2.2.1,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),bk65.1.2.2.1.2.2⟩,⟨(R Z824 u78 78),(zp true [7,11,21] [] 0 0 (by decide)),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u95 Z1496 95),(zp true [26,31,59] [] 0 0 (by decide)),(R u95 Z1496 95),(R u95 Z1496 95)⟩,⟨bk107.2.1.2.2.2.1,(zp false [24,53] [40] 1 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 13 4 (by decide)),(R (R (zp false [27,29,33] [] 0 0 (by decide)) u30 30) u92 92),bk65.2.2.1.2.2.1⟩,⟨Z1006,(zp true [11,19,25] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1780,(zp false [18] [40,46] 1 0 (by decide)),Z1780,Z1780⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,9,53] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨(R Z379 u16 16),(zb 37 0 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1142,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1142,Z1142⟩,⟨Z1975,(zp false [6,51] [46] 0 1 (by decide)),Z1975,Z1975⟩,⟨Z2669,(zp false [5,17,23] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,31] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1309,(zp true [19,26,41] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨Z2097,(zp false [17,57] [40] 1 0 (by decide)),Z2097,Z2097⟩,⟨(R u64 (R u56 Z2854 56) 64),(R (zp false [9,29,57] [] 0 0 (by decide)) u30 30),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩⟩,⟨⟨⟨Z139,(R u64 (zu 63 0 [59,47,31] (by decide)) 64),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z139⟩,⟨Z905,(zp true [7,19,47] [] 0 0 (by decide)),Z905,Z905⟩,⟨(R u95 Z1599 95),(R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨Z277,(zb 18 2 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u30 30),Z277⟩,⟨Z1038,(zp true [11,25,26] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1849,(R (zp false [3,29] [40] 1 0 (by decide)) u30 30),Z1849,Z1849⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u30 30),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z397,(zb 42 0 (by decide)),Z397,Z397⟩,⟨(R u95 (R u87 Z1185 87) 95),(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),(R u95 (R u87 Z1185 87) 95),(R u95 (R u87 Z1185 87) 95)⟩,⟨Z1994,(R (zp false [9,29] [40] 1 0 (by decide)) u30 30),Z1994,Z1994⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [5,29,33] [] 0 0 (by decide)) u30 30),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z596,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),Z596,Z596⟩,⟨Z1343,(R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1343,Z1343⟩,⟨Z2176,(zp false [18,51] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨(R Z2968 u62 62),(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,bk107.2.2.2.2.1.2,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.2.1⟩,⟨Z676,(zp true [31,41] [16] 1 0 (by decide)),Z676,Z676⟩,⟨Z1416,(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1416,Z1416⟩,⟨bk107.1.2.2.2.2.2,(zp false [20,53] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩⟩,⟨⟨Z175,(zb 5 1 (by decide)),(R (R (zp false [20,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z175⟩,⟨(R Z959 u23 23),(zp true [7,31,62] [] 0 0 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u95 Z1621 95),(R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨bk45.2.1.2.1.1,(zp false [39,57] [40] 1 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨(R u87 Z329 87),(zb 26 0 (by decide)),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1099,(zp true [11,35,59] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1885,(zp false [5,23] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,33,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z470,(zb 51 4 (by decide)),Z470,Z470⟩,⟨(R u87 Z1229 87),(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2051,(R (zp false [15,33] [46] 0 1 (by decide)) u16 16),Z2051,Z2051⟩,⟨(R Z2785 u126 126),(R (R (zp false [6,27,29] [] 0 0 (by decide)) u30 30) u92 92),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) u128 128),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u30 30),bk1.1.2.1.2.2.2⟩,⟨(R u95 Z758 95),(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u95 Z758 95),(R u95 Z758 95)⟩,⟨Z1433,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1433,Z1433⟩,⟨bk43.2.1.2.2.1.1,(zp false [23,53] [46] 0 1 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩⟩,⟨⟨Z193,(zb 9 3 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u30 30),Z193⟩,⟨Z994,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z994,Z994⟩,⟨Z1742,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1742,Z1742⟩,⟨(R Z2482 u128 128),(R (zp false [3,5,29] [] 0 0 (by decide)) u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z357,(zb 33 0 (by decide)),Z357,Z357⟩,⟨Z1130,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z1130,Z1130⟩,⟨Z1943,(zp false [6,17] [46] 0 1 (by decide)),Z1943,Z1943⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R Z507 u78 78),(m.conC 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1278,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1278,Z1278⟩,⟨(R u56 Z2069 56),(R (zp false [17,29] [40] 1 0 (by decide)) u30 30),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u56 Z2841 56),(zp false [9,17,39] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨Z88,(R (zl 62 0 [60,58,54,46,30] (by decide)) u31 31),(zp false [17,18,51] [] 0 0 (by decide)),Z88⟩,⟨(R Z829 u78 78),(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u95 Z1506 95),(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [27,29] [40] 1 0 (by decide)) u30 30) u92 92),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨Z247,(zb 14 2 (by decide)),(R (R (zp false [27,29,54] [] 0 0 (by decide)) u30 30) u92 92),Z247⟩,⟨Z1016,(zp true [11,19,37] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,9] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z383,(zb 37 5 (by decide)),Z383,Z383⟩,⟨Z1146,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1146,Z1146⟩,⟨Z1982,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z1982,Z1982⟩,⟨(R Z2676 u120 120),(zp false [5,20,23] [] 0 0 (by decide)),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [11,61] [16] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1316,(zp true [19,31,35] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨(R Z2101 u120 120),(zp false [18,23] [40] 1 0 (by decide)),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u64 (R u56 Z2858 56) 64),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩⟩,⟨⟨⟨Z150,(zb 0 1 (by decide)),(R (zp false [17,29,54] [] 0 0 (by decide)) u30 30),Z150⟩,⟨Z920,(zp true [7,21,25] [] 0 0 (by decide)),Z920,Z920⟩,⟨(R u95 (R u87 Z1603 87) 95),(R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 (R u87 Z1603 87) 95),(R u95 (R u87 Z1603 87) 95)⟩,⟨bk109.2.1.1.2.1,(R (zp false [29,51] [46] 0 1 (by decide)) u30 30),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩⟩,⟨⟨Z292,(zb 20 0 (by decide)),(R (zp false [29,54,57] [] 0 0 (by decide)) u30 30),Z292⟩,⟨Z1042,(zp true [11,25,59] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1856,(zp false [3,39] [46] 0 1 (by decide)),Z1856,Z1856⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z402,(zb 42 5 (by decide)),Z402,Z402⟩,⟨(R u95 (R u87 Z1189 87) 95),(R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u95 (R u87 Z1189 87) 95),(R u95 (R u87 Z1189 87) 95)⟩,⟨Z2006,(zp false [9,51] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [5,29,54] [] 0 0 (by decide)) u30 30),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z613,(R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u126 126),Z613,Z613⟩,⟨Z1353,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1353,Z1353⟩,⟨Z2201,(zp false [18,54] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨Z2975,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z2975,Z2975⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zu 57 1 [49,41,25] (by decide)),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk1.1.1.1.2.2.1⟩,⟨Z618,(R (R (zp true [25,61] [16] 1 0 (by decide)) u62 62) u126 126),Z618,Z618⟩,⟨(R Z1359 u92 92),(zp true [21,26,41] [] 0 0 (by decide)),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2206,(zp false [20,24] [40] 1 0 (by decide)),Z2206,Z2206⟩⟩,⟨⟨Z160,(zb 0 4 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),Z160⟩,⟨Z926,(zp true [7,26,59] [] 0 0 (by decide)),Z926,Z926⟩,⟨(R u95 Z1608 95),(R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [29,57] [40] 1 0 (by decide)) u30 30),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨(R Z298 u78 78),(zb 20 5 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),(R Z298 u78 78)⟩,⟨(R Z1065 u23 23),(zp true [11,26,59] [] 0 0 (by decide)),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1866,(zp false [3,54] [46] 0 1 (by decide)),Z1866,Z1866⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z429,(zb 44 5 (by decide)),Z429,Z429⟩,⟨(R u95 (R u87 Z1194 87) 95),(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u95 (R u87 Z1194 87) 95),(R u95 (R u87 Z1194 87) 95)⟩,⟨Z2022,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z2022,Z2022⟩,⟨(R u56 Z2737 56),(zp false [5,53,57] [] 0 0 (by decide)),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,bk107.2.2.1.2.2.1,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.1.1⟩,⟨(R (R Z695 u16 16) u30 30),(R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u126 126),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1421,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1421,Z1421⟩,⟨bk107.1.2.2.1.2.2,(zp false [23,24] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩⟩,⟨⟨Z181,(zb 6 2 (by decide)),(R (zp false [20,29,54] [] 0 0 (by decide)) u30 30),Z181⟩,⟨(R u87 Z969 87),(zp true [7,35,62] [] 0 0 (by decide)),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u95 Z1654 95),(zp true [35,37,47] [] 0 0 (by decide)),(R u95 Z1654 95),(R u95 Z1654 95)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [51,57] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨(R u87 Z340 87),(zb 27 3 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1108,(zp true [11,37,62] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1890,(R (zp false [5,29] [40] 1 0 (by decide)) u30 30),Z1890,Z1890⟩,⟨Z2575,(zp false [3,51,53] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z478,(zb 53 5 (by decide)),Z478,Z478⟩,⟨Z1238,(zp true [14,28,62] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨(R u56 Z2057 56),(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2793 56),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(m.sepC 60 (by decide)),(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),bk65.1.2.1.2.1.2⟩,⟨Z811,(R (R (zp true [47,61] [32] 0 0 (by decide)) u62 62) u126 126),Z811,Z811⟩,⟨Z1483,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1483,Z1483⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 11 2 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),bk1.2.2.1.2.1.1⟩,⟨Z999,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z999,Z999⟩,⟨Z1768,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1768,Z1768⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z366,(zb 33 5 (by decide)),Z366,Z366⟩,⟨Z1135,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1135,Z1135⟩,⟨Z1964,(zp false [6,23] [46] 0 1 (by decide)),Z1964,Z1964⟩,⟨(R u56 Z2646 56),(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z512,(zb 62 2 (by decide)),Z512,Z512⟩,⟨Z1290,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1290,Z1290⟩,⟨Z2082,(zp false [17,39] [46] 0 1 (by decide)),Z2082,Z2082⟩,⟨(R u56 Z2847 56),(R (zp false [9,24,29] [] 0 0 (by decide)) u30 30),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R u64 (zu 63 0 [62,59,47] (by decide)) 64),(R (zp false [17,23,29] [] 0 0 (by decide)) u30 30),bk65.2.1.1.2.2.2⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1550,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1550,Z1550⟩,⟨bk45.1.2.2.1.1,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨Z263,(zb 17 1 (by decide)),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z263⟩,⟨Z1025,(zp true [11,21,25] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,18] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.1.2.2.1,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z390,(zb 38 5 (by decide)),Z390,Z390⟩,⟨(R u87 Z1178 87),(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1987,(zp false [9,20] [40] 1 0 (by decide)),Z1987,Z1987⟩,⟨bk49.2.2.1.1.2.2,(zp false [5,23,53] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1327,(zp true [19,35,59] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [18,29] [40] 1 0 (by decide)) u30 30),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zl 57 1 [56,59,49,41,25] (by decide)),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk1.1.2.1.1.1⟩,⟨bk45.1.1.2.1.2.2,(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨(R Z1383 u31 31),(R (R (zp true [21,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨bk43.1.2.2.1.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩⟩,⟨⟨Z164,(m.conC 11 (by decide)),(R (zp false [18,29,33] [] 0 0 (by decide)) u30 30),Z164⟩,⟨Z932,(R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z932,Z932⟩,⟨(R u95 (R u87 Z1612 87) 95),(R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 (R u87 Z1612 87) 95),(R u95 (R u87 Z1612 87) 95)⟩,⟨(R u109 Z2328 109),(zp false [33,53] [46] 0 1 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z305,(zb 23 4 (by decide)),Z305,Z305⟩,⟨(R u87 Z1071 87),(zp true [11,31,35] [] 0 0 (by decide)),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1876,(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),Z1876,Z1876⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(zb 47 2 (by decide)),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨(R u56 Z1217 56),(zp true [14,19,62] [] 0 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2043,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z2043,Z2043⟩,⟨(R Z2759 u62 62),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 (zu 59 0 [57,63,51] (by decide)) 64),(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),(R u65 Z34 65)⟩,⟨(R Z746 u16 16),(zp true [35,62] [32] 0 1 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1425,(zp true [25,26,37] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [23,29] [46] 0 1 (by decide)) u30 30),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩⟩,⟨⟨Z186,(zb 7 2 (by decide)),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z186⟩,⟨(R u87 Z981 87),(zp true [7,37,62] [] 0 0 (by decide)),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1678,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1678,Z1678⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [53,57] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z344,(zb 28 4 (by decide)),Z344,Z344⟩,⟨Z1123,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1123,Z1123⟩,⟨Z1913,(zp false [5,53] [40] 1 0 (by decide)),Z1913,Z1913⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,6,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z489,(zb 57 0 (by decide)),Z489,Z489⟩,⟨(R Z1253 u120 120),(zp true [14,31,59] [] 0 0 (by decide)),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u56 Z2061 56),(zp false [17,20] [40] 1 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u87 Z2828 87),(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,bk109.2.2.2.2.2.2,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),bk65.1.2.2.1.2.1⟩,⟨Z821,(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),Z821,Z821⟩,⟨(R u95 Z1493 95),(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨bk107.2.1.2.1.2.1,(zp false [24,33] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 13 1 (by decide)),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),bk65.2.2.1.1.2.1⟩,⟨Z1003,(zp true [11,14,35] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1775,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1775,Z1775⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,9,33] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z376,(zb 35 3 (by decide)),Z376,Z376⟩,⟨Z1139,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z1139,Z1139⟩,⟨Z1969,(R (zp false [6,29] [40] 1 0 (by decide)) u30 30),Z1969,Z1969⟩,⟨Z2663,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z2663,Z2663⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [61] [16,32] 0 1 (by decide)) u62 62) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1305,(R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1305,Z1305⟩,⟨Z2090,(zp false [17,53] [46] 0 1 (by decide)),Z2090,Z2090⟩,⟨(R u64 (R u56 Z2851 56) 64),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R u64 (zu 63 0 [62,47,31] (by decide)) 64),(zp false [17,24,39] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z883,(zp true [7,19,35] [] 0 0 (by decide)),Z883,Z883⟩,⟨(R (R Z1569 u78 78) u126 126),(zp true [28,31,59] [] 0 0 (by decide)),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨Z272,(zb 17 5 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u30 30),Z272⟩,⟨Z1034,(zp true [11,21,47] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1833,(zp false [3,23] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,17,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z394,(zb 41 3 (by decide)),Z394,Z394⟩,⟨(R u95 (R u87 Z1182 87) 95),(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),(R u95 (R u87 Z1182 87) 95),(R u95 (R u87 Z1182 87) 95)⟩,⟨Z1991,(zp false [9,24] [40] 1 0 (by decide)),Z1991,Z1991⟩,⟨bk49.2.1.2.2.1,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1340,(zp true [19,37,59] [] 0 0 (by decide)),Z1340,Z1340⟩,⟨Z2155,(zp false [18,39] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨Z2960,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z2960,Z2960⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,bk43.2.2.2.1.2.1,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.2.1⟩,⟨bk109.1.1.1.2.2.2,(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1410 u92 92),(zp true [21,37,59] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk43.2.1.1.2.1.2,(zp false [20,51] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩⟩,⟨⟨Z172,(zb 3 4 (by decide)),(R (zp false [18,29,54] [] 0 0 (by decide)) u30 30),Z172⟩,⟨Z956,(zp true [7,31,47] [] 0 0 (by decide)),Z956,Z956⟩,⟨(R u95 (R u87 Z1616 87) 95),(zp true [31,41,47] [] 0 0 (by decide)),(R u95 (R u87 Z1616 87) 95),(R u95 (R u87 Z1616 87) 95)⟩,⟨bk45.2.1.2.2.2.2,(zp false [39,53] [40] 1 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩⟩,⟨⟨(R Z323 u23 23),(zb 24 3 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1095,(zp true [11,31,59] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1882,(zp false [5,20] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u30 30),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z459,(zb 48 5 (by decide)),Z459,Z459⟩,⟨(R u56 Z1221 56),(zp true [14,25,47] [] 0 0 (by decide)),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2048,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u30 30),Z2048,Z2048⟩,⟨(R (R Z2782 u120 120) u126 126),(R (zp false [6,23,29] [] 0 0 (by decide)) u30 30),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zu 59 1 [58,57,51] (by decide)),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),bk1.1.2.1.1.2.2⟩,⟨Z751,(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),Z751,Z751⟩,⟨Z1430,(zp true [25,31,59] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨(R u107 Z2241 107),(zp false [23,39] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z190,(zb 8 2 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u30 30),Z190⟩,⟨Z991,(zp true [7,47,62] [] 0 0 (by decide)),Z991,Z991⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R Z2457 u16 16),(zp false [3,5,9] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z353,(zb 31 2 (by decide)),Z353,Z353⟩,⟨Z1127,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1127,Z1127⟩,⟨bk109.1.1.2.2.2.2,(zp false [5,57] [46] 0 1 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.1.1.2.2.1,(zp false [5,9,33] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z501,(zb 57 5 (by decide)),Z501,Z501⟩,⟨Z1266,(zp true [14,37,62] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨(R u56 Z2066 56),(zp false [17,24] [46] 0 1 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u87 Z2832 87),(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,bk109.2.2.1.2.1,(zp false [17,18,23] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨(R Z825 u78 78),(zp true [7,11,37] [] 0 0 (by decide)),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1497,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1497,Z1497⟩,⟨bk107.2.1.2.2.2.2,(zp false [24,53] [46] 0 1 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 13 5 (by decide)),(R (R (zp false [27,29,39] [] 0 0 (by decide)) u30 30) u92 92),bk65.2.1.2.2.2.2⟩,⟨Z1007,(zp true [11,19,26] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1781,(zp false [20] [40,46] 1 0 (by decide)),Z1781,Z1781⟩,⟨bk49.1.2.1.1.2.1,(zp false [3,9,54] [] 0 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨Z380,(zb 37 1 (by decide)),Z380,Z380⟩,⟨Z1143,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1143,Z1143⟩,⟨Z1976,(zp false [6,53] [46] 0 1 (by decide)),Z1976,Z1976⟩,⟨Z2670,(R (zp false [5,17,29] [] 0 0 (by decide)) u30 30),Z2670,Z2670⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1310,(zp true [19,26,59] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨(R Z2098 u120 120),(zp false [17,57] [46] 0 1 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u64 (R u56 Z2855 56) 64),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩⟩,⟨⟨⟨Z141,(R u64 (R u56 (zu 63 0 [55,47,31] (by decide)) 56) 64),(R (zp false [17,29,39] [] 0 0 (by decide)) u30 30),Z141⟩,⟨Z906,(zp true [7,19,59] [] 0 0 (by decide)),Z906,Z906⟩,⟨(R u95 (R u87 Z1600 87) 95),(zp true [28,37,62] [] 0 0 (by decide)),(R u95 (R u87 Z1600 87) 95),(R u95 (R u87 Z1600 87) 95)⟩,⟨bk109.1.2.2.2.1,(R (zp false [29,33] [40] 1 0 (by decide)) u30 30),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨Z283,(zb 18 3 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u30 30),Z283⟩,⟨(R Z1039 u92 92),(zp true [11,25,31] [] 0 0 (by decide)),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1850,(R (zp false [3,29] [46] 0 1 (by decide)) u30 30),Z1850,Z1850⟩,⟨bk113.1.1.1.1.1,(zp false [3,18,39] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z398,(zb 42 1 (by decide)),Z398,Z398⟩,⟨(R u87 Z1186 87),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1995,(zp false [9,33] [40] 1 0 (by decide)),Z1995,Z1995⟩,⟨bk113.2.2.1.1.1,(R (zp false [5,29,39] [] 0 0 (by decide)) u30 30),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z602,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),Z602,Z602⟩,⟨Z1350,(zp true [19,41,59] [] 0 0 (by decide)),Z1350,Z1350⟩,⟨Z2177,(zp false [18,53] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨Z2970,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),Z2970,Z2970⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,bk107.2.2.2.1.2.2,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.2.2⟩,⟨Z689,(zp true [31,41] [32] 0 1 (by decide)),Z689,Z689⟩,⟨Z1417,(zp true [21,41,47] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk107.1.2.2.2.1.2,(zp false [20,54] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩⟩,⟨⟨Z176,(zb 5 2 (by decide)),(R (zp false [20,29,33] [] 0 0 (by decide)) u30 30),Z176⟩,⟨Z960,(zp true [7,35,37] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1625,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1625,Z1625⟩,⟨bk109.2.2.1.1.1,(zp false [51,53] [40] 1 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨(R u87 Z332 87),(zb 26 1 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1101,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1101,Z1101⟩,⟨Z1886,(zp false [5,24] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.1.1.1.1,(zp false [3,39,51] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z471,(zb 51 5 (by decide)),Z471,Z471⟩,⟨(R u87 Z1230 87),(zp true [14,28,41] [] 0 0 (by decide)),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u56 Z2052 56),(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R Z2786 u120 120) u126 126),(R (zp false [6,29,39] [] 0 0 (by decide)) u30 30),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u30 30),bk1.1.2.2.1.1⟩,⟨Z772,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),Z772,Z772⟩,⟨Z1434,(zp true [25,37,59] [] 0 0 (by decide)),Z1434,Z1434⟩,⟨bk43.2.1.2.1.1,(zp false [23,54] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨Z194,(zb 9 4 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u30 30),Z194⟩,⟨Z995,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨Z1743,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1743,Z1743⟩,⟨Z2483,(zp false [3,5,39] [] 0 0 (by decide)),Z2483,Z2483⟩⟩,⟨⟨Z359,(zb 33 1 (by decide)),Z359,Z359⟩,⟨Z1131,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1131,Z1131⟩,⟨Z1955,(zp false [6,18] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R Z508 u78 78),(m.conC 1 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1279,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1279,Z1279⟩,⟨Z2076,(R (zp false [17,29] [46] 0 1 (by decide)) u30 30),Z2076,Z2076⟩,⟨(R u64 (R u56 Z2842 56) 64),(R (zp false [9,18,29] [] 0 0 (by decide)) u30 30),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R u95 (zu 62 1 [60,58,30] (by decide)) 95),(zp false [17,20,23] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u95 Z1507 95),(zp true [26,37,62] [] 0 0 (by decide)),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨bk107.2.2.1.1.1,(R (R (zp false [27,29] [46] 0 1 (by decide)) u30 30) u92 92),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩⟩,⟨⟨Z256,(zb 14 3 (by decide)),(R (R (zp false [27,29,57] [] 0 0 (by decide)) u30 30) u92 92),Z256⟩,⟨Z1018,(zp true [11,19,41] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨bk43.1.1.2.2.1.2,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.1.1.1.2.2.2,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u30 30),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z384,(zb 38 0 (by decide)),Z384,Z384⟩,⟨Z1147,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1147,Z1147⟩,⟨Z1983,(zp false [9,17] [40] 1 0 (by decide)),Z1983,Z1983⟩,⟨(R Z2677 u120 120),(R (zp false [5,20,29] [] 0 0 (by decide)) u30 30),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z559,(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),Z559,Z559⟩,⟨Z1317,(zp true [19,31,47] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨Z2102,(zp false [18,23] [46] 0 1 (by decide)),Z2102,Z2102⟩,⟨(R u56 Z2859 56),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨Z151,(m.conC 1 (by decide)),(R (zp false [17,29,57] [] 0 0 (by decide)) u30 30),Z151⟩,⟨Z921,(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z921,Z921⟩,⟨(R u95 Z1604 95),(R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [29,53] [40] 1 0 (by decide)) u30 30),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨(R Z294 u78 78),(zb 20 1 (by decide)),(zp false [33,39,51] [] 0 0 (by decide)),(R Z294 u78 78)⟩,⟨Z1050,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1050,Z1050⟩,⟨Z1858,(zp false [3,51] [46] 0 1 (by decide)),Z1858,Z1858⟩,⟨bk49.1.2.2.1.1,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z403,(zb 44 0 (by decide)),Z403,Z403⟩,⟨(R u87 Z1190 87),(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2017,(zp false [9,53] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [5,29,57] [] 0 0 (by decide)) u30 30),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z614 u92 92),(R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1354 u92 92),(zp true [19,59,62] [] 0 0 (by decide)),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2202,(zp false [18,57] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨Z2976,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z2976,Z2976⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (zl 57 1 [56,59,61,49,41] (by decide)) u126 126),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk1.1.1.2.1.2.1⟩,⟨bk45.1.1.1.1.1,(R (R (zp true [25,61] [32] 0 0 (by decide)) u62 62) u126 126),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1360,(zp true [21,26,59] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩⟩,⟨⟨Z161,(m.conC 4 (by decide)),(R (zp false [18,24,29] [] 0 0 (by decide)) u30 30),Z161⟩,⟨Z927,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z927,Z927⟩,⟨(R u95 (R u87 Z1609 87) 95),(zp true [31,35,62] [] 0 0 (by decide)),(R u95 (R u87 Z1609 87) 95),(R u95 (R u87 Z1609 87) 95)⟩,⟨bk109.1.2.1.2.1,(zp false [33,39] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨(R Z299 u78 78),(zb 23 0 (by decide)),(zp false [51,54,57] [] 0 0 (by decide)),(R Z299 u78 78)⟩,⟨Z1067,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1067,Z1067⟩,⟨Z1869,(zp false [3,57] [40] 1 0 (by decide)),Z1869,Z1869⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u30 30) u92 92),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(m.conC 4 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u87 Z1197 87),(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2028,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z2028,Z2028⟩,⟨(R u56 Z2746 56),(R (zp false [6,9,29] [] 0 0 (by decide)) u30 30),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zl 58 1 [59,56,62,50,26] (by decide)),(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.1.2⟩,⟨(R Z696 u30 30),(zp true [35,41] [32] 0 1 (by decide)),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1422,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1422,Z1422⟩,⟨bk107.1.2.2.1.1,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩⟩,⟨⟨Z182,(zb 6 4 (by decide)),(R (zp false [20,29,57] [] 0 0 (by decide)) u30 30),Z182⟩,⟨Z970,(zp true [7,37,38] [] 0 0 (by decide)),Z970,Z970⟩,⟨(R u95 Z1659 95),(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1659 95),(R u95 Z1659 95)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [53,54] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z341,(zb 28 0 (by decide)),Z341,Z341⟩,⟨Z1111,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1111,Z1111⟩,⟨bk45.1.1.2.2.1,(zp false [5,33] [46] 0 1 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z483,(m.conC 3 (by decide)),Z483,Z483⟩,⟨Z1239,(zp true [14,31,35] [] 0 0 (by decide)),Z1239,Z1239⟩,⟨Z2058,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),Z2058,Z2058⟩,⟨(R u56 Z2795 56),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,bk45.2.2.2.2.1.2,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),bk65.1.2.1.2.2.1⟩,⟨Z812,(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),Z812,Z812⟩,⟨(R (R Z1489 u30 30) u31 31),(R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1489 u30 30) u31 31),(R (R Z1489 u30 30) u31 31)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 11 3 (by decide)),(zp false [23,51,57] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1000,(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1000,Z1000⟩,⟨Z1769,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1769,Z1769⟩,⟨bk49.1.1.1.2.1,(zp false [3,6,23] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z369,(zb 35 0 (by decide)),Z369,Z369⟩,⟨Z1136,(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1136,Z1136⟩,⟨Z1965,(zp false [6,24] [40] 1 0 (by decide)),Z1965,Z1965⟩,⟨(R u56 Z2647 56),(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u30 30),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 62 3 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1301,(zp true [19,25,35] [] 0 0 (by decide)),Z1301,Z1301⟩,⟨Z2084,(zp false [17,51] [40] 1 0 (by decide)),Z2084,Z2084⟩,⟨(R u64 (R u56 Z2848 56) 64),(zp false [9,24,39] [] 0 0 (by decide)),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R u64 (zu 63 0 [62,59,31] (by decide)) 64),(zp false [17,23,51] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,14,59] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1556,(zp true [26,59,62] [] 0 0 (by decide)),Z1556,Z1556⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩⟩,⟨⟨Z267,(zb 17 2 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u30 30),Z267⟩,⟨Z1027,(zp true [11,21,26] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,20] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z391,(zb 41 0 (by decide)),Z391,Z391⟩,⟨(R u95 (R u87 Z1179 87) 95),(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),(R u95 (R u87 Z1179 87) 95),(R u95 (R u87 Z1179 87) 95)⟩,⟨Z1988,(zp false [9,20] [46] 0 1 (by decide)),Z1988,Z1988⟩,⟨bk49.2.1.2.2.2.2,(zp false [5,23,54] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1330 u30 30),(R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [18,29] [46] 0 1 (by decide)) u30 30),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),(R u1 Z18 1)⟩,⟨bk109.1.1.1.2.1,(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1385 u31 31),(zp true [21,35,41] [] 0 0 (by decide)),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨bk43.1.2.2.1.1,(zp false [20,33] [46] 0 1 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩⟩,⟨⟨Z165,(zb 3 0 (by decide)),(R (zp false [18,29,39] [] 0 0 (by decide)) u30 30),Z165⟩,⟨Z933,(zp true [7,31,35] [] 0 0 (by decide)),Z933,Z933⟩,⟨(R u95 (R u87 Z1613 87) 95),(zp true [31,38,41] [] 0 0 (by decide)),(R u95 (R u87 Z1613 87) 95),(R u95 (R u87 Z1613 87) 95)⟩,⟨Z2329,(zp false [33,54] [40] 1 0 (by decide)),Z2329,Z2329⟩⟩,⟨⟨Z309,(zb 24 0 (by decide)),Z309,Z309⟩,⟨(R u87 Z1072 87),(zp true [11,31,37] [] 0 0 (by decide)),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1877,(zp false [5,17] [46] 0 1 (by decide)),Z1877,Z1877⟩,⟨bk113.1.2.2.1.1,(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(m.conC 10 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1218,(zp true [14,21,47] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z2044,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),Z2044,Z2044⟩,⟨Z2770,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u30 30),Z2770,Z2770⟩⟩⟩,⟨⟨⟨Z35,(R u64 (zu 59 0 [57,63,27] (by decide)) 64),(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),Z35⟩,⟨(R (R Z747 u16 16) u31 31),(zp true [37,41] [16] 1 0 (by decide)),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1426,(zp true [25,26,59] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨bk107.1.2.1.2.2.2,(zp false [23,33] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩⟩,⟨⟨Z187,(zb 7 3 (by decide)),(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),Z187⟩,⟨Z986,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z986,Z986⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [54,57] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨(R u87 Z345 87),(m.conC 5 (by decide)),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1124,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1124,Z1124⟩,⟨bk109.1.1.2.1.1,(zp false [5,54] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.1.2.2.1,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z495,(zb 57 2 (by decide)),Z495,Z495⟩,⟨Z1254,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1254,Z1254⟩,⟨Z2062,(zp false [17,20] [46] 0 1 (by decide)),Z2062,Z2062⟩,⟨(R u87 Z2829 87),(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,bk109.2.2.2.2.2.1,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk65.1.2.1.2.2.2⟩,⟨Z822,(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),Z822,Z822⟩,⟨(R u95 Z1494 95),(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨bk107.2.1.2.2.1.1,(zp false [24,39] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 13 2 (by decide)),(R (zp false [24,29,54] [] 0 0 (by decide)) u30 30),bk65.2.2.1.1.2.2⟩,⟨Z1004,(zp true [11,14,59] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1778,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1778,Z1778⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨(R Z377 u16 16),(zb 35 5 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1140,(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1140,Z1140⟩,⟨Z1972,(R (zp false [6,29] [46] 0 1 (by decide)) u30 30),Z1972,Z1972⟩,⟨Z2664,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),Z2664,Z2664⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1306,(zp true [19,26,31] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2093,(zp false [17,54] [40] 1 0 (by decide)),Z2093,Z2093⟩,⟨(R u56 Z2852 56),(R (zp false [9,29,53] [] 0 0 (by decide)) u30 30),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R u64 (R u56 (zu 63 0 [59,55,47] (by decide)) 56) 64),(R (R (zp false [17,27,29] [] 0 0 (by decide)) u30 30) u92 92),bk65.2.1.1.1.2.1⟩,⟨Z894,(zp true [7,19,37] [] 0 0 (by decide)),Z894,Z894⟩,⟨(R (R Z1570 u78 78) u126 126),(R (R (zp true [28,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u45 Z2312 45),(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z273,(zb 18 0 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u30 30),Z273⟩,⟨(R Z1036 u92 92),(zp true [11,21,59] [] 0 0 (by decide)),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1837,(zp false [3,24] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z395,(zb 41 4 (by decide)),Z395,Z395⟩,⟨(R u95 (R u87 Z1183 87) 95),(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),(R u95 (R u87 Z1183 87) 95),(R u95 (R u87 Z1183 87) 95)⟩,⟨Z1992,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z1992,Z1992⟩,⟨bk113.2.2.1.2.1,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z592,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),Z592,Z592⟩,⟨Z1341,(R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1341,Z1341⟩,⟨Z2172,(zp false [18,39] [46] 0 1 (by decide)),Z2172,Z2172⟩,⟨Z2962,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),Z2962,Z2962⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,bk43.2.2.2.2.2.1,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.1⟩,⟨bk109.1.1.1.2.2.1,(zp true [31,35] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1414,(R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1414,Z1414⟩,⟨(R u43 Z2225 43),(zp false [20,51] [46] 0 1 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z173,(zb 3 5 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u30 30),Z173⟩,⟨(R Z957 u23 23),(zp true [7,31,59] [] 0 0 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u95 Z1617 95),(R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨bk45.2.1.2.2.1,(zp false [39,54] [40] 1 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨(R Z326 u23 23),(zb 24 5 (by decide)),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1096,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1096,Z1096⟩,⟨Z1883,(zp false [5,20] [46] 0 1 (by decide)),Z1883,Z1883⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u30 30),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z460,(zb 51 0 (by decide)),Z460,Z460⟩,⟨(R Z1222 u23 23),(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2049,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u30 30),Z2049,Z2049⟩,⟨(R Z2783 u120 120),(zp false [6,23,39] [] 0 0 (by decide)),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zu 59 1 [57,51,43] (by decide)),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u30 30),bk1.1.2.1.2.1.1⟩,⟨(R u95 Z753 95),(R (R (zp true [38,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u95 Z753 95),(R u95 Z753 95)⟩,⟨Z1431,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1431,Z1431⟩,⟨bk43.2.1.2.1.2.2,(zp false [23,51] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩⟩,⟨⟨Z191,(zb 9 0 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u30 30),Z191⟩,⟨Z992,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z992,Z992⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2476,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z2476,Z2476⟩⟩,⟨⟨Z354,(zb 31 4 (by decide)),Z354,Z354⟩,⟨Z1128,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1128,Z1128⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.1.1.2.1,(zp false [5,9,51] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z505,(m.conC 2 (by decide)),Z505,Z505⟩,⟨Z1275,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1275,Z1275⟩,⟨Z2067,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z2067,Z2067⟩,⟨(R u87 Z2833 87),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.2.1⟩,⟨(R Z826 u78 78),(zp true [7,11,59] [] 0 0 (by decide)),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1500,(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1500,Z1500⟩,⟨bk107.2.1.2.2.1.2,(zp false [24,54] [40] 1 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 14 0 (by decide)),(R (R (zp false [27,29,51] [] 0 0 (by decide)) u30 30) u92 92),bk65.2.2.1.1.1⟩,⟨Z1008,(zp true [11,19,31] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1782,(zp false [3,5] [46] 0 1 (by decide)),Z1782,Z1782⟩,⟨(R u49 Z2505 49),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z381,(zb 37 2 (by decide)),Z381,Z381⟩,⟨Z1144,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1144,Z1144⟩,⟨Z1979,(zp false [6,54] [40] 1 0 (by decide)),Z1979,Z1979⟩,⟨Z2674,(zp false [5,17,53] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1311,(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1311,Z1311⟩,⟨(R Z2099 u120 120),(zp false [18,20] [40] 1 0 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u56 Z2856 56),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨Z148,(zb 0 0 (by decide)),(R (zp false [17,29,51] [] 0 0 (by decide)) u30 30),Z148⟩,⟨Z907,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z907,Z907⟩,⟨(R u95 Z1601 95),(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨bk109.2.1.1.1.1,(R (zp false [29,39] [40] 1 0 (by decide)) u30 30),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨Z285,(zb 18 4 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u30 30),Z285⟩,⟨(R Z1040 u92 92),(zp true [11,25,35] [] 0 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1852,(zp false [3,33] [40] 1 0 (by decide)),Z1852,Z1852⟩,⟨(R u113 Z2521 113),(zp false [3,18,51] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z399,(zb 42 2 (by decide)),Z399,Z399⟩,⟨(R u87 Z1187 87),(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1996,(zp false [9,33] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨bk113.2.2.2.1.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u30 30),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z609,(zp true [19,31] [32] 0 1 (by decide)),Z609,Z609⟩,⟨Z1351,(R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1351,Z1351⟩,⟨Z2178,(zp false [18,53] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨(R Z2971 u62 62),(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,bk107.2.2.2.1.2.1,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),bk65.1.1.1.2.2.2⟩,⟨(R (R Z692 u16 16) u30 30),(R (R (zp true [31,61] [16] 0 0 (by decide)) u62 62) u126 126),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1418,(zp true [21,41,59] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk107.2.1.1.1.1,(zp false [20,54] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩⟩,⟨⟨Z177,(zb 5 4 (by decide)),(R (zp false [20,29,39] [] 0 0 (by decide)) u30 30),Z177⟩,⟨(R Z962 u23 23),(zp true [7,35,38] [] 0 0 (by decide)),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u64 Z1643 64),(zp true [31,59,62] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk109.2.1.2.2.2.2,(zp false [51,53] [46] 0 1 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨(R u87 Z334 87),(zb 26 2 (by decide)),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1102,(zp true [11,35,62] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1887,(zp false [5,24] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z472,(zb 53 0 (by decide)),Z472,Z472⟩,⟨(R u87 Z1232 87),(zp true [14,28,47] [] 0 0 (by decide)),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2053,(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),Z2053,Z2053⟩,⟨Z2787,(R (zp false [6,29,51] [] 0 0 (by decide)) u30 30),Z2787,Z2787⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92),(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u30 30),bk1.1.2.2.1.2.2⟩,⟨Z808,(zp true [41,62] [32] 0 1 (by decide)),Z808,Z808⟩,⟨Z1437,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1437,Z1437⟩,⟨bk43.2.1.2.2.2.1,(zp false [23,54] [46] 0 1 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 9 5 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u30 30),bk1.2.2.1.2.1.2⟩,⟨Z996,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z996,Z996⟩,⟨Z1754,(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1754,Z1754⟩,⟨(R Z2484 u128 128),(zp false [3,5,51] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z360,(zb 33 2 (by decide)),Z360,Z360⟩,⟨Z1132,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1132,Z1132⟩,⟨Z1956,(zp false [6,18] [46] 0 1 (by decide)),Z1956,Z1956⟩,⟨Z2626,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z2626,Z2626⟩⟩,⟨⟨Z509,(m.conC 7 (by decide)),Z509,Z509⟩,⟨Z1281,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1281,Z1281⟩,⟨Z2077,(zp false [17,33] [40] 1 0 (by decide)),Z2077,Z2077⟩,⟨(R u56 Z2843 56),(R (zp false [9,20,29] [] 0 0 (by decide)) u30 30),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R u95 (zu 62 1 [60,54,30] (by decide)) 95),(R (zp false [17,20,29] [] 0 0 (by decide)) u30 30),bk1.2.1.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1517,(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1517,Z1517⟩,⟨bk45.1.2.2.2.1,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨Z258,(zb 14 4 (by decide)),(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),Z258⟩,⟨Z1019,(zp true [11,19,59] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨bk43.1.1.2.2.1.1,(zp false [3,17] [40] 1 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z385,(zb 38 1 (by decide)),Z385,Z385⟩,⟨(R u87 Z1175 87),(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1984,(zp false [9,17] [46] 0 1 (by decide)),Z1984,Z1984⟩,⟨(R Z2679 u120 120),(zp false [5,20,53] [] 0 0 (by decide)),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z565,(R (R (zp true [11,61] [32] 0 0 (by decide)) u62 62) u126 126),Z565,Z565⟩,⟨Z1321,(zp true [19,31,59] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [18,24] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u64 (R u56 Z2860 56) 64),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u30 30),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩⟩,⟨⟨⟨Z156,(zb 0 2 (by decide)),(R (zp false [18,20,29] [] 0 0 (by decide)) u30 30),Z156⟩,⟨Z922,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z922,Z922⟩,⟨(R u95 Z1605 95),(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨bk109.2.1.1.1.2,(R (zp false [29,53] [46] 0 1 (by decide)) u30 30),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩⟩,⟨⟨(R Z295 u78 78),(zb 20 2 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),(R Z295 u78 78)⟩,⟨Z1062,(zp true [11,25,62] [] 0 0 (by decide)),Z1062,Z1062⟩,⟨Z1859,(zp false [3,53] [40] 1 0 (by decide)),Z1859,Z1859⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u30 30),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z405,(zb 44 1 (by decide)),Z405,Z405⟩,⟨(R u95 (R u87 Z1191 87) 95),(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),(R u95 (R u87 Z1191 87) 95),(R u95 (R u87 Z1191 87) 95)⟩,⟨Z2018,(zp false [9,53] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨bk113.2.1.2.2.2.1,(zp false [5,33,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1355 u92 92),(R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2203,(zp false [18,57] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨Z2986,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),Z2986,Z2986⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (zl 57 1 [56,59,61,49,25] (by decide)) u126 126),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk1.1.1.2.1.2.2⟩,⟨bk45.1.1.1.1.2.1,(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1362,(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1362,Z1362⟩,⟨bk43.2.1.1.1.1,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩⟩,⟨⟨Z162,(zb 0 5 (by decide)),(R (R (zp false [18,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z162⟩,⟨Z930,(zp true [7,26,62] [] 0 0 (by decide)),Z930,Z930⟩,⟨(R u95 Z1610 95),(zp true [31,37,41] [] 0 0 (by decide)),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨bk109.1.2.1.1.2,(zp false [33,51] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z300,(zb 23 1 (by decide)),(zp false [53,54,57] [] 0 0 (by decide)),Z300⟩,⟨(R Z1068 u23 23),(zp true [11,26,62] [] 0 0 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1873,(zp false [5,6] [46] 0 1 (by decide)),Z1873,Z1873⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 47 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1201,(zp true [14,19,35] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2032,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z2032,Z2032⟩,⟨(R u56 Z2747 56),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(m.sepC 59 (by decide)),(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.2.2⟩,⟨(R (R Z697 u16 16) u30 30),(R (R (zp true [35,61] [16] 1 0 (by decide)) u62 62) u126 126),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1423,(zp true [25,26,31] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩⟩,⟨⟨Z184,(zb 7 0 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),Z184⟩,⟨(R u87 Z979 87),(zp true [7,37,59] [] 0 0 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1665,(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1665,Z1665⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [53,54] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨(R u87 Z342 87),(zb 28 1 (by decide)),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1114,(zp true [11,41,59] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨bk45.1.1.2.2.2.1,(zp false [5,51] [40] 1 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,6,23] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z484,(zb 54 5 (by decide)),Z484,Z484⟩,⟨Z1241,(zp true [14,31,38] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨(R u56 Z2059 56),(zp false [17,18] [40] 1 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R Z2813 u23 23),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,bk45.2.2.1.2.2.2,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),bk65.1.2.1.1.2.2⟩,⟨Z813,(zp true [47,62] [32] 0 1 (by decide)),Z813,Z813⟩,⟨(R (R Z1490 u30 30) u31 31),(R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1490 u30 30) u31 31),(R (R Z1490 u30 30) u31 31)⟩,⟨bk43.2.2.1.1.1,(R (zp false [24,29] [40] 1 0 (by decide)) u30 30),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 11 5 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),bk1.2.2.1.1.1⟩,⟨Z1001,(zp true [11,14,19] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1772,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1772,Z1772⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u30 30),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z372,(zb 35 1 (by decide)),Z372,Z372⟩,⟨Z1137,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1137,Z1137⟩,⟨Z1966,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),Z1966,Z1966⟩,⟨Z2652,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z2652,Z2652⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 62 4 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1302,(zp true [19,25,41] [] 0 0 (by decide)),Z1302,Z1302⟩,⟨Z2086,(zp false [17,51] [46] 0 1 (by decide)),Z2086,Z2086⟩,⟨(R u64 (R u56 Z2849 56) 64),(R (R (zp false [9,27,29] [] 0 0 (by decide)) u30 30) u92 92),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R u64 (R u56 (zu 63 0 [62,55,47] (by decide)) 56) 64),(zp false [17,23,53] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R Z1567 u126 126),(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1567 u126 126),(R Z1567 u126 126)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨Z268,(zb 17 3 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u30 30),Z268⟩,⟨Z1028,(zp true [11,21,37] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,20] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.1.2.1.1,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z392,(zb 41 1 (by decide)),Z392,Z392⟩,⟨(R u87 Z1180 87),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1989,(zp false [9,23] [40] 1 0 (by decide)),Z1989,Z1989⟩,⟨bk49.2.2.1.2.1,(R (zp false [5,24,29] [] 0 0 (by decide)) u30 30),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1338,(zp true [19,35,62] [] 0 0 (by decide)),Z1338,Z1338⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [18,33] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2946,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (zl 57 1 [59,61,49,41,25] (by decide)) u126 126),(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),bk65.1.1.1.1.2.1⟩,⟨bk109.1.1.1.1.2,(zp true [26,62] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R Z1386 u31 31),(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨bk43.1.2.1.2.2.2,(zp false [20,39] [40] 1 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩⟩,⟨⟨Z166,(zb 3 1 (by decide)),(R (zp false [18,29,51] [] 0 0 (by decide)) u30 30),Z166⟩,⟨Z934,(zp true [7,31,37] [] 0 0 (by decide)),Z934,Z934⟩,⟨(R u95 Z1614 95),(zp true [31,38,47] [] 0 0 (by decide)),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨bk45.2.2.1.1.2.1,(zp false [39,51] [40] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z318,(zb 24 1 (by decide)),Z318,Z318⟩,⟨(R u87 Z1084 87),(zp true [11,31,38] [] 0 0 (by decide)),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1879,(zp false [5,18] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u30 30),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 48 2 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u56 Z1219 56),(zp true [14,21,59] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2046,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),Z2046,Z2046⟩,⟨Z2779,(R (zp false [6,17,29] [] 0 0 (by decide)) u30 30),Z2779,Z2779⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zu 59 0 [57,51,27] (by decide)),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),bk1.1.2.1.2.1.2⟩,⟨(R (R Z748 u16 16) u31 31),(zp true [37,41] [32] 0 1 (by decide)),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1427,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1427,Z1427⟩,⟨bk107.1.2.1.2.2.1,(zp false [23,33] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩⟩,⟨⟨Z188,(zb 7 5 (by decide)),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Z188⟩,⟨Z989,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z989,Z989⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [35,59,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [54,57] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨(R u87 Z346 87),(zb 31 0 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1125,(zp true [11,59,62] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨bk109.1.1.2.2.1,(zp false [5,54] [46] 0 1 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,9,18] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z499,(zb 57 3 (by decide)),Z499,Z499⟩,⟨Z1255,(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1255,Z1255⟩,⟨(R u56 Z2063 56),(zp false [17,23] [46] 0 1 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2830,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),Z2830,Z2830⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,bk109.2.2.2.2.1,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),bk65.1.2.2.1.1⟩,⟨Z823,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z823,Z823⟩,⟨(R u95 Z1495 95),(zp true [26,31,37] [] 0 0 (by decide)),(R u95 Z1495 95),(R u95 Z1495 95)⟩,⟨bk107.2.1.2.1.1,(zp false [24,51] [40] 1 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 13 3 (by decide)),(R (zp false [24,29,57] [] 0 0 (by decide)) u30 30),bk65.2.2.1.2.1.1⟩,⟨Z1005,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z1005,Z1005⟩,⟨Z1779,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1779,Z1779⟩,⟨bk49.1.1.2.1.1,(zp false [3,9,51] [] 0 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩⟩,⟨⟨(R Z378 u16 16),(zb 36 5 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1141,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1141,Z1141⟩,⟨Z1973,(zp false [6,39] [46] 0 1 (by decide)),Z1973,Z1973⟩,⟨Z2668,(zp false [5,17,20] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,31] [16] 1 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1307,(zp true [19,26,37] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨(R Z2096 u120 120),(zp false [17,54] [46] 0 1 (by decide)),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u56 Z2853 56),(R (zp false [9,29,54] [] 0 0 (by decide)) u30 30),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R u64 (R u56 (zu 63 0 [59,55,31] (by decide)) 56) 64),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),bk65.2.1.1.1.2.2⟩,⟨Z904,(zp true [7,19,38] [] 0 0 (by decide)),Z904,Z904⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩⟩,⟨⟨Z276,(zb 18 1 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u30 30),Z276⟩,⟨(R Z1037 u92 92),(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1841,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z1841,Z1841⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z396,(zb 41 5 (by decide)),Z396,Z396⟩,⟨(R u87 Z1184 87),(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1993,(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),Z1993,Z1993⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z593,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z593,Z593⟩,⟨Z1342,(zp true [19,38,47] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨Z2175,(zp false [18,51] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨Z2966,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u30 30),Z2966,Z2966⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,bk107.2.2.2.2.1.1,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.2.2⟩,⟨(R Z665 u78 78),(zp true [31,37] [32] 0 1 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1415,(zp true [21,37,62] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨bk107.1.2.2.2.2.1,(zp false [20,53] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩⟩,⟨⟨Z174,(zb 5 0 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),Z174⟩,⟨(R Z958 u23 23),(R (R (zp true [7,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u95 (R u87 Z1618 87) 95),(zp true [31,47,59] [] 0 0 (by decide)),(R u95 (R u87 Z1618 87) 95),(R u95 (R u87 Z1618 87) 95)⟩,⟨bk45.2.1.2.1.2.2,(zp false [39,54] [46] 0 1 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨Z328,(zb 25 4 (by decide)),Z328,Z328⟩,⟨Z1098,(zp true [11,31,62] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1884,(zp false [5,23] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨bk113.1.2.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z466,(zb 51 1 (by decide)),Z466,Z466⟩,⟨(R u87 Z1228 87),(zp true [14,26,47] [] 0 0 (by decide)),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2050,(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),Z2050,Z2050⟩,⟨(R (R Z2784 u120 120) u126 126),(R (zp false [6,24,29] [] 0 0 (by decide)) u30 30),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u30 30),bk1.1.2.2.1.2.1⟩,⟨(R u95 Z756 95),(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u95 Z756 95),(R u95 Z756 95)⟩,⟨Z1432,(zp true [25,35,59] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk43.2.1.2.1.2.1,(zp false [23,53] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨Z192,(zb 9 2 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u30 30),Z192⟩,⟨Z993,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z993,Z993⟩,⟨Z1731,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1731,Z1731⟩,⟨Z2479,(zp false [3,5,23] [] 0 0 (by decide)),Z2479,Z2479⟩⟩,⟨⟨Z356,(m.conC 11 (by decide)),Z356,Z356⟩,⟨Z1129,(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1129,Z1129⟩,⟨Z1939,(zp false [6,17] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,9,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z506 u78 78),(m.conC 8 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1276,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1276,Z1276⟩,⟨(R u56 Z2068 56),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R Z2834 u120 120),(R (zp false [9,17,29] [] 0 0 (by decide)) u30 30),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩,⟨⟨⟨Z87,(m.sepC 62 (by decide)),(R (zp false [17,18,29] [] 0 0 (by decide)) u30 30),Z87⟩,⟨(R Z827 u78 78),(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1501,(zp true [26,35,62] [] 0 0 (by decide)),Z1501,Z1501⟩,⟨bk107.2.1.1.2.2.2,(zp false [24,57] [40] 1 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩⟩,⟨⟨Z244,(zb 14 1 (by decide)),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u30 30) u92 92),Z244⟩,⟨Z1009,(zp true [11,19,35] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1784,(zp false [3,6] [46] 0 1 (by decide)),Z1784,Z1784⟩,⟨bk113.1.1.1.2.1,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z382,(zb 37 3 (by decide)),Z382,Z382⟩,⟨Z1145,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1145,Z1145⟩,⟨Z1981,(zp false [6,54] [46] 0 1 (by decide)),Z1981,Z1981⟩,⟨(R Z2675 u120 120),(R (zp false [5,18,29] [] 0 0 (by decide)) u30 30),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,31] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1315,(R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1315,Z1315⟩,⟨(R Z2100 u120 120),(zp false [18,20] [46] 0 1 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u64 (R u56 Z2857 56) 64),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩⟩,⟨⟨⟨Z149,(m.conC 0 (by decide)),(R (zp false [17,29,53] [] 0 0 (by decide)) u30 30),Z149⟩,⟨Z908,(zp true [7,19,62] [] 0 0 (by decide)),Z908,Z908⟩,⟨(R u95 Z1602 95),(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨bk109.1.2.2.1.2,(R (zp false [29,51] [40] 1 0 (by decide)) u30 30),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨Z289,(zb 18 5 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u30 30),Z289⟩,⟨(R Z1041 u92 92),(zp true [11,25,41] [] 0 0 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1853,(zp false [3,39] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨Z2522,(R (zp false [3,20,29] [] 0 0 (by decide)) u30 30),Z2522,Z2522⟩⟩,⟨⟨Z400,(zb 42 3 (by decide)),Z400,Z400⟩,⟨(R u95 (R u87 Z1188 87) 95),(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),(R u95 (R u87 Z1188 87) 95),(R u95 (R u87 Z1188 87) 95)⟩,⟨Z2000,(zp false [9,39] [40] 1 0 (by decide)),Z2000,Z2000⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [5,29,53] [] 0 0 (by decide)) u30 30),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [19,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1352,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1352,Z1352⟩,⟨Z2200,(zp false [18,54] [40] 1 0 (by decide)),Z2200,Z2200⟩,⟨(R Z2972 u62 62),(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,bk107.2.2.2.2.2.2,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u30 30),bk65.1.1.2.1.1⟩,⟨(R Z693 u16 16),(R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1419,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1419,Z1419⟩,⟨bk107.1.2.2.2.1.1,(zp false [20,57] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩⟩,⟨⟨Z178,(zb 5 5 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u30 30),Z178⟩,⟨(R u87 Z967 87),(zp true [7,35,59] [] 0 0 (by decide)),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31)⟩,⟨bk109.2.1.2.2.1,(zp false [51,54] [40] 1 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z335,(zb 26 4 (by decide)),Z335,Z335⟩,⟨Z1105,(zp true [11,37,41] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1888,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z1888,Z1888⟩,⟨bk113.1.2.1.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z475,(zb 53 2 (by decide)),Z475,Z475⟩,⟨(R u87 Z1233 87),(zp true [14,28,59] [] 0 0 (by decide)),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u56 Z2055 56),(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2789 56),(R (zp false [6,29,53] [] 0 0 (by decide)) u30 30),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) u128 128),(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u30 30),bk1.1.2.2.2.1.1⟩,⟨Z809,(R (R (zp true [47,61] [16] 0 0 (by decide)) u62 62) u126 126),Z809,Z809⟩,⟨Z1439,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1439,Z1439⟩,⟨bk43.2.1.2.2.2.2,(zp false [23,57] [40] 1 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.1,(zb 11 0 (by decide)),(zp false [23,33,51] [] 0 0 (by decide)),bk1.2.2.1.1.2.1⟩,⟨Z997,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z997,Z997⟩,⟨Z1755,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1755,Z1755⟩,⟨(R Z2485 u128 128),(zp false [3,5,53] [] 0 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z363,(zb 33 3 (by decide)),Z363,Z363⟩,⟨Z1133,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1133,Z1133⟩,⟨Z1959,(zp false [6,20] [40] 1 0 (by decide)),Z1959,Z1959⟩,⟨Z2628,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z2628,Z2628⟩⟩,⟨⟨(R Z510 u78 78),(m.conC 6 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1283,(zp true [19,21,41] [] 0 0 (by decide)),Z1283,Z1283⟩,⟨Z2079,(zp false [17,33] [46] 0 1 (by decide)),Z2079,Z2079⟩,⟨(R u56 Z2844 56),(R (zp false [9,23,29] [] 0 0 (by decide)) u30 30),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128),(zp false [17,20,53] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1546,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1546,Z1546⟩,⟨bk45.2.1.1.1.1,(R (zp false [27,33] [46] 0 1 (by decide)) u92 92),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨Z261,(zb 14 5 (by decide)),(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),Z261⟩,⟨Z1021,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z1021,Z1021⟩,⟨bk43.1.1.2.2.2.2,(zp false [3,17] [46] 0 1 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z386,(zb 38 2 (by decide)),Z386,Z386⟩,⟨(R u95 (R u87 Z1176 87) 95),(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),(R u95 (R u87 Z1176 87) 95),(R u95 (R u87 Z1176 87) 95)⟩,⟨Z1985,(zp false [9,18] [40] 1 0 (by decide)),Z1985,Z1985⟩,⟨(R Z2680 u120 120),(R (zp false [5,23,29] [] 0 0 (by decide)) u30 30),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z573,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),Z573,Z573⟩,⟨Z1322,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1322,Z1322⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨bk49.2.2.2.1.1,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z158,(m.conC 2 (by decide)),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),Z158⟩,⟨Z923,(zp true [7,25,62] [] 0 0 (by decide)),Z923,Z923⟩,⟨(R u95 (R u87 Z1606 87) 95),(zp true [31,35,37] [] 0 0 (by decide)),(R u95 (R u87 Z1606 87) 95),(R u95 (R u87 Z1606 87) 95)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [29,54] [40] 1 0 (by decide)) u30 30),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z296,(zb 20 3 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),Z296⟩,⟨(R Z1063 u23 23),(zp true [11,26,31] [] 0 0 (by decide)),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1862,(zp false [3,53] [46] 0 1 (by decide)),Z1862,Z1862⟩,⟨bk49.1.2.1.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z406,(zb 44 3 (by decide)),Z406,Z406⟩,⟨(R u95 (R u87 Z1192 87) 95),(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u95 (R u87 Z1192 87) 95),(R u95 (R u87 Z1192 87) 95)⟩,⟨Z2020,(zp false [9,54] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨Z2731,(zp false [5,39,54] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R Z616 u92 92),(zp true [25,31] [32] 0 1 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1356 u92 92),(zp true [21,25,37] [] 0 0 (by decide)),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2204,(zp false [20,23] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨Z2987,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u30 30),Z2987,Z2987⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
