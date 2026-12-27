import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s27368 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214598701072) (lf 57349) (lf 57349)) (node (lf 1044931881915957412) (lf 7379472335485979164702) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128106595147973) (lf 1062977069569114216) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175177963) (lf 114361021104176) (lf 16175177963) (lf 16175177963))) (node (node (lf 92919001325701) (lf 1144021519279570988) (lf 92919001325701) (lf 92919001325701)) (node (lf 8707655931444491223180) (lf 1080963977670688812) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132506252353743) (lf 8707709954294892953608) (lf 132506252353743) (lf 132506252353743)) (node (lf 16846332147) (lf 8707664933691781955620) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187857) (lf 83572548403216) (lf 1187857) (lf 1187857)) (node (lf 499763) (lf 8855337977568157040698) (lf 499763) (lf 499763)) (node (lf 15101272217) (lf 9002803818478277361676) (lf 15101272217) (lf 15101272217)) (node (lf 141304358904001) (lf 8707800044979138199594) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1532059) (lf 102265856917562) (lf 1532059) (lf 1532059)) (node (lf 174830805049402) (lf 140751649472524) (lf 174830805049402) (lf 174830805049402)) (node (lf 7315726437) (lf 6272631656766815633428) (lf 7315726437) (lf 7315726437)) (node (lf 3457359) (lf 9003074060844199149628) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597587) (lf 12886147107) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 8855392005370522796062) (lf 12550758539) (lf 12550758539)) (node (lf 1663051) (lf 8707493781512778776584) (lf 1663051) (lf 1663051)) (node (lf 140203907735759) (lf 127555966140476) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5033517067) (lf 1008913531397734458) (lf 5033517067) (lf 5033517067)) (node (lf 12819193999) (lf 1144019870012129324) (lf 12819193999) (lf 12819193999)) (node (lf 1728707) (lf 6051198665889813790732) (lf 1728707) (lf 1728707)) (node (lf 16443539668) (lf 8560226089090658467876) (lf 16443539668) (lf 16443539668))) (node (node (lf 114908697059465) (lf 819749699845455888) (lf 114908697059465) (lf 114908697059465)) (node (lf 4093943829) (lf 109964048695368) (lf 4093943829) (lf 4093943829)) (node (lf 2056403) (lf 8707800028486463782924) (lf 2056403) (lf 2056403)) (node (lf 3293449) (lf 1153025970023153712) (lf 3293449) (lf 3293449))) (node (node (lf 10551960982613777399830) (lf 1144008873553674284) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200551866527) (lf 14161674320) (lf 140200551866527) (lf 140200551866527)) (node (lf 9003074085041038983332) (lf 6936777493816350752788) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490145) (lf 1153052360450097232) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074117765) (lf 878296495940796446) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 105565599891514) (lf 26941055082509) (lf 26941055082509)) (node (lf 129756332376204) (lf 93467615510536) (lf 129756332376204) (lf 129756332376204)) (node (lf 62129722695729) (lf 17181573200) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1206988890464952324) (lf 139650862964862) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 167133284016144) (lf 9372026947921477763116) (lf 167133284016144) (lf 167133284016144)) (node (lf 729111) (lf 114358605185036) (lf 729111) (lf 729111)) (node (lf 8389615723) (lf 7231970444888118886438) (lf 8389615723) (lf 8389615723))) (node (node (lf 7748434236364146507923) (lf 1144014370574942224) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576115755) (lf 7822347338732888768584) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826975) (lf 1153011674090078222) (lf 1826975) (lf 1826975)) (node (lf 3162407) (lf 1153052358302613552) (lf 3162407) (lf 3162407))) (node (node (lf 1351717) (lf 102264782946362) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 1062965521542905892) (lf 565315) (lf 565315)) (node (lf 13282160193960349040712) (lf 91270471270436) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375473))) (node (node (node (lf 13355835527) (lf 123156577935456) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125925) (lf 954876381975183438) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 1153011673687425032) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 7674611236765148987428) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9961593089371192508422) (lf 1080987068958376032) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 132503030833297) (lf 1008922876978135124) (lf 132503030833297) (lf 132503030833297)) (node (lf 1826967) (lf 6936723446222775697420) (lf 1826967) (lf 1826967)) (node (lf 2089087) (lf 8781442906086034505770) (lf 2089087) (lf 2089087))) (node (node (lf 10671546515) (lf 8855391997673941401616) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150620029082) (lf 1080980467123880020) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925349) (lf 1153035863346249742) (lf 1925349) (lf 1925349)) (node (lf 3522875) (lf 1153025970828460092) (lf 3522875) (lf 3522875))) (node (node (lf 100616656707719) (lf 1080977170468044878) (lf 100616656707719) (lf 100616656707719)) (node (lf 5302198343) (lf 1044957720908464176) (lf 5302198343) (lf 5302198343)) (node (lf 8255266859) (lf 129753513033766) (lf 8255266859) (lf 8255266859)) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 1008913528579162128) (lf 1138821) (lf 1138821)) (node (lf 1044931881915941000) (lf 774706005648179230) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 114912455598217) (lf 140753327775852) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175177901) (lf 134152230699056) (lf 16175177901) (lf 16175177901))) (node (node (lf 110512261177481) (lf 116561320263764) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879669927) (lf 7379535393577343860780) (lf 11879669927) (lf 11879669927)) (node (lf 16174948553) (lf 7674701293364533772296) (lf 16174948553) (lf 16174948553)) (node (lf 9224480056519836713138) (lf 7231970443788607258660) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 26939175854089) (lf 7822131135164449013776) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094058533) (lf 8855364999165921312826) (lf 4094058533) (lf 4094058533)) (node (lf 761883) (lf 1153019370537369612) (lf 761883) (lf 761883)) (node (lf 141304291786944) (lf 1153051258388316202) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 12550627467) (lf 131952670867568) (lf 12550627467) (lf 12550627467)) (node (lf 140200686117051) (lf 1099000914557960212) (lf 140200686117051) (lf 140200686117051)) (node (lf 7315693605) (lf 8707601874500905631764) (lf 7315693605) (lf 7315693605)) (node (lf 3391829) (lf 1153035866567475262) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409359877) (lf 109962102767688) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 9372026940224896368670) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 6051171642093026263048) (lf 13893197963) (lf 13893197963)) (node (lf 17114718439) (lf 17181409340) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624254603) (lf 1144021520219095098) (lf 13624254603) (lf 13624254603)) (node (lf 16040386703) (lf 900814491796176940) (lf 16040386703) (lf 16040386703)) (node (lf 64327135043605) (lf 7674512144379207122956) (lf 64327135043605) (lf 64327135043605)) (node (lf 974951) (lf 8707908128071660404772) (lf 974951) (lf 974951))) (node (node (lf 114910844559497) (lf 8264916043329066860560) (lf 114910844559497) (lf 114910844559497)) (node (lf 105015642841239) (lf 1080977173152399438) (lf 105015642841239) (lf 105015642841239)) (node (lf 2056347) (lf 8781713105571002810380) (lf 2056347) (lf 2056347)) (node (lf 3244301) (lf 8560226095687728234544) (lf 3244301) (lf 3244301))) (node (node (lf 999886538786652302) (lf 113261912719438) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325151) (lf 15839518828) (lf 17114325151) (lf 17114325151)) (node (lf 16040927463) (lf 7010609506107596963860) (lf 16040927463) (lf 16040927463)) (node (lf 3309923) (lf 1153051262549065832) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13221798021) (lf 105564056305694) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416781) (lf 113262583939150) (lf 59926672416781) (lf 59926672416781)) (node (lf 61028331806735) (lf 104462731952136) (lf 61028331806735) (lf 61028331806735)) (node (lf 13577312605488510795824) (lf 17181769832) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1155211) (lf 1080973874818842696) (lf 1155211) (lf 1155211)) (node (lf 16174686381) (lf 1008908583326974010) (lf 16174686381) (lf 16174686381)) (node (lf 974871) (lf 134149814779916) (lf 974871) (lf 974871)) (node (lf 17114816747) (lf 8781496947082539794470) (lf 17114816747) (lf 17114816747))) (node (node (lf 10268876947) (lf 837748703850086416) (lf 10268876947) (lf 10268876947)) (node (lf 94905178115550791936065562) (lf 954873080487510088) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1585320401457348696) (lf 7674638246268285353998) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326247) (lf 8560136024794692288562) (lf 3326247) (lf 3326247))) (node (node (lf 774711505958748292) (lf 116561118691412) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1613893) (lf 140751649669156) (lf 1613893) (lf 1613893)) (node (lf 132506789388457) (lf 103365099356196) (lf 132506789388457) (lf 132506789388457)) (lf 3506545))) (node (node (node (lf 1188959098322862084) (lf 105564660326444) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 103915728511141) (lf 1008922876038611028) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192783) (lf 1153014972222357512) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057660081) (lf 9002776810074652622884) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 87420906365063) (lf 1144046259834699888) (lf 87420906365063) (lf 87420906365063)) (node (lf 132504104607889) (lf 1144046258962284656) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798002143725928598) (lf 6936741460621285212172) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141304358985967) (lf 8707664936990316838954) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 12282159239) (lf 1080943083728535568) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 9372026976508780085344) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 90169885884436) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 9002893916859104002108) (lf 3547567) (lf 3547567))) (node (node (lf 8486322021408760414342) (lf 1080980469002928212) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503843527) (lf 1062972119552196658) (lf 15503843527) (lf 15503843527)) (node (lf 15906726091) (lf 97867943788586) (lf 15906726091) (lf 15906726091)) (lf 3539325)))) (node (node (node (node (lf 1138823) (lf 94568200896547) (lf 1138823) (lf 1138823)) (node (lf 10994736873683535806474) (lf 900825489194156062) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128107668971721) (lf 140753864745076) (lf 128107668971721) (lf 128107668971721)) (node (lf 69826572574799) (lf 107764085456946) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7379454313395251101828) (lf 139651064447102) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879637135) (lf 837764097012875308) (lf 11879637135) (lf 11879637135)) (node (lf 16174948497) (lf 78074720927756) (lf 16174948497) (lf 16174948497)) (node (lf 1024117) (lf 8781496945983028166692) (lf 1024117) (lf 1024117))) (node (node (lf 44531361882121) (lf 105564391735312) (lf 44531361882121) (lf 44531361882121)) (node (lf 7852154917) (lf 8855446063959214129210) (lf 7852154917) (lf 7852154917)) (node (lf 1007691) (lf 8707709956493916209164) (lf 1007691) (lf 1007691)) (node (lf 141303352131776) (lf 7231970450385677025328) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 12684796045) (lf 837764098891923500) (lf 12684796045) (lf 12684796045)) (node (lf 12953575583) (lf 14966620196) (lf 12953575583) (lf 12953575583)) (node (lf 15638241477) (lf 6936741465019331723284) (lf 15638241477) (lf 15638241477)) (node (lf 3424599) (lf 1153055658179723332) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630618117) (lf 123156242301024) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416811) (lf 954857690277511212) (lf 59926672416811) (lf 59926672416811)) (node (lf 13624713357) (lf 7010402333927667777544) (lf 13624713357) (lf 13624713357)) (node (lf 1974385) (lf 114362363281476) (lf 1974385) (lf 1974385))) (node (node (lf 11476885643) (lf 116561118781524) (lf 11476885643) (lf 11476885643)) (node (lf 1071953479747289230) (lf 8265096202707324796972) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 134704738771093) (lf 90169349013516) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783927) (lf 1153051257985663012) (lf 17114783927) (lf 17114783927))) (node (node (lf 936845489248256140) (lf 837769595913191440) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1107989974220161174) (lf 116561118462036) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8389369941) (lf 90169483231246) (lf 8389369941) (lf 8389369941)) (node (lf 3522833) (lf 1153035865627951152) (lf 3522833) (lf 3522833))) (node (node (lf 8191210140077751713934) (lf 12215058556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197744817) (lf 1004396186398179364) (lf 141300197744817) (lf 141300197744817)) (node (lf 16577847527) (lf 9002857866071852417044) (lf 16577847527) (lf 16577847527)) (node (lf 3178861) (lf 1153052362329145452) (lf 3178861) (lf 3178861)))) (node (node (node (lf 2617319431) (lf 1008913529518686238) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723149) (lf 12886278268) (lf 59927477723149) (lf 59927477723149)) (node (lf 100949364644900102929432590) (lf 130851011411976) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 141303419363565) (lf 134156391448686) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1187981) (lf 1080977173353726030) (lf 1187981) (lf 1187981)) (node (lf 12953460881) (lf 116561118937172) (lf 12953460881) (lf 12953460881)) (node (lf 1777863) (lf 6567779557548658819084) (lf 1777863) (lf 1777863)) (node (lf 1144052310303654074) (lf 1153049059096592422) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 14295441557) (lf 1008911879311720464) (lf 14295441557) (lf 14295441557)) (node (lf 138001394393267) (lf 1144024264971616328) (lf 138001394393267) (lf 138001394393267)) (node (lf 1153045214564909264) (lf 7674692289463813898254) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3260715) (lf 8707718984583891894322) (lf 3260715) (lf 3260715))) (node (node (lf 1026915284114751620) (lf 139650862874750) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11953940565910645915652) (lf 140752455024682) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1080992019110461608) (lf 129753378816036) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3424633))) (node (node (node (lf 84122371432583) (lf 954857689941966892) (lf 84122371432583) (lf 84122371432583)) (node (lf 130304812916909) (lf 1144046258022760560) (lf 130304812916909) (lf 130304812916909)) (node (lf 53331750363153) (lf 8560081958509419560968) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419117745) (lf 7231916400593078714404) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 113810124972175) (lf 100065759854608) (lf 113810124972175) (lf 113810124972175)) (node (lf 133603213631667) (lf 954868686601748538) (lf 133603213631667) (lf 133603213631667)) (node (lf 729173) (lf 8781415867995595816972) (lf 729173) (lf 729173)) (node (lf 140204578889967) (lf 8560136020396645777450) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 118757524684948) (lf 105563720712222) (lf 118757524684948) (lf 118757524684948)) (node (lf 8389107757) (lf 1004392886252634124) (lf 8389107757) (lf 8389107757)) (node (lf 1990891) (lf 97866467393556) (lf 1990891) (lf 1990891)) (node (lf 3342661) (lf 8781587031169715273788) (lf 3342661) (lf 3342661))) (node (node (lf 97318121824393) (lf 1144037460855996512) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729796874309) (lf 140752455090226) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943787) (lf 114360618450986) (lf 16040943787) (lf 16040943787)) (lf 3441023)))) (node (node (node (node (lf 1204363) (lf 12215148696) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 7600959365160463040542) (lf 11611234443) (lf 11611234443)) (node (lf 8560226109437932765320) (lf 6493884492663606050824) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175194347) (lf 17181327410) (lf 16175194347) (lf 16175194347))) (node (node (lf 1138699) (lf 900827140340645946) (lf 1138699) (lf 1138699)) (node (lf 16040468623) (lf 954868685662224428) (lf 16040468623) (lf 16040468623)) (node (lf 132506252353681) (lf 7010402336126691033100) (lf 132506252353681) (lf 132506252353681)) (node (lf 16443654372) (lf 7674728330355460833316) (lf 16443654372) (lf 16443654372))) (node (node (lf 10035389090457605750796) (lf 1008898685172187152) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 958525) (lf 927851487286640712) (lf 958525) (lf 958525)) (node (lf 1827019) (lf 1153025967607234572) (lf 1827019) (lf 1827019)) (node (lf 3350935) (lf 8781496952580097933360) (lf 3350935) (lf 3350935))) (node (node (lf 103364428988556) (lf 954857689203769388) (lf 103364428988556) (lf 103364428988556)) (node (lf 105015911309471) (lf 14966718512) (lf 105015911309471) (lf 105015911309471)) (node (lf 15906676901) (lf 6567833605142233874452) (lf 15906676901) (lf 15906676901)) (node (lf 3375457) (lf 1153049061915164752) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000343173) (lf 10939990140) (lf 10000343173) (lf 10000343173)) (node (lf 33538124898317) (lf 1144008874627416108) (lf 33538124898317) (lf 33538124898317)) (node (lf 15906513037) (lf 6936642379230459625480) (lf 15906513037) (lf 15906513037)) (node (lf 62129856913489) (lf 127557308317776) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 24740152582155) (lf 131954281570416) (lf 24740152582155) (lf 24740152582155)) (node (lf 62125695672337) (lf 8855446056262632734764) (lf 62125695672337) (lf 62125695672337)) (node (lf 1098997070630109332) (lf 97865930522636) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1693418338862825560) (lf 6936768496512700645414) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10403094675) (lf 954863186225037328) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 1144037463540351072) (lf 1531963) (lf 1531963)) (node (lf 778271) (lf 104463134605326) (lf 778271) (lf 778271)) (node (lf 3490079) (lf 1153049059767681072) (lf 3490079) (lf 3490079))) (node (node (lf 1351843) (lf 927843788020891706) (lf 1351843) (lf 1351843)) (node (lf 140750441922748) (lf 1004400584444756004) (lf 140750441922748) (lf 140750441922748)) (node (lf 1908841) (lf 1153049057888632852) (lf 1908841) (lf 1908841)) (lf 3162479))) (node (node (node (lf 11208302727) (lf 13087719592) (lf 11208302727) (lf 11208302727)) (node (lf 97318390292621) (lf 1008916278968844360) (lf 97318390292621) (lf 97318390292621)) (node (lf 8191291231262545068174) (lf 6936714436824497684488) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192074417) (lf 1153012775078117412) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11610988677) (lf 1008922877850550356) (lf 11610988677) (lf 11610988677)) (node (lf 97318390276241) (lf 139650863120510) (lf 97318390276241) (lf 97318390276241)) (node (lf 2023635) (lf 8707601870102859120652) (lf 2023635) (lf 2023635)) (node (lf 14020088513050675216444) (lf 7231916403891613597738) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10268893331) (lf 7822320286348798918672) (lf 10268893331) (lf 10268893331)) (node (lf 102816351084699) (lf 9372026966613175435342) (lf 102816351084699) (lf 102816351084699)) (node (lf 1153045214564909264) (lf 7674701296663068655630) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3178801) (lf 7231979464182001549372) (lf 3178801) (lf 3178801))) (node (node (lf 1324114368157466630) (lf 1080973871933161544) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 117111478853765) (lf 950367285326413872) (lf 117111478853765) (lf 117111478853765)) (node (lf 1080992018976014504) (lf 93469628776486) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3187075))) (node (node (node (lf 110511187370119) (lf 1080971124496269356) (lf 110511187370119) (lf 110511187370119)) (node (lf 130303739076749) (lf 900819992575541292) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206735) (lf 1153019370268934152) (lf 15101206735) (lf 15101206735)) (node (lf 9445818464107209818288) (lf 8781442902787499622436) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10671480967) (lf 927825095786348560) (lf 10671480967) (lf 10671480967)) (node (lf 1089973376620322978) (lf 1144019870951653434) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15101272277) (lf 7674638245168773726220) (lf 15101272277) (lf 15101272277)) (node (lf 9445881521099197104318) (lf 8560145027595900534826) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3959676955) (lf 1080950782188978206) (lf 3959676955) (lf 3959676955)) (node (lf 12953559213) (lf 950357387305697292) (lf 12953559213) (lf 12953559213)) (node (lf 1990819) (lf 129752305074196) (lf 1990819) (lf 1990819)) (node (lf 3457353) (lf 8781695117560772362300) (lf 3457353) (lf 3457353))) (node (node (lf 128104984289445) (lf 774711505488019486) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874249) (lf 140751649865788) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930605) (lf 17181261866) (lf 68727060930605) (lf 68727060930605)) (lf 89620399390736))))) (node (node (node (node (node (lf 90119) (lf 878304191582781456) (lf 90119) (lf 90119)) (node (lf 8560081976655523119240) (lf 7822194193255813709854) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 110514274869385) (lf 1099005866588143720) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057873069) (lf 127555160834096) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 110512261111941) (lf 107214867447866) (lf 110512261111941) (lf 110512261111941)) (node (lf 8707709976289488486540) (lf 100067101868076) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573265) (lf 8781496930589865377800) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443662515) (lf 9002812838871671652388) (lf 16443662515) (lf 16443662515))) (node (node (lf 9346855575561) (lf 1143997877900525584) (lf 9346855575561) (lf 9346855575561)) (node (lf 417829) (lf 900822188377571386) (lf 417829) (lf 417829)) (node (lf 14564270233) (lf 1153018271025725452) (lf 14564270233) (lf 14564270233)) (node (lf 141304358772929) (lf 1153035865225297962) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10671579275) (lf 12886278296) (lf 10671579275) (lf 10671579275)) (node (lf 106115691405495) (lf 140752454778892) (lf 106115691405495) (lf 106115691405495)) (node (lf 7047258181) (lf 6493992585651732906004) (lf 7047258181) (lf 7047258181)) (node (lf 3490127) (lf 1153051259596275772) (lf 3490127) (lf 3490127)))) (node (node (node (lf 7158066364012550996100) (lf 12886237336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772115115) (lf 954849990743326750) (lf 15772115115) (lf 15772115115)) (node (lf 1695947) (lf 1152998479547695112) (lf 1695947) (lf 1695947)) (node (lf 17114734831) (lf 129754989428796) (lf 17114734831) (lf 17114734831))) (node (node (lf 9597722763) (lf 1080971125435793466) (lf 9597722763) (lf 9597722763)) (node (lf 16040583339) (lf 7822320301741961707564) (lf 16040583339) (lf 16040583339)) (node (lf 1990867) (lf 6272559594774731063308) (lf 1990867) (lf 1990867)) (node (lf 2023543) (lf 8707800041680603316260) (lf 2023543) (lf 2023543))) (node (node (lf 114910844559503) (lf 6862963493724590800912) (lf 114910844559503) (lf 114910844559503)) (node (lf 7852236837) (lf 1144024269400817736) (lf 7852236837) (lf 7852236837)) (node (lf 1728667) (lf 1153035863212032012) (lf 1728667) (lf 1728667)) (node (lf 3326217) (lf 7674728336952530599984) (lf 3326217) (lf 3326217))) (node (node (lf 10551960982613777399822) (lf 102266796441658) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 14966980688) (lf 12819292319) (lf 12819292319)) (node (lf 7449944167) (lf 8707664924895688933396) (lf 7449944167) (lf 7449944167)) (node (lf 3514795) (lf 1153055658985029712) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 100066498166814) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416805) (lf 954865386858905658) (lf 59926672416805) (lf 59926672416805)) (node (lf 129755929673868) (lf 96766150443016) (lf 129755929673868) (lf 129755929673868)) (node (lf 62129722499121) (lf 129757942218856) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9731940491) (lf 139651064529022) (lf 9731940491) (lf 9731940491)) (node (lf 11879686313) (lf 1144008871808827436) (lf 11879686313) (lf 11879686313)) (node (lf 974931) (lf 127552744914956) (lf 974931) (lf 974931)) (node (lf 8389615675) (lf 7674692302657953431590) (lf 8389615675) (lf 8389615675))) (node (node (lf 1220629) (lf 864793392700669968) (lf 1220629) (lf 1220629)) (node (lf 67623924949035) (lf 927851482723237960) (lf 67623924949035) (lf 67623924949035)) (node (lf 1843297) (lf 6936723447322287325198) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 1153055656837546032) (lf 3211559) (lf 3211559))) (node (node (lf 10773348923200854310916) (lf 1144016570135068730) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1614019) (lf 1062972118612672548) (lf 1614019) (lf 1614019)) (node (lf 132506789404873) (lf 93469494558756) (lf 132506789404873) (lf 132506789404873)) (lf 3408241))) (node (node (node (lf 7305658333200028598407) (lf 837764099630121004) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915460059277) (lf 1008919577503727694) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412361) (lf 6936723444023752441864) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057856689) (lf 8560054952304818077732) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 87420906365067) (lf 123158389555296) (lf 87420906365067) (lf 87420906365067)) (node (lf 106114751733905) (lf 1080980471016194132) (lf 106114751733905) (lf 106114751733905)) (node (lf 2023623) (lf 1153012773467504652) (lf 2023623) (lf 2023623)) (node (lf 14093884496544902529118) (lf 9002803834970951778346) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12282159251) (lf 954842294161932304) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 9372026969911710318676) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990885) (lf 1153049057485979662) (lf 1990885) (lf 1990885)) (node (lf 3244351) (lf 7674728343549600366652) (lf 3244351) (lf 3244351))) (node (node (lf 12282290311) (lf 113259899224142) (lf 12282290311) (lf 12282290311)) (node (lf 13893181639) (lf 1062965522348212272) (lf 13893181639) (lf 13893181639)) (node (lf 7181262891) (lf 134151559610406) (lf 7181262891) (lf 7181262891)) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 1080971122617221136) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 105565331374110) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 140753327874156) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676909) (lf 17181311024) (lf 15906676909) (lf 15906676909))) (node (node (lf 110512261243017) (lf 123158390030432) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819243179) (lf 7822257251347178405932) (lf 12819243179) (lf 12819243179)) (node (lf 14027399313) (lf 1153025967338799112) (lf 14027399313) (lf 14027399313)) (node (lf 2007157) (lf 7674692301558441803812) (lf 2007157) (lf 2007157))) (node (node (lf 44531361898505) (lf 8264852992934283558928) (lf 44531361898505) (lf 44531361898505)) (node (lf 4094058517) (lf 927843786141843514) (lf 4094058517) (lf 4094058517)) (node (lf 680011) (lf 7231970430594467725324) (lf 680011) (lf 680011)) (node (lf 141304291655872) (lf 1153055656434892842) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 10403094669) (lf 11275534460) (lf 10403094669) (lf 10403094669)) (node (lf 12953575607) (lf 140751649538068) (lf 12953575607) (lf 12953575607)) (node (lf 6778560549) (lf 9002749779680795328532) (lf 6778560549) (lf 6778560549)) (node (lf 3424597) (lf 1153051259730493502) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483101701) (lf 113262785134670) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 100067102228524) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906513099) (lf 6272532570977943535624) (lf 15906513099) (lf 15906513099)) (node (lf 16040911055) (lf 114361960628286) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403045515) (lf 109964049014856) (lf 10403045515) (lf 10403045515)) (node (lf 16040583311) (lf 9371846803936382615596) (lf 16040583311) (lf 16040583311)) (node (lf 102762974726248130400632900) (lf 8707529812508821061644) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783987) (lf 1153049058962374692) (lf 17114783987) (lf 17114783987))) (node (node (lf 792713258540826760) (lf 8855211853688846254096) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 135802505322675) (lf 113262583578702) (lf 135802505322675) (lf 135802505322675)) (node (lf 1126021966727823514) (lf 9003074034455920082956) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3293453) (lf 8707800048277673082928) (lf 3293453) (lf 3293453))) (node (node (lf 999903581552459926) (lf 116560447602772) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9371810785588751548574) (lf 15973638254) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 16577798375) (lf 7231970434992514236436) (lf 16577798375) (lf 16577798375)) (node (lf 3211625) (lf 9003083092232709718120) (lf 3211625) (lf 3211625)))) (node (node (node (lf 7231862348606289805445) (lf 107215269904414) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 33538124849165) (lf 116561118822484) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644900102929465414) (lf 114358336749576) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488242360368) (lf 130857722298476) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11610988683) (lf 109964250021960) (lf 11610988683) (lf 11610988683)) (node (lf 12953460905) (lf 1080966177365033018) (lf 12953460905) (lf 12953460905)) (node (lf 103367511432038938879508502) (lf 17181016076) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114816699) (lf 9002857875967457067046) (lf 17114816699) (lf 17114816699))) (node (node (lf 117108257235091) (lf 900825488254631952) (lf 117108257235091) (lf 117108257235091)) (node (lf 105016045559987) (lf 9371900862525073948744) (lf 105016045559987) (lf 105016045559987)) (node (lf 1585320401457348688) (lf 1153018271159943182) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162411) (lf 8707709977384637136946) (lf 3162411) (lf 3162411))) (node (node (lf 1026915284316102818) (lf 123158188458080) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 55531042054213) (lf 140752454975524) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474212521) (lf 107763145932836) (lf 128108474212521) (lf 128108474212521)) (lf 3252619))) (node (node (node (lf 9740205138888510980100) (lf 105564659540012) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 1080980470076670036) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412305) (lf 6936768480020026228744) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303419314385) (lf 1153014974101405732) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9731956871) (lf 139651063988348) (lf 9731956871) (lf 9731956871)) (node (lf 8855301943827363070096) (lf 139650191573116) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1777753) (lf 7674611223571009454092) (lf 1777753) (lf 1777753)) (node (lf 141304358985919) (lf 1153019372550635562) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 119307280490633) (lf 9372026932528314974224) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094124077) (lf 1144046255204171888) (lf 4094124077) (lf 4094124077)) (node (lf 1990887) (lf 91269397528596) (lf 1990887) (lf 1990887)) (node (lf 3178821) (lf 1153029269363392572) (lf 3178821) (lf 3178821))) (node (node (lf 97318121824421) (lf 116558434107476) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893165191) (lf 1098994319501459506) (lf 13893165191) (lf 13893165191)) (node (lf 15906726059) (lf 103365502009386) (lf 15906726059) (lf 15906726059)) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 94568939978796) (lf 1204359) (lf 1204359)) (node (lf 90068884532266470469812234) (lf 1008911880251244574) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107132035209) (lf 5460866824533992112136) (lf 128107132035209) (lf 128107132035209)) (node (lf 13503584177088541573222) (lf 114361155321906) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 7379454317793297612932) (lf 105565599850554) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040468647) (lf 9371783753541599313964) (lf 16040468647) (lf 16040468647)) (node (lf 132506252353737) (lf 6272532573176966791180) (lf 132506252353737) (lf 132506252353737)) (node (lf 958549) (lf 9002857874867945439268) (lf 958549) (lf 958549))) (node (node (lf 44533509398541) (lf 900812294115098640) (lf 44533509398541) (lf 44533509398541)) (node (lf 7852154901) (lf 1008908579434659898) (lf 7852154901) (lf 7852154901)) (node (lf 614427) (lf 8781496932788888633356) (lf 614427) (lf 614427)) (node (lf 3187075) (lf 7674692308155511570480) (lf 3187075) (lf 3187075))) (node (node (lf 10335977612) (lf 105564660236332) (lf 10335977612) (lf 10335977612)) (node (lf 17114341567) (lf 14161362986) (lf 17114341567) (lf 17114341567)) (node (lf 15638241445) (lf 8707628896098669903892) (lf 15638241445) (lf 15638241445)) (node (lf 3359067) (lf 8707908152260916215888) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630683653) (lf 123158389784672) (lf 4630683653) (lf 4630683653)) (node (lf 33538124898341) (lf 1008900885806055468) (lf 33538124898341) (lf 33538124898341)) (node (lf 15906463885) (lf 1152999579059339272) (lf 15906463885) (lf 15906463885)) (node (lf 62129856946281) (lf 129755526299716) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624500363) (lf 116561320345684) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176731369614) (lf 8855392013067104190508) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 134704470204565) (lf 91268860657676) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 1153052357497307172) (lf 16577781943) (lf 16577781943))) (node (node (lf 936845489248256136) (lf 105565331259408) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1107986125593821334) (lf 1144030866470584404) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 794719) (lf 96766553096206) (lf 794719) (lf 794719)) (node (lf 3359007) (lf 8707908134668730171440) (lf 3359007) (lf 3359007))) (node (node (lf 303139) (lf 139650191786110) (lf 303139) (lf 303139)) (node (lf 141300197728433) (lf 950356289404665892) (lf 141300197728433) (lf 141300197728433)) (node (lf 16040911047) (lf 1153024868632461332) (lf 16040911047) (lf 16040911047)) (node (lf 3195245) (lf 1153055660864077932) (lf 3195245) (lf 3195245)))) (node (node (node (lf 2617368583) (lf 1080971123556745246) (lf 2617368583) (lf 2617368583)) (node (lf 90673421238059478307602444) (lf 139650863005822) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912858300559) (lf 134149546344456) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192107217) (lf 17181818990) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11611021453) (lf 113262784905294) (lf 11611021453) (lf 11611021453)) (node (lf 16174817457) (lf 123158188703840) (lf 16174817457) (lf 16174817457)) (node (lf 2023641) (lf 6936714439023520940044) (lf 2023641) (lf 2023641)) (node (lf 68727329366077) (lf 1153051258119880742) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14295408773) (lf 1080969473349779472) (lf 14295408773) (lf 14295408773)) (node (lf 103916399583387) (lf 8855392031758801862734) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709958062288) (lf 8560136005003482988558) (lf 123709958062288) (lf 123709958062288)) (node (lf 3309867) (lf 9003074055346641010738) (lf 3309867) (lf 3309867))) (node (node (lf 161630826807302) (lf 927851484602286152) (lf 161630826807302) (lf 161630826807302)) (node (lf 14295834821) (lf 1004400585250062384) (lf 14295834821) (lf 14295834821)) (node (lf 8855486620552901755048) (lf 130852890460196) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3449251))) (node (node (node (lf 92918464454791) (lf 954870334929666092) (lf 92918464454791) (lf 92918464454791)) (node (lf 130304007577741) (lf 139649252049020) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843385361) (lf 8707655911099364409352) (lf 62127843385361) (lf 62127843385361)) (node (lf 9445818464107210014928) (lf 7674638258362913259556) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 13892722831) (lf 837753103238774800) (lf 13892722831) (lf 13892722831)) (node (lf 133602945163411) (lf 1008911882130292794) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510288969) (lf 1153014972490792972) (lf 6510288969) (lf 6510288969)) (node (lf 140204578824383) (lf 8707709972986590625834) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 972861642219094152) (lf 900806797093830686) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115557187757) (lf 1004396184787566604) (lf 106115557187757) (lf 106115557187757)) (node (lf 1925315) (lf 103364025614356) (lf 1925315) (lf 1925315)) (node (lf 3375433) (lf 9002947960054632546364) (lf 3375433) (lf 3375433))) (node (node (lf 128104984289447) (lf 131951596896368) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535120437257) (lf 950373883201585212) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846250155) (lf 127554758180906) (lf 16846250155) (lf 16846250155)) (lf 3473791)))) (node (node (node (node (lf 1335435) (lf 13087719576) (lf 1335435) (lf 1335435)) (node (lf 15772000427) (lf 8855337962174994251806) (lf 15772000427) (lf 15772000427)) (node (lf 8560262138234951729288) (lf 6936606350433440595976) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 140203907735783) (lf 104466221613116) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1006739467) (lf 927843788759089210) (lf 1006739467) (lf 1006739467)) (node (lf 12819194023) (lf 1008911881190768684) (lf 12819194023) (lf 12819194023)) (node (lf 8855446076609906933904) (lf 7674485122781442850828) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16443654356) (lf 8560172045895129923620) (lf 16443654356) (lf 16443654356))) (node (node (lf 10035389090457605750792) (lf 1080956279210246160) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 303125) (lf 954873085050912840) (lf 303125) (lf 303125)) (node (lf 2056415) (lf 7674728317161321299980) (lf 2056415) (lf 2056415)) (node (lf 3514795) (lf 9002857881465015205936) (lf 3514795) (lf 3514795))) (node (node (lf 12617678988) (lf 1008900884732313644) (lf 12617678988) (lf 12617678988)) (node (lf 140200551866551) (lf 14161510460) (lf 140200551866551) (lf 140200551866551)) (node (lf 16443547845) (lf 8707655917696434176020) (lf 16443547845) (lf 16443547845)) (node (lf 3408225) (lf 8781713142954398154832) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074084997) (lf 13087473788) (lf 11074084997) (lf 11074084997)) (node (lf 59927477723179) (lf 12886393000) (lf 59927477723179) (lf 59927477723179)) (node (lf 15906414733) (lf 1153002877594271752) (lf 15906414733) (lf 15906414733)) (node (lf 62129856913457) (lf 129756331606096) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9887652990688889487364) (lf 131954483134576) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 167129056116752) (lf 1008900882853265452) (lf 167129056116752) (lf 167129056116752)) (node (lf 1098995421161226388) (lf 103363488743436) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056315) (lf 1153018272770555942) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 1008906381753581584) (lf 12013707411) (lf 12013707411)) (node (lf 34638710399027) (lf 131954281250928) (lf 34638710399027) (lf 34638710399027)) (node (lf 1843423) (lf 114358739402766) (lf 1843423) (lf 1843423)) (node (lf 3522847) (lf 8781713125362212110384) (lf 3522847) (lf 3522847))) (node (node (lf 1368227) (lf 954865385785163834) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151792) (lf 950362886474530852) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047274569) (lf 9003074038853966594068) (lf 7047274569) (lf 7047274569)) (lf 3211631))) (node (node (node (lf 13355786375) (lf 102265857007674) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577771) (lf 1080973873006903368) (lf 130304007577771) (lf 130304007577771)) (node (lf 8781650092566125297806) (lf 7231862342004387381256) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419363537) (lf 6494019616045590200356) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1417357) (lf 1080980471888609364) (lf 1417357) (lf 1417357)) (node (lf 132503030833321) (lf 1080973873946427464) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728663) (lf 8781388846397831544844) (lf 1728663) (lf 1728663)) (node (lf 14020088513050138345532) (lf 7674638261661448142890) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10671562903) (lf 900799098633388048) (lf 10671562903) (lf 10671562903)) (node (lf 138001260109995) (lf 8855446078252865290324) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 9002866869972572291086) (lf 876647) (lf 876647)) (node (lf 3211569) (lf 8560145037491505184828) (lf 3211569) (lf 3211569))) (node (node (lf 12282306727) (lf 109961364340808) (lf 12282306727) (lf 12282306727)) (node (lf 15369674949) (lf 950373882396278832) (lf 15369674949) (lf 15369674949)) (node (lf 7449976939) (lf 96768163708966) (lf 7449976939) (lf 7449976939)) (lf 3219847))) (node (node (node (lf 110512261111943) (lf 94568939749420) (lf 110512261111943) (lf 110512261111943)) (node (lf 130304812884109) (lf 927841590339813420) (lf 130304812884109) (lf 130304812884109)) (node (lf 16174948559) (lf 7231970428395444469768) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464106941382832) (lf 9002803831672416895012) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 13892706439) (lf 954846693550620688) (lf 13892706439) (lf 13892706439)) (node (lf 1089971177395601554) (lf 7600959380553625829434) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14564368585) (lf 8560081960708442816524) (lf 14564368585) (lf 14564368585)) (node (lf 9445881518900173848766) (lf 8707718980185845383210) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1302683) (lf 86871620157470) (lf 1302683) (lf 1302683)) (node (lf 105565801365676) (lf 950362884863918092) (lf 105565801365676) (lf 105565801365676)) (node (lf 1597603) (lf 130851816718356) (lf 1597603) (lf 1597603)) (node (lf 3490121) (lf 9003056046445689634876) (lf 3490121) (lf 3490121))) (node (node (lf 128104447385737) (lf 105564391850014) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485877828) (lf 140752455172156) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13429788193594314408036) (lf 97868346441776) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 107212585435152))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 105564056190992) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044928033423917192) (lf 8264916051025648255006) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595147913) (lf 140753059340392) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726061) (lf 129754184122416) (lf 15906726061) (lf 15906726061))) (node (node (lf 92919001391241) (lf 12886392995) (lf 92919001391241) (lf 92919001391241)) (node (lf 8707709974640019669132) (lf 1144014372453990444) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132505178595473) (lf 9002857859474782650376) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577880243) (lf 1153019372147982372) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175854093) (lf 819742003263946768) (lf 26939175854093) (lf 26939175854093)) (node (lf 417813) (lf 7822347331036307374138) (lf 417813) (lf 417813)) (node (lf 761931) (lf 8707664920497642422284) (lf 761931) (lf 761931)) (node (lf 141303419248833) (lf 8707908131370195288106) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 12550660251) (lf 109962438312008) (lf 12550660251) (lf 12550660251)) (node (lf 12953575611) (lf 14966439950) (lf 12953575611) (lf 12953575611)) (node (lf 7047258149) (lf 6567779561946705330196) (lf 7047258149) (lf 7047258149)) (node (lf 3539279) (lf 1153052359107919932) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1089541) (lf 12886147139) (lf 1089541) (lf 1089541)) (node (lf 15771984011) (lf 8855446048566051340318) (lf 15771984011) (lf 15771984011)) (node (lf 1925323) (lf 5460875831733246869512) (lf 1925323) (lf 1925323)) (node (lf 16175194319) (lf 130854501072956) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403029131) (lf 102265521143866) (lf 10403029131) (lf 10403029131)) (node (lf 16040419471) (lf 8265042159511796252716) (lf 16040419471) (lf 16040419471)) (node (lf 1728659) (lf 6493920523659648335884) (lf 1728659) (lf 1728659)) (node (lf 974963) (lf 8781587017975575740452) (lf 974963) (lf 974963))) (node (node (lf 97316510998665) (lf 864785696119160848) (lf 97316510998665) (lf 97316510998665)) (node (lf 7852236821) (lf 954876383585796174) (lf 7852236821) (lf 7852236821)) (node (lf 2056395) (lf 8707908114877520871436) (lf 2056395) (lf 2056395)) (node (lf 3178765) (lf 8560172052492199690288) (lf 3178765) (lf 3178765))) (node (node (lf 10551960982613777367054) (lf 12886392984) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325175) (lf 15570985064) (lf 17114325175) (lf 17114325175)) (node (lf 7047274535) (lf 9002812830075578630164) (lf 7047274535) (lf 7047274535)) (node (lf 3539297) (lf 8781713156148537688168) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11074183301) (lf 107214598815774) (lf 11074183301) (lf 11074183301)) (node (lf 33538393350157) (lf 1008908582387449914) (lf 33538393350157) (lf 33538393350157)) (node (lf 129756332327052) (lf 97865662087176) (lf 129756332327052) (lf 129756332327052)) (node (lf 62129454063665) (lf 130857453863016) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 95117487743115) (lf 954873085252239432) (lf 95117487743115) (lf 95117487743115)) (node (lf 12953460909) (lf 105565600006202) (lf 12953460909) (lf 12953460909)) (node (lf 974919) (lf 129751768203276) (lf 974919) (lf 974919)) (node (lf 8523833403) (lf 8560136018197622521894) (lf 8523833403) (lf 8523833403))) (node (node (lf 5704425491) (lf 7822257235954015617040) (lf 5704425491) (lf 5704425491)) (node (lf 94905178124558541550665754) (lf 8265096218100487585864) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12986944728738600517712) (lf 7674611224670521081870) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227943) (lf 7010609522600271380530) (lf 3227943) (lf 3227943))) (node (node (lf 95119098552453) (lf 109964048924744) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630403) (lf 1098994318561935396) (lf 1630403) (lf 1630403)) (node (lf 132506789404841) (lf 96768029491236) (lf 132506789404841) (lf 132506789404841)) (lf 3457393))) (node (node (node (lf 1122313) (lf 878304193461829676) (lf 1122313) (lf 1122313)) (node (lf 130304812884139) (lf 1080977171541786702) (lf 130304812884139) (lf 130304812884139)) (node (lf 62127843434569) (lf 6936741458422261956616) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419347153) (lf 8707628904894762926116) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9731956875) (lf 131952335093872) (lf 9731956875) (lf 9731956875)) (node (lf 132504104607913) (lf 1080987068085960800) (lf 132504104607913) (lf 132504104607913)) (node (lf 1630359) (lf 6494019602851450667020) (lf 1630359) (lf 1630359)) (node (lf 14093884496544902398014) (lf 1153018273038991402) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671546503) (lf 9371900831738748370960) (lf 10671546503) (lf 10671546503)) (node (lf 9224218816401005428890) (lf 1144030862041382996) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876163) (lf 1153051256509267982) (lf 1876163) (lf 1876163)) (node (lf 3277119) (lf 8560172059089269456956) (lf 3277119) (lf 3277119))) (node (node (lf 15503646887) (lf 1144027565251346510) (lf 15503646887) (lf 15503646887)) (node (lf 15503794375) (lf 140751649767472) (lf 15503794375) (lf 15503794375)) (node (lf 16040960235) (lf 17181229094) (lf 16040960235) (lf 16040960235)) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 107212048400400) (lf 1335429) (lf 1335429)) (node (lf 10994520700901422022666) (lf 1080963976731164702) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 119310502109321) (lf 140753462091886) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080994218402152620) (lf 103366038880306) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 6198790635083801870468) (lf 12215148668) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879669903) (lf 8264979109117012951084) (lf 11879669903) (lf 11879669903)) (node (lf 16175079633) (lf 1153051256106614792) (lf 16175079633) (lf 16175079633)) (node (lf 958579) (lf 8560136017098110894116) (lf 958579) (lf 958579))) (node (node (lf 44533509398543) (lf 8855148803294062952464) (lf 44533509398543) (lf 44533509398543)) (node (lf 7852236851) (lf 8265096210403906191418) (lf 7852236851) (lf 7852236851)) (node (lf 1007699) (lf 7674692288364302270476) (lf 1007699) (lf 1007699)) (node (lf 1157564758318907584) (lf 8707664940288851722288) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 12684845205) (lf 139649252262014) (lf 12684845205) (lf 12684845205)) (node (lf 106115691372703) (lf 140752454844436) (lf 106115691372703) (lf 106115691372703)) (node (lf 15906709733) (lf 1153011674492731412) (lf 15906709733) (lf 15906709733)) (node (lf 3473749) (lf 1153049061109858372) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630585349) (lf 116559172534356) (lf 4630585349) (lf 4630585349)) (node (lf 33538393350187) (lf 837764099965665324) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027415693) (lf 6567680476157833232392) (lf 14027415693) (lf 14027415693)) (node (lf 17114718415) (lf 134153170223166) (lf 17114718415) (lf 17114718415))) (node (node (lf 11476787339) (lf 109964250579016) (lf 11476787339) (lf 11476787339)) (node (lf 855780697633505422) (lf 7822347323339725979692) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 102762974726248130400632852) (lf 9002677717688710758412) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880247) (lf 8781713118765142343716) (lf 16577880247) (lf 16577880247))) (node (node (lf 936828446616682632) (lf 774698309066784784) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 855784546461073558) (lf 1008922877649223764) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321749) (lf 1153051256375050252) (lf 6510321749) (lf 6510321749)) (node (lf 3326221) (lf 8781587024572645507120) (lf 3326221) (lf 3326221))) (node (node (lf 999903581552459918) (lf 123157517369440) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115691421873) (lf 2097363) (lf 106115691421873) (lf 106115691421873)) (node (lf 15638257863) (lf 7674692292762348781588) (lf 15638257863) (lf 15638257863)) (node (lf 3309929) (lf 1153052362060709992) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1105927) (lf 900827138461597726) (lf 1105927) (lf 1105927)) (node (lf 59927477723173) (lf 123158188589152) (lf 59927477723173) (lf 59927477723173)) (node (lf 100948774286038799349235726) (lf 127552476479496) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13577312604388730732592) (lf 134156257230956) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9731940485) (lf 954876383787122766) (lf 9731940485) (lf 9731940485)) (node (lf 11879653521) (lf 109964049170504) (lf 11879653521) (lf 11879653521)) (node (lf 1777875) (lf 6272631652368769122316) (lf 1777875) (lf 1777875)) (node (lf 16846315707) (lf 1153024869840420902) (lf 16846315707) (lf 16846315707))) (node (node (lf 14295408787) (lf 927847086018904080) (lf 14295408787) (lf 14295408787)) (node (lf 105016045559979) (lf 1080973870054113352) (lf 105016045559979) (lf 105016045559979)) (node (lf 1585320401457315920) (lf 1153019370671587342) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195179) (lf 9002857882564526833714) (lf 3195179) (lf 3195179))) (node (node (lf 8412490009117514285188) (lf 131954281480304) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940559313576148996) (lf 1004399485335765034) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789159081) (lf 114360215797796) (lf 132506789159081) (lf 132506789159081)) (lf 3375481))) (node (node (node (lf 9740205138888510980100) (lf 107215270019116) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304007577765) (lf 1080987067146436704) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843434513) (lf 7231916385199915925512) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419314353) (lf 6567833613938326896676) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 113809185431687) (lf 711652313672171536) (lf 113809185431687) (lf 113809185431687)) (node (lf 1466419) (lf 900825491073204282) (lf 1466419) (lf 1466419)) (node (lf 6510288981) (lf 8560054939110678544396) (lf 6510288981) (lf 6510288981)) (node (lf 141304358953199) (lf 7231970447087142141994) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 84122707067016) (lf 1143993478646038544) (lf 84122707067016) (lf 84122707067016)) (node (lf 8389107771) (lf 140751649439752) (lf 8389107771) (lf 8389107771)) (node (lf 1892547) (lf 93468420816916) (lf 1892547) (lf 1892547)) (node (lf 3195205) (lf 8560226102284798001212) (lf 3195205) (lf 3195205))) (node (node (lf 92919941079177) (lf 1144030863786229844) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486430125394151096454) (lf 1099000916571226162) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846282987) (lf 104465013653546) (lf 16846282987) (lf 16846282987)) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 94568201084972) (lf 1335431) (lf 1335431)) (node (lf 10994736881380117200906) (lf 1080969474289303582) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560262142083443769540) (lf 76974940848136) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13503521126143666995278) (lf 129754318340146) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 7379454317793767399558) (lf 107215270133818) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12819243151) (lf 900825490133680172) (lf 12819243151) (lf 12819243151)) (node (lf 123709085524113) (lf 6493893502061884063756) (lf 123709085524113) (lf 123709085524113)) (node (lf 8389566549) (lf 1153024869706203172) (lf 8389566549) (lf 8389566549))) (node (node (lf 44533509398537) (lf 927833891879370768) (lf 44533509398537) (lf 44533509398537)) (node (lf 499749) (lf 1080966173472718906) (lf 499749) (lf 499749)) (node (lf 1007643) (lf 1153024868095590412) (lf 1007643) (lf 1007643)) (node (lf 3252619) (lf 8560136023695180660784) (lf 3252619) (lf 3252619))) (node (node (lf 12617728148) (lf 900814493675225132) (lf 12617728148) (lf 12617728148)) (node (lf 140200686117023) (lf 14966669354) (lf 140200686117023) (lf 140200686117023)) (node (lf 16443613413) (lf 9002776801278559600660) (lf 16443613413) (lf 16443613413)) (node (lf 3490139) (lf 8781695128555888640080) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630814725) (lf 131952335323248) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 1080958479844114476) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906513093) (lf 81372987424776) (lf 15906513093) (lf 15906513093)) (node (lf 62129856946257) (lf 134153572876356) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7453250302387237781643) (lf 123158188548192) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176731336846) (lf 954857687324721196) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1098997070630109380) (lf 93467883945996) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1144050111280365750) (lf 1153055656032239652) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 936845489248239752) (lf 900819990696493072) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1107989974220062870) (lf 1080987068757049440) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778319) (lf 97866064740366) (lf 778319) (lf 778319)) (node (lf 3440927) (lf 8781695110963702595632) (lf 3440927) (lf 3440927))) (node (node (lf 319523) (lf 105565599760442) (lf 319523) (lf 319523)) (node (lf 106115624304816) (lf 1004399484933111844) (lf 106115624304816) (lf 106115624304816)) (node (lf 16040911015) (lf 1153029266679037972) (lf 16040911015) (lf 16040911015)) (node (lf 3309933) (lf 1153055660998295662) (lf 3309933) (lf 3309933)))) (node (node (node (lf 9597689991) (lf 107212987924510) (lf 9597689991) (lf 9597689991)) (node (lf 97318390292645) (lf 927851485676027976) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967695) (lf 17180983304) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192107185) (lf 17181868148) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11610988677) (lf 1144027568137027662) (lf 11610988677) (lf 11610988677)) (node (lf 16174686353) (lf 131954281726064) (lf 16174686353) (lf 16174686353)) (node (lf 1777815) (lf 7674584201973245181964) (lf 1777815) (lf 1777815)) (node (lf 14020088513050675347548) (lf 6567833617236861780010) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 954846693886673028) (lf 105562780958736) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911211163) (lf 954876379022393422) (lf 105015911211163) (lf 105015911211163)) (node (lf 140752589668568) (lf 9002857862773317533710) (lf 140752589668568) (lf 140752589668568)) (node (lf 3326251) (lf 1153051258925187122) (lf 3326251) (lf 3326251))) (node (node (lf 161635054706722) (lf 954873082366558280) (lf 161635054706722) (lf 161635054706722)) (node (lf 15369576645) (lf 950362887279837232) (lf 15369576645) (lf 15369576645)) (node (lf 1049465172316979368) (lf 134151425392676) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473785))) (node (node (node (lf 110510650499207) (lf 1008900885470511148) (lf 110510650499207) (lf 110510650499207)) (node (lf 103915460010125) (lf 837769597792239660) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192721) (lf 1153018270757289992) (lf 62128917192721) (lf 62128917192721)) (node (lf 9445818464107210014896) (lf 8560081973902582349860) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10671480971) (lf 105563317993488) (lf 10671480971) (lf 10671480971)) (node (lf 133603213598867) (lf 1080969476168351802) (lf 133603213598867) (lf 133603213598867)) (node (lf 794713) (lf 6567833600744187363340) (lf 794713) (lf 794713)) (node (lf 9445881521099734106334) (lf 8781496949281563050026) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 118757524684936) (lf 927828394858102814) (lf 118757524684936) (lf 118757524684936)) (node (lf 12953559227) (lf 950356287794053132) (lf 12953559227) (lf 12953559227)) (node (lf 1925283) (lf 107762072190996) (lf 1925283) (lf 1925283)) (node (lf 3408201) (lf 1153035866433257532) (lf 3408201) (lf 3408201))) (node (node (lf 128104447402121) (lf 1144046256949018736) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166948361) (lf 1004417078730031164) (lf 48933166948361) (lf 48933166948361)) (node (lf 15772246187) (lf 129753781469226) (lf 15772246187) (lf 15772246187)) (lf 3506559)))) (node (node (node (node (lf 1597579) (lf 102265521373242) (lf 1597579) (lf 1597579)) (node (lf 102815948431499) (lf 900806795214782494) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262142083443769480) (lf 7010393326728413020168) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507192058063) (lf 107764756545596) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2885787659) (lf 927848738104918074) (lf 2885787659) (lf 2885787659)) (node (lf 11476983951) (lf 1080969475228827692) (lf 11476983951) (lf 11476983951)) (node (lf 696403) (lf 1152999579327774732) (lf 696403) (lf 696403)) (node (lf 134706416615636) (lf 8781532974780047196196) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 79724190736521) (lf 92368641425424) (lf 79724190736521) (lf 79724190736521)) (node (lf 958501) (lf 1008916280579457096) (lf 958501) (lf 958501)) (node (lf 1826971) (lf 1153029266142167052) (lf 1826971) (lf 1826971)) (node (lf 3178761) (lf 1153024870511509552) (lf 3178761) (lf 3178761))) (node (node (lf 1302559) (lf 1080958478770372652) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 14966816828) (lf 12819325087) (lf 12819325087)) (node (lf 16443547813) (lf 9002803822876323872788) (lf 16443547813) (lf 16443547813)) (node (lf 3440993) (lf 9003074071839315427408) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221568645) (lf 139648916717694) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964941) (lf 123157517500512) (lf 59926403964941) (lf 59926403964941)) (node (lf 129756332376260) (lf 90169080578056) (lf 129756332376260) (lf 129756332376260)) (node (lf 62129856716849) (lf 130855843250256) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1206973497100812292) (lf 12886237308) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 167133284016172) (lf 9371954890327439704108) (lf 167133284016172) (lf 167133284016172)) (node (lf 729159) (lf 104463000387596) (lf 729159) (lf 729159)) (node (lf 8523849851) (lf 6936777503711955402790) (lf 8523849851) (lf 8523849851))) (node (node (lf 12013723795) (lf 1080963975791640592) (lf 12013723795) (lf 12013723795)) (node (lf 34638710399019) (lf 1144046259633373296) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827023) (lf 134149948997646) (lf 1827023) (lf 1827023)) (node (lf 3227941) (lf 9003074054247129382960) (lf 3227941) (lf 3227941))) (node (node (lf 1400995) (lf 1008908581313708090) (lf 1400995) (lf 1400995)) (node (lf 140750441922736) (lf 1004406082002976804) (lf 140750441922736) (lf 140750441922736)) (node (lf 62129454227529) (lf 1153051256911921172) (lf 62129454227529) (lf 62129454227529)) (lf 3285391))) (node (node (node (lf 10134610055) (lf 12886278307) (lf 10134610055) (lf 10134610055)) (node (lf 103915460059301) (lf 109962438082632) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092566125265038) (lf 8560027915313891016712) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419363505) (lf 6567806592340562624548) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1171471) (lf 116561319788628) (lf 1171471) (lf 1171471)) (node (lf 106114751766673) (lf 1144024268729729096) (lf 106114751766673) (lf 106114751766673)) (node (lf 1827015) (lf 9002749775282748817420) (lf 1827015) (lf 1827015)) (node (lf 114852565098911132447113276) (lf 8560081977201117233194) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10268893319) (lf 927820696397660176) (lf 10268893319) (lf 10268893319)) (node (lf 7010609527555859234970) (lf 1008922873085821012) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106994141370981130044981282) (lf 1153025967741452302) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359035) (lf 8707718990081450033212) (lf 3359035) (lf 3359035))) (node (node (lf 11342766215) (lf 1144024266716463176) (lf 11342766215) (lf 11342766215)) (node (lf 14295801989) (lf 1004417077924724784) (lf 14295801989) (lf 14295801989)) (node (lf 7315742763) (lf 103365233573926) (lf 7315742763) (lf 7315742763)) (lf 3375485))) (node (node (node (lf 84122371432581) (lf 107213927448620) (lf 84122371432581) (lf 84122371432581)) (node (lf 6936768500368374268044) (lf 954863188104085548) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448465) (lf 7674692286165279014920) (lf 14027448465) (lf 14027448465)) (node (lf 9445818463007429755056) (lf 1153018272636338212) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 13892837519) (lf 1008889889079164944) (lf 13892837519) (lf 13892837519)) (node (lf 1089973376418857106) (lf 7822320309438543102010) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14564368537) (lf 8707655913298387664908) (lf 14564368537) (lf 14564368537)) (node (lf 9408965512754617893054) (lf 7674728333653995716650) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1269907) (lf 94569275523116) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 1004406080392364044) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 134150351650836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359055) (lf 1153049060572987452) (lf 3359055) (lf 3359055))) (node (node (lf 128104984289417) (lf 819749700784979998) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485877768) (lf 950373883335802942) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13429734148749317144620) (lf 103365904662576) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 774708755769425936))))) (node (node (node (node (node (lf 1106053) (lf 107215269789712) (lf 1106053) (lf 1106053)) (node (lf 1044931881915957384) (lf 8855211861385427648542) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128107132035269) (lf 1099008065611399276) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175177957) (lf 130853695766576) (lf 16175177957) (lf 16175177957))) (node (node (lf 110511187435657) (lf 13087801526) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707709976289488437388) (lf 864793394579718188) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206729) (lf 1153024867827154952) (lf 15101206729) (lf 15101206729)) (node (lf 16846315699) (lf 7010609514903689986084) (lf 16846315699) (lf 16846315699))) (node (node (lf 44531361898509) (lf 864777999537651728) (lf 44531361898509) (lf 44531361898509)) (node (lf 958515) (lf 8265069188806141919290) (lf 958515) (lf 958515)) (node (lf 1007709) (lf 9002812825677532119052) (lf 1007709) (lf 1007709)) (node (lf 141304291786976) (lf 9003074050948594499626) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 12550627475) (lf 123156577845344) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405471) (lf 1004392886789505044) (lf 106115691405471) (lf 106115691405471)) (node (lf 7315693637) (lf 6936714443421567451156) (lf 7315693637) (lf 7315693637)) (node (lf 3375445) (lf 1153055657642852412) (lf 3375445) (lf 3375445)))) (node (node (node (lf 872488965) (lf 13087801496) (lf 872488965) (lf 872488965)) (node (lf 8633913990596238000266) (lf 1080950780309930014) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1663115) (lf 78074452492296) (lf 1663115) (lf 1663115)) (node (lf 17114718443) (lf 134153036005436) (lf 17114718443) (lf 17114718443))) (node (node (lf 11476770955) (lf 107214866972730) (lf 11476770955) (lf 11476770955)) (node (lf 12819161231) (lf 8855337969871575646252) (lf 12819161231) (lf 12819161231)) (node (lf 1744981) (lf 6567707499954620760076) (lf 1744981) (lf 1744981)) (node (lf 1040503) (lf 1153035864822644772) (lf 1040503) (lf 1040503))) (node (node (lf 114910844559501) (lf 7600833256674315042832) (lf 114910844559501) (lf 114910844559501)) (node (lf 7852040213) (lf 1008919579114340430) (lf 7852040213) (lf 7852040213)) (node (lf 1663131) (lf 1153049057351761932) (lf 1663131) (lf 1663131)) (node (lf 3195149) (lf 1153029268558086192) (lf 3195149) (lf 3195149))) (node (node (lf 86441664369572064459407374) (lf 109963377836104) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200551833759) (lf 15839420524) (lf 140200551833759) (lf 140200551833759)) (node (lf 7449927719) (lf 1153019371074240532) (lf 7449927719) (lf 7449927719)) (node (lf 3162467) (lf 9003074085033454960744) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13221666949) (lf 878304192522305566) (lf 13221666949) (lf 13221666949)) (node (lf 59927477755949) (lf 109964049055816) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695823) (lf 103363220307976) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510992464) (lf 134155988795496) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11610988683) (lf 1008916280780783688) (lf 11610988683) (lf 11610988683)) (node (lf 11879686289) (lf 954865387798429754) (lf 11879686289) (lf 11879686289)) (node (lf 581655) (lf 130851279847436) (lf 581655) (lf 581655)) (node (lf 17114816755) (lf 8707709970787567370278) (lf 17114816755) (lf 17114816755))) (node (node (lf 5704425477) (lf 8264979093723850162192) (lf 5704425477) (lf 5704425477)) (node (lf 94905178124558541550600218) (lf 8855392028460266979400) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12986944728738600517712) (lf 6936768483318561112078) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309863) (lf 7231970451485188653106) (lf 3309863) (lf 3309863))) (node (node (lf 125905692598437) (lf 113262583808078) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663171) (lf 1099000915631702052) (lf 1663171) (lf 1663171)) (node (lf 128108608430249) (lf 97867541135396) (lf 128108608430249) (lf 128108608430249)) (lf 3482023))) (node (node (node (lf 40133315338247) (lf 105564659351587) (lf 40133315338247) (lf 40133315338247)) (node (lf 130303739125901) (lf 113260972965966) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523123217) (lf 8707628889501600137224) (lf 44535523123217) (lf 44535523123217)) (node (lf 141303419347121) (lf 8781415881189735350308) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 113809185431691) (lf 131954482577520) (lf 113809185431691) (lf 113809185431691)) (node (lf 132503030800529) (lf 131953610162288) (lf 132503030800529) (lf 132503030800529)) (node (lf 2023575) (lf 6567806579146423091212) (lf 2023575) (lf 2023575)) (node (lf 14093884496544365527102) (lf 6936777505910978658346) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12282224791) (lf 1008885489690476560) (lf 12282224791) (lf 12282224791)) (node (lf 9224227823600260169882) (lf 1080987064193646688) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876131) (lf 1153055654555844622) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 8781532987974186729532) (lf 3350935) (lf 3350935))) (node (node (lf 127005875298439) (lf 1008922874964869204) (lf 127005875298439) (lf 127005875298439)) (node (lf 13490512007) (lf 140752455073840) (lf 13490512007) (lf 13490512007)) (node (lf 16846266603) (lf 96768432144426) (lf 16846266603) (lf 16846266603)) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 1144021517400522768) (lf 1597573) (lf 1597573)) (node (lf 10994736881380184383522) (lf 8855274911780210950174) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 128106595131529) (lf 140753864646772) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 104465550524466) (lf 1957999) (lf 1957999))) (node (node (lf 7379382255801213173892) (lf 13087719548) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040468651) (lf 8855274919476792344620) (lf 16040468651) (lf 16040468651)) (node (lf 15101206673) (lf 1153055654153191432) (lf 15101206673) (lf 15101206673)) (node (lf 8389566549) (lf 8707709969688055742500) (lf 8389566549) (lf 8389566549))) (node (node (lf 26939175837705) (lf 711647914283483152) (lf 26939175837705) (lf 26939175837705)) (node (lf 3422855189) (lf 8855392020763685584954) (lf 3422855189) (lf 3422855189)) (node (lf 679963) (lf 8560136003903971360780) (lf 679963) (lf 679963)) (node (lf 1157564758318907584) (lf 1153019372953288752) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 12684845197) (lf 100067102097452) (lf 12684845197) (lf 12684845197)) (node (lf 140200686117047) (lf 14161313828) (lf 140200686117047) (lf 140200686117047)) (node (lf 16443580645) (lf 6494019607249497178132) (lf 16443580645) (lf 16443580645)) (node (lf 3490133) (lf 1153051260133146692) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483134469) (lf 116561320018004) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 105564660367404) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906463941) (lf 6936615357632695353352) (lf 15906463941) (lf 15906463941)) (node (lf 9372026984762366017742) (lf 17181425726) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13624270987) (lf 113262785462350) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176731369638) (lf 927836089560449068) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 119311307415701) (lf 1153002877862707212) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783975) (lf 9003074047650059616292) (lf 17114783975) (lf 17114783975))) (node (node (lf 7674638247921714299016) (lf 9371720687753653223440) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1107989974220161190) (lf 1080980471687282772) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8389402717) (lf 1153055654421626892) (lf 8389402717) (lf 8389402717)) (node (lf 3293455) (lf 9002947953457562779696) (lf 3293455) (lf 3293455))) (node (node (lf 999903581552427150) (lf 131953610391664) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 141300197744829) (lf 2097375) (lf 141300197744829) (lf 141300197744829)) (node (lf 15638257831) (lf 8560136008302017871892) (lf 15638257831) (lf 15638257831)) (node (lf 3342697) (lf 1153055660595642472) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1006706695) (lf 954870333990141982) (lf 1006706695) (lf 1006706695)) (node (lf 59926403915789) (lf 131954281611376) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929465358) (lf 129751499767816) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192107241) (lf 17181802604) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11611021453) (lf 1008919579315667022) (lf 11611021453) (lf 11611021453)) (node (lf 16174686377) (lf 113262584053838) (lf 16174686377) (lf 16174686377)) (node (lf 1827033) (lf 6493992581253686394892) (lf 1827033) (lf 1827033)) (node (lf 16846250171) (lf 1153035864956862502) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268876933) (lf 954868683783176208) (lf 10268876933) (lf 10268876933)) (node (lf 103916399648939) (lf 9372026963314640552008) (lf 103916399648939) (lf 103916399648939)) (node (lf 141302345441489) (lf 7231970431693979353102) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244331) (lf 1153024870645727282) (lf 3244331) (lf 3244331))) (node (node (lf 1026913085091496068) (lf 12886147196) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681115941660810297348) (lf 1004406082405629994) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1080992019110461640) (lf 127554355527716) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3408249))) (node (node (node (lf 1188989884648439812) (lf 927848737165393964) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 103915728511117) (lf 131952670638192) (lf 103915728511117) (lf 103915728511117)) (node (lf 62128917192777) (lf 7674638242969750470664) (lf 62128917192777) (lf 62128917192777)) (node (lf 132506789224625) (lf 6936768495413189017636) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10671497359) (lf 774702708455473168) (lf 10671497359) (lf 10671497359)) (node (lf 102816619585683) (lf 927847088837476410) (lf 102816619585683) (lf 102816619585683)) (node (lf 5973385289) (lf 8707628891700623392780) (lf 5973385289) (lf 5973385289)) (node (lf 141304358887615) (lf 7674692304856976687146) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 972861642219094152) (lf 774706007527227422) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 68723570860077) (lf 950349690724188172) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892515) (lf 96766955749396) (lf 1892515) (lf 1892515)) (node (lf 3227973) (lf 8707800054874742849596) (lf 3227973) (lf 3227973))) (node (node (lf 128104447402149) (lf 1080987066072694880) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 140751649783858) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 107763548586026) (lf 16040943819) (lf 16040943819)) (lf 3408255)))) (node (node (node (node (lf 1597575) (lf 107213927677996) (lf 1597575) (lf 1597575)) (node (lf 12550774955) (lf 105563720482846) (lf 12550774955) (lf 12550774955)) (node (lf 7969930299079227113608) (lf 6272523563778688778248) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203907735787) (lf 134152364916786) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7379454317793767399556) (lf 900822190994817082) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16040583345) (lf 927847087897952300) (lf 16040583345) (lf 16040583345)) (node (lf 132505178546321) (lf 6936615359831718608908) (lf 132505178546321) (lf 132505178546321)) (node (lf 134706416615636) (lf 1153025969217847332) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 82209907429028706310520840) (lf 954855489643642896) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 499733) (lf 9372026955618059157562) (lf 499733) (lf 499733)) (node (lf 104576584825608356753915930) (lf 7674701295563557027852) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3293443) (lf 8707709976285125509168) (lf 3293443) (lf 3293443))) (node (node (lf 12617728140) (lf 927836091439497260) (lf 12617728140) (lf 12617728140)) (node (lf 12819325111) (lf 14161412144) (lf 12819325111) (lf 12819325111)) (node (lf 15906676933) (lf 1153014973027663892) (lf 15906676933) (lf 15906676933)) (node (lf 3318163) (lf 9003056057440805912656) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 131954482806896) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964965) (lf 94569275293740) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027366541) (lf 6272559592575707807752) (lf 14027366541) (lf 14027366541)) (node (lf 62129856946225) (lf 17181474884) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1155085) (lf 123158390112352) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 9371900847131911159852) (lf 1450033) (lf 1450033)) (node (lf 972894631594852500) (lf 96766418878476) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 958569) (lf 6936741474914936373286) (lf 958569) (lf 958569))) (node (node (lf 10134659219) (lf 927841588460765200) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 123158188228704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1040479) (lf 103363622961166) (lf 1040479) (lf 1040479)) (node (lf 3473695) (lf 9003056039848619868208) (lf 3473695) (lf 3473695))) (node (node (lf 352291) (lf 900822190256619578) (lf 352291) (lf 352291)) (node (lf 1153027620231151792) (lf 950357388916310052) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9076870068535266164902) (lf 1153035863748902932) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342701))) (node (node (node (lf 10134560903) (lf 1144021518340046878) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511147) (lf 954873083440300104) (lf 103915728511147) (lf 103915728511147)) (node (lf 8781650092566125297862) (lf 6272631650169745866760) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303419363561) (lf 6936723459416915230756) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1155205) (lf 1008922875703066708) (lf 1155205) (lf 1155205)) (node (lf 106114751766697) (lf 12886392956) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728711) (lf 8560027917512914272268) (lf 1728711) (lf 1728711)) (node (lf 14020088513050675347516) (lf 6936768498711723900970) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1237015) (lf 1144019868133081104) (lf 1237015) (lf 1237015)) (node (lf 138001528610987) (lf 1080977168588996686) (lf 138001528610987) (lf 138001528610987)) (node (lf 140752589668560) (lf 1153024868229808142) (lf 140752589668560) (lf 140752589668560)) (node (lf 3391789) (lf 1153055656971763762) (lf 3391789) (lf 3391789))) (node (node (lf 1324114368157466630) (lf 1008916277895102536) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 13490495621) (lf 1004406082808283184) (lf 13490495621) (lf 13490495621)) (node (lf 1080992019110232232) (lf 17181212708) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3506553))) (node (node (node (lf 92919001325703) (lf 1008913530458210348) (lf 92919001325703) (lf 92919001325703)) (node (lf 130304812884133) (lf 105565331488812) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448521) (lf 6936777487219280986120) (lf 14027448521) (lf 14027448521)) (node (lf 8892402629997261095088) (lf 8707655926492527198244) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13892706443) (lf 900803498022076432) (lf 13892706443) (lf 13892706443)) (node (lf 837769598262853778) (lf 105565599531066) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 729161) (lf 6936768482219049484300) (lf 729161) (lf 729161)) (node (lf 9445881521099733975230) (lf 1153024870108856362) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 118757524668552) (lf 954849992622374942) (lf 118757524668552) (lf 118757524668552)) (node (lf 12685107373) (lf 1004399483322499084) (lf 12685107373) (lf 12685107373)) (node (lf 1990851) (lf 127553281785876) (lf 1990851) (lf 1990851)) (node (lf 3424585) (lf 8707908141265799938108) (lf 3424585) (lf 3424585))) (node (node (lf 97318121808009) (lf 139648178307196) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259970569) (lf 1062965523153518652) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 134151828045866) (lf 1941613) (lf 1941613)) (lf 3539327)))) (node (node (node (node (lf 1335443) (lf 107214867202106) (lf 1335443) (lf 1335443)) (node (lf 129205167038635) (lf 927828392979054622) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262142083443753096) (lf 7674476113383164837896) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175194343) (lf 114361826410556) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885804043) (lf 954870335869190202) (lf 2885804043) (lf 2885804043)) (node (lf 16040419495) (lf 105564660006956) (lf 16040419495) (lf 16040419495)) (node (lf 1745107) (lf 81373255860236) (lf 1745107) (lf 1745107)) (node (lf 134706416615636) (lf 1153029267752779812) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 97316511015049) (lf 1144006673993547792) (lf 97316511015049) (lf 97316511015049)) (node (lf 958485) (lf 1080973874617516104) (lf 958485) (lf 958485)) (node (lf 1728715) (lf 8560226075896518934540) (lf 1728715) (lf 1728715)) (node (lf 3227913) (lf 9002866888664269963312) (lf 3227913) (lf 3227913))) (node (node (lf 10551960965571011592206) (lf 94568201551916) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325179) (lf 14161576004) (lf 17114325179) (lf 17114325179)) (node (lf 15369543845) (lf 1153018271562596372) (lf 15369543845) (lf 15369543845)) (node (lf 3473761) (lf 1153051260938453072) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10000375941) (lf 139651064201342) (lf 10000375941) (lf 10000375941)) (node (lf 33538393350181) (lf 12215189628) (lf 33538393350181) (lf 33538393350181)) (node (lf 114362766885004) (lf 91268592222216) (lf 114362766885004) (lf 114362766885004)) (node (lf 62129722695761) (lf 134154378182736) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1206988890263601156) (lf 13087801468) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1369155862660481040) (lf 1080958476891324460) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 974937) (lf 107761535320076) (lf 974937) (lf 974937)) (node (lf 8389615731) (lf 7010609516003201613862) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013756563) (lf 100065222819856) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 139650862661756) (lf 33539064487979) (lf 33539064487979)) (node (lf 2089183) (lf 17181032462) (lf 2089183) (lf 2089183)) (node (lf 3326245) (lf 1153051258790969392) (lf 3326245) (lf 3326245))) (node (node (lf 1466531) (lf 1080966175351767098) (lf 1466531) (lf 1466531)) (node (lf 140750441906352) (lf 1004417077119418404) (lf 140750441906352) (lf 140750441906352)) (node (lf 7584161865) (lf 1153055654958497812) (lf 7584161865) (lf 7584161865)) (lf 3342703))) (node (node (node (lf 11208351879) (lf 13087801512) (lf 11208351879) (lf 11208351879)) (node (lf 95119232770189) (lf 1144024267790205000) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092016033906830) (lf 8707601867903835865096) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419347177) (lf 6936741473815424745508) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 43432789811215) (lf 1144030866671910996) (lf 43432789811215) (lf 43432789811215)) (node (lf 132504104607917) (lf 1080977172481310798) (lf 132504104607917) (lf 132504104607917)) (node (lf 2023647) (lf 1153011673955860492) (lf 2023647) (lf 2023647)) (node (lf 14020088509751603462204) (lf 8707655929791062081578) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 12282175639) (lf 8265096187314162008080) (lf 12282175639) (lf 12282175639)) (node (lf 9224227824150620029098) (lf 9371954912317672259668) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892581) (lf 9002947934765865107470) (lf 1892581) (lf 1892581)) (node (lf 3391803) (lf 9002866895261339729980) (lf 3391803) (lf 3391803))) (node (node (lf 15503532199) (lf 1008919576429985870) (lf 15503532199) (lf 15503532199)) (node (lf 8412670170696942895236) (lf 1044951123838697520) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449960491) (lf 114360350015526) (lf 7449960491) (lf 7449960491)) (lf 3391869))) (node (node (node (lf 92918464454789) (lf 1144008874291871788) (lf 92918464454789) (lf 92918464454789)) (node (lf 8707709976289488486564) (lf 1008906383632629804) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132505178595529) (lf 8560136001704948105224) (lf 132505178595529) (lf 132505178595529)) (node (lf 16577896691) (lf 6936777502612443775012) (lf 16577896691) (lf 16577896691))) (node (node (lf 7600770206283894702214) (lf 1080947483117223952) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8929061901273685835922) (lf 8265042167208377647162) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101272265) (lf 8781442889593360089100) (lf 15101272265) (lf 15101272265)) (node (lf 141304358904033) (lf 1153029268155433002) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1269899) (lf 12215189656) (lf 1269899) (lf 1269899)) (node (lf 69823216705567) (lf 1062965519932293132) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876069) (lf 17181081620) (lf 1876069) (lf 1876069)) (node (lf 3440975) (lf 8781713131959281877052) (lf 3440975) (lf 3440975))) (node (node (lf 792726454291169416) (lf 864785697058684958) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114912455614661) (lf 140752455336016) (lf 114912455614661) (lf 114912455614661)) (node (lf 13429788191944845590572) (lf 104465416306736) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 878296495001272336))))))
set_option maxRecDepth 524288 in
private def p27368 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa24196c32d09ce0cba3c4c6bd0d4e1274278868f0f1128ce519853309ea43ac5168a370a5e1524884c79b0fc21f7c883c6c30d224222865d0cb0d71440e0a89102a20b28bc1c58a2aa1d725f45178375030206548758a32a207057c27e817083531b140d45101893a1a3c25643998a820e6287fc39b20e943be0a1815121dd43f60438fe0a1f714ec38290e28f1312b43c4878f0fc21e8c3e787ef0fce1ae437190f98c661b5287bcfe3032543d60688134a1e701f40388022a11f1a9c84750818a6613d42979080a1e30e4c1da475f8fc21d7a877ca31093a13c429884aca14f05ec2a0815b0a023f047f48555075e065c85381948c4f189c87450ed872638ba875c14309ea42845189095893a14b47e186932129060e0c1816ca1d31aac357857ca1ab1a2c34790d4a1cf1fcc3c0c7c70f01439637290a50a91438e24c8556a1c3043c7054fc98a820e847e450df8a76433a84fc41f213d06a61bf8179035143761c190db86ea0ed21c6c17b07191516279846f0a894366251852aa13f0e5c1b0836305e2427a86bc5af0ba5435651890a9893e42a2869c0a90045434601c80711fc6426c0618196a19f059c1d18fc0a19b03d401150cb898a0ff2863c541218d432627984710a8d431e1c38fc88e771da439d50c59c4e0c746e450c3891e154a860c3231d0942f62a090bca17f12941a58140a17b0e747e450bb8a7e0e540d585290ded42e629f83951f8142de36486c70af942d625186c70d1142ce29f86cb07421bf225cc49f097112d61e984b4a163034423e8423087d42be2c6860ca15b059c7e050ab893e12d23d0c7a30f4142a60a884b8812f04ec17b4095812a001c04b46298d960dea30dc6270c5215f230bc6170c3615f2853c1750146015484d47338a6e1cca0d4c53703510e362a0838d02ce06aa844c36d0db11cce2a487990fda06a639987eb2111060e038807d1fc503a60b280e881c7060c07181a8a117422c3c450a58f32428e3f687eaa14305440ca509f844615f21ccc39902ce3f2284ec1e5066d426e0a78149004542667ed86d8a12f1f843ef50959fbe12b2849c78f0f461f9c36c478b8fa61e2a848c49d09da12b47ef8fc2a11f14dc35e907b0dca42363ef908b8fc21fba844c1a109921b92843c39f0ded42160ad8170a10716a437a50818db215247edcfdb0fbd046e06f811aa0ff1e8c39c47d78f421e8c3eb507d82be0cc63588330a0f71af436c50038a76400a0e1c035038541e627d84b6a0ef0f4c25b474180da1d043ec871ca0eb1b2c35886f6827f15c42ba813f05f941562cd9054a0e706f40538263044d1ef62f580a704ce089a0eac5a703a91d96058852a8ea31d943de8750a0e315c4306474b837e1d2a837c5df20d541b602e84e8a0d7027c10841d583660752834c5ad082d0f461e083d0a0cf06fc34382faa0cb10cc29550638b2a1a62830c4310a55417e2d5857ca0bb0964113505b87ce008a254c09d017d0f3e1e084a9079d3eee2ef8fbaa0b3163c81a505789f613a282ac4b30d41414e2f2860ca0a306240c38022a09f194430647278fb61c9a826c74f0e2a075a825c5990c19412681c82c09f7b06e47de442f885e14aa0e7c1b90b26073a823c599208b06e40e7504380c213a20e4c1b9008209d40e44713836e1c4a804c59d039706e40e54713813a1c4a3dbc1b920111d2e09d90148e2717f43d887130e96084238cc7190f6d41063ec8740a07f06e4024859f039d1d163d885fc8e2b1c543a2420f8bba083a81ec5e70bd214aa81dc2bd20731d043ec875883cf15f401181e70afa008c359903782d20cd281ac6830d3140ce3a1874d8fb61d32818c6670c1940be0c08360a05b1674815c1b9205507460dc81d0a05701040e85029859e0b4c5175027a03e1c92812c3c30092167c1ef5023836a0752810c1b90b26072a80fc7d90e95407626a8334a0370f0c01184270881406600983e702aa140c20e47b59fc606622ffc5ff017e1ed4395c7970e55405e394876f8f961dba80ac68305f9404e04e823d017d40460dc81c8a01f06e4024859f03991cf63e5873ca01b17d40598226a01704ec341834f05f940262ce868305fa002c0e850078e4a02fa802c74b0fb21ec2801c4f90aa5075e0db805303ad40063f687329fff149c21f473589961cd43e987909ffb06fc0be818105f93fee02885a503ad3fe60bf80b30a553fde3418ff58b1e1a5a3bcc7c70ef13fce29d84ff092a154a7f8c9730b7e25e2074c0e91fd1176633585d78bb2157c2eb4fef8a76127c27c84e89fdb05540c94feb8a7611e421184589fd305ec0d44fd78a7a3f5a7f3c40b080213a27f2c365083f1b3c366857c8833107c26884188bdf06e42cf81d08bdb17bc2f6852a9fc705f40bf80229fc3140c0ba4fdf8f363f763f087889fb71f843cd47838852117a38dc71b0f053f6629e83e3084611dc22c4fd787c611727eac6cb0df1154629d84870aa13f4e211843c9fa314fc35886cb0dfa0a941b14fcf8d961a1c17e41778a7205e436281a30dca1ce43d187f482db05dc26a816c86bf0d4c058822686bb0d7c294835c9f9b168c2ef86149f97163c2e74fc9830a06aa7e3c08b08353f1631c86351eed3f0e29984ed0a5a15227e0c17b035502a605280a90a553efe2ba85611f7b01140e84fbb836e0cf41074fb982760bea7dbc1b30385) (ReplayFast.packedGroup 6 0x426a8c6c16d13251c5e54c8a9b153a1c5c49284750a5a13b454f85470f363f748c389930a0621a4436918d231f022c0d4518da2f205bc06b80c92317057489151898c22114422784c70a27144c0cf513da1461df435e86110dc613142284717953a264c043871723122a7a38bc99310d221b42348717152e03b4073909b2279462627689930f26050c0b65187828644028c2c05904010e9e271845e83570e9c0d55183893e14ac25b91818862064a8bfc0df02ed45f688586d4a2f7112c87386e2a2f3064c0cd818106f545de27f8552a2eb14942215173a20e2a1a8b8c6b1074e1bf28b7c6bd22d31a9c8b4516d8d961bda8b5c7810e6d45a630886e2a2cf00f401b8444a2cb1444371516384420d8a8b0c4f90ab1457e2fe87a90f55457635e915b8d4e1b8a8aac0dd22a945661ad852aa2af00e4047515581be2a5c211862d08b5453e064914ea2a71b148a8c6a70dc9453e213843ea29b1a9c39c514b8a221132865c68f0b7e432a8a4c3a314ed451e2ca860ca28b0f242555143884a14aa3e5c1690f954506079845aa27f189422d4fdf8a5a1a3c7e18fdf095544f606890b103260f5c7f1512d9fba1e6c2a447c98a5a44b238dc71b0f9144ee2b58698a27303340cd513782c2008a89ac6a722671af437251319fc64462350c42308ad1a6e35085630d3544be289844ca25b151c3cd8fdd20351e4e296868f0a8e3f7c2564005800a1e4a895c6b10ded43260ed8334a06f078481b506ba0d61ae2848c5b903b6081a2f7c0490bdd41ae26283faa0bb40043cc8534a0371a4c2565019884611623f6c5f708811f860ed832c8fb710ac29547d987c610523e9c039007a12da3e8c05b09d11f2e0b180228f7f011c80d47b9800e4062399c1790e651ece29690908f5f01042f7417786fe05da299c5332191070e2c581c28f4706f482e4769836a41aa2a6c58707a1083e0db820e834714e40d141d3836a074a29ac5330a9908460db8210841b06dc1064213836e084a10ac1b704290f361e083cc889b14d422644ad893a12b2255c49d0955152e299854a8dcb14dc37241a78a72069a0cfc539033d069629c81a48dcf14dc37346e38a6e1b8a228c53508a1112e29a844a889f14d422747618ed21d8228bc7a30a2d1dee3d1877a8e3f1f2c38f476d8fb61db23d4c7db0f65132e3e984ca8f4f1f4c3e847578fc21d5a3c8c7ed0f211d763f6875c8ecf1d9c3df47978ece1eba3b8c7670ee11cbe3cb872e8e431e5c390455d8fb215723cac7d90f7115763d3855c8f271ea42ae45178f2a145a3c8c7930a2d132e3c884ca83b306d40ec45458a661512894c58f0d31068629c81a08a8f14cc2a3512780320bf225ac4fb096944960bd815b0355420e29f9082a18714ec8614097837e025a83cc49f20f141be0db906e81d315040744fe98a823fa280ac1bf20293f5629f8fd48f0714f43c14fcf837e3f3a1efc3c307bd1a26251868886bf06f41af4141894a05020e6c1b9039907a60dd81e88aaf14ec2ab45558a7615522a9c53b0aa512ee24f84ba896f127c25b44598a7a11622acc53b0ab10fb61e283ec844f06f4113445b8a7a116a22bc53d08ad117629e845c88bf14f422f46fd8a7e1bf237ac53f0de91be629f86f885fb06fc17e42ff837e0bfa17dc1bf05f50bde0df82f685f306fc17c4fb9837e3ee20d7c541035d06ae2a081aa8def14fc37b46fb8a7e1bea886c4ff221942d635590b48f7b06f43de500d837a40322a8c4ff0aa1448e011909b02b205ba890cfff2231447e01e843ea23b0da40cb511b81a2065a867c541219d3f062a08fc0a23303440c951178026055288ac423088106b62a081aca15b14fc1d390aca22715ac2e850838d5e420a888c0cd02a6064a887c195032e054c0a680c38186008a071c54101c5443629d84870aa5442e3c787e6a10f14fc3659086a20b056c7e445498a66152287fc4e5083943be23c843ca1d71f3c35c50e588de192a3bbc7d30eed438e30782ae8fd71fb429b87eb0dc9435629d90e2a0ef1ac429f860f074a1bf2399c4f50d8a0dfc39950758a820ea40d54fd787c20ff238bc46f08d22a547ec8a96800b00143cb87169fa314fc87f4a3989ca05ba3c7c7a30f1d1cc63b487308efb1fb43be4a378b5218ba25ac49f09691f1e24f90768f8b1f1c3e24a3588fe3f5a3efd0eb0fbd06c61cd81851fa215040b38185036128ae358853f145528ce211852a94570e6c5154a2f8d7a28ba518c6c3145f1a448404a2d85520cd2515d0750d961bf44fcc6230e2125f606b81988e7314cc29786bd21c906a65158a2f146614ec51b8691220a06a451c87030d621bdc2aa8e550d8e13e434d41a9a20a28bc4be8375145a28dc361869114560e344fc817906d214e451986a706fe06a43728e2f0fda1fd438283b30f9a1f743d18a351bfe1b5c39c86410342130435c497d946628bc5188a2d146e25f451c870306da38a24bec97d146228b451b8a2f14560e344fc837f06da386a4beca37146228b45178a2b071a27e4519838f221628e40d481570fda25f43c3850102e24354877510b945e28ac1c689f902f214e41be838f034228e439c86a70d8a1e8c3fa86e4946328bc515838d13f214e451983830302442c0ca8a39028628dc1dc8705146a1e2451890a112f91e262988788a2170e0c29d870320e943ae3f087ce865f)) (q (ReplayFast.packedGroup 6 0x337475782491cf5495e73e8cdf04923ac292ac3411bf1494e1818dd6a4a3020403b8022a49f0b2c1de524d83ee404272ece5d249a3c341158e80a49b08c411b8e6c9cbb3ba476a82431cb9492e9258e83063e3612925c31d06363692924c5990395491e27c8554a48b16ac35a524389ea1522920c6f90df61abc85b523f89aa48f61c88fc0a477011402484b6a473171430f867aa46f14bc2a352358302065a225c5110895488e3419062a19b48449118fc102f606b40a98165219948ce34c859b096d1f1e27d87c6a46300fc02184b6a273054c89c522f80e648b6075812aa45705ec0cb52299fc6443a913d0e90df5489607280eb0045488e7e0921102f613540b281ad032612dc0518043004548860bf817d00fe01cc01151d98082476290fc6c30db1487624590f48c4f1bdc31386f8a437149421e5219830a06b290bc4d509ca106a90ac4d5082d484e2b8869ca3db02248f651f9a42647e4187830b1b91484e6b88e0d0642371a435c6950f650336296886a81870334061473f8e7e0f3224bc497026948460b08fc0a41f05ec0ca520d8482093c6cd47ad8b8201b439087aca417149437c513782ca44da904c0ef0359481e27884f713a942ee381855509a6135485d52058c4619d2901c5bf1c914806247855681fb03f40d651ff87261bea8fec17d032947ee0c08375032947e66b983091ad147de34891f58d860db484045178a2e1f9a8f9c53121271a3c84984aca3e3089c15286c90df91cf639e8728a3df1e2c3f18a9ea3db173424b8418a3cf479c8f791ed1dae092c67251ef8456090411f8ce8a3db08cc11a8cf6a3cf479c7378ccf0472396a8f3d1e7199a091472f51eb8456090c11f8ef2a3d308cc11b8f16a3cf08bc1168cd2a22f001c88b51e5808a478e2ce81d0a3c3002400c8154a3bf13d48ef50a5a14a151a8efc4f113cd47762d685ab09d1473e8e78458a3b714b425651cf8556115a8e6c477087d471e119823f1dc943068e391cd21823d3a8e6c30d06223a528e3ceb5238e3e1a8e4d1c9239d1fae3f58546a393472418691cca3b3166413c81d0a39f389c8e78e16a3af04ec0aa51d5a21641ea8e9c7a10a8d47463418fb8a39f0c246ea51cd8646371a8e4d1c91c19472e2408556a3930c446e451c786123d5a8e2c21706c5087e10f857ca38700fc0aa51c1891a155a8dfc6930d2227aa8dec2bd23771d343ad51b99922309c0878d32a0f3022c0af8fe09533060454c43d987b2054c83c47198e3217f2802c5fd200a08423f5c7eb0f3146de3998990a36b03f47ec51b38012023a8d8c0ad0045412e2f5904aa35f1ac48cf51ad8c461be28d4c3c70a55467e31186faa3270f2421f518d8e6629d28c3c375230d2a3e3998a8ea30f0b4c1c283b6a2f314b42a351498c42115a89ec695153d44c63478a94a1131664815507783b608022e5c5c70b9615f2550c1dd03fd2a7e3619088953b108c14c8456952f002454b4a998d960d8254bc0c90f692a5635e86a70daa1ae431986e2950f0b2c0d4451381be144c2274a7784460d8a4c9c0df033d1cfe3b8873e81f3264c07c8151226127fe3618790924b1ddc26583fd02ae467a07cc0f913fe45244c940f9a2622a6454f80f9132614042a98479152e430c49280df0a62443454a83e1091a2a742778461230e1e1c3c586950efa44f43f18451089a2a8428886d906da2a1c365907714ed44c64c980f90a024632436d193033d1fa61f580fb1fd51d861a287610fd121a6213844281f3264c07c886910da44c40a884fd097212dc2cd9199235245e434c8fe301921a043419183004613840a051a78d021a62898c99301f213f4434886d02a2469c0b681710fa644c48d5c15d012144c60a89130a3530f7425b51a781f2264c8d2c4fd02a21f1a8d1c7310fd1468636586fca33f01940ba519d82be05d28cdc3e308ad466603b919582ba05ba8b9c7a70eee41aa8aac08702d91afe24886bea27f134c273816e9537139c0b845bb8a4e110207cca9b0b7603e454f512d81da008a85fc423029e034485884410c0e0f7a07cc143153214b427680f910d744b4256486781a242c4211871787be165c22040f98d2a2a6207ac0f501f2008a35fc0d1088116ee38b8a95153616ec238892501a245e22ddca9f22e61c5c54a8a9b1532264c0b69199124a06a404080770b7627fc4c9815b10d221b4892817b1fd21d140c980a306f642fc01145bb932613b429685470d2a05b40d4807701021e6c7ee84ad232a0f2c84b863110d621a4433886d22aa16ec35f83690e893f4e23d8423227d1d167f181948d8311ec7e946bfa1021b7c35f86c10aba1d128aac79d0f4e1e6c84b879920021ae435184c90d4e2a8453b9107062e2a1c8408fd107361b2c28a86fd033e196c8aa5199932621a4436807d226301c489840e9810a05b2071c15b01c603a484d5149a29244928cbc08502e9465634a84aaa3231144084864aa1971ddc3d390caa31f108c22f517395322a6c2768717152a2a74237852d0a8e1e7454f87a70f36425c38885bf0d1e1ae43538aa114ee3f448b947b982b63fa238bc99315361c5c8c787b8a31b29dc0af8170a23b139c0ba47b9953213b42968a9f231a461c3c587e313261a540a781a90b9a21a44368489232210643dc85f708763f8c88e86dea327131c2265191829210643dc87bf0192) (ReplayFast.packedGroup 6 0x3d2a997c2270ac207428c5c3c5094213a2783c4d523153b8e1458289066939a67348ee3048608ac7834ee39e7a08dc771532d82b2050254dc4d315354cae0ae8062a65314a40c9442982fe10a405a4ca1995632841218ca4a64f06fc0dd8332a1f7057c87d8174a64b0b54098865b056528e62688a38a6470f9c031532180aa00dc048531f873e421c4fc91a0a63b15542a984930e114c6e312919a93ff05e44ff519782be465a980c4f1260121161d286b102be4322421c843108a008a98cc15d00f205ba909c56124254c5e35886ab05f5442e88584aaa62b13442a9416582ca04dc01149858b7e2612917c2cd245d4ba61e4930aa3e302b48f8529b845e4a6a951c31f254547a611591e89fbf13b47ef524d8b364ba20e1c03b249906ae0b381aa836706cc0e1454d80621532805c1bf20151e2629b8788a18f056c863531389f212da988c15f25254c3e2a2846f0f3e4c363e2864c8c2f1abc35590b70c2e1be282bc49f20ad4c1e02d840307d94bfe1e185770aca4c1a979c2dd25e548260bd9208a5e70de40678282a5d73c04795822d1edd43ee269833289070f0c93c85770aca1a7c36f837905ba033c1da819b070a120a46fc375070a0ed2432c6930d22237236fc5730aca3e54462860c890721940a183c324f2120c46e88a706d64baa241c143078649e41b88483113e13c49868695095a1e2c3f186df0bee3e52462c3c3078e0344248843e8907050c1e1927925d62374241852f252e2362241c3c324f2441c3ee87e721461e8446288d90a024a942a9848321f61c0c46688db22de237a462c3c324f213d42a3846125e62314237928911b642fc46652eb878613c498692ff0d864baa986c52d0a624a5c47152ff89e20f0c84992eb8d2612b47ee879b252e238c975846125e6232c94490b111a54b668e987e6a3df13b48f94fa78a5a13b434a91ef095921960a183c324f23e9c1b4837910e6219443e86c30d2a14c436c87e70f1e13c42564fa7a5b20b44007856503a241147d380cf010a0efc1da81350726199494b92fea5b315dc01082fd23913e9e007856505ba033c1bc8283050e411404292d90769231e2e788c71f4d43be1e183c721dd4c2e27c90aa90df21bc440861110f14c261e185770aca13f4983c69921554c16247843ea6071b4429553018d1e45f2884d109250d4bfe2b985650c1a0de416e8707077d3e561e183c701a2110a7c9cf931e5218dc7ca47c989ea1f2297ec48b087d4bee92583031b154be60fb81cc918f231c4705271a42e3f82937d27124dd06861bf86e50992068297bc1c124be0934935435586aa14aa97ac50307860f142e68fc6a5db1ac4976527989fa49e2979c3c3078a021c2818416a5e30f1c1e29148a5df07e496e52ed82be13a23d1c0a70f454bae2768546a2fb14c48be84aca5d312cc1ef46d785724ba2283c6d70a0e1b7a974c5f90c911e4e27a8792a0bb13d482e4bbd86fe29d25d8d2e9177a2f3c11f8bb0977b08b45de52e997ae2ed41198bcca5c30e143de4bbf97962fec11f8be697534b845df4b9997322e741238ba8a5cf0f7c21f52e5973a2ea41268b90a5c706fc0de83649ff72e645ce823f172106d60da8ffaa5c32f7411f8bf4977b08ac5de4f5b80823d6a96fcb91173208ac5ca52dd8b2601040e652db97222ea41218b9897a32f4411a8b82a5b30a8409552d78a7e14ec38552d58b2607ec01d81cc857f08bc15f52d38a7e14ec338870ca5a314fc29d86670e194b3e28e851b23894b3615685b50c5d4b2e02c805505612e1606f8b84a5930dfc56246dd8bba08422f1c52d0e65178601c80908a2f17842f185170db94b1e31d82bca58b077c10052c38a5e1cca960c73d01754afe39580baa57b290429f854113f64aee1bf8a52a573014495652b780a2076295ac5df04214ace2d185c0a563014c95652af85be1c1a956c5a703b14aae302857ca553014c2d281d894cb11ac23a8a64a2f313b48bc52a783b217043cbc7970e9146ee02a80fe857746ec15d52a58a021552951c31706363a4a950c031079a405c05e42bf813a0afa94fc02f1f6d0afe2ef82bf237746ec108529d8ee21c8a94dc09d042148261c89208a533033c0cd52978a02430a82ec0df08d641740d1529587c2118c22652938a0205c2948c2d107694a3e18d83051cd94a3618d83051d0118766bf831b1bad0fa630e83e908ad4a2e2078591007a0f7a944c4f308c6151a943c4f3246d4a1606d8198a507054488c528199ee39bc1278f16a4ff16fc52c527d9c96381c3208e44a4f70984924527982a212da93bc3ef0b9d49d693a8f1d1cfa092c6815275a4ea3a541208d14a4eb08fc1228cde9ceb39d47788e8d04563c5273ace75045a08fc7314e759cea08cc76e52738072024a932d2651cd633cc1258ef6a4cb499411c823319bd49969328e94a4e349c474582351a1949c611c823319a949be7778ceb04963982936cccb0496375a92fd26d24be33a411b8cd2a4bf08f492f526d9a223a3c11a8ef2a4d749ac11c824b1cc949ae677823319b1231e2df88c6a4d3005400b90e89eb716640e64ef99df20d0419d8ef09df33d6c19f8ef8a4cf1cc43d252659a2a08d477b5263996a08cc65852619d1634341208f12a4bf093c72f525d8082404292dcf0f060e0c141818f431b3e479473e4e699cd23abc1188e7aa4b3))) (q (q (ReplayFast.packedGroup 6 0x24c0f091d3220e1f9c3d085470a8a11844149422a3a714bc4c889b70bf24f842a241e18a5e13d44df8835220e508c8e987e6812744640be817f0a4e4a6436f87c701a2124435f9423026a4dcc00a81bf001a15e404986990972078440c54458a4e065aa21d2250255508e0689423026a0154098543f8aea18329dcd0372771508e2938fe307ba10fa943c371284545f61b786da80ff26d44e5836d0d8613d403f89c922fa4a1c4e2407f89ea14bc4da91070fce1e842a380d1104e208c4c1807f139a151423489c5138e108ca1f544193f21c2aa09c49101a2504aa1fc48b07a610faa1ec2c706f550ee1be8369076941b6030906c8fdb1e4c98084610fd950e62fb85f90d7e2732a1bc66d0e214a1e347852f09ea47bc36c81430fce442c3d08461250d45f64da89cb13921b0c29780d109161a3c885814323de45f41b485f70b76446a885c0d1033644641b48527087e1b641e4910aa86b015401144999fe61264068848f2402446438485270d7e10fc303866707be00f409a5433892204d2a18c60f26291c5e38b843ea85f123c801533583b64cd24fcc6b1074a27e2a16c491026150ae36593fca853108c23e8440a7c34f843cd5427891a154aa12c5110db1508e2fc8506a843186c9ee541f83b61ac41d28334a83b13d49ff539d8a624e72a0dc377280d506688b9156a5074a949418552a82f189498a5283891a1c228cad28309fa054493c817f02fa0f7401190f32329505626b852aa82744640cd852728094e9e1e984fb20b601d420b510f87a61f1c8a793a680ff124406882e7026a01fc0398fe3221e446499b84272809504604382c7243949fe2eb927ea81f0e7c54c40d381a604d2a06c0db03354c5623c93150d4146060a8918124f1502e23c8552a8130f6c98545e182ea05c419a81e30bc14e9e1ec93a7266d501e06d8196a8031a6c29291a707b65002a02c37b2807182406d8440a803165421e53ff8a5e15229f4cfd127d21c429fec62327b91c6e325871b08a14fee37f91c08c8f141c32393f98f8a1f929fbc65123414fd627b93f38b7e45429f8c5bf14ad4e4e358839b27254fbe2df906aa7db0ddc0ca53eb9a0631d40818d4aa7d31c2c32d93e78d620e6c8d0506b89ee41aa5aec6910d262d728bfc6a722fd4546353817906fe1b148a887ef0fe21d7c3d386b906320c1c1a2506b89561e347ee87790f9e41aa9f2d10b0a0d05de3538176a7c713e425c505b878a416a9f0d0970a0d4f7e48b868f12394c7627f931ca7bb1ac41d286fca7b716fc32653d98c4a19da9ebc6b1074a1bea9eac22b1d291266923900309321c2257cc6bd0d862be286ac6ff21a94f4e2c685ce8e8306d40288740a7a31a3c36c53cf8a4e06624fcc6f713f21bf29e6c08908394f2e579837f16714f262b393c78af21a629bfc6b10c46076c37e86c726fd4f162af913aa74f1f2c9d347618ec22a7a9e1c5650aee1a62918d2ff24623f8a8c5c6910d262d8235ac56d0aee1ad48c553038aee15cc1e39302a783159c2b785cea77f15942b685cea3bb47742e753bd8ace15bc2e850c982be43240a481db27770cd419686ad05f943260af8a9b21914ee60728022892f021c24b53b797962e341878bf0a76b050c8fd53b38ac215a42e844138826175a9d8c04526d94ebe1c98706a75b15842b186d0a75704ec17e4f819f023cf411f8eaea753062c29548df85a2237a9d3c3e720ad4e96806852aa74708fc758527fa4fe3eba9d0c5eb044d45b60dc81bd04f93f2e8ec81988b5f134c26a8332841308240ff85af1f950e26381838922da15529cfc3bf076a0e3c383539d89e244029cdc2cb077d4e660c086cb06c54e5e1f3841aa72b0b2c1da53938c5a46829c8c04502a90b7e38282df077d4e3e3619092a71b0b1498d41e189aa134c199932703c14e2e34086d0a7130f9c03d841aa70f15842b88698a70b037c22653838d021b442b091a6a7030154046537f865a0cd40b182fca6fb078c19a4b178d861af458b528da51a36241818da2a6f71ac437d5379899e14aa9bbc53f201a029c29586c9044d4dd63419342a6e716542cb84ba93ff14e44ff537189e213dc5a2536f80aa039499b536d8b320742896c0e722594dae0798130a6d30ba49a7536785a643729b2c59d20894d8e3478d66a6c3165434b535f9dee3b9411f8e6aa2830fac22f4485890a18948a0535d842e0aba919d233097107860f08022a6b702b415a535981f6008a9abc3891fa946168c28208a5330de494c535586f20ed29a9cfdb153d4d063489341153d4cfe99f87dca6a30e3c9a7c7010779185e30b919ea03b134c80e5185a30a023a9a6c37f22a54c6e1c583b4a35f0e3c38091ae88ff11fc98d534b8d4e2ba20b2c17b1f8206b40518164a2db134c8b653478d620e3c0af819b02da05c42819346a69343cc0b65347806e0ed419a812503e24d1602c8090a687167434c53418fba0dfc99fd0a322690ede16283b6a67b1a2c854c4fd21514a461c59290a3a711848e9533b8302033c1bb8196a67316fc4895337829a054c01147df8d721f7c36a45c98b8a172485b53358c460e9415a53338aa6134422e51c3832a470c0cb53319cee47a476f51c5873e1b2c7a84f5d8d221a4c5984f5183020ddc8e24f4b82fe031c0cb4efb9e963bec7a8833f1eb93d2e7a58ef306763ba27a5c341067a) (ReplayFast.packedGroup 6 0x3ebc0a180e90bad20b624880d1130229423efc15f21f91e2e03a89cf117a22fc8ca4499810a04d203ac82d093227343ef84f10d1e14c403a848f107a050c880878b0fc62a7c4da933b10c34a1c07c483d8a62442c88c86c3030226d224cc7df09e21a3c298807521aa274424c86bd02864c0488085f70f161afc3f1852720f60da488d47df8fbe20b694b80748fbf2724a1780748f0b165c2ca90aa833f1e1439d819e8f7f4f4c2c6882885cf165c30640e78d7a1a9c3ef409388fa406203fd3d31c9101d603a80e7012601fc043921d21fa0b8c0af8a3c80ff01d40738093105a237c068869b0d224dc43df853100fe0b9c0a1939d0f0e3f743c5877d0f9e1f8c8838a4515922bfc588808505c616fc0958135273e1ae406e846108fa0da42628b072296424a173c483105a034434d929901d2066c0c1887505ce0ecc2b381b9037a15d441e407f8a624dc424180d10d220ba424881350fda01fc04288608f7f4dc446f84830d222c3446b8ae1168a060c0a487bf16b616fc8a88b5f071e41f417e85630ad6173c72347bf81a20ba42488135010a29a2173d27f14d9024e0738075116a22dc8ca8b2d0d1e14c4068818302864e743c587e3220e2b4c5268af3010a060499d911b01f20da4283907b0bf22ce459a93e90125039e03a80e701a20b9c28180870916487417482dd05c6455487e814909ca057420b841d07aa4ef42e887bf105315a430642e78d22039c46f8075105a1a6c29784f51052120c17385470f921e6c0a19097253205b40c187ed220e218c0948567037206f42ba8491107b183473442e78906237c068852f09ea11843f68143029e0b9c433883d00fe225c23784631611225e57d8469160101fe06882e900fe04d241ec89708c6226a03fc14921e64344213836900fd20a634880e711be01d441680d10a5e13d441485470f321e6c3be9097220e2bf45638a43010a0b8c09a812b08fa124406e8b05273e4a541b494249053120c23087ed029e20a44338831906211bc2318b5290632d1c2348b409053120c23087ed01a20ba485f8135010a295c2318a608fdb034488c816d0306149c03e856725cd0b9e9ce8787093a14bc36189ff08421fb20c1c183223108161c7936881db1fc43d386b881cf01d434880d1105a20c40a1814f1052060499d911b0dbe0da40738793273a47bc230878b0d761af43f185070bee11042228427084603b42818087040a448c44289f9118108160ae90fc81db11840a4814f07be159c2cf8591213643cc096805f040a291c2318a4881cf4cec36f882d0d36034434888b1107a021c245921d025a0b9c3888b2f1f4611a459280e701da426a173c2e7149520f60c0911b06d24cec07c882d01a21a4429784f5107a151c3cd909720f6141c59985f915a2292c9f48b2f130302140494829828620b429788290f264e743c587e3220e2b140af90fd08c22bb4237846315ea42fc5774829905a14bc27a8af1220e2b443f387a10a8e20a441ec461163611bc2318b2f217e2c92418c075105a0344348852f09ea44640cd8527030205fc0be8369282620c44c087e722aa20f24c0c7a10f1e151c2558461232520f6348852f09ea441c2838af515da17dc23785450b7e110c3ce83c922e520c645988b1269120b693c90a9261246541ed93c6905341e4525481da20e2b123bdc5eb06bd01fe06884910d7e10fc2fb83c927c901d603f818100ea1dec4e5407580fe060403a877b86ea446a323d13521164e7203ac07f03021a4403a89cd22364cec1b480f90bf2141c0f0c7e70f42507203ac1e1028614bc27a818122364cec1b480751392424c35d86bd13a20cc64fc89a480eb03e488d836909221a44888807505ce260a03ac14d01a2209c411852f026a04c403a8055138a4cdc21380e7287220a44e341e183024462049c2e7026901fe03f82d1012626f41b686c301a226b4348807f03c2118423e84910916277c4f789d707c213dc2df915113e20e3c358833102864e7c1bc899b0bf24c044f38153029a16fc27b8691106220cc2fc85070fce1dec1fe8065130e4ee40954331a5324ca44cd86fd0bf2183c32341e1812626f41b686c301a220c441981350262015440c9119028607848ef91f313cd0786418883326dd024e03f809305a21a6c34880d10a5e13d441e81e10d86441c9a087e70f421e3c2a38461026a04c402a881d028600e49ce8155135627b409d8137071e0cc240ed2990dbe20b20f0c0d1137626fc0f081430f9211842378135136e02244c041e1903e207434880d1253244640cd898106d2488490e81e0907b1a44068852f09ea124446281350262015441e86c306da4d04416814323de26ac8d789ec905b034488c910b105a206241ec0d1092204d40988055118a20744dd8819223644640a1883d06f2264241ed39d0f161f8c348837123de1af44e187010a0e3d0c1248d2e9033149c88f8fe2812701fc168807f012605340a98691103247d4348881d103e01d44d1939f06d20de40f0407589160f4c90e8075229e008a40cc14d02a61a44068852f092204d4098805523a64d04a11881926a220f2a11c0d1092204d409888c526dd474e46284910a5e20740119229229e109c073836907a61afc4dc89b70bee20a69f0928881270b4404941e1a3a626fa049c0d103360da494c86df0f8e4464348852f09ea)) (q (ReplayFast.packedGroup 6 0x13d48a65143a28615f23b0c6c30ec10ea61d49124a84b14042a9416782ce3f02935c391224941e68a885bf1272256483c8916a4bf057403c8fe081b33e0c74a82371ded032e06580d9004541361c282269d0741343b44ded9bda35cc18f8e269bdb0c5c18c8d7c9b670fcc1e64da5861e0c4c6ea4da1864a386c19d83411bd536166d98dd6867f15a42e9432586760cfc6f64213813a17741094321963a119c593430d80220024048430b86160c846d0832306123692185c30d06163a4c1898e7e86170c2c1928e82861b36146c3830d1b1536861908da1062236c2190c32706420c3c7a64755820e32da397ce0b1a7e041466540e1a4be49ac128823b1999027e04f906f01c21cbc3a947498e921d54a11c1d900060842a10ce291c5e0eb470554158b2217529d3c50320b6008c03c841687b3122c1ec87c707a6453c0a693a7266d48ae1bc80db245503f61c880fca71f14c49c748c1891e2304068911b0336149c023843e918350bc4605413828643e2a01c143262146ae0b891ab02d94fb621b819aa7d30e8c89253e582a247ea92ace2f24aa38626d9cd7f061e38626d3cdb31b4e36341858e849b4f0c841848da69b673a546d9830f1e9d4f3e64383f71ed54f1e31d86411f614ef63658706a7730e141b95267837206ec0ff4119a4ce046294ed29d07990836106939fa066408a3ebc4f50b7e15143eb86b8a70b1f9c3d09178a6e34dc479c86391e614dc631e863b1f314dbe34182f8a6d30344a16535b884611eca0153598b0216941fc863f0b81334e2c181b50edb0f343b6874296a7334c5a95341a6b6089a940c5f3044d448e0b68175029e136c270815d224545ae27a8534a2cb1c0c923507f84ba0d3c9a882fd00324cba6dfc03b039d06b60bd81ac99a7334c6df823f048234426dfccd319fa092c9404cd3849a093c1218cf696a72d4c6698ccf04a24a02669c24719a52d4e73b8cd9048a3a3a1b9c2c506e60ed2577c77d20022bba3ecc4770fb11cd66df831b1d691b9624f84a30d3d145635886fc889f114422784c522c9143e380916a8997145437287f10fea132c83f850f034d145628a850d0e6a069a0cfc46b16a61e649a0819ea6a7163c9e285d4a6a3002c004834f04ba089c2b882fca693009c2c0932187ee0f3298cc26126d94c3e080910b163a11cc59a51db8e060ee25afd0b728412d4e3be900116bd067e2a585350a0a067a0d2c0df20021df40d2837d0df6183c5a941a388d606943cc81a2a17f14bc85f512f872644ba87cc4ed23b5061e0c390f8a1a713b4869411d823a4c82914c5032631249627b8924a32311b48c845178bba145a865c4ef2195401e0189006a27344e4914517389ee45ca173c2e7087d45ae1c9912f0c460b4c8cf86c90cf2181c87443a7874e1bea54fc67b086a19d2284cfc30a5a1e6c84b913c898314bc9a993fe897b14bc54f41a182f2428c80086c50341068e06f846b261e14d42848505097a068c8b59384833f13040cf53418a12152a0cfc0df033e113a310c62d2499144e06f846b261e152c1be87990dfa40043be860f0a2514f6310853ca6771824221530f88d6152c0d28798a5cf19ac32f8444a5c718242448440a52b06049f6527f81b6182410b82c906ee0a0a5acc46b16b149361cf91a0a4430a0c823827c99a70924669521d8d2a4a1a8fac021001e05528efc13b2721474e2c98fbc898f12cc26351ad878e0f0c2214d498d7a1b6a64dcc9b021e35228d4c4a509460bea8ccd14f266d45067ec8299160d29a6211914093bf29a44ef8b1e94d311bc534512f8e0246b2263d147088506963be900101be06940d184c7225d14f629e842308f65054350501b89ea406a8c9c4e50669261e2df8986a313040c645517d8d1642a47ae516389fa48ca8a5c4a1235145263048440a2473f8c295511f88d62c62885d10b129611d458f511d9cd63ac411e8cdea2230dac57b469d8aca15dc34e510b88e211bc4a951018a5e41ea87cc2ef2659439635d89f888fb03cc23e842308b5436630786d6a03714b480d509589ea425457150d38a5a12aa85fc6c30bf245f284ec1dd265528ce2a1931e90db173420a46c18a7a28ca288c46b01be1df480085150a2221b223fc42308fd0fa629e842308f60fa436086070c022bfa845c0df23112d1621c843308ad03de07b93588a272d1428950198b821eae1e6876d0f55144e235851296bf037c5a9c513168b131c2284b418bf20ae43264b3381b6182c143859f08852cc629a879b212e2c02592d0f90d712c3634786b8961318b4583c42308ee466a582d1f1055d2c06297910695ff15f420f90d895fb1ac41c786fa95df037c4364ae1884611ec8a44ac9a79e10fa4efc46f13bd2b1e166944294db16fc9874347868e1fba534c469163129862938192948b136c0ae90d2948705440b64a3d89a644724ffd05122c6008a4f8c3972139279e0ed81fe868f1d7c1a349df88c62ca24ebc18125c523067f988c0937b08dc6f549a389fa466425b83dd0045261e03283fc91af118409848c181a2123c88d85270e2d226e023924c912f093c7024867884e4cda3b3c7670e91218e2df90e4907b011480847bb8f521eea416c1bf037a0d723c5c04526c9034e24580d280eb01d456b8075139e4a5c03a89cf0f162cc459b882d16761c443ef8b210b7e11bc34d8f5d0f92) (ReplayFast.packedGroup 6 0x7ac61e53c183e207dc6e053b58b0e1db29a5c587079a1dac9a4d04120454cd61148dc5196e00ec990d1e30322382418f8d6ea5f308a461e8c150082478c0c88c53063e30d292ed095046208ec6f785f7242637f492e81f703f207ac6238e211bba334e1fb802d19a549762fb8def24ba484a95bc0410452404292ec22924ba424a1e7c033079d4a9e11485eea12b17dc6f78dc3212a37ac6ec83191bed42566ec8df7254e42540c88cb4a54f0c7c6b6520b8b2640aa8d4c229220f00ec80841c38452070a86bc5a500a64a9a6f9d28b03fa103c85480949bdf08dc1278cb50bee26f418d920a9bc307cc86b4dd9845240242ce91e320560094024803b25f22b6c8d4894f03d637648838e431bc21694028806f0e3a410495b4dd9847a37bc6f98dd907ee4d2402887238ee21c8c03752f984521fdc6628cbf182a253c0f58587198632cc1fb929d80a24a740375093a12632ec65a823b1989484e6e18dd1047637224ded213049a26f2909cdf50466388a905c1911ad946a6627823d1881465e01d92f8a2fb4eac7fe8192a2e30dec0c0903ca2b345646e1824b1bd5456611c82351b91425611491e52129441e72183f71c65425611491072129455e6f982391c4142567de85930b324252883c229047a37dc7de85930d6e37ca84ace4d0d6e390a849d0931bea08e4711509384a208f46f5508f9caa1adc7244fc59f8a32d41158cb09f8b09041178dc2980708bc6f54b05997608b465a4ae987de023a572cae51bd12b9e1a8868705f92b966b683131bed2b8e18f8e0895bf37ec1898e0895b72b6c124823d1bcd2b6e6fa822f1c091fde65b8cc5046232d239dc7090aa903be26a80ee8e6f38ec71c86331c79113e39d87f70e6e1e0406f8611089d2b568ab808f006e064a0d5c1ab0a5245c2565d13709d12a06358833482e7054427e817285c70b8c042812a88a30f842338450941b054427e9084927b0d648ac43a7a4160e9a3c3c479087d152e16883bc823304642a540ef81de3fa22b7c53109de424a29ac37315a912f695283ed0e110dce4d7837328a212f457244cb8a7615ba25ec373234a2b6c854868b27ca2b2c582893d09e611c429a879b212e12f4573437395ce2b8c9358a0d160a24f429884f118062b94a12910d07da11e456d8ae926962b7c35e83e101be132c0a1939d0f0e424c851836d06e244cc5658a8106fa0dca265c3ed26962ba429c91fb15960dfc26581572525300e57184ed27fe1e6c84b8531227a21ac9da8aca96373c1c0ba40e381a205ec0718192960b4a5c5728ae723ee2b2c8fd89af0286054484a4a4fa88a110a202c4e9080a05d2522c1bf03760cb21d0c583264106160c286cb07420d8a45cc5a70bbe508a3b4d041203e075c2ad8768910b14c4347908e90c346a47dc86870a5503d607a82a1242120760ed93350c462c123ead00d0bd61d9411347b9896a126a3b9c3031ea515be280869b278605442b78579246502fe2ee809d017e409c108471b837e06f41b346a389460bf22f0c14321250fb694b910d07d915be280856e87db140495286ff0e06509423c83ed0ee614fc4428a4f07da118435186b1108a0e940af85e08d4745f456b8933159a2b3c2df83e10f72207438d86a30d721f3c3ea90970eea218238dc2b707c216fc38d860f0dfa468435d8ac5089a3f5c1fd8a3b00ca0f24161816d24f203e40a18ad10bf24c0240ec3e1110e1bac1cf8ac5089a3f5c0328175224605b40ae842721351ee606e80df0f72282a3eac7cf0faa425c3bc881d07f614c41e4927915a1221628084f109ee22b458d856fa4f20544a248a4507ba4ca47e2816e87db00542b3856f0af222ac45c93c10d320fb42df917d1806484c4424773a21a4a5c8cb942508c24a9438186ff08f20ea43b98a4f95aa211452747738ee627ec4228a0a8ee71dcc88380f901b61dd4a2988450bae29445208a47149213dc2df80df07c211341fe810f1985514e4228910a83724943bf5107908a51323b9c7730eea03e415c89328eeb0604a0d4773958a45f456b8933159a2b3c15c84f70b7e037c1f080f901b611341fd83fd0792043c93c869b199111363b987750efa425c2268505220d51460a88a4502d9513e37782b0a89b293c15c8910a897057403b8174a893509421b9278a88f10b42955439860e37eaa16c18103254c1e7048dfb06223712511c6910d26288a8e0ccb70206310a8cbd1c1254a1c0c0b68151232d01ae3b8872300d54bb680b80bea42714fc976484982f6212c4248fe2a3d305743e851c1a3822916a12850102a242a491993c50cfe11e452251c1a54a1c0c8cbc69b1eba382287bd0f71b8920a611e8e5a8abf157c41450f79bce08d465b5079a426451a7f3c69311f53f160ae815921ed2916a12850124f24bfc91987d3260e15e47f7843702ba43da0acc15914893a3e280919692cb16ac7f385d692c7258c7e28f6d0c663dba4b1cf711ef218fc7bf496192c247ac8f48ed692c339bc74782311cbd257e064819692b31a9c076934c929f07e48104945871e1ac483e8fcf0ded24e613481c2922f0d3c17e47d78d4e1f5a0b2c03f02c923ee49c88fb129e4374165891692131c148e048fba85a24244a288fb23ee258a47dc8fb12be253c4ac89650e064a924acc95f129e4a94382910d12c2256427b9078a85b24e41c6894ea29b)))) (q (q (q (ReplayFast.packedGroup 6 0x15dc38392ff0d2e423a61ac15b0e0e0e449274b91a47e056a586d26b02b52afe235846910152aee0688aba89273fcc249486d89f642aa35ac68f0fd5124e1e1800f078a005c27f886d09261ad24cac17b2605230e1e183c701a24c12443ceb11a5a08d4784481d874a1ac4167881c90bf19c433388d0909308bc66547819dee3c741188f828d6b023420b415b90be17843c08807104e056c45b86b5078647b4456846310920f0c8bc9279116521263cd9097160222fa35ac5e10f02201c413815b116e22ec23488bf09ea2cc20adc53b0a023a3c03a884b02b60fb435a4845a626479498547f589f24bfa3f5c6d9212e43aa3c0c7eb0f02209c42288868f03178445d846d11861b14308915b0fea1e843c0916b116d1e0645d85e111861844362915b0fe21ddc3f987810f8a212498e88ac909311b427b85bf07c226523f5c3390bc22afc46187eb22fe14ec00784a1002e212498147eb91861a9c45b84f511862b0c3f592f5104d1fae19c8573003a089c23583c3115a1fac29688b324f2209a3f5c6c50fd64a241be8799110e428c16781db21c61b8a561c3c3078e036c99d486d87860f144364abf957e2b0c45b486d89fe124c4364ac38dfe4a944134abf8bc211ac55f882725ea22b488488be957f14bc45f4373871a0dca192ce1b064a383a557caaf060e492a55dc3c3078e4bf21dbc393076d038697b80e0956b0f1c25088d5831a14aa469d0270db923461e183c70879233629d8181229522be0a1901a8bc31784457482b89fa12da2f0c8d30786178493c882a8bc317841ba8181119a233e0a18194919b2334468886b119d23462f083c30aee15941ba838923f623540a1869926162334323878906fa234444ec7050771178644e85e1119a15dc2b2869907864c2c46791f711a5178627880210aee0bf444e88d30a621b0c1b685e1094e1a74349800f0aca2abc0e883791b620c147a64aafa4960c1497d4aa983f636fa4dec9bd24252a9e290851b09d11d461c0875104292a8e81e90ae95233f8428190fe95070c047aa4a7984ba0d3c9974a098bba4a6a4ffc1051aad275e29793852279267e8ab8cc289df13bc2df8b0c932b46447eb492d820a305216fc37905bd21f634a90f890f71694106444b87c21194308844b22b51ebe4eb89fe889f149c21e40cd933e2a0c0668a09224a03341d18a08819b2a0c22787af1522033407c47af889e2aec3d7852d0e662b0c3ecc84503511ebe55a91031505113e22780f88f2b14043ca444f8a02113c3cac7050aa9113e28085550e062b0c55f86a70a6e4a5c496864f08e616fc27b850110fa21eca1290a71412454454893e508f22ad4557849d07c2113ca0d908a819b2aec27a93e506ea2ad434d8693019a0c5c713468d81e23fa2327d10d0c9e4a941f68aab01f21c145548aa728a22a8c3c48143262229e2327d10d1329175691d91e2874300b41d045c1891611022aec4a5093e148c8e14351872243320ebc56b0ba901ae2c6864f0c1900ce2fb8def00d6484c11481d706f6425411e8cb10066372c0c78b91171e15741a890608abb37bc03585f72426425411e8cb1032235a41e0c3051b8d075e6f7806b0bee484c84a82310fb23712035c033212a08f403592a7197e08a402091e31c6a064418f8d7480d700cc84a823b0bee08a484987af1c3900a6014806e806700cc6f781d71b9e0f042ae404f809e00b42c383f31b66042c035455d9ad20c146e39059079d0f066f781d7212a08f4658819124b9075e019925d212a08f40eb8cc3032208a402091e31c8e0c7c6bb41d7a12a08f42fb8229023a253c3fb411d8452482a019d25d212a08f41188def023a0fdc01981d7032232c20ebc1d7032232da0ebc939032230520dbc4fd215500ce08e83f724ba42541188def006635a461a89391add00ce6f79095047a0f04658811d07ee30f401b83f1046237140db803307de161c1e783051b8e1a0c34d84a7187a458c1e88095011e1dac9e08055208216940eb8d30879f0c7c6ea43c1823a0fdc92e9095046217dc6ec831f1c1224e462941b7824a049c625411da4ba425411e82311bde170408e8dc5039232da08ec5c124ba04740e4909524ba170408e8587078208f42ee81b70bee08a46ec9011127233240228c15193e0f3c3b59041036a32cc1498cc70b461a342ae411da4ba425411e8def196204746e08d6b052234c41498dd30b0e0f342d186330bba1dac3ca86131f9a375c370844907661c243388dcc8fb30ecc6eb411d9bde04746698c3c823b378c6f79095047a32c42e0925d024a08f465880370b4a16e41e493b503ae34c4051811d00aa4e042818191210a1f6407f4de39bde425411e8cb124ba35ae01994528b83497484a823d1bde1704016803328ae35ac11e81f725f135ae11e8231266a310a2e0d25d212a08f41188def045217046e28cb700824c822e0c5c10b4a497484a823d04524d2c0f58cb30082478c6f1831f1ad54d2e6f785c10b4a168ca2445c1a12a08f41188def04521704a2a47ab832235ba2e0d34b212a08f411494231bde17049a58d31052237022e0d3b50b0e425411e82311bde075c3d585c0a8af32c4a29c1911ad135ae0c88d6a8b83161c11485c10c66514ca2acdc5196e01048f186b71c11514ea1194499b820a4c6e9542383d632cc35b804123c6378a9e0d3c1187e) (ReplayFast.packedGroup 6 0x904124822f1cc922464448cd9045633ba444c23104863332441c24104922f023b9c31d0ee521be2ca86e490db127c295485990ae0d2c557485790ae4a8c6c3831d1b61215e95183150632362a107c1d32066083a108c5df013a4ae4819821086ab0d5c1aa46ad8d5a417a42acfc521ed214e29784f5214a4572420d0a322b90cbe1d8832e8a1f2104287482fa85620ba0d9c0350365214603b909c904f057c54043d995760f6200ec01d104d213e130904a909b4d4453c406b8bca01aa425c67f2251211e13592ee8ef709943bd484384f23d6a420d2f100fd20fe877807e83cf29140f3482f874a4dfa413c01b152d203e298913c90131acc4f846e38a4e4602228c6e321ce114239fc1e5066906ce2c5873f0365200628087108fff090c1248cb08ff7155424d41cb839640442b08009044d1e4e6568307194d1dfe93e877f0c6e18ec721477f9c0a18cc701469d857a40e4811464d9ca634fc2248e408bc3394c72086351c9d124e2b19112870f3f2427390b282af055c47141a59f323e7c3198fa080ff124c03f8387033a178400e8017034a237c07f88df0aee159434c883b0ff6037c3488d3c834b15dc2b2807f27ca1a5c0d28387033a178400e801702b6237c3ba80ff23f621940a18c35101a20243ff880f11f60dc435e91ee834b01fc1ba8181001e15cc2bb856d0aca23343fa86cb0d2e065c0d294250f2a21943178e271ca21dd421c81d110de39341268dd4834b1fd403f83750349124e03f8387033a17842bb801d0aca005c32688bf116e23343fa86cb0d2e22cc347807501fe201c06f8d670e121234a128d5f0926119c456464d870e150c03f819d0bc2007400b807501fe201c06f8d3f02b61c2a03fc07f0c9a1a743bf88a90aee008445387930e0a228427a93ff0f36425c17e93c30d2244041808e168f271dfc2b9807f115219342f0856d11461c1c31786110fea229c2bb8565113e1a5c3478e508eff01fc34e881f1462220a34ec07f11291936326838700ea1a72326c69d118a01fc326877f028601fc45185e1078615dc2b28551114211a445386990f2621b444f464d8c9a228a3bfc69d25321b7a34ec387033a01fc2f0801d002e03fc40180df1a7d193644c93bf24050e76448878911110e263bf87f108950e1e1c4839d24d601fc40f83870732436c1658858873b0e2403f8895073a449441343898042003c00b801d1086212c03f884726ce17841c4885110a611a427a807f108e056c42b88550a5e42948b74389909601fc42387f506ea213c8fd838910aa050c42b86470f120df444e88528a974fe46a4450581b61832208c0331c090bfe32986511a46041479841a5830200848e1415b830214fc365914a82af1a3c46c407f82b601fc484884d1066210403f884d034a055c19c80210aee0bfc0ad8573003a1c0470c841106fa0cec92a8e2906f2089a208d0ed02b50696420807f109a056c8d78157907614bc399883e80ff1a7403f88e123ee239a03fc5e1034a11a442084f500fe1a744268179033a056c1e2801d002e45ac3cc879b0f3a40040d090970f4e104407f881b0ff620fc06f8b85033e14444c98aef0d6234ec0ab84c90a0a20ec24d9057164a1a3c4174411a2d61e7c3e2879b212e2aec7ca85f70822193415b881b0e0e1b7c1c79354882316fc58088ca834b1a74426883280ff213441b8ab5109a21040ce85e1003a15b42b2801700fe11a420880ff1a7e45ac72480df0f321e6c2e781a1212e203c0d2880088232aec9df8e4880ff1a7455a88410ada10447ca8abb00fd1046471819d0bc215dc00e856d0aca005c07f880901be11b46b18d610b9e104497f869726c623620d2c5e108d2056c1e185770aca0e3c35881a50dee14a42a581930d3221b48fa454b82b60e3c2a5880d01b642fc3ff4ab58b7215dc2b28699211d251646d868f11cd1a7642687f5067215dc01082fd0d3a47d4432888b9c2e0c146be484d82b6120c4a283c324f221040ce815b0672178400e801701fe222c55f8ab5109a037c1e19279067215dc01082fd0d3a34f41838d34909b21344074ab5878649e42b985770042159429d93110d2e1b444328ab505fa385c1808e26957f2cc4400488b878649e419c83ed14621a744458865157e2e4461ac0df1a792e4647d89d7101928c62bb8021071e0bf483e494582b600845188b91186a120c4078701128930d646288009723005c420819d003a040407f85e11663037c1e192790d3a219469e4a3182b61e541e19279108205e40ce85e1003a005c1bf8a3101fe213482e80df06fe1e541e192790aee159446c8ac310ee1a5c471868f06de356c6b383af1aa928c6241815a909b20242f188fa90832cc4426815b10aa2b0c420836f146224244284b31909a056c169817b0a820ce42509303072a4d3a586cef51dc208fc73349959dde3b6c11f8e60909b056c19c84a1161a14ec42690bb132921360ad8b0d0fea17842b985770ada1594429884f10aa1a5c347910d109a4efc2df8faf0e0618bc42b86111f552c362f08b0d10a2214c23484f516622152586c15b071a2c345c88c35072a4bfc65f93950aee159434b833900420bfc007837903a247d45574cbf8aca15b42e8815b186a32fc85c83c3001e005c6b5808d242e126c4684d6ba412056a65fc5730aca48ac3064c358ada30d42b285d11722)) (q (ReplayFast.packedGroup 6 0x3f6a4aed107202201140b645d589fa17bc2ea81b68e7f1acc39f495b92ba142c4ad4925943a142c50f47779d22344c11a8ef489734abc1dc445189fa412c25c444b936e26fc1fe89b8843f107c10f43fd8b7e13dc23986a708a20e241f0844b0eee04241fe450b8d4e184449283e10a15249635385370b7e0e241f089248ecf13dc2df83070d71184e9fc86da83b3169c0ec87670c25417e114822b045e37248448cba8c970024325505d88ca112e2df844aa0af140494147c188ca4f6a3bec4732195192e21387168897184432587c10efa428c225421f843e0d8a444c2491111413e15091f0980f0e3c83e46558056301a00ec01100391016281840485ff195417f41f583ea104a0acc4e102b116162c290d681eb06f407a492da3724704084892ca0971a0c8b148a78892229a619c10518652ad655a91dca0930e943f050398bde2112819cf21020a3572364c3c5078e3b62313c6c90c4d409e1e98444a04343cca214761860a1d8280dd0b508c53fd620f91428297052c9964fdba07a18327ebc07f24493f361278cba9f9305740388174895b47542564de18b1a37827e2c60b2555197635886cb073619727d5c7110df5186e84c93fe88c718b403f861a81e3118c4ec409381e2024a7cad39313c13d7e24691489eb7182433b4d239a0632740868d229eaf190471c4f4d8a4a149c1b04f498c723c52228c61108a1034e16b90f0810f021c0694f458a4a10fa779c2a5025d046615c81189db3117c03f4e858c0a086c141450d886e0a1a285c50d0a1534966928e851d1a094466b4e85849a093c6874d259a4a3aa41258f768a17142c8bd4e818aea159c8274bd78082073a185c1bf03720c2a5e7cdf71baa08ac7044995932a2f5c1198bce97af2f5c74547739d0239b412187729d030c0c1839258995b32b4742831d1ead39b66688e6d04923a020ebc56303ad39de72e8e65860a2f4a72dc2331db11eb602885a50f59383e82492a89beb134426985b69b033b7467d82391e2933be11782451de133a61fb874097af26541168e72979f3bbc1158f12979b2f345e78233047e379a5e7cdc5045a370a5e6cdc91bd608ac6fe4b7da6be2df49ea8f1c96fb471c1168e7c88af0f141e3845700fd25864b08b7d179a08b41238e64979b39dc11d8e5a96fb25848f5824d26612dde053822696e7029c826489f913e2f5c5bb82391799227e44f8bcf048a2dca44fc22f045a2df244ac89519d233bc117889e99df33a4779824519dd33a61238249046233a25e9cd811c1e2f4c6c148918066225c4488e04912f00cc6fa4891845637423ffc8910ffe37441208cc49123371444b8cb6905322444144ef795160dfc5014ed5845e36666cc83071b39366e01d81ed202132ae1248ed4994b3294117823d1b3532966528231195533967de85632755333e721935103a13336115824119e52fa677b8e7c905333345f4824f10512fa6667823719c92f4e6c082311b112f0e5e18b7117a6090c1818be897a70c0c5e94bc39e8a2ed65e1824917693d16181824f17d13c5e940852a9df33be418d83031b313be69478d829def3b9411a8d029dbf2f143518e8f860e2eda743ccdf1cfa08bc7354e0f841608ac70747358e6a394618e831f1b19390e2b08563224e089a713c1ef2041386e17c82f70ae200641134e0f8636363c11b8d9a9b03364c6c782431b0137be1178231195e37a68ec8dbc9bc70adc08a81091935376615b9257048609046964dbf9c8638cc1f88e3a9b6708641404db183020d8a413c38f104d36a623c85568cff1b1c33f86fc9b4329bc2df8a5c9ae7491c9528154964b0c045928d750e96361a592cb2506030c047068da1062a0c646e3878b1c2d0c06181830706020c147138dc90f1635ca6d0ce0d062e35c26c5c35d20ce0d8a6c3cd871b920c6c6b94d87862a0c5c6b44d75a18a0c6418a8dd49ad737341818e12964b2c946f6901500164d92592c0452756158c8224325864a3684592833d1bd1357e7438d5f063a0c6c7af874b1b51357e74383031e8901f603e816c9ab71c242ab4d49984e328a69ec2e928653446928816c99b31e743d3879b1fba13cc86983f70d710d9e3658366999b224473b8edf046a33f265fc6350c7a3812656c303060e3ad256dc35f27491fde56d87f6994f161c01883cc984f329c0868115184d329e621810b1a65328e7008c4b021e330232ec6fd0cba1bda61ac59904da465c21a826d204a403c0fc841c980f16147db4c01846a08e45dd4741804e1d022e8c59303f217425c8c59904ee3ef2364c6c70d92186c9134b85a28e18342cc91c89663215c9d591c8964b36847064aef9ec22bbc7a74afd837606f41574aef86823bda54bc38f152e2bf255fcfdb0da92aee3c28675156b16442c790aa952f209c14983bc9503002c0484a799df23d22351c4a50d4529162918192946319dc38649f185421bf24c9c24917ed236660086b7180d101e28f849f204a101c22044a1837a128c25085eb0b3215f23b8c6d3181d1cb695f875281831dc439680c0919b136c2668174918b135c266841b086e107245fc3ef012922de251849f1fe922ce01b84a1094a028ca1a48a9899a4de2453c5a7256222863b38614913f08b4688489d845208c47de8ca2912b225444e8ce5047633da44ec251047a3b5a44accfd1dbe08e478b48919122) (ReplayFast.packedGroup 6 0x14c42268a8a879706b40909142873700e48eb437ba52e0d161bc83750e0a1c0c1d983af01420da41a2837b0a7644341f083cb13d50dee1a2837b284a1184280910d28a2502c5a4850b16a90deea128461075e44941bc8345019a0dd438183b3094e1a6c280910d2816256c15c86931e3e24941bf8b030a162c2a1a2c37906ea1c1438183b3075e02841b4837b07c2443429d839b079626ec1a28976889b193c3488a0307f716fc4ac43e1894e152a1e5c4f92072058a1cdc17b1f82015c56a437b86f20dd41b491250a021af4886940b28a2051c34d88fb06f60ae43488e0886f7193c1fe8aac82cf0ae47f341638fa6127c04a808f230a015c55a41478a621af42788d450d6a1f742df90a322d228649a68afa828b1fcc3e286d6814302840b384eb091e034410490911ab502860b384eb06d20dec1bb84bd0e1226944e690ad00cf260c88688f5139e27144da8821104a25c423985bf09ee05e429c8005139213e4a0589c707c2037c22683a5283e1f841fd8163202a4ba2002c6910d8613dc2df8473093a14c440791f320d61fac3ee87e3028e0c140a283cb0d521a943ae879121960d240338517014200121bdc16701f213ac29d8369097a1c241bd89a51306056c31481810d620e6c38d9037139a1d9c27c886d10ce460a3b3c8f5139e0ae42fc8fcc82cf0ecc0b38209891e43d20b3c3790e060ecc1ba83af09d61ff488683690a9613e4a0589af02ce08244f9890113ee276c4e0875fa2d6278a104c9af207208244f38988841340e41b486910896240c4d0898d057217e410490851e79112e35e844b068a23b44b983fd12e90d1635386bd0d2205e41bf934d0fde1fc43af90970f4e0d1494387670c9d26be4d789b111e226cc4d389a912f71af41fe454ba21a152c0b392071386184c4f989f70ec3276c4e093f312f5184e309918b12f227d44df89e9095a0dfc0bc85310ec1184e9038613137625dc4f693f313a9270ea05931509a2134c26a8a2d1fd5184e29892070f821ad43098ff08f83240c4e189a113ca277440782b90bf24fe43e046138d1e14c49038c930c261e241bf81790ec1152e4d789ab1362152c4788473134d152e47889b3131e269c2df854a8ffb443429d8501284a4494521816d147a05d4a058191031a053c26d807f22fe403421584271636410c0dc892d10521ff28bfc52b275a0f7c7ed844292b7256c4b65091a12204b28bdc07512e13f367e6910d0a0e27143f284730b7e4c328b5c6c507f9457e291906c9bff37fc65e810f1891455e4fd92bb14810d1e362834695b3455c56c5089a1122cfa2a5c5f90a62152c5a049b7893e26da844d089142d455e9648a0aa187425c6a249b9854a4862309c6bd132226ec4dc85f90a62184c36b5091a18650f42699090a2a30604211847928164c546ad86e911511b5e308846d0dad0d9e1cf8366a29308a41bd4b43a21a2d0a848c2992499324e47f88f311da4fcc47b44eb8dfe1c14275914913a113ae8a4848d19261c14a139003139e13ac1b49090a117422c442509193922694298898321221ad28a5c48d20054526246942481df03bc2a944ad89e21a3c29884ac992b044464a488593a2273c44289c8a2873f0426a855299270b3c6494d458a624f42649c7050ce250944c14c7d98fa33ac0858c9298fb040c0888d44946b244c51a891498f731ec63e4abb89a62aea893d127183544f609e82f698fb3db463e83f71ec5449e632823518b1444e6708d0f1836334c6854e8d845e343267bc011236530065dd8bd504822dea565cacb18d633dc0888f1294cb2e4c6008b7a94b73a3468782351de1246e48d8a6508e2450452d5109a2b232ea883c0c921361d12741c24f1a29351e7418d4718d543e687c8c4683b3176c0ec50ff8b024d642ee915e9a8f351c78950aba15637f287cccbb020634da87bc63720751f4602b87d0861b102418646f1988e32ec0888e1e8bdb17b42d886f10c5d43ce534849aa1e30a3c145935721e13b662bb83c708c63b62876c125006e4d1263dd0ed1eca0fe463d50ed87e20fcc63f4f77a1e63dda640cc59190208dc63250eba1da3dba763d0eb1d8d43ce74682371de143c694086f8a1df3dbc745824f1a1943b677782371d1543ae72b82371d6d435e1fb85849a8f042c6a34acba1d6435a2a0c54115953fa689b8fe8a1d704540878d0ca1cf21b434d4e839d0631f40868c2ea15742ac69b43338f960cca862c0410092110a821c0ff218a410a86dc02700d9435e60d90d38226312a866c17d02a9431602e80fea167045470f48b9a03e22e281dd03b257142ae0848c469db30f1476c4e83822a04246a848a18b4e228495c476d837a107c940473d8bba08f4741458b8b1600d402883f30eda4ab2254c4a90e7a4a7a254c02f09511d26114806a8e33177432ac7190e9100ae01592c10ca9383e3228e0ea14f18cc9594ca78b3209b48cb43cd80624bb41e640c1806209240608ca6a14b0444950509d84524db284cc69501990bae11482eaa12b4f3c7be413f827e14aa847c6951f0d422e1bf89b4a1130dfc57b5085a61610d480150718ac641c22f9c5f30da11ad635386bd0d69419e6fb8e09045e3322225c8f313821af4225504b80ea285a808c0331af13f3634789c89deb00cc7114e91884a40348268f4c943f09046e44a1d9c463f346e449b78f0a))) (q (q (ReplayFast.packedGroup 6 0xff43f489a8873b036c1bc819b0286443416f85350a0251441ce83b68973034c16b89b3099612e2285c8f10a020fb4a12910d08f2250423089350a1624da37dc6fb11123f8a1dbc0db0336054434d940702fa1dd417b8527076d12e6280940b00fe0de4a03817d0eea036c17b819b02a2256c293910d058a0ede599916d07be3f8c527944b208e472216bc379076d02869f580a10212043c64e40d381a60b5c4d640d381a60b5c1bc89b3136245341be84b8931b036ca0386091586066c8b68a4f222e011c7f142d792b60de44bb82d7077e2634069870701b6501c3048ac322da3f8c527828724be40924c6c37902a25032069c37901a625da4c5c395224925de9dc83791649087e31f8f14826f04dc27441898312107c828802306c20bd410f4975a67e2c024b9c00523b50ede38183b6897312e41da496d8d9641441b140ed8d4e1a3c076913492b70de406a8959829e066a382c705248d24960a49020913b025c8fe82f691134f24185488586da423a433c527087e09e421e450d9e42322c0878d18843b10d428641898312006410e485181b64a14910804504f9204621b85a085f70bec8e440e580fe03cc40840c581ca031410c9324908316fc8b9879c904b092478948218bca18ba40ed1b7134120560098a809023159476c47fd863a35a208cc47502311fce1f588508fe33e2419e8f028fdb494c70c47e58c663cb23e9cc551c16043c665438789a61aac919421d843a362a078c38708d203c21c3c9e108de274a0c2c387137206123e0c4271d211efe1f990a48ee7129c8df46cf84921b3a225c2d308950d1612c83448ecf16048534761800a1c423afd42b10391c6e0f890ec8dff0344a1446fb800a065236bc2b70ee51b3e44e88888d7321bc8b846b5800a37f2354c6cf14ed1a962f9852a8d27455424887ec8d1b08a442a93a10ffd186e1d988548c272fa46668e868a9733cc1278e6a8a7321043ee4145828a45ba28bc4ed0a5e186a24ec49d061e01fa049c68d09ca024a287c52f217e11a496c44eb9bf20ecc6f344ab8066393a225c62307262bf438086230726467c55d862687c30e4c287862315f90d1605390f083c3078485f430f8c5a4f5a077cc29184a0c3c61640a19866308a033c4d52179001603392a500ce4804033855101de24241bc92470d3600147f388f711fe240447785bf0bf23ebc3df8fb2800b019c077855708c2155426a84d306f20dd4484855101420d141f090bb00ce491c34d8369089614e48df84ab1332193c4c88811102a05e400244ab85724a1c7a187e5075a1f1486c86fa88973fc44bb896f16824fe490e43e19362507c4c543458a6a507c4c440a180ce03bc2ab84790aaa1354923837906ea24242a88369068a48f4050844b0f8227b21a2c9f30c26437c4d740ef91ea03bc1f084ab12e2019c2a889c50a7220844128369139e13ac4da8179068a00144e444eb80ce3f444d244ab89d60f8607789d100ce15444e289cf0d7a0ff41f089c681df019c4e6848d01de271c8b0855109562712275c0670aaa05ec26a907489571a6c2338067237e3e8a24ec3a50c4d0f860338da8868b019c92341479ace04147a1411b859e19ea077c067239502864fb89c113e61d7c4ed4067828e019c94b848f01de45ea033c14707c20fb405084ab139a0d141b4811b00ce269208dc14707c20fb44e78691014213ac25589cd11ea01941bb849d01f2271c15c811b250d0f861f084ab828e02841b486ff091a50944e789d109d6452c442908b13920df425589a489d70d144b844ab8d7a0da46a289830fba0b3c0ed87e121460d3c871915c868b44341a2444d81a244642268527000e1c5a24ec14722a1046e8d1811a889b44642938819001a1c5a1f0c1470e110ace96682b286f7015c02d8fee868b05ec1a2801715a90d160bd8ad519ee001c00a80551fd1046e236811a82c710f413d843e828f0ebc381870506ea051c0b189f316d62c548929451144e462c5b0910d0a6a13c44ac90c91b41058e0a383750e0a1c0c1b48b17068a058ca17918b1fe650bc90389e91a8a1f9c3c783e082c70d14381870506ea0de41d983af01420da42a5853b02c50d160a387030e0a0dd41b49451068a2c5c5b184f10a6a500c8f94345a8a21a6c382814723160ebc892837506d20d145878a2106fe38b21a2c4ad028607d69888534828f0de41ba87050e060ecc1d780a1028e0d1406689f7284a51445b2869b0d262bac247910d2622057c4b68b5102920ae42df93bb03ea3cda1a2c14706f21c0c1b4834506f63fcca1792070d2226842fc85070fce1e3c4f683e1891e0f2e0688531273a12ac0a183c922410dee1a283790e0a0ecc050853b02c60d141bc83750e0a1c0c1d783690a950d160a3837906ea1c1438180a100ca0da4a12846128a21a4434d8345079617e47f980850a0e0dec20993f11c8d0f2ea128461028e0de41ba8703014201941b48691068a17e4283910d0fca1f141bd88fb169616fc5a0437b8fce1e3c3f190cb273a050c9888adc868b193c5498ab721961b0c3f18d4482c713e481c910d02c5051e1d780a1068a3fcca1783cb028e0dec90383750ec1051e1b4837506f20d14a1780a1075e0f2c1bd8ff3240e0f8435383b3091e034409881470d224a1c3f187a70d7216fc4ea414781e6051a1f0c6a70d7a193c34885bf0fd6) (ReplayFast.packedGroup 6 0x6a21c4d3472206050c43580c286a31f6407141a980ca08144c841838c42265a071c0a5134221fc44080650306030c0d48aab01c60c2e0cd9229102506a60328183018611c43e481431b0e066c8168dec830702944d08065215205448d2868b155613cc06684c1152606040ca40fd8302446a052c0f900ca03f427a80a50186060c0a886e1019a14bc9ff8691103a1e643cd879d131e428c84b87a7152a0c2c4ce4183814a030c03280cd0d7a06a485485d508a21a2c0c141a981fa0194066852f0e661af41a881a906d206540c0899086a31a4406641a9a102019207ec0fd014a030c4b790a90d1617540a88065019a114435e8183a1020da48fc40fd81f202940618a0d06a103b61cb873f213d029607c8183035203f405280650a5a1ccc0768a88830703f41c4815f0a06060c0b84389835203f403285e3132203b61ba838301d906a607e838d014a28040d4879b1fba25bc032815f0a0622bc0b841a99f86019207ec1a901f90ba63ce87a70f36425c3cc90a3226103f61748a7512420194296873313fa05ec07e8a7b08d6275c06642e985d248244fe42e980ca14b41fd41a986ea0e1407640a580ca14b405285450f3a1e9c35384ef01990296032852d014a06a417480cd24861e643cd90a3212e0e220d4c1a900ca14b447785330f36425c066877310d60c5c88043fba31a01920d4c0a50352120c0668065094e21ac0a186928353019429681a90a661e643cd90a3212e0b4c06683898d7a44d4a1d8d44835306a449082d300ca437406692c3124501c624880d11a7a192c038909b089906a693589fd03520c2e81490dc83531bec0d4418380ca038e0a190990f65029606680a506e6281a052c0650a5a21ac0a191fb151d01960328005019a03e438280a50286038c323837d01db2a1c1da40e380ca03e407180ed12122b02076c0650e0a03340528143273a3f743e7878d0ef20e240c1864f01c611cc2778a851342131428089872339029607180a51342038c052806526222a12052c065000a06540bd80a501da4c444fe40ed80ca00140ca817b12de029603280f923f6029448483fa814b0194002838903060ff407c80cd0d360c2c0cd8195014a05f48fd87050c9e1e549888bbd01da06a42df88791a210fee03280cd0e0a1a3c1c4864f133a0fec4c8438980ca13dc327418380ca03e432780e3019a2424171892f12561a9c35e870509de1f343d390a30712456ca18892681c703e403280cd22ca1c0c39c406593360194494887510ee038c35f8369140a0194494887510ee01d41ba9195151a033406186c309e247cc0a181828d7f281403289290efa0544061807511be2a3435f80cc8efb019449480d10335019607c899b00ca28141c68a7e80cb1fcc54680cd0d860db453f910302be030c278880f23e61f743f18143214605b40b8934d00ca140c55e8aa5152e1df43808ab88fe71fcc53f481381ae441a3f9c99b01f20dd486e838307720b4c3f9828927321c1a3f9c8270e0d1afe068819b0286511488d86c30a621a3c98085f70d7e16ec52785c1157211841e493ef15491f7e14793988e731a6c3488e54868f0dfc1a391528e0b030ca2883fd2006123c4774351902e204c1a843fd89f2033407c91650c9e5144a0583fd134225ec4cb43fd81f25144382899c833b400c00293ed2625030e07c819d156e030c558864f019a1af43f988fb12122acc1fe8aad08f250944cc419d81862ac41f68998818703e40618a03071a29f2061c0f9033a030c47d419d819a14bc0ce820515161b2c53e86b127ce144c3168aac840b47dc066419d89ea2adc353819d0e7203320cec0cd156e067477b8a7d01f2150c348869b1caa4d9c38340c3833a237c54580c3156e3bdc4ba80cc8187237c545899909ea033458087e714fa1e843ef80c3040a20c491b47f395620b8e00288c0818721cc43881a901d2053c0a4912d05c61fcc061488f856e223c461496b8f0208b41238f0881b303644b58eb1047639aa4b5c233049a3c224adc46d08ce2c7a4a0c6330c6a3e6249ad3711e823eb43228fa08fcb1f947948f330c6a3cd23f2c7e50c7e18e479d47e58fca3caa461cf930c7a190c7d2488f8c7619147cd488997a22f2a424c849049a092c6624849996209446e847e9884a11023c4c8491bf11bee1c590c88823104411688968af7375ca10822b1bf1145e28b823f049a381228bcdc5048e3742285c2511e7d132e65b8cbb047e32c225cc31d1ca9121634a8516876f186c884439da2b2498c8844379851e0a343644333857229b216fcdd71c9e093c66542dd96b225aa09cc4911eb5034e1bc813901a60b7416f8977019e51148b6922f090a01fc89c898c85bf25dc09c80d305ba03a4042926706f20efc067848313020b8c3358665040e4bcc02f80ad213504e61bc81388043002c010813b066508260798fd682730b7c069929905ba033c8b688c3032e149c294839d027250bc0aa803904110e7628090d122450b7e06982dd076a4ebc1df40e58af6039216bc38f12e50b16881838d268e288ca0940d381a60de49c640d386f2034c7a582c5111e22344d8895b0a020b5c84d944b147d0b5e949815d0df50b1606982df0a6a142c16b837901b6066c0a184b90f120b140a7815313550b1606d8379058a45b435e940702fa443416f85351e960e7440d89a70046)) (q (ReplayFast.packedGroup 6 0x4b8427b456d8962213c8ec80d300ca15963c48e0a8a672e4c5f2822f170112c606984b105964922258c0d320e212c49b083b3195a1cd41ba93aa8a5b003c89b8fc08963034c838852d09624dcc299860d0bde17ac27544b18a5a0ecc069907100ca2e442b2856d09620dd42b9d3ab195915b63c289b70c1a17ac4444565972214b43bd84eb87660adc06980651996375c11a84ea8a67418c25d452d8876034c8389063032212ea284ced50f2514164a78e27055d04fe351813e89f7399c1258cf089cf139c74a8cdf04a23ac2273c4e71d063e0a273c24d09cd13de2bd84f39bae08cc6fc44ef8162065a273c24b1a591316751824b1a4113064248a1c8907387c1288cc08397034c0e544818902120c18286cf1b1d120e6558ce689033294118823d060a33d223bc481060a11da22bc457063e0c147a944819e1a34141178ee888f70a74095444d889a36f223bcca51b25115e6dd83071b4511361828f54882339b478682411a090ff6069837504fd0fee9b78734878f0c7c7344367a41a3282127c367049e3cf41208366878b23545da8b70878706443ff4379976e09fc66843779766220c5b743679a56090c6804351955e4c1c0c886d6866b1b5c98341cb8596072a13fd00d014e063c78b4161806638ea006c00d1046003445e800d02c21a449e481b9037e42a4458827f0f65060e0c08182866737e46eb823519950b161158d8c858742a447d427f9b4a385a0ffc77500c9060e0de81bf06cd05860c1800502c1079e16180648307003445a415b837a06e48b691e700c9006e13f896100c900360ad800d075e0ecc06981bd0376006c74082ae8037056c00683b301a601940de81b9037e397441481911cc900360ad800d01a601940de81b9037e184c0c88d84801b003c0ad80d300ca15e42ba81b9003e003400d8567037e0eb40f3888d05a6183429a85f91eaa0c0c75841618af206e42b381bf0d3247220adc0d300ca06f40df81ff06ba0ccc2ba81b90ace0b140c1815b02c22bbc73f823720623bea199c37106d62292162c1bd0372034c0328961037e07fc1ae857920c62cc20ffc0d300ca15e40de81b9037e07fc4b09063239107fe06980650af206e42b381bf076207fc8e4837106d61a7c45293e5107107fe0dc81bf1d2a0c0c7a74183837a06fc1ae82cb10b505860ad80d300ca0dac0de81bf06ba06e41a08d5e82b7034c032836b037a06e40df8ee70606397a0abcf4b00c904667a88064822f001490740cf819e0192072c00f037a46c2071c24b1cc503860078005040a066c0a78fe2810b0ddc032407f840e474c0ff4017801e03a40428149029e0644563400f8aca15b407092ff09f6038c2e78117078601fc8589309001e005c04780e51c9238dc62a83f71159045e07087f501ca01fc1e2871115c21c2a072c0e501c20f0c93c87f510650396072941d0f36425c07083c324f2034c03293c30d222c049438e551036207c41b885f21b9039607083c324f220ea070c0e500fe038407285730aca20fc282818281cb038c2b98565022e183416288650aee159434b856d0b9e03943888faf117616fc456411790ca039438885770aca1a5c7d9807f0786003c2b290b1066a01940b08f4306f23c2c11b81d11d690396072811702ae034c2bb85650d2e01fc2b9856d01c618344688477118d045e47180d300ca17e407188e081cb034c36f80d301c60394032815b0e0e15cc2b2860d0aee1a5c03f91ad016e23442308477023217e4474880b11b623243538853128a45e466c860f0f361e9436490970e6203748808247022d056e06985730aca038c30680e500ca01fc468815b08c211dc19985f911b6228c8bc86c306de430c3cd43338a5e0ccc46d88a3128a45e43618abe866714bc27a85470f36425c85f88990666200a08cc8651f65039607180e511d6237429680d300fe15cc2b2860d11ce234423b88cb10ca1f5a072c0d30ae615941a8860d01ca046405b91ac823323741a888e701a615cc2b2860d0a5a019403f880d057211d48bc879f0f8a234423b88cb10c6183c36480dd02310d46370835081c31204070439588f250920a3c1471a5d0e260bd8204858f0b1c032435180fe0f1457088ea866b036c8d642c580fe0f0c1e380db23990a161268e7c8507104477a4205800a065a0d4d1c500c9061644a828300c9060e03f83c3078e1e1a0b0c8bb0572201a07ec96b0f023b9411d8f3e81f338441838e3481c701fc23d80e18c4a115a066c0331c4637ac82f8dfc81870a140708064814b109481e843c80cb038c052806501f2033407e815f2206030c34d869110d639540a183af06362a6c0b683351b36375207ec0cd00ca47dc05280f906ea29d2071c1a9014a0dd407c40a5819a058406180a501c6060485040e382c2030c0528151220622741fd40a5814a019447780fd01c505860328fc30f363f740b084a70d3637b20b0c065028621f2052c0a501f1038e8fb8990814b033407180a500ca05844d08a0d218e030c2848a9282c3038c1c6898b21720e542738161035a0614827899105ee0c92071c06501c608141a886b127ce183c1fe80cd283a1e6c7ee82c5033e060c1c48064858b01944b782c52206030a1fec20501c60d443588a3300c90d4610280cd030201944c790a10186233c435420580ca0d441028a7487f717548fc435186a2) (ReplayFast.packedGroup 6 0x8a48a347dfa52a01923ecd27f00c91f5ea0880648f9f08a49d847cd84524dda3e5c229265d1f1611492d48f7308a496e47b7a59e01923d7d28500c91d76114925a8df708a4924460d84524792305c2291f791826114900e8c0b08a4806460384521eda2b7c60500c90fb61148fbe84ef09dc032427984f20192136c26d00c907160e2806483a308a40e8427184e20192134c26900c909ee13d806484eb09d4032425f84be0192131c26300c909ae135806484df09bc032427384e60192133c26700c9036e06d806481ab0354032435f84520d7a132c26500c90986130806484bb0974032425584aa019212dc25b00c9096612c80648437086c032425784ae019210cc21900c9031e0638064839b08a40e643838c060192170c2e100c90b6e16d806485930b2403243498c120192113c229044d0a1e143806485030a0403242ed8c1601920e3c1c700c909f613e806485b308a430641f585b20192070c1a101c207d41b9897883eb0fb495240e1834203842a984ff284a27d44f981f513b103860d0800505da27cc472850114de512c3c380e085db06841a4800503ea29c41c1853483eb034c03282ed23f606740fa89e9137e14c4347836f269a423490f438f82b205c2176c1430d7a034c032800506e215bc29a82ed28a226241c1c2cb26350bb64f48a6b05da1bea1a4c1a101a601941a4848713b22d3ca2887af168d0d262438b4c85db0e149ca41a193de2d9c29a8b3522062d6c1c18b11071a28941768b69101e06843ee42ed96ce2cd429a8c070d220bb441380d300ca0e0c588836f0d8628940bc9103152e2d6c34d84f11a8a47cc3ee81430eba4d1c0b68349002e0ecc6cd820b1cd10e0e59a8375166a14d41c183b9071e1c1a3dac3930c4d109e21380228f670e5c9be43ed87da49ac3d3c4bd0e210fb650a80d300ca1e9c51283ed28a228a45108a270f5f1af427885352622050c1b891f28f0f035c3c347a7942a01c44868a270f4e1ebc510853502be0e3c5078fa713ae050c23881710a06286a1c7c38f21ba0dd43ef93e68f5f440c29a47a78a861c1a3d2cb930f4a08b41158bba8f4b2f541198bb28f3f106424487108f3b32dc1238cc48f2b1e743ca8f328f3b08b41238f048f2b08ec76e43c381a60f0c032478da08222e228bcf6f1d16090c789434782f20d1a185c5171c4637241218dfc801f003c18540ed801e03b20c4c00f031103de00780f68197003c0654789801e2d7a225c00f08951e1e00791068f0b003c920476d801e1db22a0c00f0a811e0e0078fe88f03003c7fa477d801e3f1230bc00f0c2d189e00786268d5b003c3564779801e2c6a07ac00f01e9056600781588eeb003c3d74773801e4e9a3a2c00f23291cfe007910e87d3003c1f44739801e2bfa398c00f13451c9e007881882cb003c0b24705801e3c1a2e4c00f0b911b7e00793368daf003c3e546cf801e41422e5c00f0b951b2600787448d7f003c84d4693801e43a2327c00f216d192e00787b48c8f003c7f1441f801e107a310c00f1fc915f6007857c8047003c01145ef801e003434d84b32331152e443911d046e152a24bc19b276217bc5274301860235d48e88d8681d30d341a58e7680e3003c074814f001a125c0388fe3223501c600780e9001a054492f8071092e0b441da83bf1f9214049d7449785a2003c24b801101d20644006814f1249125e00782d101d2003484d819102a2109c310849700e118860748191029e054446f80d300ca005c2e08443204a0f7c44d88291c860d42074c00f001a465406980e912ba1a6c1e745678ace50fa30dc61b1d5208cc782461b849a08ec73144c5898a43ba2eac00f12d91316262824d04a233522e9c0d316e5093e12792588b9f3a4c75782471cf515ee17c8aae8ae700143864217842e0192284c0c3051e2d4a282c0d3137a019227bc3ef0ba511964ef8b1d164e119459a44b98e1a36121e7c4b906360f3a1e0c4f706360f0227bcd71060635a225cc7fd1af90f46002853f0e1a1a6c0b343b7a2160de6987895085830b047478bc485830c0c18e8bea83d32f2c1818bf082cf2f2c18e8c1081f33a9c18e8fa280d712e46eb401781a613dc2b98017215e17ac1d7806506d20edc0358504802f005c2b980d300ca03e430d84f681f3034c838857306ea45f400b84b100ca2e449a180bda0ce2b9418f8508813300145ae401781a617ac30685970afe451c3bd884f0ae613dc2588065000a1c1c29f8375274240347218099015a453c00b84a70f0a21b426886e90f061ee4080930706f2090407c82c102ce00c405e901707a1059e74d863b1d3903e63ad8727017a00c407c401781a60dd42f5860d274213dc3bd85730326390c1d780050e0e14fc8a3884f0962157c032800d23c241f40f48017260e0de41208dd502ce462a1bcc57906f20c1c66e457986060c7468341e9a742004429f85eb03d24d0437487d5260e3b7c120830316f115ce2b9857786ea1ef22b9d1d90962034c2b99147032215da296c0c901ae14b22bbc5771b8a0c7418d8d9c8aef034c032857704560c6c18e8d948aef034c0328d69063e2f3a2b9c5e70ac2476421984b101a641c4032837503221a6496f813f155d13de069907120c60dd425884f7077915b65e58b8304822f9a27bc0d30ada12c4838806509ee184c3bd8573032513de1be80d300ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11122f9c35b0be518963128bb31782091c5dd46258c4a08fc1268be28c4b2fdc1218bd48c2f332471f81131c11039602a80e48127024c30b8c91022634ca30bc10d0ea916d66138e011a76042462545b19e56093473945af847e3a6a2b9c23f18b5141e11f8e988997141c2658245143d141e2658dfd04963712240c81d04c111de690824719f111960e8909d0f590f4661b822f18250ebe24092a7107218349ba869b0ae6141c232847707a2141c1d783bd032619947ff4573a54e183434d84b726ea204c0ed85ae875f0ebc2b2448189021fcc004884d254e204c34d9387044e0d343f084650a0f49e44d244818bee20e4306859d26ea120225acd09060a32ba258cbdf17c214aa24eccf3046234b223ecccb1c9e092470544658fe600241ba888687b31c2c98f914887a34e1c3f143a987520c741818bec87532f1c1838bb886f30ea41bc8dd507530c741818e1686f30c1c6e3433785a612c2196ce1f1982092c6e64311a7ee185a16ec10f017503be07782dd189604340838c1885bb042c43f40ef81de326c08a8c9485af001429f870b276d0ace9608fb684ef1a8c5f78bc90622303a104c6a3058107a60a786bf23d21de20c6c74b00d503e634293aa80cb0b5c1a4806504ee034c042818d1ad61d2c07c418d8692021416b856f00ca09dc069842b031a15cc0f480f9195907a62b9886f0e9607a20c6c42b05ae0d24042856f05da09dc0698761031a003424e8627012e32b429f82b30de6439a0f4c1e9041103e60c686a327561a1c16e857302ce1f6c07c42dd8d4614fc3ed8e3f063a373216bc34901a61d8417682771b0a40d439a416f899e13840b742b3801a1a4c8d386f484f71ac419b42719b9a384c1888e3e8357001438587110c4606ac1d489a484133614656938b11a9024e7008cc1020a34ea032c0d3000a024c032834901e70edc0798b0711720f42079c1a1160e22e2032c09304e2001406980f3069211f423280d3000a01944e540f3869209c4230827b0bee082409880d301e60cb4006836916760f6416b8b2e841309c4230827b01a611a409880f3065a1f5c4e341638d264932049c8af0412189406980930ae618ac230827704f609c400684230efa058c9b5910b094600347ec83d701f6191c36086870d0232b2049c0d304120014457862506d2021430785f7166e2ce457c809314264f2c37387ef212e099634885068127024c8da8378841322bc2f283490c5e15ac10480850da108261a488af0566021400281a10bca18bc2da860f04ca09ec13885f701a60b74155820907a32ca4235895285bb00140d08369055a0df446b88b5162e14bc36d87dd21461b9c16e42b381a6118413d827107a20aac09882b287a30014069820911710ace00288b884130d2413288af0bca09c4159862f0b6616a42d880d308c209dc13d832d278a12d4104850309aa034c51689a4841303ac0068415083a0f5c10484a507a21c9c21748af81a6188c3b088ae917322e4593846d12a122e623a8469129922d65ab846b12d122be13b88af0ac616546568735116304ec04282fc915f188c316800d01a6127429a800515a611a4567432d800a1192137c2cb04de0cb40194831869e20c2196c28b031e22bc1e081f703d605b419689a4915f029c1378005069e1a8c40186050f9a14ac167870f175d12e600284b8915b0c7c80848a586d24e3a04cc68b21520262451c855113b06441e7488d89fa223244cc15122c5225600683e92291223e298907a911b05448c14887a70e089a441c6050885220699e88fa90ff378c64d810319f121f62f8822690f3164c40b880b030921de2cc82d890eb3cf4797863f1e6d21ce2cc8566906b2fe45c0824517c91f963f2888f0c82230a3d6c5930ced1cfe2db857c8dff4a9c21e45a38b060fc42d190188a5b160c1fb87ac86e7342465783131a5d02d610c80b481e303c44bc837313990f2e0bd852d032d0b5e7e1869527c103c64e6853510ea23fc43989f505ae237c4df81a109ea27cc29786b10a7e20d443b80170dfe1a4458087e70f421e3c2a3846101e20f2c39f89e890ef21d494888fe90eb21d40d089cd0a6a0b5e43982d713e921d64e6887313ea27cc069837123ee507434889bf0a6a1e6484085111f2921ce4e689f30dc221cc070473b8dc221d40d080e1097a27a427c873a90eb21d44f4887727d2288243bcb610a5e150c3708707165e1ccc8a68b0f06fa0dd41dc4875a20627cc4e6887381a60dc4517422984522dda13fc22904fd21c61148cce8acf08a482944978452159a043c229092d01fe114807e80cb021c032413982720192062c0c500c9219e971806483130624032486590ce0192065c0cb00c921464288064843b087403240d381a601922afc2290abd058e0b180648f8308a43e04863845241c23b6c2290ed91df63be806490bf08a47ed485b9ebe0192424ce8500c921161148844907f501c032483d9b66019241dc22923a520e6114902c906f08a467248338452389a418c2291c35209e1148ada8fab08a43ea4823845242ba173c22905cd207e1148b84903b08a49d0481b84522a8a40cc22910791ae611486b88ebf08a43af48178452253a409c229201120361149078901708a4815480784524132314c2290c51200e11492808ffb4d6c03247f5a6ba0192263c229098d1fce11491e28fc7) (ReplayFast.packedGroup 6 0x8b45ba4755847208bc5ea4533909e1c4429947378372148c28f80db08860194130856f04da1ebc02285230f5e128c24f84a509ae133442881550b963f1a20bc51f09ae133421e843f082e10543e282788e4708cc5b746ff8dfe3002381c70319e11c1e67687d91a1d1c0e67f822d1a251bfe5ba823f16dd1bce789824b1ce51b6e42b813b23911b567778e8d1e2513ee3bb84fb047208cc66d46cd979208fc5f2468f8d66464c2db4543a13a1bfa29cc595234e4192282c6450c722c3478c82331cf103363aa80cc88df0ecc00b87010122034c1ba885525be228c219818f2706439a234c0d7065d0ece048889101a50cbe0648022839b2e9c5c7824d1735039e31f8639105103861fb83a1005a1c8a048c2d305a20b2c04880e101ce246c0d040e781c2024416580e708da11d42398a592282298a073c2d10596024407080e7039a244a073c2d1059602440709141122a11a448c40e181220b2c16882d301a61c0c070832f07662474230900311f614c448f93df09e21af407386d50c7214e21d9c6350c7e00cc147910d0bae3912197c2d301c2024423080d3076617e4019832f051e0a3499943b385a60384381809105960ecc2398461200611bc52f8a572816140452e84f10a621a3c4c280e688df11cc2368a54876702442309176865f11b42398b42839b11bc239891881f70fac07d845881230b2c1d980d301220cbc2cc81cc865f02441d9871b01220b4c069832f076317ac16c432f81220ecc069839d08720cba0e6c14503990cbe6f88e1f04663732177cdcf1986092c710409185de0242070c5430e060382177c2cb0766034c0cec819256e066a0a2c0450082066a048c3b301a613041778145051a0a3c0ce82cb05a20b4c1d980d301ae0cbc1d8809121e617621d8c3ef0bb2104c1d88dd1062a388a1d8c3b11ba634c46e08dcf25621e5c3b343b1849a38846ee8e251a6e18cc2c2432f85de0a340a2828f033a0b4416983b301a64b9419785050762176421b939721e517666e68e3b049a387a282c19d05de06f414680a701ae14b40a280d307660b2c972832f051e0b4c32386c90a0a05642d0c8030a5514b626d84d7094a1b6a282c0d7014e06f4379842d0276008c1d887790e6e26221d8c4d109aa018a197c0d7014e0a340de819d05960b4c1d985d727661e8c8fd832f02b210c4379842d0276008c82d921526450cbe26d84a52646008a0acc181277a14aa0a2c2ef051e0b2c16983b30e060cbc2a782cb221a502c2ec82b705961c0c169854301c20ec416880d302b216fc99c8a5f028a29520acc0d30766056469243b194ba299c82e8a72865f150c07080d322ee175c4b18e3b049a17e46d08ea0860343ac180823b049a3982180cf0104663a8a177c3b30a09078e62b823b18bd06761d981e30512034c849828901a606744de41e58336065c01c8646806b00d429641e385960cbc42183b31b0e0cbc0c5803f07620a24165884303c60b4c1d9830103ca16841ae8db10d9a4e6417782f120c61c1ca0481548b430b2c1d98b24865f0a2416583b301a60e74197819a83c70a2416583b301a6078c403839d10661682403c1e324be06ec1d987868e3716546ba41e385120ecc06982cb0e3605b4197839d0376032435f81e306011c6e653871b07391fbe3c387ee8b4318246539270865f166402281cc833b0b2c368415992121c0c069800502b21ef421c84330bd606042a988a90be6207a0acc2cb05c60a34144832f02b2127c0ce818b100d056619782e312120a2488685d7037a0ec406480d7000a14ec426885b0a0250940ac84370ef21a6c8d5842d102a16840c5886101da4eea42dc32f05c60a24146910d037a032406b809512fe1b5c77184d909c6201c0318646909b0014426432f8e0600142f9832f109a51444bf484d8d364722403c1bd0192035c88680050a76065429594470de650942a9813b012a134426a86da81c7296c0718239100d20a66948f7f04963ab2403c23319ad1fbe32381968c37186c7bb47d9845a33ea3ebc23b1a591f0629487b3873a1f5426040e381c633b23d6c5eb072d1d561418755048a08fc1168dc323b232d23aacde7047208cc65b91d91b89142e78e850b1a0513ce2798e288e4f38a4727824d1bad1c663e5830a8b4705ec88d452d8c72168a254c235095109fe13f82628043006401042e1805a14b20b4c1690f6504e6170813887c30b4c1f046f38f82034a368d2b701a51ae635c80648be71a1c2f9462b90e20972256c829050112363f18064872f201c069427da3ce09f2178c397105a107c1b086a905e215f2143c1bf0d0615f208bc2310e31019e5a98286803b24242469425003a0b8c47a401d8c56123480193fb003a242482b89c9139e274403389b506de12b40a1811680cf007403394268ae72e4c2b9822d04762f8a2b9cbd504622fda0bbd1e70cce030a00ed4170039037e2b98c6c803b1234a12801d121225c200ec005091a1bcca1286d10e4e24241678101138e037c0bb89b503021f6434883710eaa00743d6869b1e3635547b98115237632123d6c005033214ec24f84f9096e4f8ca0090608eab1234a12890906e2050c256900313911c9e9fd848d284a24244e846f3891a509448489ce80f301e48b380228db7018c0114627a56e189a368c909130518ae00280db288a216a313c6090df6)) (q (ReplayFast.packedGroup 6 0x5dc14784bf02be198c0b88289051a130c3de8181014e06f430380d705e214b435988090b6e0d6c26e906482e305dc144828b051e130c0b886630f7a181c0c084bf0d1e0bc20b8c4bf0842057c145828908b649e480e801d02e2050c16982cf149611fc3e48a4c88b712fc147845b02ee10dc33980a7003a121616482d30e1627e432e880288b70b2416782d505160a24147828d0842130c336866f08b6103c9a98df288b718c493c843d0c0a171c7a6432d9c6e392462a8cd31bc90bbe33389bc83c732040f1824d0466319a0bbc01d09860b240bb84c305920b4c318828f051a0a2435286290cc619a422d8e29065a0bbc326832107de12146488cb30b0a32c2242c24b09091a9e69f81071995193616a82d30c9a2532352c4c30592199c260445ba88a116a314c4c309820b22070cc8f1f2203847d742fb8db60bea30acbf91792093460445fba3a2062c1b0417782ee49920b1c1bd0446058a2f1c39f03021aa40b14079804601e43e884fd07bd172e34986f4809f172c0278c8d1f6235947c78f9f02160fcc2248a34809f093474f8ea71a82013c63045cb9f063dd47b58d57009e321a2e3cff70b8e3e0c7ba8f851aae3b342ed88a68b8f18c42e3824d1d663a7c7538e591a823ad42ed85870b4e112436986150f7617ea2e3ceb106463eca2b9c5730b8e09346468d651da63ea486b8f8e8b8f3df47b58ecd19a6321a2b9ceab1d3e39646698c608a6f3a5c7b0824d1f15143e26180d9059111fe16a82d3059e2934488846b08e2292423f8a4689cf181435244db8e16139a25fc2d3097d130e16984c3000a0da416784da86430c84238911e89b729345298a2f14a104fe09f88268993294c4fd834714810c4e7aa83131b79037606e89568987188c16482d30c524f7425fc2cf14751286002870a890b041c6984421859e0b4c4c1441781ba247a1f0c0a705161be47ea8802877308e46fc43919f661adc7d4438d851e47fa1c2c37122210dfe7888c6b1e2a334c75c42658dfe3004122824b1765078647a826512060e4c0f0897311f90786069890106e20994481839303c20dd40d341e181a60994481890111e60dfc47d844b03c203c21bfc4f512021b0c29780d304ca240c6a287e70f42151c23083e101e2143c2a288f9161223da132c8f501a624041b888f501ba09941c281a684cb23d406e87f904ca23b41c883ca84cb240447a80d304ca17e4078801d11fa4b0c479426584ca0dfc47c87dd214624048ae860f071a4c5447e438d8fce1e84a0e890086ff09943f387a10fba428c480837f283a23f21bfc9010d7a00748b480f084cb099448042c38d2a223a0d3c3b901220ed20bcc69b1109046e29187d10c8d037606e811b06ea23d208dc0dd06ea12841b4895502f2046c88041798d161a54161411b8fce1e843ee90a3094203741ba89550a5e1af400283690dc21c2c27a86a70d22457491b87eb1222183c23085b9023603ca06ec4a10a6e0e3424286c509b60dfc0bc893f0a5e23c420b87dd0fce400485187a122661b9c26484bf0986183c0d392370f22037422484610842116c49b44db871a23c41c68905090a1284892837d12ea24fa20bc369082e487a242c931071b0e344a1848511f60e3425085e3120e4fa447a4485871a440c47a438d89420e342428949121e178c47d9103120112161c6848511f6440c25088f3258623b2242c6bd09420da424244a1800a0da44b384a109b623ec34a888f0fba428c2b98947229224ec1c6934d121515ce002837512a1136e00288fd000a440c49d44a1800a034c4a84417901e22020bac4db099a15cc0ba84170a46128c2ae83750d464d0c2e081930942476422b45c1893e12949c84573882e070c06944178b8209ac0e185c10082127c25288cd02aa17041358847008215cc20b84a10fe623622e0c573093e147c1979025088515ce2e085230ae63f2a2e0cb9110de17043b08b8b063e303a2e0d1d9093e0cbc812851f0cd210fa2b9c7cf04d914ce41c826a894309bc0e444078df609b2197c32f207e1704197849f0b3e128c26b84cd0eaa101c61a81f903ee1074244848709421a7c3888e290ee23022250d2a704d1101e299832f03721284953827500ca15cc203820689431e5c2508533065e06e42b9820701b6101a2b9c51f094a102403d80cb08811286299832f0092127c0dc852309461294250856f0b96081c04581550f5d1286197843b09ae13642b985c7109e1f6425047558eaa0cba3ecc5b70ca220d2299c32f0a661d5695380d28a670cbc26b84cd03de07b420e8489118a1f640f5859f0eaa128c24f869f0a651d560f781ed118a0cbc0248523093e12947f641178b02169408b45c1865e201c95382750a3e01942208409080e1704433826901a600143aa4807865e4a9c291883e8eab1c446028c0917ca2db45c08641021e25a22e3c4d7093e13341978c350c1215cc2e384a08ae72e4c2b9843b0ea91f6626b84cd09164f323cbd2a7065d1de63bc8b7b16fe091c5ba47798ef2264c5ea4779848a09445f147778eee302239bc1ef0f7114ce24f87a717022f946078b6d021e3f9a20bc52303290cbe0dc84a5099a1cdc20b8041256e202c2c99389065d105e39b8417090e122428f84d7099a110c84e803b0836205c3bc80170a651de63aa884f17251dde1238be48ecf2e4c3aac75516f6) (ReplayFast.packedGroup 6 0xda427a85470f36425c90f8ac481d30014385853f0e22002c89290ad220a1bac377914901d204fc56880ef800a03bc569413f80ca118433b82db147503be4eb8ac481d305ec44640d5869e18aa062c28908f502f64568e4c81470d3c302813e80f301e400587ec80f301e4042800b031901f6006839b02d607a203cc00b0e6a41646c2800b800a002c13f80bd03ae01e4067807d0e161c4433581351552028c55780c50d35028e0eb80bd00ca01e4067827f000a1c443358135155204c405180550e1601f4074800b001a1b7c34d80d50b86171493940d5a16a0ea4557800d0c9e063c2be408191a602ea03ec08100f201f40068745017a033c0eb827f0016200434d866b130204d40e7816b155d020603c807d001a02f406781d700ca3f2432381930d7e0204554883c810302f403c80cf03ae09fc00281350cd61c4203ec14f00f901e607480bd001a05b48d3869b05ae054427e807901aa0e3a03cc0bd04fe0014388866b00ca16ec0b680bd0d360b5c93c8151000a09fc38591290e22195c33f866b0a7e212c07491a7116e075c032800b001a14ac0a5817308420a0415089f9088e03bc51d808100f105ce93c800d155201240b9815d084d0b5e13f800502da03a48d383310e150b063719404831f064403282c1050217d446a416d82da02f4005827f03ae0de413a8aa9000a1c4447a866b08b6328a0b6c00b06f205b400590a9017a09fc0eb837904ea2aa40028045039e07bc87d8711126619ac7ae861681d3163c2c9800b06f102f617480bd023a06440c7827f0016001489488b703ae452416b870b0e2214e432b80e90cfd0ba605e811d0322002c55740bd80160ba440b83af10760bcc05e83110492115c32f884e85d309fc174865f0ec10c5e0c0878083af09fc0eb42e984fe00141db827f001600141a8884b07b109fe00580d306ea02441e2827f05d212b419a8bc306ee18142c788b7234e2352174c27f078a0244069800b075e20ec1f0427f81a604741e2809106ea034c0058351270e41cc1d9400ba0b2002c069837501220f1435183290c561814127819106ce09fa127c24f062e4eac343831d05d10c5e193831f062e360a194c00b078a02440699059078e164c40587f6827b2984221400ba0b20014250813d06520d3c1a594370e2219ac32b865f23424c5c0058465078d0ca68a4813c83af0014a1b413da0b20ca48548f5d027905b6554816c827b04f400287110cd650dc82c861704ea227209ec3290942021400287110cae04f423f8405019e43f40eb82f927564ca49fe440588fe0ca42508085000a1c4432b813d0d4614fc24284990d0a10140eb44998d4614fc17c82fd0d62101440a44859fc205b40eb93aa88ff0ca400287110cd650dc23f80cf093111fe25080050e2200342e48657088f4f744994329a0b212840428005286e1c4433586570652111c067813515520f3a223c3cf155209d4223845b800a260c47a85cd0ffa0c82194c329012d111e09a8ca311e90ca609d8fcf27b904f609e913d06523f3c28a436786ce2f1c18d8b8886cf0c7418f8b86864f0c9c1b343c7895a06441e3442181523fe41404329865244f2208c0310b0e17fa16ec02705b90f8622b82f304920c421e3c3c717a50dde1bb8ef885e70bcc3c943c58cbe005a1b9c8590af50c4e15b8dd90626127469682471a2a0ebc697837303a2158c83f83071a110c4e15b8249048a08bc7c18f09075e3ecc1e2804526a20c4a1e2c249048a3e0c15b83af1f6608bc78481d10ac641fc1838f5486e701149a88372818b0b1c06280eb26d1031606989a521aa033c00680d3074a27e406286df26510ede0278710872b503c3e6437786ee4a347368249060a32821bbc2430606104218bcca104923622188cadf1b310bce18f83051a0d0bc635c848c814702b405184ac85df1654349853f0fc61f541cf831084f71b5c13d42eb85420a947d542e983220ddc1e242d580aa0164156887d05690376095892d01b90b4e02782ea84df064413742cf803a12f2164c1b9037a006a161c5170b62091c11f8ea2833b1bcc67c418792b62ca42398b1882f305e447d80dd100a23d4850815102fe05f4398891082f325540bc89511f861e6c84b895710d60c5c1614179803a061c0bc894c830f0e5447a417982f2255c4a98611088e25544a888b910a505e625e88f482ef1e1c4ac87ee82e325544a88177128607840b8814302a23e9c47d417183c2254c4aa895109ea05e447d90a90f8e20ac345817082f3254c0bb894312aa25440bc914913ae019406d8461222a22e20bcc4a702ee250c388817912a905de4a8895512a61c440c388fb0a5e13d40bb8fc2830f1c440f08151126606047e880dd032905de17489571fa224ca0b8c3b712960f24420923682bf191c4af86de8283066c9188194809f013c26182c9059e0672027c2c90986013c17784bf0282130c38d8171084200340bb818b059e057c26180ed164905c60a0842102ee130c42b91f90d06165421d882b0d2d0506287804f884205dc26182d505920b4c16781bd051e0a2c1468289014e05c4178845b0cda19bc1f084bf02be185429b804f008611fc32386bf0046061c95e814105e6139a23fd32300c616b4a0a445b85e205c40bb8289051a0a3c26182c90c62116c33984370ae5116e00e8177014e121425f42f18842))) (q (q (ReplayFast.packedGroup 6 0xd3440c834f0fc22692070c34f027d0136026807701c10cc6005847c8653002c1a78cac812f002c6568735069e025a0a9c00d04ba0d3415082190652054c0a88783075641dc4c1432980ca002c151867504ba0ca41d58065001619d483b84b908a2260a194c00b07460fec25c4327a78e3cfc31986411e810c867898f491e310c4e7b8824d1d490c46113938b0c0a1d92057c0af059d05060ab86df0281069e0cd90cd032d02ce2ca83b0815f069c06980af1016063c05980050e4d069e002818f254a157405780d30a76066c0cb92350c161f02059c18f0872155a057c18f000a02bc069808727364ada057c1a7016616542b19409031e4a9400280ae834f02cc2ca8005239102ce0c78005254a157406980050a76069c05989bc85ab0c4c285427b84d201aa127c00b1c9d07c60058d8482b3002c3f640f39f1e19047c640958a4a45d499484c70b361a7a047c037014e002c04781950302063c04a828b0f7a1c6204ac037014e06540c081bd0d920b5416981f71b0d023e0c7818b012a0b4c14781f703fa0a2c047866725a210ec21c80f317562e945cf8b8f006a2e82079c7bd0872063c005816b1532356c386408f814e002c0c7818b012a0b4c0fb828f011e013c0ac81cd25ca511c07985d8811f029c0c5853b221a023c302880310da5062047c037221a023c02b8095031e007400580a703160a2c16981fd03ee07c4147824f04f601c4384427ba21a14eca2390032831093e11181bd099a136429085531dc6053c2fd8810812b002c04a831117320c2c3e2800b012a0c4401b818b049e443413d9117011d093e0c7800b049e029c15183210c0a10b41cf8a3086430d542d0431188661ef41ab91d905d33fec9d48b8f172e08fc5cd4095806e029c0c581bd031e002c04a808f00464434252813b072a1c2a04ac05500b60164053800b05aa0ad41118095086610e432884590abe18bc29f80710aba4ea204ac09500160c2a04ac7cf00162e64127809504f6445a127c24f172d025605382d50016015402c82b5012a01ec0c5818f05d20bcc3118fd302f20c8471d8e01048e387a179c18f0e210ba605394470cb60566038870c812b46a404a910d031e002c1858ffb08661944a268b9702b102ce2b08397016202cc1aa852b07264eb216bcf4d0c090b061228c20857f091c1288c1885633b6c11d8f1284ff087c3ca8247047618fc76d421f84fe190c10f427f9eda1904789427ba00610dc42242079db608e467c41e98e0e33bc6c0418f831e024400580d303d209ec103830b0082029c1da83970ac2074213dc18f03d2024400580a7076a034c3d6839707da0c2a127cba7048e2e6a103d1fb0f7907a60698091001603320c7c09101a6002c0c781d783ae07a412282391bcd07a66018dfc83af2c1465b418f8016034c048816d099605ce0cb923502fe12020b6c16d1c4638141228cc482db05b4128879c82db37f41248cba82d71ef41ad906481d314a428e852306b21f52057cffd032a04ec8e1403380663e02038c6cb100500ce2e7824d04863c6a005c0af01a60244005801700e211bc01980e902760d3c80a81910c0a093a074c07106f202bc1ba8033015e01c4237800b002e034c302819120aa110a038c033015e0244069800b002e01c206ac0d306ea220a005c0af0122034c0058033017b2e44038c191075e1fdc06a81728017002c0578091078600ca005c0af08de002c04887010cca18043bd80bd00e2034c1ba86050452089c21f8193001202b482a81510e2e2a4404580e901263f9a074c617082d02f6057846f0ef6180433287010122034c00583750c0a08a4113843f0326004400480ad23c20f4c0988ad5230a24b420b4033815e02440698033002e19943288631017a0ebc8ec909d027e00ec06a9067063e35bc64f8d6d1af60f440b582be817b0f3c91183c0806702bc04880d300660f3c3ff83c111224b6c3418917094a0ff2019c3af027e035401980bc815f05b40c780af01d245241d78181027e0354019819323b202f20d5c03b213903a6057818f02da002c032827504ba03a40eb8ae3063e391c72686410355075e6bb8d6f1af2327c6b68641031906ae7048e4d1bee33240c6c09d237a1b7209fc88b060e0c7c6b840e9831e063407480050e164dd482489a4815f063c0b68005172202bc09d80d515ce06ac0429441012d02be057818d03b604fa0d5c1910fed02be00280af0e1505ce0b981ab049232e41838cc8815f05b40c78b91015e06443fb914904420d3402280e9001a09ec4d241ab9c2a0c1c72640af831e03a42e08b91031a05b40d5800b000a09743b0870b0a7e188c15782b10cee1bac46a8207015e114c09091ba831f03a44d2800b02da41dc0c6c0e9130505cea1c8e0882db013c3b0416b822a043c654414f89ae128c39f413f81d22692077d14900c903a607480050e161c4456b882f14a103a6002870b01d228ac07491031eba4524077813f029714c4032800506d22bcc361921f09e247cc3f380db02861e3c8a2813c827f0014385836921ca4202077c00515e247dc59640e981d2001438587110016052c0a7914901de188c09f414f9416001456984ed03020214298869506d201d4499854921023f7c3cc83c90a222254567414b8a7e052c0c086cb111a2b420a5c00515a62b44854868b02961184160414b8a5e) (ReplayFast.packedGroup 6 0x50c0708085009a002c1b48e551bf2382c3a59055013a177406a8e191c6e0304018841107ea0d0c8f940dd849e02fe04280ee80cb0194002804d001631a405f8c8c810302148a48080817b08bc7a14097801620e40e491d901e6025a040c00b010209d430e408180161874070826900ca0014026800b01023c2c6478f431a5e02f47d94081a6ea002c25a8081000a002c06e8c3a810309a409f80650242043c040413f8016367c1828f0e8243002c2264081809a002c09083050102365a090c04d00163bac040c09d004e0202070c0852292038203cc00b1ca204846cf822f046237a403c4121810a0134005831f063a0c1c6cb8e6b106e3baa070c04d001637e409080050016038462a4121801609d40c88e5081c31a2c005827b00ca002c7278ccb1c1602f604e88d3013a0b72058c08522910266026800b01310216026800b010a02f40588191066502c600580b11afd02f605e80b1010a0604002804d00164a9c40b80e11b2e30ec6da8db90b06048465781c923b209bc6de4121971a05d411e809d1b7a1efc2cc8db70cd2217a070c085009a002c5c884aa817b021407080bd01c202c4042804d0016365c6f78d9e81c302c4042804d001600ec0c88d97058a367a058c0e10d3602c206ec00500160c1463c40b181ba050c00580b123b21cd2079c26f1f6503860a180850016038425d92a70e69038624f8143010a0604026800b01ba038425b84cf0a7212aa070c0851072002c2cd90351b0902c6058808481bb050ca1640d5813a009c39682128163002c02684aa802f0b9400b40a381a6013400584ab23b2187204cd1d909550016002819100161874002827523b224e441c8097063e028c04c800512721eaa051c00504ea476449c8839012e0c7c00581911b790266002827523b224e441c8097063e013400582310322365a04bc04d00163c2c7d982311e850256026800b0956034a03ecdf91bae08ac7054005800a01ae0058cca80770134005861300f90016002800b0fda01ac341803b000a22c4005861c80d70014005806a8077002c05b8005009a184c027800b000a013405b854b1112025c17880950075025e00580b7000a013400b854a812b08d46eb407d80ca0a0201dc04d001639ac18e8f0a800b01f40058939155202dc01d809500ca0014822857f1c16393c72485dd0c821c4a03ec04d001637e2002c04d001637e449c80b703da00ec04a80651552002c03e80051e723aec79f85a50bba160432a4095a13a0cc2002c63103da24e4005807d1d762aa479c85a5013a00140328f3f0162160439e863f1a963cc4090845509360fbc20483cd1e4d01f649c8aa9001608bc032807d016202543208065049d0256318822f00ca027400580051f52177450486430576407c7cc8101020a358c22a849b200e1024079407d80fa08bc0328aa9001602547d485a50d390256117818c80fb08bc032809d03da2aa40058ed11da619042c085dd200901e6005831f195d01360268217009a034c03e8ad7219e001402680d300f201f456b809504c6095c005904b1c5e05c4844872f0d620baa03ec099012e01f403c804d00ca098c069800b06d214bc0518ac509ea1a4406a86d90fce1e842a2854715da118481340d58d7644ac57c40a3a3ee01f204cc09700fa0254026806504c6034c59d8af509ea2c0429787e70f42151c2309115088a0f4c4ef409780fa0254026825d00ca098c12b80d300161a6c7ae8fb3012e2cec8fb8af4812f3ad42c48d2f1e8618dc7da82a51ace051c04d80a280fb0134069800513960134069800515a62bcc59b80790416002c1b491250132284c1a38b390d621bdc363889902962cb203cc079009a0974131825701a6002c34d8277012e03540b38cad0656086415083a500fa037206ac00b0e69025e03c869b009a097404b4079809a034c00582a300f24f5c06a815113490356026825d00160e1c37a86c705f2361203cc04d01a6095c0a9825d00f102c61938fad1f5218dc79c40318062153480b80ba814700bc1594095809a097403c8095009a0974032825701a6082c00583690cea4814152829f040206b42644095809a0974032825700160a8c03c8674809b02540518337012a028c2f59149009a013c24640a381460384058800b01460d3c3f640b1814602541a985330c1a064a051d14901aa028c04a82d1059604fc37288870c0a029c058822510d211040c983110966226c18684e11fc2478209fc5610b361e8c434822681ab02548a483ad051a0a3c302800d00160d141c686f90f0a0e9c26984c305a2200c434844107aa1fea051c0950396082400580d502ce17cc05140d5812a072c1bc4095812a035480583af02b1035606a8095812a01348a440d5875e025406a9148812b02542bb8095001a002c00b86070f6a04fc04a8375103a002498c85eb0be64e2c1bc413f812a005c1ba881d00124c642f5800b225e04fc437856d062104fe04a8375103a002498c85eb001608242b6882681ab0d3c0f84095801602540c8837520e615c49c3856110160ef41c58372812b025409f838b10620d4495380d4812b0dd4302869b270e127c1af8227003240540db831110da112c3638094836f0ebc5e1413f80160ef2070c375009b0034005832904ba4a9c070883b10322e440c88869027e06dc7ae804d0d7d04fe194825d01c2)) (q (ReplayFast.packedGroup 6 0x1762265c0050995073600281cc83c700140f140e7800a039a266c0051a8d13260029126898f00144cf44c5800a186a180c005060105160028144810f001404344c3800a1eba260c0050f4912fe0028878897b001484a42c3800a0b0a1e5c0050795055e00281568977001428444b9800a175225bc0050989120e0028482801f001400744b5800a503a076c00501d9056e002815a895b0014a2244a7800a2cc2251c005273106260028188843b001410e44a1800a2b2a24ec00514c9126600286f0891b00148554485800a43e223fc005216511ee0028ef488ef0014692446f800a2122233c005107d11960028d7488c700146c34185800a061222dc00513290c96002832488af00142ae4453800a4562228c005149d11360028774889700144b14449800a48d2033c00500cd111e002882c884f00145d44421800a4baa20bc0051ff5101600287b687fb001473a43fb800a49ba13ec00504f90fd600286c8836300140d843ed800a192a1f0c0050c410f660028ce087a3001472b43cf800a343a1e6c0051d890f1e0028eca878b001475f43c3800a3da21e0c0051a150efe0028d4e877b00147ac43bb800a3daa1dac0051dd90ece0028f10875f00147a343ad800a38721d4c0051ec90e9e0028ec0874b00147b143a3800a35421cec0051ecd0e6e0028f70872f001478c4395800a320a1c9c0051ef10e460028d12871f00147c2438d800a38921c5c0051d910e1e0028e9486ef001472f4375800a3a22061c00501850dce0028dc886d7001462c401b800a006a1b4c0051b210d9e0028daa86cb00147064363800a2fd21b0c00517e50d7e0028bfa86bb001461c435b800a31da1acc0051b590d4e0028b9a86a300145fc434f800a2e720cbc005032d06660028198869b00141b1434b800a0d821a3c0051ed90d160028c7e8687001478a4337800a3dea19ac00519090cc60028eb8865700147374329800a3c4a193c0051d850c460028d0c861b001460d430b800a32ea182c0051b5d0be60028d4285e3001475e42ef800a3772175c00518c50ba60028dfc85cb001462342dd800a31aa16ac0051aa50b460028c96858b00141b242bb800a0d72159c0051ddd0a1e0028dea850b001475b4283800a3bc2140c0051dad09ee0028c6484ef00146174275800a34da137c0051ee909a60028c8684cb00147c34263800a3d3a12ec0051e39095e00280d30456060412b818f05a9095e00280d30f9e25f484e4243848603ca127c37106d62c4a115c1cb044b001459241cb8596072a109c0050f7a13bc40e420f800a21dc42785e70bd2227c3b3852a839700140e5420b857e31ca104c00504122094686420984a211da0f8cf2b048a34820e5c18f077d07260028778836f091c14241ad800a3c744ff8d14833b0014279416788c6059a0cdc0051c3d0656002827d0872006a0c8c0051726299411c8722819b0014066418d800a38a20bbc005073905be002817682cf1a4c7d54159800a05ec41f4153800a066a0a5c33d041d0306002834924ea2df43de8433177e03043038601037a10e40a540c1800a0d2493a8b7d177e054c06080e981d205aa0a5d2390295054e00286cd17f1052e0c087388183001437d90c10182369a018c2cb01a6052c14480308297034c0a5825110260e420a5cd1d1a5a349c6118ce30b0e0fdc016929c828f051c0a583f318d208b463a414f821a383a0a5cf27045a3bfa0a3cf31045a3c0a09fc64f0e1504f6002819480a7014c0ec4121800a3b1a07ec6bf2659027e0c7870880df05f40114001a0de1d4c395809b0892041c05d8001013d01a695c87470e42177c028806f00d2119c23988a081e7001471140ef800a168a06ec00500ce197c93a40d9800a036493040c1800a183406080dd031e49d2070c00524e90376002860d018209f493a826502b617ac2ca87e3003a1a64385868105dd0366002819d047e091466a40d5800a174c1dd40c1800a18340608bb10f4a037406a80d881bb179c2f493a881b3001430680c10f4a2ec42ca843327521a04006857c81ab15ac83140c18b2a10cc89d8005014e18343b682e8817f13640a740bd800a3a9c7ba82331e0502de002870d16f902c60028e208147001408e8e20813300141414097800a163c3b6828706c102560028bcc810b001407e4081800a130203cc0050e4d01ae00280d880cb0014185404d9d6609347d8403b800a26f2018cf0904a233ca00bc2390fad002e24f913f147205bc27e870509d100160268005006202dc01d800501a64a9c01880b7001618341d780170279002e0058017012a001200bc00501a6005c37d400b806202dc00280d3009a002c19887cf00ca02f47854065800a034c18f8078806300140698031013201aa018c03100160194697831d19bd00c60188065800a0644051403180620014026803b89d600ea018c68b000a034c042800b012e183430184b4800b02040c8800b19960204070800b000a415472a40058016038472a800b1c6e002c0408191009a02fc018854b01ba161c00283cd013a37e2002c00b0102064402680bf0062152c042874b000a009c06e814307ea019473583031dd5019604e85dd2026104439487250ede407c2a688a50425001600580810322013405f80310a960014630802f00c900c6002800b18aa002c058826921c202c413480dd0102) (ReplayFast.packedGroup 6 0x208c0bd8075045e122c06e85cd0c4d05ee0bd85eb039a208a0bdc5eb02f6208a117c171045e05b4250810907c20bac35a422f89420b741868249048208bc079836b04f6213c084c4350cc21994194400f86860dbc0848269001e1994079823104f60a74246410986de04240c6800f0cca03cc118839709120a741408074872f0efc16a83f7072b122403a4343831a0bcc1b783270663121c03a4329891212f403a41398dd214b2007c139001e10dc2448075064f0b9405883f707590b8616e83b306850a0614183f7076904e6007866501e6196c3388631050212440b8813905c20bac1cb86b503b301440ec42eb821e0c2a0ecc1d90dc20cfa170c345072a176c2d285810c6217f49a487b085670f0417083ce8503003c332867102d9092616e8249061904e61758331021e0f62007c36f009e003c14081cd02720d24779818485030dbc0e680ce801f013c0b8800f06de12848ec80f30c62073412f84cd05660d0c198832921fe0a02159c115064e0d1c08b82b2899b0b741758345022e09ea007c04f02e213342508203001e19dc152801a8b430b541fb83be844b112411240938262024c0b8456d8cca14b223fd22d02e104ae095847e818b031414e847f925a05c2209d2690b8909ce10d8149a4d2027a047c53f0a59003e068827302e20ba400782e5087211fa007c0d104e60ba40b8800f0cbe023c13a810d0826066a047c65f006e16c49c0400f811e15b4007408f887601d421c8508801f034421d827305d2036c01b82730b420b2c33280a7011e003c0a4877285970b2c04a455b8ab6190c31a83968ab7156c19445b78d260cfa2adc63707350ece1fb83b284e70b4c139450983360eb41f880b084130ca41a183f1076505ee104817a873b0e541ce83f707250e0617583a707ee0f321b7c4190a1201d20e9c53d06de14da001c3810ec61c5481181d30ab6000c3a845839a72040c65e456b87ee01d20f0cb9317fa0cf41b0407b80f601d20bcc26d088905c60f0817102f216dc2c1846682e305e42db81e102e21d7c2b545838a52160a183c181060d0f8e1f180748b9f07341a441e1815e07822e4c4ff00e9171e152829904f917161a4809e8b87148c0cb42ff9a460bfc08381131a950bfe17f8d608b83013c9ec40b7854a061200bc017016d04fe00b813e82cf005c0b345bd802e2b5a1dbc017076d0e1600b8384830f005c0c344db802e136a0bcc01702f116de00b893282e3005c0b845b1802e1e9a2d1c0170f3d168600b944c8b37005c56c4595802e455a2c4c0171f55161e00b8d5a8b0b005c7ae4583802e27e22bfc017263d15f600b92d28af7005c96b4577802e4b422b9c017149915b600b885c85a7005c169456b802e24422b1c0171651157600b8a488a9b005c593454b802e2bc22a4c0171655151e00b8b3a8a8b005c528453d802e273a29cc017148114de00b89b48a67005c5794531802e224a296c0170e1d14ae00b8b3e8a4b005c50a4517802e285a1d5c0170755145600b8b3c8a27005c57b4511802e2bd20e6c1cd0a461474294804f0a2210ec953827d03021f52288c04f0a1f4a9c03243b98772332a285d2a7003507360e681968863197c060433f802e1c2a0e6d2a7039a10ec027801d0036029c19f8802839b10c40e6849f065e40920e6c43b039910c621d84310a564a9c02792da8953106403a43bb802e1c442b2847d109e0382045c08b00e90d2e8868074859f108c8cd80748363005c00e8d5a82f712f4332850882cb16f42544075802e2c8400b82cf0a1606c4591807502f622ac0cb813d02ca0df48a641b1802e2c8400b8075059e142c8fb8aed03622b3203ac017059e142c28785110a2a2c8429786cb030201d44a58a110a7a04f41dd86cb0346144c1be86b10d563ee41a54515802e143c03a82cf0a162c7c8858b210e2206040ff81970bf2390421c8e4e8a23143c0ff801716420b3c38583710319143e00b8b2115da0b3c8fb850a80eb005c03a8a10860f050c09e42cf802e0b3c4e24263860e098a285c0171639101e79783231ce50f8600b871103190eee00b8b18870f005c03a42098cbe1984104433f802e1b2c38580348487019c114801a818f031c115c21904f908261dd826907e609ba0e7c145039d07c60c083e0831f005c4c140d5841207c407940d38a52065a01ac0c1036d005e0c7822b230e005c069807904560604121801701a617ac1d88197104603542cb8439051e00d212ec4490425090e00b819d01a5072e2b0833e836f072c0db8243070d06de0db93a2839709740db8f3e806b39047248e371ca600d46eb40178396005a16bc6090df611420e5c1cb0da10b2e421809884af1ddc1a841c397ce0d7c1238c0a812308e4770403190ea3e5c3208f9c802f095c00b82cb080d005e12b809101a6070c0c68817254e005c0184005800a0b5a190c005064114260028c7a8a0b00145644173800a05ca13fc00504fd087e002821e8627001418942b1800a0ac20ebc00503ad05b6002816c828300140a041a7800a069a27dc00509f500ce002803289eb001438141e9800a07a2164c005059113ce002850489e3001431244ef800a1b521bfc00506fd13b60028a7885f7001417d44db800a136a0afc00502bd13ae002902e89d300142f144e7800a444a071c00501c5079600281e489c300143d944cf800a)))) (q (q (q (ReplayFast.packedGroup 6 0xf9c03a428387ca01d2140c28101e302bc07842818502145439d8534850306842a3852f1f861e6c7ee85250a2a1ccc9ce83070a2109ee10b82c484d318c41794253870e05c2124cd1923123572085c10b183a041c618410b8216044464c41039ab2345c0818c88845b08b4703421f843e03ca11fc29d025f35240978170845b31440878cc6840f13bc1038245045a33aa0c3c7c509ae0cbc5c988b308b201d411f822d030e0d8211fc5230a422f645ed83f1096108de6218ca3022232da0a3c147001d009620c8075046e08fc0128c6e847f0fc41fc8c6c846f106411b80748417513c1d540df883201d400780df041609241f98c71047e3172124c5af1e49037e20c8075001e092406f83f90a0e009206fc0df001d09261f883f7189508f601c829b00b213ac09d844c846f3ca463883f31e4907460e8800e845f08fc6e542159b9e08fc701420b9d4208fc79441f39b9a08fc70041f188b60ff41f882091cb639c20f1c5831891074610582bf058104a609481f705a5070668d8c1f1a3e06de20c856a836b0ac4210418b8aa201d20b3c21b0171057e1be859b0fc21652091cc791e1e043c684412181b6054a084c50300e903b637c82f3221a4f4a05cc0950aea15a42b8877d0035028e9658646802f02542b485750ae215840f880171f721f7a00bc27d0ae215a42b085750f12065405180db0b0e005a051c01b012a0e0a040ce3b1c7a18dc700406d848615fc034c33f036d014e29681b6807f0c4c7cd402da4da0632014c1b902a605bc0a2815f034d009679183f71e51003e08483e1005a003c0148025108e0dbc029859d090e01d401f8025005200b402980a30b3a0fdc35b83c280a700b44058028807f003c0168029108e0d1435b8334805b003c0168293001e00b4147803f0cb211ec2c68566807f00a4012836f08720094007802d051e03cc0f184c50242334c1ba8237076900b601f800f051200b201fc03f05ca009413d403f805200b405381bd00a60dac18d831d06060d7419a835b007e163c8e8874b03161b5c0764053801e01a4016802906e60a34029834f06a6118c232830306ca1d2c216893c80a708bc0b8402d871a0b941b9831b00a60094036836f0b1a0dcc0168029001e0eb403482d303e602042c582ee81030d8c1b083590316217a036c0290872014e1b980f3046e0a1a014c05304ba0c2c014845280a700a4040402d804a003c334866306dd00a6012800f005200b41244029801e00a40e8802505a607e4273402d88c2003c15b81c100a617dc01482530eae1f0c17281d107b2014401283c1005a040409182d101720f3c15983f700da1c7482092b10c9102e600781f90df500a600782e503a2014c0b38817004a003c1b78029070202e409185a0817300940078171017206d413482d505060a6414a839d0bbe4ae43a1874d042a0ce427687cf0c060c1418f8336836b00940b8800f01720fdc0da8281077e1d0c1da8299052a1d341ce83bd0bbe085419c8341075e1f3c3018367063e0f0a014c23d02e202e401483a705f20f3414c828d052a0e841c58285078a1dac2ef901f042a0ce41a086b705e2180c1e3402980a20b7416a829907264ae43a3872100521f3c18242dd80a206d466987470e4200a43e7836684f70eb40588cd305dd08f60808123077e0b5467482f882cf0b940e8810302e2059c11e827b05de040c3a084c6847b205c007416780a6003c166927a80a70b940e8802502ce003c079847b021208f40c6832700a60f041d383a9050204043a0405380a6040416e80b119d20bba16ec3cf19a60f62029c28f051a0b741c882d1079e0f64319805285bb0a340b882690206334c17c423d804a059c1b7847b001e0b7403a849504790b760b3827a850305c4081828d077d09ee012832684d305c4081828d05a9059e00781670cda06320b3c00f03f20b4c012816703f2175c2e8849509fe41a20b3c47b001e07e4145859303720634249852d2766059a0e8c00f0512074423d4249902e0dba0e8c00f03d61bea012c1d1061600940e8800f00d208f60b8828d0909009601280f3047a225a029c0530dc214b211ac10b02220b42118cc4b04920e8a0e8c00f00d210dc0b881d1051a0b94117c19b021609d20e8c02508f501a6007804f00d1072e079844b051e0c0431f84c480d30b8c1f04025845e01a401281090876165c00782d9086a0f4c1ee81d1059a072a0e8c1d10991072e03a860903960fec1fc80e2845f10ec0b88435093101a6084822e804b042421d8597046240941ef8025008e10d41d88075001e0fec26483f90ace038c27d8de104d201a4142823507b101a6034831b06d109a61bb806907a109260858103062108c62cb810904820ec411842418a42146c294885e846304240c6843b001e09042bb823084830f5c0bf817d0302218c24b905b05e613fc61a880d094d08c6953849d085d0426027800e81bb106c03a400f81ba0344118800f08720372007c00f01ba019412487370a1e0b8403a8241090e168c0c6400f80ca0904084817101ba10dc08e800e849303740328241021205c421b811d001e0dfa120c109046305c40cd82e5022a0ba20bdc5190a85042606880dd82da075c06e810902f60dbc117c597076105ee1178109091e0f82084c0dd045e05ec084812f054a19ea0bdc0dd0cca07341b740dd8bd6) (ReplayFast.packedGroup 6 0x44e62a8c4f030a310c017812b02260a94335822d0c6e03c2089cc4f18860b9460a8245005e31342c0864101e2196c11685db057a1d6c3d485fc8177313462182e5182a091401782611882315404e85a5048a04ac33280f10c7608b41558dff067a083204dd21101fd014617283230612314c9118c44805f03d418f8237022a04d2015c4d509ca0b8a000c0f50002382c099802b0226036c665402b800204cc067802782b604d4098805503c9000608b804f0002315401780d1199604b4013828d1bf20c1404e81f504da02ec6eb87290e4a00ac38f8e490b1a0a446f2878d00a2436c72985a909ed00be08b804f01e200b40b080ce805b12b42204001822e063407a8125199600047278251058d00060928ccb023e34fc04d8ca71bae00b4017825b017637e439280011ca60a4c3b48de4822f0a0407a8473022e063407a80db03fe056466584ad0d4e002c0ab843f02220a3462a8df900aa0b0419e80ff239e38ba08bc557175e2eb40c680f502e2052c078847308ea093c0c0819702c2206c21d8e49022e18e41478e5282c3178414784aa829f050c1f18a9c8297013c099c0051c15045e71b84a903ee375c0ce81b281eb02040d540df86fa0cf4251800a812b06c42964093803610ec13e408b867a002a040c0df1be2066c040809302c208e46538cc1108e10ec04540938102024c0fb80df1be209b471d85dd04d6330404e819b02a61e2c71f86d3082240fc7184093810209b471d80df1be2066c62580931c72022c81f82db03d603c46ef863300a238f40a582971c55024e04081f9039d022e71c8c4b036e38c2040ce01000a053c06f8df10336020404582791982024c04a809d05560aa40fd8e2b1bbe38e419e887a811738040a780df1be238ec07a81ed03f6377c71c808b022d03d606f8df10102066c0998c4b05560aa47158ddf00a2052a040ce01000a053c71e80f504f2020415d81fb03de312c81d8dde81eb3804002814f01be37c46608095013a07ec95a8e39203e1d6496340df81be06ac0b580f1009e38040498095029e001415280f48357373418a819a82d718c406f810d04aa098470080951c76053c0fd808a821b037c241884f1c7503d613081fb0575037e06f819b1c02001412f83151b99037e1478e3d04b22e845d180990bd6013c43b80b301d209c204cce3b099e211c71c86330501025665181348117190c7ab40898d960cfa020c67d01e100160a78215000a025426580650bd610ec0538041054a022c18d80df00f6022404180f481170f8c5a24041800a019404a84cb0f7a029c0de81f3082e08540a7813300f6022404180230d9e0434252816b1a6209d41848d34800b08540a78005019a213c15981cd035612a2002c1b9042a053c0b680990082029c14f82a5054604cc03d808b0112008c15c80f107ea073421e814d23be001214fc081057608be15980f0842b08540cd81f3048e091471d91d91981085610a822f254e0a7c12385090f8a003a14fcdbf1c661f141f98c4e845f0854117817303ad08be8ec8215812a132c03285eb08760c6c10a414f844a053c1778329012a01940f9832f045e0a7c1d8422f829e0ca40f9806505de16342cb8215842a14241f8822e865f11c4068432981b60892177c22505de036a193c36d0a890bbe0a782ef0596089404a8065057207cc0de87bd01e215cc0c081cd08d60fa42ae42ef81a208920a7c2251086053c71d82ef059603442b9884308ea11ac5eb80f10b821572177c0db10861ee43048dbe853f00742b9414f844a053c14f80da859717242a9429f8f72091c058414f844a210c2dc82bb01b60b2c14f8247054a066c177814f04e902060408cbf1c0e190c7254325a7ce002a18fcc151886434c09a4237846e04d207ac0f501fd04ce2da8132863710c441142f985f2061215dc7e50cee03c20d1c3250576002a0c8c3b10321050e21181a2801714dc00580af0a6501de00e80f08017002c29b401180ee05ba005c31b0a6205bc00380110016152c18380db02a6050c4358512863714c40b780770a710c4e067813486230d24078430f858e11fa183c385001d0a0602780f084a70a0c17141a1819e08920cfc3e308b903c62a380f10342067c8fb8510833f067c1cc8534833f14d4078852504a60bcc140819f061e158a0d1c3e308b1067e29280f103420a040d1819f06fa183c29a82f326f504060808ae885e30404178408d8202023207fc10101fd0b4e08088be82e304041694135826a05c2096c12d02e104c60988170826704cc0b842d185a205c2044c08902e10b1e1638170819f033c0b842cd892205c211dc48f02e103460688170824f049c0b84125824a05c20fac1f502e101ce039817083970b340b840eb81d605c208fc11f02e103be077817082a3072c10f400b82a2002a0a5c23b0295085610a80b083e707cc0cd411b8a3a046a182c3b9031903f60be80fc809b01341c740e981d2099a13fc5f704fd0c0e54180f285f30a2406242cb8596075a00bc223002d060e0c184e88043111c25c401f803e0082178c3ef09350bae1f783de80eb107403a42e3882a01d2170c40900e90b761e9807485ab0f5c03a42d1891601d2162c40b00e90b062018074857f100403a42b787fe01d2159c5cd00e9022604480748107020c03a42b187aa01d214dc40f00e90a1e2068074850b)) (q (ReplayFast.packedGroup 6 0x3c0c7dd874f0e2a0752040c0810086013c07882c708e604cc0cf846d03ce157204ec043052204cc02780f1058e0204239819f03ce063c078847508da02bc2a640938fe20632040c13301e901d633d80f080af0bac00e8108808f19ec08240438086015c1578133008e0aec133822500920802023c0db026603cc0218057055e2bf415a821900ea03ac0a980470dbe4a2c175809c80eb02040218057055e08643fa82b515fa04cc079804902ce02fc04980c702660a6c25082bf01e602fc024806700160d2435080ff00ba01d455386fd0092019c09985c5022d01d634986ad248a05ac03a40938092019c040804300ae0abc10c82b5026603cc07c8093069216b493b40f9826603cc0218057056a0abc10c8081017e2bf4063c14100aa000a05fc4d1058a024c257815281270bac350800701fd020602b812480eb1a1408a40578086015c024816700ea012404981bd026603cc01e928b05d60aec05f828706920b2c15d803d01e6041c0b5852d023614fc375842e80af036c03a803d0092031c0b3815b04fa020410b80230016056c0248067026603cc1a4805722c2023e0b5837a80af0124033834901e2015c09980f900e6023c193812281f303c416e8473027d023e07882dd093e04cc07984f712ca023c07c407581b604cc024806704fa099c150812e808701240998075008600f4090c23f04f901d60dd81330092036c13e829d00ea0fb402c812e80eb012406381bb044a077436f86bf00e903ce2cb8591057502c6058812101e504ce024821d02660b5409a828d051209640af81bd02660adc17081970c8e4cac0d3415f82660b7209ac049086a10dc06140c5818a09f2099c133026a0124027821c826b04d402482f101b610d410e80c3037a079c10b828b051a0a3c534918f032e14a4323803d09c61bf427281af05e6057a09ac435026a04ce163813282bf16541244135815e04d406d807580ea054a09ac133009204d41ed80db01860e2400680af03fe034c14792470186079c145828d04360b4c0b581e30dfa165209ac671248d04ce024821c8247048c19086450c7a0e4a090c6330719041e54f8105926a03c207ccbff17ce18f460640e58ca20bfa040c013029a0fb2024c0db02a603940c480db0b3e0124083903f222e12cc25782dd010210d407c8073061d03e606d8197089203e40f380db000503e606d81b903ee015408d818501f204141398554820b036c0ac81b905e229a480d82a304e6057c0994081820e062406d8197222e0b7407280f1207e16ec136810508e60202082c073026903960c481070242445c16e859f00920bac81f82db0312004c082834901b6061407281970b76000c1664105895e0d2406d903f05b6061400e81890092167c0dc8449032e04ac005811b03f601cc07c821b0b6e2a7c15181048313036c01441178d36161408b41078b3e0124083903f0372512c0b7403180620c6410f416b8d26027a0b0c0f105e624d20a5c039023504160d68105067604ca09fc2f31c81049609281bf079504ce8198d18820b353478781051a1104c62cb82d8825b312c118805f067a31f2092c3cb037a068a091c321068e18ec1cd411f89f6038c31c83fa822f34bc64781111f450456286833b0245044e2e484f905d5042e236801881cf12dc23b84bb01cd042604f818a820f042427e82ea8207156c07940dd873e002a065c1a9001500861cf80208177154c07a84730b9102d6065822a8157129428f8523016a008a04ec2d10625026e186810704ed022e60b8107185501d602381a680bf042c081405187c60062017c28300e900661b885488007014400e802f0006017c00c822d00a2022c7028ddb0c6207643e9408b82da043c66290f7196500be02880bb005d014604d8225000600bc07880ab003208b402f80510256056c045818502da1dfc05681c7038a02745cb853b262a0cc493b85ad0b56150405bd06d01fd027608786371989022e0788599109e022c087809d086a02dc9e29277066102de664930b0b09022e0eb808a815700bc0558019016e03740c284d302561f4c29682a10b110376112802f003202dc028816d038e071406e87d300be19ac09581851bea056c09f84d313e20cfa06ec54f248e14040d340b7805e02dc05dc6650fa502de017809b0157153c3e9409b85e61f4a045cde71bb6084465b401980be0144112802f0256056c04585990ca6159c0e282610fa60aac6ff80bb086a00642e482f280330aac32985670bca115400c8405016e28dc31785b301b900660d1800b00320d3c19e8b948033115408980ab0032026a055c6a305fa008c34380ab0fb5044e009805d27760bda05dc12b0ca616642b385e508aa0bc429d854f0052170c209906c816f1ba4376802122be0d32045c0b70255017e09582a90fa604ac112805103de000c017822d05f20a742cc866503ae03c40e2809d05d2379c095805f02b60a9c0ef81db1bfe0624045409d821e18ec661405180a2371403382e906460c2470492231bf501460338003021e0c2c6588323061233249118cb880070894001806700a230f2001cc4305ca3054122812b02260984620809d0006313405d8c3f055208b431d91bd2569000e60a8c4305ca091408982611882027401781ef187e000c11685a7273e4ad2001c6610256115415585e5146e37fc370833d0005) (ReplayFast.packedGroup 6 0xd40784097812e002a08bc43101e102ce31880b2822b18c41d840ff82c6002a07bc4eb001503ce19c848081df18c443940e18c6221da06bc33910f9034e19c822881a318c42b340cf8c62125a064c4b500150316318855e818318c443140b98c62208a05bc63105cd02c619c881c815b18c442740a1a5ce03c204fc1ff0015027639c800a8113111c00540878232002a040d087001501fe19c87bc80f30ce43024073883e002a038c2f5001501a6111800a80cf180407840658cae03c2031c65101e1018631180f080bb186407840598c3e03c202ac6310c5d014e33c80f0809f181c078404b8cbe03c200ec18100150056318809e801318c42964007802a05ac3e8400380060cc401380af000e0b4c00e80170266079c0ad846f0012153c233845102a60bb40b5814a8013005c0018331004e02bc00382d303ce11e41c4872f00aa040400480fe800f000c003809c802303fc0a480b6800f000c057838908f2007429d80170266009c00680070a9e11440ab845705da15bc0b580b703ce04aa003c00700060e2423c8017004e079c0ca80a1015a2a8407f40078372000c057801d002e04cc233845102a605140be864705da15bc136812b00ba01846b9911702d63fba001c0170266009c003800d0022114413682250052000a008c007072a00441798dd6805301ec0f24011802e001c1ca813303660bcc71b4007809e003400380110449001e02780170266009c01482f10846110c006816f000e119c0be856f05da014c2b680f70095014e06982f10b6218b42e5404b802e04cc2118443004e0284136825b0852014c35f804b07d9014e1f5815d14d20a4c031404f804e013c00b813300520bc4211844302a600e408083eb00aa117c029862d0ad9014e027802702a600e408080550e5e013c013802905e2108c00b82d30266110c078826d04b607f47248dd71bf20594665404f809e0634224800b002e009c00181e7064d013e1798029802e04cc1a48450802f013c00b802900ce0614029852702fe060486287ca80a7005c0cb40298052013c00b815b00a602bc1028449016205fc10981e50d1a21cc9654053809e005c1dd8029809e005c33280c102e6159200bc01701ae0324027843900521f2c03240298872005c1c2847a802f035c0278439004e0604038801700a614ec00e833108f202bc169810103da00a407880af0a7601a402c402980aa013c26c80290bda4b2c1ab82b480b30ae4080816900b20202034c0f10572153c705405997c617e42de40538302014c014857f0302014c21c804f00b2511c19f81c280b310e4027833f04ad00a626c802880a701c406b804f08720b243658053010e02141ca865b259601ca029c04f0872035c00b86cb0be61fcc04483030eba091c1318264802f01c40c080d7009e10e4216819525b613c4a2383550d96014c03486cb009e005c013801d08f202bc169810100b2015415a862f146e4b12038c439009e01c40324053809e0e54198805280e3013c21c82c9030204f400792b700fe07740b783710a79013e013804f02e201c40ba81eb025207e403c8437060e060405c832d0afa14b43659446817314ec0278079086e009c0b8807103f204a40f581750302511c365809f065902c60e9800e80f311240388129060d01c603c843900e205da03cc03b00e301c405c80790afa0a2c147804f018a0bcc0788331019e1bf426c86af1ff2089c2b09277070a02c2067c5210a521f3406940c580f2013c04f407180f215f4147804f013e06041108071249a1364a238448817310e412e4079809e02e403c88630166129a05cc0790172013c21c842b01660314067835f127a32b2067c0b304962f2c49e8378818b2e0c66f893d0af102e65e48351049a092c60484391701021e296808480e7009c0b781008053137ca234027804e034422481970a3a148c069802903960b5c2704029804e03440cb817f0892021c346402781a20b1c112815b00e603441638225004e0c3c01480c50405009e01380b901c207ec067830f0051038605c81a0804f02e41638027032a085c06780670b1a0b34078823b05a20f84179927701c2034c84140e1801603bc1b680f327ea14aa039c07303c902e608a802704760b3405c859301a2045c43980e1030a07242bd81391ff221f40c0860b0331045e3e2800f0b260e140c08183041e14b423e40b9822a02e40688066822b009c166823b024e04540e582d705e60b7a08ac027024e0b34168858d0abe0ec427b81f902ed04261a4802c820b17240b040f9809205e2073c823026212a2048c09109e9036606c884f040d031e28f843e8173163421882d9076202e2016c0c70889009e068802d01ce009c16381cb009e0344411855f0b1a17a427b843f0536182407c830681cf009c0e582c7009e03c406880e7020a179425682e6820b0344013804f01e20b1c0e580e7020a041e256843e820b03c42cb86090762047a073c4450c12039a07cc4970762157c4318191066615dc18b40e188fa21cc07040f386da145a075c65f01d64b9a013c0d1004d03ae0e680c78092019a047c015007a023c17540bf81b615bc3f440818fa20402021c04303ce020404ec0af031d02060998043009e03c4163808108e611b423a81e7059e298a040c043076e010c040828d052a027409980491d4e09bc7678fa11f12))) (q (q (ReplayFast.packedGroup 6 0x3c00180090086111412d81210406063a004c00d0006171c147812e8003008c00f800d000a003c0018027018609f4176801508e600242e48001095200bc02180310016042402f803301be0082000c023003e009c23985c9000a079c0008003017e14ec0068017007a0b740468007222e291200bc0010006001401180bf0a76007c0068029004d0056002800d04fa079c00080c305da000c01180bf0a76007c013801505a6172400b8029818e00d428240178046009c16985c90002000c00280bf0a76007c018803d011a001c29081e1010d0056002800d01860bb413e8023001e000c013801509521724018800b005e04b400b8086802b0014006827d03ce000400f8005001e000c00a80cb0b7e0c9c1a34023801a001400180270052008c256809f087e012401885c70e5e1a9c1478092806300140218049001a0a5c151827c805309a400f4023800a012a010cc7d0115007e006800500060a04078401d800a056200cc01f264e008a00bc08900e5003600280da80170a6402140098006053a002c027000a0a040068017001203040678171001601ec04181f708d20fd40a6813b26c20de200bc00d004e00140b8800b0502002406780288013009c0028171001607dc0068281001e000c1a5800906020a3c1db81a480130034002834b0006009c0b8800b03ee0a04007815100f6020c23684750252005c03580210011005e002800d00060a3405e400b801a0014140800f000612a4158801700160a3c08a834b04d2069402689410c723ea2005c017001a000c00784a905620f240028281001600ec21d80d101c618e427d40178006003400792a709510036002802700060a0423980f48017000c1fd830108763a6477e823307490016001800b0232003c8a78077019a005c02780b1000a01d407f833e800b0334001800b0232453c00b80b1003a019c027800d000a009c152806300b203945f384330139005e001800b001e01dc15d804100c20cfa002c0030009002e01382b9001611cc0018037058604340da400b800600dc0058017254e0b0a00bc0270006003c01b82bb002e0a940a1810b043d005e01b850b0017000c0078037043e009c15c800b036a09fc2368f3f00a2005a005c0370006009c15c800f004a459c90d82bb0592087c00580a7054a035c151814301ee011c0118071003211b416193430061011e001800f004a016c00b8f391e7e18fc72040378016009c15c800f0006031421d8433004a014c03f803700b603ec02382e3002e134c08280810211011e00180270572003c005843b00a602cc0568473080e082201bc00b0006009c15c800f0876009401b8053014e02b40678023094a011c2398101084e03a407e404780a617ac005807f087603140078003008e0b8c00b84d3020a0204152814300a9011e005800f00061294029807f0bd6031426e83e301d2032402a8095008d014e0058003004e0ae4007843b004a00dc06780c500a601f40f892df0982116c1fe84f3002e0a141f181090dd202a40379064802f003c001801704d1014e0058003004e0ae4007843b004a00dc21980cf01c203bc0bd813501460292005c0270572003c001816d01b2002c13e81e901de18e404881228017009c001816d01b211d4239846d018a003c05681150bd6165c07380b7229e3d14282842300f2002c01c80530402016c00b8a6280a7056c01382b9001e000c011813b0032032402a83208097000c06d8043020d00fe05a8022806b00e4003808c806708c411a809a801f003c000c0030001003e0078033004e000c05d403384d2003e0078003050200cc02580eb01b6046421e842500f212fc08f40338502000c019805300ae017406d80d3010900ce14080030262045c188914f01e61f142b28147045e210a007c069001e000c01980db01e100ce034800f00ee000c08c803300960194050843d084a047419f806d064a1aac42582fa8067007401a8593007e00cc01a4069801e0a0202bc00308fa03c201fc80b0f9e064a019c11d08f9003e007809e8037000c02482610889003e013803f08e611b400182b90036026402b80a700d202e400781030f8a0a6c2d482a30be20cac2278097063a00ca05cc00301720a9405ec143003102e600182cf003101a600d802708e611b40018171051e07f41678019001d015e00d8099004e11cc00184450b220b7494582d500d205c414780ff03f2015c26d4069804e0ae400181d1025e04441528cfd0c6a33fa00dc02700d202e425f801a817305c40fc803a80d3009c239846d08ea000c3a482cf0696153201fc003004e027c15c803f17ba2f6c034845b036a06e42c980c1018a0492034c09f007e000c04c806901a902662c6811480d3027c001803f023a0b0a01fc003004e05c40fc803f01ba02f201fc003004e05c40fc8069051e02e401f8099096d0376013817103f2000c180858d018a1d24093809501ba03b200bc5c905c5000e00b80db0005001e3188006802318c400841098c622082078c10901e10416318810481cf18c407340d98c620362075c0eb01e1023e318808e827318c40b541358c62061a086c631021902563188094801708f400540218042002a099c27b001504c62e780f082570ce410541298672093a093c6310481049618b800a81cb039407840ed8c6203b208fc339048504660e680f0806b) (ReplayFast.packedGroup 3 0x40de80090016010c01e85c7051e00b417681130ab204e408d84c3002a0b04010803f015604da010c00b002a0b740028023001200f4001800d0002010c147802d05da044c0de80bf003e156409c811b222e130a00ac0230006002c004803d000a00340008043051e00b417681130ab202fc00f8027011e0402009c1010026005427c8154802b008c29d801f0006001c2ac400b8046003400180090a0a00e40028001088a096c17680c71e8a06f405f853b003e003c005818b0b92094c09c80070efa00fc09d85ef0d11002e0018005001a14140048039004e04040078001088a096c16981dd04010026000800d000a)) (q (ReplayFast.packedGroup 2 0x260038001001a008c001800500921414022844505da031c05f8013004d001e000800d003a008c001800500921414022844505da3d1406388650d82453c00d80f9037202fc29d801f001e009c0c585c9095200ac09c80070022005c36f81ed0032477c156812b026500060018005004602fc29d801f001a) (ReplayFast.packedGroup 1 0x23015e007c0068005001e000c0138001009203e400384730012312c012810f0381))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27368 : (runProg 6 (evenMask 217) (s27368,get4 s27368 0) p27368).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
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
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h60 h64 h78 h80 h87 h90 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u26 Z1417 26) 28) 60)
  have u32 := (R u60 (R u28 (R u26 Z1426 26) 28) 60)
  have u20 := (R u60 (R u28 (R u26 Z1428 26) 28) 60)
  have u12 := (R u60 (R u28 (R u26 Z1429 26) 28) 60)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27368 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4004 u27 27),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1037 u92 92),Z5213,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1866,Z6674,Z1866,Z1866⟩,⟨(R u102 Z2763 102),(R (R Z7337 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z181,Z4368,Z181,Z181⟩,⟨Z1144,(R Z5450 u27 27),Z1144,Z1144⟩,⟨Z2083,Z6852,Z2083,Z2083⟩,⟨(R u113 Z2924 113),Z7440,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z353,(R (R Z4749 u12 12) u126 126),Z353,Z353⟩,⟨(R u28 (R u26 Z1308 26) 28),Z5721,(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨(R u107 Z2275 107),Z6980,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3299,Z7619,Z3299,Z3299⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4941 u12 12) u20 20),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R (R Z1594 u23 23) u27 27) u32 32),(R Z6098 u64 64),(R (R (R Z1594 u23 23) u27 27) u32 32),(R (R (R Z1594 u23 23) u27 27) u32 32)⟩,⟨(R u49 Z2523 49),Z7189,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3684,Z7792,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4081 u12 12) u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1082 87),Z5299,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1890,Z6727,Z1890,Z1890⟩,⟨Z2821,(R (R Z7365 u16 16) u80 80),Z2821,Z2821⟩⟩,⟨⟨(R u1 Z213 1),Z4536,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1188 87),(R Z5472 u32 32),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6902,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7474,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z386,(R Z4801 u27 27),Z386,Z386⟩,⟨(R u26 Z1324 26),(R (R Z5759 u32 32) u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 Z2323 109),Z7023,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3357,(R Z7666 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z747 u16 16),(R Z4965 u12 12),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1614,(R (R Z6270 u16 16) u80 80),Z1614,Z1614⟩,⟨Z2574,Z7239,Z2574,Z2574⟩,⟨Z3762,(R Z7841 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4196,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,(R (R Z5363 u20 20) u32 32),Z1107,Z1107⟩,⟨(R (R u102 Z1993 102) u110 110),(R (R Z6766 u16 16) u80 80),(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨Z2853,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),(R Z4586 u32 32),(R (R Z273 u14 14) u38 38),(R (R Z273 u14 14) u38 38)⟩,⟨(R (R (R Z1226 u20 20) u23 23) u32 32),Z5505,(R (R (R Z1226 u20 20) u23 23) u32 32),(R (R (R Z1226 u20 20) u23 23) u32 32)⟩,⟨(R u43 Z2214 43),(R (R Z6926 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3113 45),Z7532,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z455,(R Z4848 u27 27),Z455,Z455⟩,⟨Z1477,Z5796,Z1477,Z1477⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7081 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3498,(R Z7686 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z883,(R (R Z5010 u12 12) u126 126),Z883,Z883⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6334,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2651 u20 20),(R (R Z7293 u16 16) u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4294 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1128,(R Z5397 u20 20),Z1128,Z1128⟩,⟨Z2049,(R Z6792 u64 64),Z2049,Z2049⟩,⟨Z2878,Z7417,Z2878,Z2878⟩⟩,⟨⟨(R Z323 u23 23),Z4696,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1243,(R Z5693 u27 27),Z1243,Z1243⟩,⟨(R u107 Z2237 107),Z6950,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3211,Z7575,Z3211,Z3211⟩⟩,⟨⟨(R u107 Z551 107),Z4890,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1515,(R Z5858 u126 126),Z1515,Z1515⟩,⟨(R u113 Z2507 113),(R Z7162 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3596,(R Z7775 u64 64),Z3596,Z3596⟩⟩,⟨⟨Z970,(R Z5038 u12 12),Z970,Z970⟩,⟨(R u43 Z1789 43),Z6476,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2699 49),(R (R Z7316 u16 16) u80 80),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4032,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1041 u92 92),(R Z5220 u126 126),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1876,(R Z6698 u64 64),Z1876,Z1876⟩,⟨(R u102 Z2776 102),(R (R Z7341 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z186,(R Z4492 u27 27),Z186,Z186⟩,⟨(R u87 Z1175 87),Z5455,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u102 Z2087 102),Z6857,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2942,Z7454,Z2942,Z2942⟩⟩,⟨⟨Z359,Z4778,Z359,Z359⟩,⟨(R u26 Z1312 26),Z5734,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u45 Z2301 45),(R Z6991 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7629 u64 64),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4948 u12 12) u20 20),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1602,Z6228,Z1602,Z1602⟩,⟨(R u49 Z2529 49),Z7198,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3708,(R Z7807 u64 64),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4086 u12 12),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,Z5309,Z1095,Z1095⟩,⟨(R u109 Z1931 109),Z6733,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u87 Z2831 87),(R (R (R Z7369 u16 16) u64 64) u80 80),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u65 Z227 65),Z4552,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1193 87),(R Z5479 u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2175,Z6911,Z2175,Z2175⟩,⟨(R u60 (R u43 Z3007 43) 60),Z7479,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨Z398,Z4808,Z398,Z398⟩,⟨Z1398,(R Z5770 u32 32),Z1398,Z1398⟩,⟨(R u109 Z2327 109),Z7031,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3375,Z7673,Z3375,Z3375⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4995 u12 12) u27 27),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u87 Z1618 87),(R (R Z6280 u16 16) u80 80),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2602 113),Z7257,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3773,(R Z7845 u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4214 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1111,(R (R Z5375 u20 20) u32 32),Z1111,Z1111⟩,⟨Z2006,(R (R Z6771 u16 16) u80 80),Z2006,Z2006⟩,⟨(R Z2864 u64 64),(R (R (R Z7391 u16 16) u64 64) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u102 (R u78 Z282 78) 102),Z4608,(R u102 (R u78 Z282 78) 102),(R u102 (R u78 Z282 78) 102)⟩,⟨(R u87 Z1231 87),(R Z5658 u27 27),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u43 Z2224 43),(R (R Z6930 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3145 109),Z7536,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4857 u126 126),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1491,(R Z5805 u126 126),Z1491,Z1491⟩,⟨(R (R Z2458 u16 16) u64 64),Z7112,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3506,Z7700,Z3506,Z3506⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z5015 u12 12) u32 32),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1731,(R Z6346 u64 64),Z1731,Z1731⟩,⟨Z2667,(R (R Z7298 u16 16) u80 80),Z2667,Z2667⟩,Z3831⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4330 u32 32),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1132,(R Z5403 u20 20),Z1132,Z1132⟩,⟨Z2057,(R Z6817 u64 64),Z2057,Z2057⟩,⟨Z2882,Z7421,Z2882,Z2882⟩⟩,⟨⟨Z331,Z4720,Z331,Z331⟩,⟨Z1247,(R Z5704 u27 27),Z1247,Z1247⟩,⟨(R u107 Z2241 107),Z6962,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3239,Z7584,Z3239,Z3239⟩⟩,⟨⟨(R u107 Z558 107),(R Z4899 u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1519,Z5865,Z1519,Z1519⟩,⟨(R u113 Z2511 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3620,Z7780,Z3620,Z3620⟩⟩,⟨⟨Z986,(R Z5043 u12 12),Z986,Z986⟩,⟨(R u107 Z1827 107),Z6520,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2713 113),(R (R Z7321 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4061 u12 12),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1065 u23 23),(R Z5268 u32 32),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1880,(R Z6712 u64 64),Z1880,Z1880⟩,⟨Z2795,(R (R Z7346 u16 16) u80 80),Z2795,Z2795⟩⟩,⟨⟨Z190,(R Z4512 u27 27),Z190,Z190⟩,⟨(R u87 Z1180 87),(R Z5462 u126 126),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u102 Z2091 102),(R (R Z6885 u16 16) u80 80),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨(R u60 (R u26 Z2959 26) 60),Z7458,(R u60 (R u26 Z2959 26) 60),(R u60 (R u26 Z2959 26) 60)⟩⟩,⟨⟨Z366,(R (R Z4789 u20 20) u32 32),Z366,Z366⟩,⟨(R u26 Z1316 26),Z5743,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u45 Z2309 45),Z7005,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7653,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4955 u12 12),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u87 Z1606 87),(R (R Z6236 u16 16) u80 80),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2551 113),Z7218,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3719,(R Z7832 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4102 u12 12),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1099,(R Z5321 u20 20),Z1099,Z1099⟩,⟨(R u102 Z1976 102),Z6740,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2840,(R (R Z7377 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z237 65),(R Z4566 u32 32),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1197 87),Z5494,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2197,(R (R Z6917 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u107 Z3044 107),(R Z7485 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4838 u27 27),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1409 u92 92),(R (R Z5777 u32 32) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2335 45),(R (R Z7053 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3399,(R Z7677 u64 64),Z3399,Z3399⟩⟩,⟨⟨Z776,(R (R (R Z5000 u12 12) u27 27) u126 126),Z776,Z776⟩,⟨Z1660,Z6300,Z1660,Z1660⟩,⟨(R u113 Z2612 113),Z7263,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3810,(R Z7850 u64 64),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4236,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1115,(R (R (R Z5380 u20 20) u32 32) u126 126),Z1115,Z1115⟩,⟨Z2021,(R (R Z6776 u16 16) u80 80),Z2021,Z2021⟩,⟨Z2868,(R (R Z7395 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4660,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u87 Z1235 87),(R (R Z5666 u27 27) u32 32),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u107 Z2228 107),Z6935,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3153 u126 126),(R Z7560 u64 64),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4863 u32 32),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1499,(R Z5816 u126 126),Z1499,Z1499⟩,⟨(R Z2482 u110 110),Z7139,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3522,Z7708,Z3522,Z3522⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z5020 u12 12) u32 32),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1756 u38 38),(R Z6448 u64 64),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R Z2676 u124 124),(R (R Z7303 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3860⟩⟩,⟨⟨⟨Z172,Z4346,Z172,Z172⟩,⟨Z1136,(R Z5414 u20 20),Z1136,Z1136⟩,⟨Z2067,Z6824,Z2067,Z2067⟩,⟨Z2886,Z7427,Z2886,Z2886⟩⟩,⟨⟨Z335,(R (R Z4739 u12 12) u27 27),Z335,Z335⟩,⟨Z1293,(R Z5711 u32 32),Z1293,Z1293⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6968,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3248,Z7600,Z3248,Z3248⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z4927 u12 12) u32 32),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u26 Z1537 26),Z6044,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u113 Z2515 113),(R (R Z7177 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3641,Z7784,Z3641,Z3641⟩⟩,⟨⟨Z1021,(R Z5050 u12 12),Z1021,Z1021⟩,⟨Z1849,(R Z6532 u64 64),Z1849,Z1849⟩,⟨(R u113 Z2720 113),(R (R Z7326 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4074 u12 12) u27 27),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1071 87),Z5278,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1886,Z6719,Z1886,Z1886⟩,⟨(R u87 Z2817 87),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z194,Z4520,Z194,Z194⟩,⟨(R u87 Z1184 87),(R Z5467 u32 32),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2095,Z6893,Z2095,Z2095⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7468,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4794 u20 20),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u28 (R u26 Z1320 26) 28),(R Z5754 u32 32),(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨(R u109 Z2319 109),(R Z7015 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3328,Z7657,Z3328,Z3328⟩⟩,⟨⟨(R (R u78 Z722 78) u110 110),(R Z4960 u12 12),(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨Z1610,(R (R Z6248 u16 16) u80 80),Z1610,Z1610⟩,⟨(R u113 Z2555 113),Z7227,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3758,(R Z7836 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4114 u12 12) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1103,(R Z5326 u20 20),Z1103,Z1103⟩,⟨(R u102 Z1985 102),Z6755,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2846,(R (R Z7383 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z250,(R Z4574 u32 32),Z250,Z250⟩,⟨Z1217,Z5499,Z1217,Z1217⟩,⟨(R Z2204 u110 110),(R (R Z6921 u16 16) u80 80),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7503,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4843 u27 27),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1466,(R Z5782 u32 32),Z1466,Z1466⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7060 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3465,(R Z7681 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5005 u12 12),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1674 u80 80) u92 92),Z6308,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨Z2628,(R Z7286 u64 64),Z2628,Z2628⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4268 u20 20) u27 27),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1124,(R Z5385 u20 20),Z1124,Z1124⟩,⟨Z2044,Z6784,Z2044,Z2044⟩,⟨Z2873,(R Z7410 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u102 Z292 102),Z4676,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1239,(R (R Z5671 u27 27) u32 32),Z1239,Z1239⟩,⟨(R u107 Z2233 107),Z6942,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3181 u64 64),Z7571,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4870,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1509,Z5849,Z1509,Z1509⟩,⟨(R Z2486 u80 80),Z7146,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3545,Z7769,Z3545,Z3545⟩⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R Z5025 u12 12),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1772,Z6466,Z1772,Z1772⟩,⟨(R Z2680 u124 124),(R (R Z7307 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3866⟩⟩,⟨⟨⟨Z176,Z4356,Z176,Z176⟩,⟨Z1140,(R Z5445 u27 27),Z1140,Z1140⟩,⟨(R u102 Z2077 102),(R Z6838 u64 64),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2890,Z7431,Z2890,Z2890⟩⟩,⟨⟨(R u87 Z343 87),(R Z4744 u12 12),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1302 u90 90),(R Z5716 u32 32),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2269 107),Z6976,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3261,Z7607,Z3261,Z3261⟩⟩,⟨⟨(R u45 Z634 45),(R Z4933 u12 12),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u78 Z1559 78),Z6058,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u113 Z2519 113),(R (R Z7184 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3656,Z7788,Z3656,Z3656⟩⟩,⟨⟨Z1028,(R Z5193 u20 20),Z1028,Z1028⟩,⟨Z1856,(R Z6598 u64 64),Z1856,Z1856⟩,⟨Z2749,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2749,Z2749⟩,(R Z3974 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4008,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1038,Z5216,Z1038,Z1038⟩,⟨Z1867,Z6682,Z1867,Z1867⟩,⟨Z2764,(R (R Z7338 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z183,(R Z4472 u27 27),Z183,Z183⟩,⟨Z1145,(R (R Z5452 u27 27) u126 126),Z1145,Z1145⟩,⟨Z2084,Z6853,Z2084,Z2084⟩,⟨(R u113 Z2928 113),Z7442,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z354,(R Z4750 u12 12),Z354,Z354⟩,⟨(R u28 (R u26 Z1309 26) 28),(R Z5723 u126 126),(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨(R u107 Z2277 107),(R Z6981 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3300,(R Z7622 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4942 u12 12) u20 20) u32 32),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1599,(R Z6100 u64 64),Z1599,Z1599⟩,⟨(R u49 Z2525 49),Z7190,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3686,(R Z7793 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4082 u12 12) u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1083 87),(R Z5301 u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z6730 u64 64),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u87 Z2822 87),(R (R Z7366 u16 16) u80 80),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u65 Z221 65),Z4540,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1189 87),Z5475,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6904,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2999,Z7475,Z2999,Z2999⟩⟩,⟨⟨Z389,Z4802,Z389,Z389⟩,⟨(R u26 Z1325 26),(R Z5760 u32 32),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u109 Z2324 109),(R Z7026 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3359,Z7667,Z3359,Z3359⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4991 u12 12) u27 27),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1615 87),(R (R Z6272 u16 16) u80 80),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2576 49),Z7244,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3763,(R Z7842 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4206 u27 27),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R Z5367 u20 20),Z1108,Z1108⟩,⟨(R (R u102 Z1994 102) u110 110),(R (R Z6767 u16 16) u80 80),(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨Z2856,(R (R Z7388 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R u78 Z275 78),(R Z4588 u32 32),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u87 Z1228 87),(R Z5508 u126 126),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u43 Z2217 43),(R (R Z6927 u16 16) u80 80),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u45 Z3115 45),Z7533,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z459,(R Z4849 u32 32),Z459,Z459⟩,⟨Z1484,(R Z5800 u126 126),Z1484,Z1484⟩,⟨Z2435,Z7086,Z2435,Z2435⟩,⟨Z3500,(R Z7687 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R Z906 u20 20),(R Z5011 u12 12),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6336,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2660,(R (R Z7294 u16 16) u80 80),Z2660,Z2660⟩,Z3827⟩⟩,⟨⟨⟨Z139,Z4326,Z139,Z139⟩,⟨Z1129,(R Z5398 u20 20),Z1129,Z1129⟩,⟨Z2054,Z6797,Z2054,Z2054⟩,⟨Z2879,Z7418,Z2879,Z2879⟩⟩,⟨⟨Z328,(R Z4704 u126 126),Z328,Z328⟩,⟨Z1244,(R Z5694 u27 27),Z1244,Z1244⟩,⟨(R u107 Z2238 107),(R Z6958 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3232 u64 64),Z7576,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4892 u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1516,Z5859,Z1516,Z1516⟩,⟨(R u113 Z2508 113),(R Z7166 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3609,Z7776,Z3609,Z3609⟩⟩,⟨⟨(R u87 Z979 87),(R (R Z5040 u12 12) u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u107 Z1815 107),Z6478,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2700 49),(R (R Z7318 u16 16) u80 80),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4036,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1042,(R (R Z5248 u27 27) u32 32),Z1042,Z1042⟩,⟨Z1877,(R Z6700 u64 64),Z1877,Z1877⟩,⟨(R u102 Z2779 102),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z187,(R Z4496 u27 27),Z187,Z187⟩,⟨(R u87 Z1176 87),Z5458,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u102 Z2088 102),(R Z6862 u64 64),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z2946,Z7455,Z2946,Z2946⟩⟩,⟨⟨Z360,Z4779,Z360,Z360⟩,⟨(R u26 Z1313 26),(R Z5736 u126 126),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u45 Z2306 45),Z7002,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7632 u64 64),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z702 78),(R (R (R Z4950 u12 12) u20 20) u126 126),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u87 Z1603 87),(R Z6230 u64 64),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u49 Z2532 49),Z7200,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3710,(R Z7814 u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4096 u12 12),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1096,(R (R Z5315 u20 20) u27 27),Z1096,Z1096⟩,⟨(R u102 Z1972 102),Z6735,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u87 Z2832 87),(R (R Z7371 u16 16) u80 80),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4554 u32 32),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1194 87),Z5480,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2176,Z6913,Z2176,Z2176⟩,⟨(R u107 Z3037 107),(R Z7482 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z400 u80 80),Z4809,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1399,(R (R Z5772 u32 32) u126 126),Z1399,Z1399⟩,⟨(R (R u109 Z2328 109) u110 110),Z7032,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3378,Z7674,Z3378,Z3378⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4996 u12 12) u27 27),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1621,(R (R Z6282 u16 16) u80 80),Z1621,Z1621⟩,⟨(R u113 Z2603 113),Z7258,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3794,Z7846,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z87,(R Z4216 u32 32),Z87,Z87⟩,⟨Z1112,(R (R Z5376 u20 20) u32 32),Z1112,Z1112⟩,⟨Z2017,(R (R Z6773 u16 16) u80 80),Z2017,Z2017⟩,⟨(R Z2865 u64 64),(R (R Z7392 u16 16) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4616 u126 126),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u87 Z1232 87),(R Z5659 u27 27),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u43 Z2225 43),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3147 109),Z7537,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z489,(R Z4859 u32 32),Z489,Z489⟩,⟨Z1493,Z5806,Z1493,Z1493⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7117 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3517,Z7701,Z3517,Z3517⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z5016 u12 12) u32 32),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1745,(R Z6348 u64 64),Z1745,Z1745⟩,⟨Z2670,(R (R Z7300 u16 16) u80 80),Z2670,Z2670⟩,Z3854⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4331 u32 32),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1133,(R Z5404 u20 20),Z1133,Z1133⟩,⟨Z2058,Z6820,Z2058,Z2058⟩,⟨Z2883,(R Z7422 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u87 Z332 87),(R Z4732 u126 126),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1253,(R (R Z5707 u27 27) u126 126),Z1253,Z1253⟩,⟨Z2242,Z6965,Z2242,Z2242⟩,⟨Z3241,(R Z7587 u64 64),Z3241,Z3241⟩⟩,⟨⟨Z606,Z4900,Z606,Z606⟩,⟨(R u26 Z1524 26),(R Z5871 u126 126),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2512 113),(R (R Z7174 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3632,(R Z7781 u64 64),Z3632,Z3632⟩⟩,⟨⟨Z1016,(R (R Z5045 u12 12) u126 126),Z1016,Z1016⟩,⟨(R u107 Z1828 107),Z6526,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2714 113),(R (R Z7323 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4062 u12 12),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1067,(R Z5272 u32 32),Z1067,Z1067⟩,⟨Z1882,Z6714,Z1882,Z1882⟩,⟨(R Z2809 u23 23),(R (R Z7347 u16 16) u80 80),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z191,(R Z4514 u32 32),Z191,Z191⟩,⟨(R u87 Z1181 87),Z5463,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2092,Z6888,Z2092,Z2092⟩,⟨(R u60 (R u26 Z2962 26) 60),Z7459,(R u60 (R u26 Z2962 26) 60),(R u60 (R u26 Z2962 26) 60)⟩⟩,⟨⟨Z369,(R Z4790 u20 20),Z369,Z369⟩,⟨(R u26 Z1317 26),(R Z5745 u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 Z2310 45),Z7006,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3318,Z7654,Z3318,Z3318⟩⟩,⟨⟨(R (R (R u78 Z719 78) u80 80) u110 110),(R (R Z4956 u12 12) u32 32),(R (R (R u78 Z719 78) u80 80) u110 110),(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨(R u87 Z1607 87),(R (R Z6242 u16 16) u80 80),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2552 113),Z7223,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3733,Z7833,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4104 u12 12),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1100,(R Z5322 u20 20),Z1100,Z1100⟩,⟨(R u102 Z1979 102),(R Z6747 u64 64),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2841,(R (R Z7379 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z239 65),(R Z4568 u32 32),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1198 87),Z5495,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2201,(R (R Z6918 u16 16) u80 80),Z2201,Z2201⟩,⟨(R u107 Z3045 107),(R Z7487 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4839 u27 27) u32 32),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1410 u92 92),(R Z5778 u32 32),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7056 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3460,Z7678,Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5001 u12 12) u27 27),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1666,Z6302,Z1666,Z1666⟩,⟨(R u113 Z2613 113),(R Z7264 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3811,(R Z7851 u64 64),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4240,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1121,(R (R Z5381 u20 20) u32 32),Z1121,Z1121⟩,⟨Z2026,(R (R Z6777 u16 16) u80 80),Z2026,Z2026⟩,⟨Z2869,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u102 Z289 102),(R Z4668 u126 126),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u87 Z1236 87),(R (R Z5667 u27 27) u32 32),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2229 107),Z6937,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3176,(R Z7563 u64 64),Z3176,Z3176⟩⟩,⟨⟨(R u78 Z503 78),(R Z4864 u32 32),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1500,Z5839,Z1500,Z1500⟩,⟨(R (R Z2483 u80 80) u110 110),Z7140,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3524,Z7728,Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z957 u20 20) u23 23) u27 27),(R Z5022 u12 12),(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨(R u102 Z1768 102),Z6452,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2677,(R (R Z7304 u16 16) u80 80),Z2677,Z2677⟩,Z3861⟩⟩,⟨⟨⟨Z173,Z4348,Z173,Z173⟩,⟨Z1137,(R (R Z5417 u20 20) u126 126),Z1137,Z1137⟩,⟨Z2068,Z6825,Z2068,Z2068⟩,⟨Z2887,Z7428,Z2887,Z2887⟩⟩,⟨⟨(R u87 Z336 87),(R Z4740 u12 12),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1296,(R Z5712 u32 32),Z1296,Z1296⟩,⟨(R u43 Z2247 43),(R Z6970 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3252,Z7601,Z3252,Z3252⟩⟩,⟨⟨(R Z615 u92 92),(R Z4928 u12 12),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1547,Z6052,Z1547,Z1547⟩,⟨(R u113 Z2516 113),(R (R Z7179 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3652,Z7785,Z3652,Z3652⟩⟩,⟨⟨Z1022,(R (R Z5052 u12 12) u126 126),Z1022,Z1022⟩,⟨Z1850,Z6578,Z1850,Z1850⟩,⟨(R u113 Z2725 113),(R (R Z7327 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4076 u12 12) u27 27),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1072 87),Z5281,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1887,Z6722,Z1887,Z1887⟩,⟨Z2818,(R (R Z7362 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨(R u1 Z195 1),Z4526,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1185 87),(R Z5468 u32 32),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2100,Z6895,Z2100,Z2100⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7469,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4795 u20 20),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u28 (R u26 Z1321 26) 28),(R Z5755 u32 32),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨(R u109 Z2320 109),Z7016,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3337,Z7658,Z3337,Z3337⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u110 110),(R Z4961 u12 12),(R (R (R u78 Z723 78) u80 80) u110 110),(R (R (R u78 Z723 78) u80 80) u110 110)⟩,⟨Z1611,(R (R Z6258 u16 16) u80 80),Z1611,Z1611⟩,⟨(R u113 Z2556 113),Z7234,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3759,Z7837,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4116 u12 12) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1104,(R (R (R Z5353 u20 20) u27 27) u32 32),Z1104,Z1104⟩,⟨(R u102 Z1988 102),(R Z6763 u64 64),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2847,(R (R Z7384 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R Z268 u14 14),(R Z4576 u32 32),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R (R Z1222 u20 20) u23 23) u32 32),(R Z5501 u126 126),(R (R (R Z1222 u20 20) u23 23) u32 32),(R (R (R Z1222 u20 20) u23 23) u32 32)⟩,⟨(R Z2206 u110 110),(R (R Z6923 u16 16) u80 80),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3105,(R Z7511 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z440 65),(R Z4844 u27 27),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1467,(R (R Z5784 u32 32) u126 126),Z1467,Z1467⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7062 u16 16) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3467,Z7682,Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5006 u12 12),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1675 u80 80),Z6314,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u60 Z2636 60),Z7288,(R u60 Z2636 60),(R u60 Z2636 60)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4270 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1125,(R Z5386 u20 20),Z1125,Z1125⟩,⟨Z2046,Z6786,Z2046,Z2046⟩,⟨Z2874,Z7411,Z2874,Z2874⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4680,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1240,(R Z5676 u27 27),Z1240,Z1240⟩,⟨(R u107 Z2234 107),Z6943,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3182 u64 64),Z7572,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4874 u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1510,Z5853,Z1510,Z1510⟩,⟨(R u49 Z2495 49),Z7150,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3546,Z7771,Z3546,Z3546⟩⟩,⟨⟨(R u87 Z967 87),(R (R Z5027 u12 12) u126 126),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u102 Z1774 102),Z6470,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2682 49),(R (R Z7308 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3868⟩⟩,⟨⟨⟨Z177,(R Z4362 u126 126),Z177,Z177⟩,⟨Z1141,(R Z5447 u27 27),Z1141,Z1141⟩,⟨(R u102 Z2078 102),Z6849,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2891,Z7432,Z2891,Z2891⟩⟩,⟨⟨(R u87 Z345 87),(R Z4745 u12 12),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1304 u90 90),Z5718,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2270 107),Z6977,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3262,Z7608,Z3262,Z3262⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4935 u12 12) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1567 u90 90) u126 126),Z6066,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u113 Z2520 113),(R (R Z7185 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3658,Z7789,Z3658,Z3658⟩⟩,⟨⟨Z1031,(R (R Z5198 u20 20) u32 32),Z1031,Z1031⟩,⟨Z1858,(R Z6600 u64 64),Z1858,Z1858⟩,⟨(R Z2755 u38 38),(R (R Z7332 u16 16) u80 80),(R Z2755 u38 38),(R Z2755 u38 38)⟩,(R Z3976 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4010 u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1039 u92 92),Z5217,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1873,(R Z6686 u64 64),Z1873,Z1873⟩,⟨(R u102 Z2770 102),(R (R Z7339 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z184,(R (R Z4474 u27 27) u32 32),Z184,Z184⟩,⟨Z1146,(R Z5453 u27 27),Z1146,Z1146⟩,⟨Z2085,Z6854,Z2085,Z2085⟩,⟨(R u113 Z2934 113),(R Z7443 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z356,(R Z4772 u27 27),Z356,Z356⟩,⟨(R u28 (R u26 Z1310 26) 28),Z5732,(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨(R u45 Z2299 45),Z6988,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3310,Z7623,Z3310,Z3310⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4943 u12 12) u20 20),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u87 Z1600 87),(R (R Z6108 u16 16) u80 80),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2526 49),Z7191,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3688,(R Z7795 u64 64),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4083 u12 12) u32 32),Z35,Z35⟩,⟨(R u87 Z1084 87),Z5303,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u109 (R u102 Z1924 102) 109),Z6731,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u87 Z2823 87),(R (R Z7367 u16 16) u80 80),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4546 u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1190 87),Z5476,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6905,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u60 (R u43 Z3002 43) 60),Z7476,(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨Z391,(R Z4803 u32 32),Z391,Z391⟩,⟨(R u26 Z1326 26),(R Z5768 u32 32),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u109 Z2325 109),Z7027,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3372,Z7668,Z3372,Z3372⟩⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4992 u12 12) u27 27) u32 32),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1616 87),(R (R Z6274 u16 16) u80 80),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2579 49),Z7246,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3764,Z7843,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4208 u27 27),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1109,(R Z5368 u20 20),Z1109,Z1109⟩,⟨(R (R u102 Z1995 102) u110 110),(R (R Z6768 u16 16) u80 80),(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨Z2859,(R (R Z7389 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z276,Z4600,Z276,Z276⟩,⟨(R u87 Z1229 87),(R (R Z5653 u27 27) u32 32),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u43 Z2222 43),(R (R Z6928 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3121 45),Z7534,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u26 Z469 26),Z4853,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1489,Z5802,Z1489,Z1489⟩,⟨(R Z2456 u64 64),Z7101,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3501,Z7697,Z3501,Z3501⟩⟩,⟨⟨Z921,(R (R Z5012 u12 12) u32 32),Z921,Z921⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6342,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2661,(R (R Z7295 u16 16) u80 80),Z2661,Z2661⟩,Z3829⟩⟩,⟨⟨⟨Z141,Z4328,Z141,Z141⟩,⟨Z1130,(R Z5399 u20 20),Z1130,Z1130⟩,⟨Z2055,Z6809,Z2055,Z2055⟩,⟨Z2880,Z7419,Z2880,Z2880⟩⟩,⟨⟨(R u87 Z329 87),(R Z4714 u126 126),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1245,(R Z5698 u27 27),Z1245,Z1245⟩,⟨(R u107 Z2239 107),Z6959,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3234 u64 64),(R Z7577 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4893,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1517,(R Z5862 u126 126),Z1517,Z1517⟩,⟨(R u113 Z2509 113),(R Z7169 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3610,Z7777,Z3610,Z3610⟩⟩,⟨⟨(R u87 Z980 87),(R Z5041 u12 12),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u107 Z1818 107),(R Z6490 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2708 113),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4044 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1063 u23 23),(R Z5254 u27 27),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1878,(R Z6708 u64 64),Z1878,Z1878⟩,⟨(R Z2782 u126 126),(R (R Z7344 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z188,(R (R Z4506 u27 27) u126 126),Z188,Z188⟩,⟨(R u87 Z1177 87),Z5459,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u102 Z2089 102),(R Z6880 u64 64),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R u60 (R u26 Z2950 26) 60),Z7456,(R u60 (R u26 Z2950 26) 60),(R u60 (R u26 Z2950 26) 60)⟩⟩,⟨⟨Z363,Z4780,Z363,Z363⟩,⟨(R u26 Z1314 26),Z5738,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u45 Z2307 45),Z7003,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3314 u126 126),Z7639,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4951 u12 12) u20 20),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1604,(R Z6232 u64 64),Z1604,Z1604⟩,⟨(R u113 Z2549 113),(R Z7201 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3712,(R Z7826 u64 64),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4098 u12 12),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1097,(R Z5316 u20 20),Z1097,Z1097⟩,⟨(R u102 Z1973 102),Z6737,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u87 Z2833 87),(R (R Z7375 u16 16) u80 80),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4556 u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1195 87),Z5488,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2178,Z6915,Z2178,Z2178⟩,⟨(R u107 Z3041 107),Z7483,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4811 u126 126),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1407 u92 92),(R Z5774 u32 32),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2330 45),(R Z7033 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3380,Z7675,Z3380,Z3380⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4997 u12 12) u27 27),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1653,(R (R (R Z6290 u16 16) u64 64) u80 80),Z1653,Z1653⟩,⟨(R u113 Z2604 113),Z7259,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3799,(R Z7847 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z88,Z4220,Z88,Z88⟩,⟨Z1113,(R (R Z5377 u20 20) u32 32),Z1113,Z1113⟩,⟨Z2018,(R (R Z6774 u16 16) u80 80),Z2018,Z2018⟩,⟨(R Z2866 u64 64),(R (R Z7393 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 Z284 78),Z4652,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u87 Z1233 87),(R (R Z5663 u27 27) u32 32),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u107 Z2226 107),Z6933,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3150 109),(R Z7538 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4861 u32 32),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1494,(R Z5812 u126 126),Z1494,Z1494⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7127 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3519,Z7703,Z3519,Z3519⟩⟩,⟨⟨Z932,(R (R Z5017 u12 12) u32 32),Z932,Z932⟩,⟨(R Z1754 u38 38),Z6404,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2673,(R (R Z7301 u16 16) u80 80),Z2673,Z2673⟩,Z3858⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4332 u32 32),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1134,(R Z5408 u20 20),Z1134,Z1134⟩,⟨Z2059,Z6822,Z2059,Z2059⟩,⟨Z2884,Z7423,Z2884,Z2884⟩⟩,⟨⟨Z333,(R Z4734 u12 12),Z333,Z333⟩,⟨Z1254,(R Z5708 u32 32),Z1254,Z1254⟩,⟨(R u43 Z2243 43),Z6966,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3242,Z7598,Z3242,Z3242⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4903 u126 126),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u26 Z1526 26),(R Z6026 u64 64),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u113 Z2513 113),(R (R Z7175 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3633,Z7782,Z3633,Z3633⟩⟩,⟨⟨Z1018,(R Z5046 u12 12),Z1018,Z1018⟩,⟨Z1833,Z6528,Z1833,Z1833⟩,⟨(R u113 Z2718 113),(R (R Z7324 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4063 u12 12),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1068 u23 23),(R Z5273 u32 32),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1884,(R (R Z6715 u16 16) u80 80),Z1884,Z1884⟩,⟨(R Z2810 u23 23),(R (R Z7349 u16 16) u80 80),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z192,(R Z4516 u32 32),Z192,Z192⟩,⟨(R u87 Z1182 87),(R Z5464 u32 32),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2093,Z6889,Z2093,Z2093⟩,⟨(R u26 Z2965 26),(R Z7460 u64 64),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z372,(R Z4792 u20 20),Z372,Z372⟩,⟨(R u28 (R u26 Z1318 26) 28),(R Z5748 u126 126),(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨(R u45 Z2311 45),(R Z7008 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3322,Z7655,Z3322,Z3322⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R Z4957 u12 12),(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z1608,(R (R Z6244 u16 16) u80 80),Z1608,Z1608⟩,⟨(R u113 Z2553 113),Z7225,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3739,Z7834,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4106 u12 12),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1101,(R Z5323 u20 20),Z1101,Z1101⟩,⟨(R u102 Z1981 102),(R (R Z6748 u16 16) u80 80),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2843,(R (R Z7381 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z244,(R Z4570 u32 32),Z244,Z244⟩,⟨(R u87 Z1199 87),(R Z5497 u126 126),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z2202 u110 110),(R (R Z6919 u16 16) u80 80),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z3047 u124 124),(R Z7488 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4840 u27 27),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1411 u92 92),(R Z5779 u32 32),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7057 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3463,Z7679,Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5002 u12 12) u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1672 u80 80) u92 92),Z6304,(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,⟨(R u113 Z2614 113),(R Z7277 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3816,(R Z7852 u64 64),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4248 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1122,(R Z5383 u20 20),Z1122,Z1122⟩,⟨Z2032,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2032,Z2032⟩,⟨Z2870,(R (R (R Z7397 u16 16) u64 64) u80 80),Z2870,Z2870⟩⟩,⟨⟨(R u78 Z290 78),Z4672,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u87 Z1237 87),(R (R Z5668 u27 27) u32 32),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u107 Z2230 107),Z6940,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3179 u64 64),Z7567,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4866 u32 32) u126 126),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1506,(R Z5841 u126 126),Z1506,Z1506⟩,⟨(R (R Z2484 u80 80) u110 110),Z7143,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3525,(R Z7729 u64 64),Z3525,Z3525⟩⟩,⟨⟨(R (R (R Z958 u20 20) u23 23) u27 27),(R Z5023 u12 12),(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨(R u102 Z1769 102),Z6458,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R Z2678 u124 124),(R (R Z7305 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3862⟩⟩,⟨⟨⟨Z174,Z4350,Z174,Z174⟩,⟨Z1138,(R Z5443 u27 27),Z1138,Z1138⟩,⟨Z2069,(R Z6828 u64 64),Z2069,Z2069⟩,⟨Z2888,Z7429,Z2888,Z2888⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4741 u12 12) u32 32),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1299,(R Z5713 u32 32),Z1299,Z1299⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6971,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3258,Z7602,Z3258,Z3258⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4930 u12 12),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u78 Z1548 78),Z6054,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u113 Z2517 113),(R (R Z7181 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3653,(R Z7786 u64 64),Z3653,Z3653⟩⟩,⟨⟨Z1025,(R Z5053 u12 12),Z1025,Z1025⟩,⟨Z1852,Z6580,Z1852,Z1852⟩,⟨(R u113 Z2726 113),(R (R Z7328 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4078 u12 12),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,(R Z5283 u126 126),Z1076,Z1076⟩,⟨Z1888,Z6723,Z1888,Z1888⟩,⟨Z2819,(R (R Z7363 u16 16) u80 80),Z2819,Z2819⟩⟩,⟨⟨(R u1 Z200 1),Z4528,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1186 87),(R Z5469 u32 32),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6900 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7471,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z380,(R (R Z4797 u20 20) u126 126),Z380,Z380⟩,⟨(R u28 (R u26 Z1322 26) 28),(R Z5756 u32 32),(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨(R u109 Z2321 109),(R Z7021 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3351,(R Z7659 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z724,(R Z4962 u12 12),Z724,Z724⟩,⟨(R u87 Z1612 87),(R (R Z6260 u16 16) u80 80),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2557 113),Z7236,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3760,Z7838,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4118 u12 12),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,(R (R Z5358 u20 20) u27 27),Z1105,Z1105⟩,⟨(R (R u102 Z1990 102) u110 110),(R (R Z6764 u16 16) u80 80),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2850,(R (R Z7385 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z4582 u32 32) u126 126),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R (R (R Z1223 u20 20) u23 23) u32 32),Z5502,(R (R (R Z1223 u20 20) u23 23) u32 32),(R (R (R Z1223 u20 20) u23 23) u32 32)⟩,⟨(R u43 Z2212 43),(R (R Z6924 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3108 45),Z7513,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4845 u27 27),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1468,(R Z5785 u32 32),Z1468,Z1468⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7066 u16 16) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3491,Z7683,Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5007 u12 12),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1676 u80 80) u92 92),Z6316,(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨Z2640,(R Z7289 u64 64),Z2640,Z2640⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4274 u20 20) u32 32),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1126,(R (R Z5388 u20 20) u126 126),Z1126,Z1126⟩,⟨Z2047,Z6788,Z2047,Z2047⟩,⟨Z2875,Z7412,Z2875,Z2875⟩⟩,⟨⟨Z300,(R Z4688 u126 126),Z300,Z300⟩,⟨Z1241,(R Z5679 u27 27),Z1241,Z1241⟩,⟨(R u107 Z2235 107),Z6944,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3183,Z7573,Z3183,Z3183⟩⟩,⟨⟨(R u107 Z547 107),(R Z4887 u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1513,(R Z5855 u126 126),Z1513,Z1513⟩,⟨(R u49 Z2505 49),(R Z7151 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3589,Z7772,Z3589,Z3589⟩⟩,⟨⟨(R u87 Z968 87),(R Z5028 u12 12),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u102 Z1775 102),Z6472,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u49 Z2688 49),(R (R Z7311 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3873⟩⟩,⟨⟨⟨Z178,(R Z4364 u126 126),Z178,Z178⟩,⟨Z1142,(R Z5448 u27 27),Z1142,Z1142⟩,⟨(R u102 Z2079 102),Z6850,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2892,(R Z7433 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u87 Z346 87),(R Z4746 u12 12),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1305 u90 90),Z5719,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2272 107),Z6978,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3263,Z7612,Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4937 u12 12) u20 20),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1572,Z6068,Z1572,Z1572⟩,⟨(R u113 Z2521 113),(R (R Z7186 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3680,(R Z7790 u64 64),Z3680,Z3680⟩⟩,⟨⟨Z1034,(R Z5210 u27 27),Z1034,Z1034⟩,⟨Z1862,Z6606,Z1862,Z1862⟩,⟨(R Z2757 u38 38),(R (R Z7334 u16 16) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4012 u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1040 u92 92),Z5218,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1875,Z6694,Z1875,Z1875⟩,⟨(R u102 Z2772 102),(R (R Z7340 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z185,(R (R Z4476 u27 27) u32 32),Z185,Z185⟩,⟨Z1147,(R Z5454 u32 32),Z1147,Z1147⟩,⟨(R u102 Z2086 102),(R Z6855 u64 64),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u113 Z2937 113),Z7453,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z357,(R Z4774 u32 32),Z357,Z357⟩,⟨(R u28 (R u26 Z1311 26) 28),Z5733,(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨(R u45 Z2300 45),Z6990,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7628,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4947 u12 12) u20 20),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1601,Z6176,Z1601,Z1601⟩,⟨(R u49 Z2528 49),Z7193,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3707,(R Z7796 u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4084 u12 12) u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1093,(R Z5308 u126 126),Z1093,Z1093⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R Z6732 u16 16) u80 80),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u87 Z2828 87),(R (R Z7368 u16 16) u80 80),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4548 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1191 87),Z5477,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2155,Z6906,Z2155,Z2155⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7478 u64 64),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z395,Z4806,Z395,Z395⟩,⟨(R u26 Z1327 26),(R Z5769 u32 32),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 Z2326 109),(R Z7030 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3373,(R Z7672 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z750,(R (R Z4993 u12 12) u27 27),Z750,Z750⟩,⟨Z1617,(R (R Z6278 u16 16) u80 80),Z1617,Z1617⟩,⟨(R u49 Z2588 49),(R Z7247 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3765,Z7844,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4212,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1110,(R (R Z5373 u20 20) u32 32),Z1110,Z1110⟩,⟨Z1996,(R (R Z6770 u16 16) u80 80),Z1996,Z1996⟩,⟨(R Z2861 u64 64),(R (R Z7390 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 Z281 78),Z4604,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u87 Z1230 87),(R Z5657 u27 27),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u43 Z2223 43),(R (R Z6929 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3143 109),Z7535,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u26 Z479 26),Z4854,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1490,Z5803,Z1490,Z1490⟩,⟨(R Z2457 u16 16),Z7109,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3505,Z7698,Z3505,Z3505⟩⟩,⟨⟨Z922,(R (R Z5014 u12 12) u32 32),Z922,Z922⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6344,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2664,(R (R Z7296 u16 16) u80 80),Z2664,Z2664⟩,Z3830⟩⟩,⟨⟨⟨Z148,(R Z4329 u32 32),Z148,Z148⟩,⟨Z1131,(R (R Z5401 u20 20) u126 126),Z1131,Z1131⟩,⟨Z2056,Z6814,Z2056,Z2056⟩,⟨Z2881,Z7420,Z2881,Z2881⟩⟩,⟨⟨Z330,(R Z4716 u126 126),Z330,Z330⟩,⟨Z1246,(R (R Z5703 u27 27) u126 126),Z1246,Z1246⟩,⟨(R u107 Z2240 107),Z6960,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3235 u64 64),Z7579,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4896 u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1518,(R Z5864 u126 126),Z1518,Z1518⟩,⟨(R u113 Z2510 113),(R Z7172 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3613,Z7779,Z3613,Z3613⟩⟩,⟨⟨Z982,(R Z5042 u12 12),Z982,Z982⟩,⟨(R u107 Z1819 107),(R Z6492 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2712 113),(R (R Z7320 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4048,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1064 u23 23),Z5264,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1879,(R Z6710 u64 64),Z1879,Z1879⟩,⟨Z2787,(R (R Z7345 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z189,(R (R Z4508 u27 27) u126 126),Z189,Z189⟩,⟨(R u87 Z1178 87),Z5460,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u102 Z2090 102),(R Z6883 u64 64),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R u60 Z2958 60),Z7457,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z365,(R Z4782 u126 126),Z365,Z365⟩,⟨(R u26 Z1315 26),Z5739,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 Z2308 45),Z7004,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3315 u124 124),(R Z7642 u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u78 Z705 78),(R (R Z4954 u12 12) u27 27),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1605,(R (R Z6234 u16 16) u80 80),Z1605,Z1605⟩,⟨(R u113 Z2550 113),Z7215,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3713,(R Z7829 u64 64),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4100 u12 12),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1098,(R (R Z5317 u20 20) u32 32),Z1098,Z1098⟩,⟨(R u102 Z1975 102),Z6739,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2834,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z233 65),(R Z4564 u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1196 87),(R Z5492 u126 126),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2196,(R Z6916 u64 64),Z2196,Z2196⟩,⟨(R u107 Z3042 107),Z7484,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z402,Z4812,Z402,Z402⟩,⟨(R Z1408 u92 92),(R Z5775 u32 32),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2332 45),(R Z7036 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3388,Z7676,Z3388,Z3388⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4998 u12 12) u27 27),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1655,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1655,Z1655⟩,⟨(R u113 Z2605 113),Z7260,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3800,(R Z7848 u64 64),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4232,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1114,(R (R Z5378 u20 20) u32 32),Z1114,Z1114⟩,⟨Z2020,(R (R Z6775 u16 16) u80 80),Z2020,Z2020⟩,⟨Z2867,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u78 Z287 78),Z4656,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u87 Z1234 87),(R (R Z5665 u27 27) u32 32),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2227 107),Z6934,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3151 109),(R Z7556 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4862 u32 32),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1497,Z5813,Z1497,Z1497⟩,⟨Z2478,Z7138,Z2478,Z2478⟩,⟨Z3521,(R Z7704 u64 64),Z3521,Z3521⟩⟩,⟨⟨(R Z933 u90 90),(R (R (R Z5019 u12 12) u32 32) u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1755,Z6416,Z1755,Z1755⟩,⟨(R Z2675 u124 124),(R (R Z7302 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4344,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1135,(R (R Z5413 u20 20) u126 126),Z1135,Z1135⟩,⟨Z2066,Z6823,Z2066,Z2066⟩,⟨Z2885,Z7425,Z2885,Z2885⟩⟩,⟨⟨(R u87 Z334 87),(R Z4736 u12 12),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1292,(R Z5710 u32 32),Z1292,Z1292⟩,⟨(R u43 Z2244 43),Z6967,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3246,Z7599,Z3246,Z3246⟩⟩,⟨⟨(R Z613 u80 80),(R Z4922 u12 12),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1528,Z6042,Z1528,Z1528⟩,⟨(R u113 Z2514 113),(R (R Z7176 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3635,Z7783,Z3635,Z3635⟩⟩,⟨⟨Z1019,(R Z5047 u12 12),Z1019,Z1019⟩,⟨Z1837,(R Z6530 u64 64),Z1837,Z1837⟩,⟨(R u113 Z2719 113),(R (R Z7325 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4064 u12 12),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1070 87),(R (R Z5275 u32 32) u126 126),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1885,Z6718,Z1885,Z1885⟩,⟨Z2815,(R (R Z7351 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨Z193,Z4518,Z193,Z193⟩,⟨(R u87 Z1183 87),(R Z5466 u32 32),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2094,Z6892,Z2094,Z2094⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7467 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z376,(R Z4793 u20 20),Z376,Z376⟩,⟨(R u28 (R u26 Z1319 26) 28),Z5749,(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨(R u45 Z2312 45),Z7010,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3325,Z7656,Z3325,Z3325⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u110 110),(R Z4959 u12 12),(R (R (R u78 Z721 78) u80 80) u110 110),(R (R (R u78 Z721 78) u80 80) u110 110)⟩,⟨(R u87 Z1609 87),(R (R Z6246 u16 16) u80 80),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2554 113),(R Z7226 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3756,Z7835,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4108 u12 12),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1102,(R (R Z5325 u20 20) u126 126),Z1102,Z1102⟩,⟨(R u102 Z1982 102),Z6751,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2844,(R (R (R Z7382 u16 16) u64 64) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z247,(R Z4572 u32 32),Z247,Z247⟩,⟨Z1201,Z5498,Z1201,Z1201⟩,⟨(R Z2203 u110 110),(R (R Z6920 u16 16) u80 80),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u60 (R u28 Z3067 28) 60),Z7492,(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4842 u27 27),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,(R (R Z5781 u32 32) u126 126),Z1412,Z1412⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7059 u16 16) u80 80),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3464,Z7680,Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5003 u12 12),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1673 u92 92),Z6306,(R Z1673 u92 92),(R Z1673 u92 92)⟩,⟨Z2626,(R Z7282 u64 64),Z2626,Z2626⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4252,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1123,(R Z5384 u20 20),Z1123,Z1123⟩,⟨Z2043,Z6780,Z2043,Z2043⟩,⟨Z2871,Z7402,Z2871,Z2871⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4674,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1238,(R (R (R Z5670 u27 27) u32 32) u126 126),Z1238,Z1238⟩,⟨(R u107 Z2232 107),Z6941,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3180 u64 64),Z7569,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z512,(R Z4867 u32 32),Z512,Z512⟩,⟨Z1507,(R Z5848 u126 126),Z1507,Z1507⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z7144 u64 64),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3528,(R Z7732 u64 64),Z3528,Z3528⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z5024 u12 12),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u102 Z1770 102),Z6460,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R Z2679 u124 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3863⟩⟩,⟨⟨⟨Z175,Z4352,Z175,Z175⟩,⟨Z1139,(R (R Z5444 u27 27) u32 32),Z1139,Z1139⟩,⟨(R u102 Z2076 102),Z6830,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2889,Z7430,Z2889,Z2889⟩⟩,⟨⟨(R u87 Z342 87),(R Z4742 u12 12),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1301 u90 90),(R (R Z5715 u32 32) u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6973,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3260,(R Z7604 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4931 u12 12),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u78 Z1553 78),Z6056,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u113 Z2518 113),(R (R Z7183 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3654,Z7787,Z3654,Z3654⟩⟩,⟨⟨Z1027,(R (R Z5056 u12 12) u126 126),Z1027,Z1027⟩,⟨Z1853,Z6586,Z1853,Z1853⟩,⟨Z2734,(R (R Z7330 u16 16) u80 80),Z2734,Z2734⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4080 u12 12),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,(R Z5296 u126 126),Z1077,Z1077⟩,⟨Z1889,Z6725,Z1889,Z1889⟩,⟨(R u87 Z2820 87),(R (R Z7364 u16 16) u80 80),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u1 Z206 1),Z4532,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1187 87),(R (R Z5471 u32 32) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6901 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7473 u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z385,(R Z4798 u20 20),Z385,Z385⟩,⟨(R u28 (R u26 Z1323 26) 28),(R Z5757 u32 32),(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨(R u109 Z2322 109),Z7022,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3353,Z7665,Z3353,Z3353⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4964 u12 12) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1613 87),(R (R Z6266 u16 16) u80 80),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2558 113),(R Z7237 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3761,(R Z7839 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4120 u12 12),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1106,(R (R (R Z5361 u20 20) u27 27) u126 126),Z1106,Z1106⟩,⟨(R (R u102 Z1991 102) u110 110),(R (R Z6765 u16 16) u80 80),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨Z2852,(R (R Z7386 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R (R Z4584 u32 32) u126 126),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R (R Z1224 u20 20) u23 23),(R Z5504 u126 126),(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,⟨(R u43 Z2213 43),(R (R Z6925 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3111 45),Z7531,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4847 u27 27) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1471,(R (R Z5788 u32 32) u126 126),Z1471,Z1471⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3496,(R Z7684 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5008 u12 12),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1677 u80 80) u92 92),Z6328,(R (R Z1677 u80 80) u92 92),(R (R Z1677 u80 80) u92 92)⟩,⟨(R u60 Z2645 60),(R Z7292 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4276 u20 20) u32 32),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1127,(R Z5389 u20 20),Z1127,Z1127⟩,⟨Z2048,Z6789,Z2048,Z2048⟩,⟨Z2877,Z7414,Z2877,Z2877⟩⟩,⟨⟨Z309,Z4692,Z309,Z309⟩,⟨Z1242,(R Z5689 u27 27),Z1242,Z1242⟩,⟨(R u107 Z2236 107),(R Z6945 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3184 u64 64),Z7574,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u107 Z548 107),Z4889,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1514,Z5856,Z1514,Z1514⟩,⟨(R u113 Z2506 113),Z7161,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3591,Z7774,Z3591,Z3591⟩⟩,⟨⟨(R u87 Z969 87),(R Z5037 u12 12),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1781,Z6474,Z1781,Z1781⟩,⟨(R u49 Z2694 49),(R (R Z7314 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3874⟩⟩,⟨⟨⟨Z179,Z4366,Z179,Z179⟩,⟨Z1143,(R Z5449 u27 27),Z1143,Z1143⟩,⟨Z2081,Z6851,Z2081,Z2081⟩,⟨(R u113 Z2921 113),Z7435,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z348,(R Z4747 u12 12),Z348,Z348⟩,⟨Z1306,Z5720,Z1306,Z1306⟩,⟨(R u107 Z2273 107),Z6979,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3298,(R Z7617 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z4940 u12 12) u20 20) u27 27),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1588,Z6086,Z1588,Z1588⟩,⟨Z2522,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2522,Z2522⟩,⟨Z3683,Z7791,Z3683,Z3683⟩⟩,⟨⟨(R Z1036 u92 92),(R Z5212 u32 32),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1864,(R Z6672 u64 64),Z1864,Z1864⟩,⟨(R Z2759 u38 38),(R (R Z7335 u16 16) u80 80),(R Z2759 u38 38),(R Z2759 u38 38)⟩,Z3992⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27368 ok27368)
