import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s32735 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 1044926383753330726) (lf 57349)) (node (lf 25841543503883) (lf 9371657641756916432920) (lf 25841543503883) (lf 25841543503883)) (node (lf 59928551710789) (lf 1144014369366392878) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 639585917635510280) (lf 15906726091) (lf 15906726091))) (node (node (lf 900803497552822404) (lf 100066497314844) (lf 1071946878650089508) (lf 900803497552822404)) (node (lf 33538930286629) (lf 327708) (lf 33538930286629) (lf 33538930286629)) (node (lf 942163) (lf 9150485882748046737466) (lf 942163) (lf 942163)) (node (lf 2023543) (lf 8781587002582412951560) (lf 2023543) (lf 2023543))) (node (node (lf 46730922074131) (lf 13423108168) (lf 855781789896474674) (lf 46730922074131)) (node (lf 94905178124558541550600218) (lf 1144001175226777630) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 761939) (lf 950362884863918092) (lf 761939) (lf 761939)) (node (lf 3547567) (lf 7674647252368028483596) (lf 3547567) (lf 3547567))) (node (node (lf 10478164998020038557708) (lf 113254932512784) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1630403) (lf 918844280247222312) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 1044957720237375526) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 8560136005003482988558) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3219847) (lf 1044932980823097394) (lf 1335443)) (node (lf 59926403964941) (lf 1008889885857513496) (lf 59926403964941) (lf 59926403964941)) (node (lf 121509793800333) (lf 1144026463994478638) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438094895) (lf 936836692550746120) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 13624500363) (lf 878301993499017246) (lf 9003074047650059616292) (lf 13624500363)) (node (lf 134702322573477) (lf 136347495284764) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406036) (lf 116561655005256) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147449) (lf 6124985642184786214924) (lf 8121147449) (lf 8121147449))) (node (node (lf 7822230218758660702340) (lf 15033983072) (lf 1044942872669356088) (lf 7822230218758660702340)) (node (lf 7010609527555859234970) (lf 9371756724247253647390) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827019) (lf 1004406080526581774) (lf 1827019) (lf 1827019)) (node (lf 3424537) (lf 9002857861673805905932) (lf 3424537) (lf 3424537))) (node (node (lf 15100813471) (lf 900819985864507408) (lf 15100813471) (lf 15100813471)) (node (lf 7822338331541218279556) (lf 1117015860944044072) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 1062972119015325738) (lf 7852564549) (lf 7852564549)) (node (lf 3342661) (lf 6567779561946705330196) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 107214597963792) (lf 1044942876427747396) (lf 10000375941)) (node (lf 61026049777679) (lf 9371783742546483036184) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967751) (lf 9150404814656219037748) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941737) (lf 7674593206973476683784) (lf 1941737) (lf 1941737))) (node (node (lf 17043571204107) (lf 112161125400620) (lf 8560136018197622521894) (lf 17043571204107)) (node (lf 93694038668630720082395158) (lf 918844280247222300) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777815) (lf 139652204838996) (lf 1777815) (lf 1777815)) (node (lf 8523833403) (lf 936836692819181580) (lf 8523833403) (lf 8523833403))) (node (node (lf 6715326495144419672198) (lf 2684583952) (lf 8707908141265799938108) (lf 6715326495144419672198)) (node (lf 12685099188) (lf 113260301500446) (lf 12685099188) (lf 12685099188)) (node (lf 6241755165) (lf 116009483894820) (lf 6241755165) (lf 6241755165)) (node (lf 3178789) (lf 7010429358823966933006) (lf 3178789) (lf 3178789))) (node (node (lf 88255274378863047984037892) (lf 13690830864) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874309) (lf 900819985864507436) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 1004407183125233724) (lf 7047274535) (lf 7047274535)) (node (lf 3244369) (lf 846758097833099284) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208417415) (lf 878301993096364056) (lf 8781397866791225835556) (lf 11208417415)) (node (lf 6863008549520194945170) (lf 136349643374616) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535388905489) (lf 102266795671606) (lf 44535388905489) (lf 44535388905489)) (node (lf 13724918087124272316468) (lf 1062924286098341896) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 44531361898509) (lf 918841538581725238) (lf 1098971775351849002) (lf 44531361898509)) (node (lf 66524279136281) (lf 900806791724859422) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288969) (lf 1004406080123928584) (lf 6510288969) (lf 6510288969)) (node (lf 1148555360443547838) (lf 747674507715854348) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1269787) (lf 10603446288) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 136347495284776) (lf 12819292319) (lf 12819292319)) (node (lf 123709622460577) (lf 1004406082002976804) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457327) (lf 8781397854696597929998) (lf 3457327) (lf 3457327))) (node (node (lf 126456052375714) (lf 810731499300290584) (lf 126456052375714) (lf 126456052375714)) (node (lf 7969930299079227113608) (lf 1144026463994478636) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751456828358694338600) (lf 1071986468652433516) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3318163) (lf 801730904363253796) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 846770199171924010) (lf 1106053)) (node (lf 90068884532267569981440010) (lf 918817891967893528) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928551661581) (lf 954865381221548078) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 8781289765007005958152) (lf 16040943787) (lf 16040943787))) (node (node (lf 109961364447364) (lf 109964249595932) (lf 7674692301558441803812) (lf 109961364447364)) (node (lf 64325255864357) (lf 109955994976284) (lf 64325255864357) (lf 64325255864357)) (node (lf 1990867) (lf 113262180548666) (lf 1990867) (lf 1990867)) (node (lf 8523800631) (lf 6051171644292049518604) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801155093) (lf 13691543628) (lf 9002857882564526833714) (lf 46732801155093)) (node (lf 103916399648939) (lf 954849988058660894) (lf 103916399648939) (lf 103916399648939)) (node (lf 778267) (lf 950367282910494732) (lf 778267) (lf 778267)) (node (lf 3244301) (lf 882782497342423052) (lf 3244301) (lf 3244301))) (node (node (lf 10551960982613777399822) (lf 102258474074128) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115943860034904130) (lf 1117002666804314152) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925283) (lf 950357389318963242) (lf 1925283) (lf 1925283)) (node (lf 3506491) (lf 9003056021156922195982) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409359877) (lf 3408255) (lf 107762877497400) (lf 1409359877)) (node (lf 59927477723149) (lf 900803493190025240) (lf 59927477723149) (lf 59927477723149)) (node (lf 8117504253868195217548) (lf 13825065006) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943823) (lf 6125057697579801018376) (lf 16040943823) (lf 16040943823))) (node (node (lf 42333143965709) (lf 918841536971112478) (lf 8707628905994274553894) (lf 42333143965709)) (node (lf 134702859460757) (lf 900818886352863260) (lf 134702859460757) (lf 134702859460757)) (node (lf 729159) (lf 113263388508236) (lf 729159) (lf 729159)) (node (lf 66528306077753) (lf 6936642381429482881036) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2080579607) (lf 17047249022) (lf 1099005860212703288) (lf 2080579607)) (node (lf 9224218816401005428890) (lf 100066161770526) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056403) (lf 1062965520066510862) (lf 2056403) (lf 2056403)) (node (lf 3375389) (lf 8781505939988143390732) (lf 3375389) (lf 3375389))) (node (node (lf 319523) (lf 1144014369366392848) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 1144050653250650152) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 950362887414054962) (lf 16443580645) (lf 16443580645)) (node (lf 3424585) (lf 9002749779680795328532) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221666949) (lf 116561319460880) (lf 1062963872007028816) (lf 13221666949)) (node (lf 11142328850567594852366) (lf 8265042148516679974936) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8191291231262545068174) (lf 7527172400960118521908) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1990771) (lf 6936741458422261956616) (lf 1990771) (lf 1990771))) (node (node (lf 43433863553039) (lf 1597484) (lf 8560226090190170095654) (lf 43433863553039)) (node (lf 93696104730988573316399126) (lf 13690830876) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827015) (lf 139654620758136) (lf 1827015) (lf 1827015)) (node (lf 16846315707) (lf 1098966279404814348) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330573011789929414664) (lf 112155286536208) (lf 9003074060844199149628) (lf 10330573011789929414664)) (node (lf 69823216705591) (lf 139648580960286) (lf 69823216705591) (lf 69823216705591)) (node (lf 123160135106764) (lf 122607493185586) (lf 123160135106764) (lf 123160135106764)) (node (lf 3309861) (lf 87970460139534) (lf 3309861) (lf 3309861))) (node (node (lf 98967120789636) (lf 1144027563506122768) (lf 98967120789636) (lf 98967120789636)) (node (lf 99135754527527676485877828) (lf 12214255660) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 1062965523153518652) (lf 15638257863) (lf 15638257863)) (node (lf 3424597) (lf 1044916484390191124) (lf 3424597) (lf 3424597)))) (node (node (node (lf 22541666230281) (lf 918841536568459288) (lf 7674611236765148987428) (lf 22541666230281)) (node (lf 8929061901273685835922) (lf 810734797835190300) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858317001) (lf 109963377180726) (lf 114912858317001) (lf 114912858317001)) (node (lf 136905641320661) (lf 7231970428395444469768) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10035389073414974177288) (lf 1144021519950659638) (lf 8560136020396645777450) (lf 10035389073414974177288)) (node (lf 66524279021593) (lf 10603528222) (lf 66524279021593) (lf 66524279021593)) (node (lf 5973286937) (lf 1062965519663857672) (lf 5973286937) (lf 5973286937)) (node (lf 8523817057) (lf 8560036924712169029644) (lf 8523817057) (lf 8523817057))) (node (node (lf 10671579283) (lf 109955994943504) (lf 10671579283) (lf 10671579283)) (node (lf 140200551866551) (lf 1116991671687872552) (lf 140200551866551) (lf 140200551866551)) (node (lf 1013431976714698912) (lf 1062965521542905892) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3277107) (lf 8560054940210190172174) (lf 3277107) (lf 3277107))) (node (node (lf 31338833174565) (lf 918817891967795224) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443753096) (lf 1008922871206674476) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257865) (lf 6051162634893771505672) (lf 15638257865) (lf 15638257865)) (node (lf 3473761) (lf 882795697656070180) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597573) (lf 3195253) (lf 1044928582776586282) (lf 1597573)) (node (lf 128654337392778) (lf 10200875032) (lf 128654337392778) (lf 128654337392778)) (node (lf 130305886871749) (lf 1144016568389681198) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 7674512142180183867400) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 123158389325852) (lf 9002857874867945439268) (lf 9597722763)) (node (lf 64325524299797) (lf 360476) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762974726248130400632900) (lf 9371954898024021098554) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130743) (lf 6936615359831718608908) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108257235091) (lf 13825761358) (lf 936852081955274808) (lf 117108257235091)) (node (lf 138001394393259) (lf 1144001175226794014) (lf 138001394393259) (lf 138001394393259)) (node (lf 614427) (lf 1062972117002059788) (lf 614427) (lf 614427)) (node (lf 3440913) (lf 1071933684510556172) (lf 3440913) (lf 3440913))) (node (node (lf 105014166282391) (lf 123151745138704) (lf 105014166282391) (lf 105014166282391)) (node (lf 117111747322053) (lf 1008918473160097832) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 1004406082405629994) (lf 1876069) (lf 1876069)) (node (lf 3277119) (lf 801728704534691860) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630618117) (lf 3244417) (lf 882808891795603516) (lf 4630618117)) (node (lf 34637770743847) (lf 9150395792063801491480) (lf 34637770743847) (lf 34637770743847)) (node (lf 8707854109071898083468) (lf 1144030862041055278) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773485263) (lf 7010501413119470108680) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 81000834017453136196747268) (lf 13087522846) (lf 936839987327336486) (lf 81000834017453136196747268)) (node (lf 1098981675319574676) (lf 837769590141796380) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 679959) (lf 9372062994310682837068) (lf 679959) (lf 679959)) (node (lf 136905641238745) (lf 738678309214519308) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10671562903) (lf 83565970915344) (lf 8781505966376422457404) (lf 10671562903)) (node (lf 33539064504349) (lf 102265185058846) (lf 33539064504349) (lf 33539064504349)) (node (lf 2056347) (lf 950350790772703252) (lf 2056347) (lf 2056347)) (node (lf 3490077) (lf 8781532961585907662860) (lf 3490077) (lf 3490077))) (node (node (lf 1368227) (lf 1144016568389681168) (lf 1368227) (lf 1368227)) (node (lf 13893181639) (lf 102258474074156) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 116011093688376) (lf 15906676933) (lf 15906676933)) (node (lf 3391821) (lf 6936741465019331723284) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617319431) (lf 139651063988240) (lf 1099008062188847212) (lf 2617319431)) (node (lf 63225610002451) (lf 112160387203096) (lf 63225610002451) (lf 63225610002451)) (node (lf 1712209) (lf 113261777895476) (lf 1712209) (lf 1712209)) (node (lf 16846348531) (lf 8707628889501600137224) (lf 16846348531) (lf 16846348531))) (node (node (lf 113810124955783) (lf 123158389325870) (lf 8781695105466144456742) (lf 113810124955783)) (node (lf 1107989974220161174) (lf 1117015860944044060) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1630359) (lf 950340894362599432) (lf 1630359) (lf 1630359)) (node (lf 8523833455) (lf 6936714439023520940044) (lf 8523833455) (lf 8523833455))) (node (node (lf 10330573028832560971784) (lf 229392) (lf 9003056050843736145988) (lf 10330573028832560971784)) (node (lf 34638307647519) (lf 112155286667304) (lf 34638307647519) (lf 34638307647519)) (node (lf 778271) (lf 104464342736958) (lf 778271) (lf 778271)) (node (lf 3260711) (lf 6125057700878335901710) (lf 3260711) (lf 3260711))) (node (node (lf 1026919682161262724) (lf 1144037459110920208) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128106595147913) (lf 12482723884) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 1004417078864248894) (lf 16577781927) (lf 16577781927)) (node (lf 3359063) (lf 7010609506107596963860) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79790579942186610048679940) (lf 1008895936929988632) (lf 9002776810074652622884) (lf 79790579942186610048679940)) (node (lf 31339638579221) (lf 927828389891653660) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027448521) (lf 9150512902146787754038) (lf 14027448521) (lf 14027448521)) (node (lf 136905641205941) (lf 8781496930589865377800) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1204243) (lf 1008908582051905594) (lf 8707718980185845383210) (lf 1204243)) (node (lf 11511308765289750265880) (lf 819741997224263710) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16711885013) (lf 122606285062156) (lf 16711885013) (lf 16711885013)) (node (lf 3162371) (lf 6936741460621285212172) (lf 3162371) (lf 3162371))) (node (node (lf 12550627467) (lf 136347495235600) (lf 12550627467) (lf 12550627467)) (node (lf 1564861) (lf 918834384642424872) (lf 1564861) (lf 1564861)) (node (lf 942187) (lf 1004396186532397094) (lf 942187) (lf 942187)) (node (lf 3506485) (lf 855761998687174670) (lf 3506485) (lf 3506485))) (node (node (lf 57728185999399) (lf 711652306961285144) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893214411) (lf 1144050653250650156) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899593) (lf 630578718380752904) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309923) (lf 1071946882005975076) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1597575) (lf 3342709) (lf 97867272749106) (lf 1597575)) (node (lf 24741897609229) (lf 900803493190008856) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 927853678659469358) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726093) (lf 801728703729385480) (lf 15906726093) (lf 15906726093))) (node (node (lf 10403045515) (lf 89620801224734) (lf 8707800041680603316260) (lf 10403045515)) (node (lf 103915996995749) (lf 109955994992668) (lf 103915996995749) (lf 103915996995749)) (node (lf 134705007206549) (lf 7822347338732888768584) (lf 134705007206549) (lf 134705007206549)) (node (lf 17114783927) (lf 8559928838321111941132) (lf 17114783927) (lf 17114783927))) (node (node (lf 117110136283269) (lf 14228414548) (lf 1098981670956531768) (lf 117110136283269)) (node (lf 105015911211163) (lf 7600869293167915466782) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810643) (lf 1004392886386851854) (lf 1810643) (lf 1810643)) (node (lf 3277077) (lf 7674692288364302270476) (lf 3277077) (lf 3277077))) (node (node (lf 8191210140627843072142) (lf 918833285130780688) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125908377247941) (lf 13825065000) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 950373881993625642) (lf 7047258149) (lf 7047258149)) (node (lf 3195205) (lf 882793497827508244) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 10939105296) (lf 1071960076145508412) (lf 9463472261)) (node (lf 61027123585067) (lf 100065759117336) (lf 61027123585067) (lf 61027123585067)) (node (lf 100948774286038799349235726) (lf 17046683694) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1958125) (lf 8781388844198808289288) (lf 1958125) (lf 1958125))) (node (node (lf 13691363466) (lf 116561319460904) (lf 1098969576328593446) (lf 13691363466)) (node (lf 34638441930803) (lf 1144014369366392860) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777875) (lf 136353267253326) (lf 1777875) (lf 1777875)) (node (lf 1121531563521933528) (lf 87970325921804) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12282159251) (lf 954846689523597328) (lf 8781532987974186729532) (lf 12282159251)) (node (lf 1423171021246464044) (lf 9371846796239801221150) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 6510321741) (lf 950367283447365652) (lf 6510321741) (lf 6510321741)) (node (lf 3440927) (lf 9003056020057410568204) (lf 3440927) (lf 3440927))) (node (node (lf 29140078370853) (lf 1117002666804314128) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893165191) (lf 139646432821292) (lf 13893165191) (lf 13893165191)) (node (lf 15369543845) (lf 127558314950712) (lf 15369543845) (lf 15369543845)) (node (lf 3408207) (lf 7010564470111323176980) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11208302727) (lf 107212584583192) (lf 7010510435711887654948) (lf 11208302727)) (node (lf 102816619602099) (lf 116558433779736) (lf 102816619602099) (lf 102816619602099)) (node (lf 53331750412361) (lf 123157382692916) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007157) (lf 846751500763332616) (lf 2007157) (lf 2007157))) (node (node (lf 113260302033034) (lf 12080930868) (lf 855777391849963562) (lf 113260302033034)) (node (lf 31339772813337) (lf 86864505929758) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288981) (lf 950357387037261832) (lf 6510288981) (lf 6510288981)) (node (lf 140204578889967) (lf 8707601870102859120652) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 972865490711134356) (lf 837756396002066448) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11732696719070832541742) (lf 109955994992680) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1826975) (lf 950352990869733412) (lf 1826975) (lf 1826975)) (node (lf 3260715) (lf 7010501416418004992014) (lf 3260715) (lf 3260715))) (node (node (lf 88859811120682653817520134) (lf 711652306021744664) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119311039013001) (lf 13422362668) (lf 119311039013001) (lf 119311039013001)) (node (lf 66527500509225) (lf 1062977069569114216) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359067) (lf 9002947938064399990804) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79791760605869320014209030) (lf 1144021517937393688) (lf 846766893926121508) (lf 79791760605869320014209030)) (node (lf 64325524299827) (lf 98959536488476) (lf 64325524299827) (lf 64325524299827)) (node (lf 15101206733) (lf 123157516910646) (lf 15101206733) (lf 15101206733)) (node (lf 1117027414004498612) (lf 8781505937789120135176) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10403094675) (lf 918844288233209928) (lf 9003056036550084984874) (lf 10403094675)) (node (lf 34638710399019) (lf 927828389891768350) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101272217) (lf 1004393985764278284) (lf 15101272217) (lf 15101272217)) (node (lf 3252619) (lf 8560054939110678544396) (lf 3252619) (lf 3252619))) (node (node (lf 10478164980977407000588) (lf 100059182366736) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12752224416) (lf 1144014369366392872) (lf 12752224416) (lf 12752224416)) (node (lf 1990885) (lf 1004407181648838694) (lf 1990885) (lf 1990885)) (node (lf 3506487) (lf 1071934784022183950) (lf 3506487) (lf 3506487))) (node (node (lf 57727112224777) (lf 7600770210677578252312) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893197963) (lf 12080021550) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 8559919828922833928200) (lf 7449976939) (lf 7449976939)) (node (lf 3228009) (lf 91270202982438) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 155653) (lf 3195245) (lf 1062940782262845478) (lf 155653)) (node (lf 90067113590792198824411146) (lf 83565971046424) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928820162629) (lf 900822184887795758) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 6936615357632695353352) (lf 15906726059) (lf 15906726059))) (node (node (lf 109960357789828) (lf 107214597963804) (lf 1098968476816965668) (lf 109960357789828)) (node (lf 33538930286613) (lf 3087368220) (lf 33538930286613) (lf 33538930286613)) (node (lf 679955) (lf 109963645616186) (lf 679955) (lf 679955)) (node (lf 8523817079) (lf 9002947931467330224136) (lf 8523817079) (lf 8523817079))) (node (node (lf 15944596496389) (lf 13423370312) (lf 1062947375842525234) (lf 15944596496389)) (node (lf 94905178124557991190806554) (lf 810734797835321374) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 761931) (lf 1004406080392364044) (lf 761931) (lf 761931)) (node (lf 3293449) (lf 9002812825677532119052) (lf 3293449) (lf 3293449))) (node (node (lf 1302559) (lf 136347495268368) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 927851479636181032) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 1062965521677123622) (lf 1892547) (lf 1892547)) (node (lf 3391803) (lf 8707709957593427836942) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3416479) (lf 1098976176351641650) (lf 1597587)) (node (lf 33538124849165) (lf 1116976278525018136) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886822541) (lf 954876376337989678) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503584176538450182190) (lf 1044923083607834632) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1155085) (lf 837759151492251678) (lf 6936741474914936373286) (lf 1155085)) (node (lf 134702322573461) (lf 376860) (lf 134702322573461) (lf 134702322573461)) (node (lf 9002984002601856041108) (lf 123158724870216) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 66528440295481) (lf 6272559594774731063308) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 954862087049461892) (lf 16644333688) (lf 1062957271447273528) (lf 954862087049461892)) (node (lf 9224227824150620029098) (lf 6863008537417445982238) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056415) (lf 1004407180038225934) (lf 2056415) (lf 2056415)) (node (lf 3473689) (lf 7231979437793722482700) (lf 3473689) (lf 3473689))) (node (node (lf 15100813465) (lf 918834384642424848) (lf 15100813465) (lf 15100813465)) (node (lf 8412634141899923931268) (lf 15033172008) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 1071972721200316458) (lf 7852564517) (lf 7852564517)) (node (lf 3293511) (lf 738671706507608084) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 107214866432016) (lf 1062957274937262148) (lf 11074117765)) (node (lf 61027123585039) (lf 7527172385566955733016) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405666967695) (lf 100067638165556) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941713) (lf 8560036922513145774088) (lf 1941713) (lf 1941713))) (node (node (lf 17043571204103) (lf 112163272884268) (lf 8707709970787567370278) (lf 17043571204103)) (node (lf 93696104730989123407855654) (lf 13422362652) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728711) (lf 136354475212896) (lf 1728711) (lf 1728711)) (node (lf 17114816755) (lf 1044923083876270092) (lf 17114816755) (lf 17114816755))) (node (node (lf 1253401) (lf 3087237136) (lf 8781695117560772362300) (lf 1253401)) (node (lf 1564735) (lf 116558836432926) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 122606553661476) (lf 15101305045) (lf 15101305045)) (node (lf 3195173) (lf 738678309348737038) (lf 3195173) (lf 3195173))) (node (node (lf 88255274414891845003001860) (lf 1144026463994478608) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120437257) (lf 918834384642424876) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 950367286131720252) (lf 7449927719) (lf 7449927719)) (node (lf 3293521) (lf 855765297222058004) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13356032135) (lf 837759151089598488) (lf 765702100364902436) (lf 13356032135)) (node (lf 8929061901273753084066) (lf 139648178307096) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750395921) (lf 9371783759039157452854) (lf 53331750395921) (lf 53331750395921)) (node (lf 112434528969722038816768052) (lf 1071931485487300616) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 44531361898505) (lf 1008913531129298998) (lf 7010609518202224869418) (lf 44531361898505)) (node (lf 31339638497305) (lf 927828389891735582) (lf 31339638497305) (lf 31339638497305)) (node (lf 8120967257) (lf 950373879711924232) (lf 8120967257) (lf 8120967257)) (node (lf 1148555359906676926) (lf 6936723446222775697420) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 2080612379) (lf 1144001175226662928) (lf 2080612379) (lf 2080612379)) (node (lf 17114325175) (lf 376872) (lf 17114325175) (lf 17114325175)) (node (lf 1013431976714764496) (lf 950363985986175012) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162419) (lf 765690005736996878) (lf 3162419) (lf 3162419))) (node (node (lf 126455045701766) (lf 819738698689249304) (lf 126455045701766) (lf 126455045701766)) (node (lf 8560226109437932765320) (lf 954876376337989676) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282196222757367775272) (lf 1099008065611399276) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3375457) (lf 90170691354660) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 855777398426681386) (lf 1138821)) (node (lf 129205167022219) (lf 954846689523728408) (lf 129205167022219) (lf 129205167022219)) (node (lf 100344237589254090412032012) (lf 1008908577555300398) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846250155) (lf 720657313366704136) (lf 16846250155) (lf 16846250155))) (node (node (lf 1006739467) (lf 112163272884252) (lf 8560136017098110894116) (lf 1006739467)) (node (lf 64325255864341) (lf 112155286667292) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728659) (lf 116560715481146) (lf 1728659) (lf 1728659)) (node (lf 16712130803) (lf 6124958620587021942796) (lf 16712130803) (lf 16712130803))) (node (node (lf 46731190509573) (lf 13691805772) (lf 9003074055346641010738) (lf 46731190509573)) (node (lf 103916399648923) (lf 1008893184392413214) (lf 103916399648923) (lf 103916399648923)) (node (lf 680011) (lf 950373879980359692) (lf 680011) (lf 680011)) (node (lf 3293455) (lf 936825693676175372) (lf 3293455) (lf 3293455))) (node (node (lf 10551960982613777367054) (lf 109955994992656) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681079912863791333380) (lf 13422362664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 116009885696042) (lf 1990851) (lf 1990851)) (node (lf 3178813) (lf 738678309751390228) (lf 3178813) (lf 3178813)))) (node (node (node (lf 2483101701) (lf 3473791) (lf 127554087092280) (lf 2483101701)) (node (lf 11068316684945203691532) (lf 927825091356901400) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707800064226900869260) (lf 1144027563506122798) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718439) (lf 6272631650169745866760) (lf 17114718439) (lf 17114718439))) (node (node (lf 42334217707533) (lf 927831144039825438) (lf 801731996895559718) (lf 42334217707533)) (node (lf 134702322458773) (lf 918833285130780700) (lf 134702322458773) (lf 134702322458773)) (node (lf 974937) (lf 116561923440716) (lf 974937) (lf 974937)) (node (lf 8121032761) (lf 7010429357724455305228) (lf 8121032761) (lf 8121032761))) (node (node (lf 3691192343) (lf 83564762955792) (lf 1071986461069115448) (lf 3691192343)) (node (lf 9224227823600260169882) (lf 9371765731446508404766) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728667) (lf 1062972117136277518) (lf 1728667) (lf 1728667)) (node (lf 3391773) (lf 9002866868873060663308) (lf 3391773) (lf 3391773))) (node (node (lf 352291) (lf 918836583665713168) (lf 352291) (lf 352291)) (node (lf 5302198343) (lf 17046683688) (lf 5302198343) (lf 5302198343)) (node (lf 15638241477) (lf 950367285460631602) (lf 15638241477) (lf 15638241477)) (node (lf 3457353) (lf 6936723450620822208532) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221798021) (lf 123158389325840) (lf 1062977066146562152) (lf 13221798021)) (node (lf 11142328850567594819598) (lf 9150485864056349065240) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8781650092566125297806) (lf 109963242962996) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679219) (lf 7010528434717234380808) (lf 7852679219) (lf 7852679219))) (node (node (lf 43433863667727) (lf 107214597963822) (lf 8707800042780114944038) (lf 43433863667727)) (node (lf 105015642841255) (lf 13825064988) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023647) (lf 950336496316022792) (lf 2023647) (lf 2023647)) (node (lf 16846250171) (lf 6125057699778824273932) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330573028832560988180) (lf 113254932381712) (lf 9002893917958615629886) (lf 10330573028832560988180)) (node (lf 34638576082975) (lf 3087368232) (lf 34638576082975) (lf 34638576082975)) (node (lf 794719) (lf 14966587448) (lf 794719) (lf 794719)) (node (lf 3326245) (lf 846764700405825550) (lf 3326245) (lf 3326245))) (node (node (lf 125356406513826) (lf 14227767312) (lf 125356406513826) (lf 125356406513826)) (node (lf 99135164195684672269221896) (lf 1144014369366392876) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257831) (lf 1062972120223285308) (lf 15638257831) (lf 15638257831)) (node (lf 3473749) (lf 1062930883168108564) (lf 3473749) (lf 3473749)))) (node (node (node (lf 40133852274697) (lf 927831143637172248) (lf 8560054952304818077732) (lf 40133852274697)) (node (lf 1482805) (lf 819741997224149020) (lf 1482805) (lf 1482805)) (node (lf 123709085573325) (lf 9371846809433940754486) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905641320629) (lf 7674692286165279014920) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1225023080250851340) (lf 900827140340645946) (lf 8707709972986590625834) (lf 1225023080250851340)) (node (lf 11511308765289750364200) (lf 1144001175226744862) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8120901657) (lf 1071979315988381704) (lf 8120901657) (lf 8120901657)) (node (lf 25770836088) (lf 8707610877302113878028) (lf 25770836088) (lf 25770836088))) (node (node (lf 10671579275) (lf 112155286634512) (lf 10671579275) (lf 10671579275)) (node (lf 140200551866527) (lf 12080021544) (lf 140200551866527) (lf 140200551866527)) (node (lf 1013431976446263456) (lf 1062972118612672548) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309875) (lf 8707628892800135020558) (lf 3309875) (lf 3309875))) (node (node (lf 22542605918217) (lf 954846689523630104) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 14227767340) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 6124949611188743929864) (lf 136904835915977) (lf 136904835915977)) (node (lf 3514795) (lf 936838893184614436) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3228021) (lf 1062942981286101034) (lf 1138823)) (node (lf 1053944578863022218) (lf 1143997876691861528) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 112713566560397) (lf 1117002666804314158) (lf 112713566560397) (lf 112713566560397)) (node (lf 1639370194860933196) (lf 738678308946083848) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 10403029131) (lf 1335324) (lf 8560145024297365651492) (lf 10403029131)) (node (lf 64324987297813) (lf 98959536537628) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 136351925076026) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783987) (lf 7010402336126691033100) (lf 17114783987) (lf 17114783987))) (node (node (lf 117110136283283) (lf 13826023502) (lf 1044938474622779448) (lf 117110136283283)) (node (lf 105015911276715) (lf 6715425577628246376478) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007643) (lf 1071979316256817164) (lf 1007643) (lf 1007643)) (node (lf 3457297) (lf 1098955282677432332) (lf 3457297) (lf 3457297))) (node (node (lf 8191075032088930599054) (lf 136347495284752) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125907840344261) (lf 1117004865827602472) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 950363986388828202) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 87970862792724) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 107212584452112) (lf 936852087324147772) (lf 2483200005)) (node (lf 25841409253391) (lf 98966247473176) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 15033172014) (lf 1695823) (lf 1695823)) (node (lf 140203773452495) (lf 7674584199774221926408) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9463480452) (lf 100066497314856) (lf 1044926379994841126) (lf 9463480452)) (node (lf 1098977826827436180) (lf 900819985864507420) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 581655) (lf 139651667968076) (lf 581655) (lf 581655)) (node (lf 1121531563521933528) (lf 747685508469276684) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10268893319) (lf 837753097467133968) (lf 7674728343549600366652) (lf 10268893319)) (node (lf 33539064438813) (lf 9371783745845017919518) (lf 33539064438813) (lf 33539064438813)) (node (lf 9224371956932425629850) (lf 950352989795991572) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522845) (lf 9002893890470824935436) (lf 3522845) (lf 3522845))) (node (node (lf 1400995) (lf 918844280247222288) (lf 1400995) (lf 1400995)) (node (lf 15503794375) (lf 112155286683692) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 122608163455032) (lf 15906676901) (lf 15906676901)) (node (lf 3457357) (lf 9002776801278559600660) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617368583) (lf 107212584484888) (lf 6272640672762163413028) (lf 2617368583)) (node (lf 92484965266054652776169490) (lf 9371864807339775852568) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 44535523156041) (lf 9150539922645040398388) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880243) (lf 8781415865796572561416) (lf 16577880243) (lf 16577880243))) (node (node (lf 86871016292486) (lf 1335342) (lf 801734195918815274) (lf 86871016292486)) (node (lf 1107986125593821334) (lf 15033171996) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023575) (lf 1004392885984198664) (lf 2023575) (lf 2023575)) (node (lf 8523800639) (lf 7010501415318493364236) (lf 8523800639) (lf 8523800639))) (node (node (lf 84122774184073) (lf 86864371630096) (lf 9003074085033454960744) (lf 84122774184073)) (node (lf 69823216672815) (lf 360488) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843423) (lf 129756533358700) (lf 1843423) (lf 1843423)) (node (lf 3326247) (lf 6272631653468280750094) (lf 3326247) (lf 3326247))) (node (node (lf 1368103) (lf 16643981328) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 1144016568389681196) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 1062972120357503038) (lf 15503777959) (lf 15503777959)) (node (lf 3424599) (lf 8707709960891962720276) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79791760533807327459983364) (lf 1008913529116033048) (lf 801730897383931940) (lf 79791760533807327459983364)) (node (lf 64325255864371) (lf 1116979577059786780) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101206735) (lf 113261912113206) (lf 15101206735) (lf 15101206735)) (node (lf 136905641074869) (lf 7231979435594699227144) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3422724115) (lf 1008913531397734458) (lf 8781505956480817807402) (lf 3422724115)) (node (lf 11511308765289616048152) (lf 837756396002181150) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14564368537) (lf 950349690724188172) (lf 14564368537) (lf 14564368537)) (node (lf 3187075) (lf 7010528436916257636364) (lf 3187075) (lf 3187075))) (node (node (lf 837756402512576650) (lf 327696) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12819341473) (lf 954863182198259752) (lf 12819341473) (lf 12819341473)) (node (lf 106994141370981130044981282) (lf 122606687027238) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359031) (lf 936826793187803150) (lf 3359031) (lf 3359031))) (node (node (lf 57727112241161) (lf 711652307095502872) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 17046683692) (lf 15772262603) (lf 15772262603)) (node (lf 16712016073) (lf 6936606350433440595976) (lf 16712016073) (lf 16712016073)) (node (lf 3342691) (lf 1098968479770247204) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 846774597218435122) (lf 1204363)) (node (lf 59926403964965) (lf 918817891967926296) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510062301325) (lf 1008918473160097838) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676941) (lf 87970057486344) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476787339) (lf 107212987269150) (lf 8707908128071660404772) (lf 11476787339)) (node (lf 103915996995733) (lf 112155286683676) (lf 103915996995733) (lf 103915996995733)) (node (lf 134704470204565) (lf 9150512912042392404040) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 8707502790911056789516) (lf 16577781943) (lf 16577781943))) (node (node (lf 810731505810817156) (lf 14227767363) (lf 882809985133166648) (lf 810731505810817156)) (node (lf 138001528610987) (lf 8264952079822667284510) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810635) (lf 1004393985898496014) (lf 1810635) (lf 1810635)) (node (lf 3293461) (lf 8560136003903971360780) (lf 3293461) (lf 3293461))) (node (node (lf 8191210140077751713934) (lf 1008905279020367888) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111747289221) (lf 1144027563506122792) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 1044951123436044330) (lf 7852630117) (lf 7852630117)) (node (lf 3227973) (lf 1044923084413141012) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 13086588944) (lf 1098981673909780540) (lf 10000343173)) (node (lf 61026049810447) (lf 9371765728147973521432) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465358) (lf 6863008549512073887796) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040927441) (lf 747672308692598792) (lf 16040927441) (lf 16040927441))) (node (node (lf 112159649513604) (lf 123158389325864) (lf 7010609516003201613862) (lf 112159649513604)) (node (lf 31339772796967) (lf 918836583665713180) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827033) (lf 139651802185806) (lf 1827033) (lf 1827033)) (node (lf 136905708339416) (lf 846764700271607820) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10671546503) (lf 1008889885857349648) (lf 8560226102284798001212) (lf 10671546503)) (node (lf 1423171021246464028) (lf 112160789856286) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 6510321693) (lf 1044951121959649300) (lf 6510321693) (lf 6510321693)) (node (lf 3473695) (lf 9003074034455920082956) (lf 3473695) (lf 3473695))) (node (node (lf 24741763391493) (lf 13422362640) (lf 24741763391493) (lf 24741763391493)) (node (lf 8486430125394151096454) (lf 918833285130780716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041038983332) (lf 129756532932664) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440975) (lf 7674647256766074994708) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13355786375) (lf 89620398571544) (lf 7674593222366639472676) (lf 13355786375)) (node (lf 133602945179827) (lf 9371900836136794882072) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535523123217) (lf 9371954894725486215220) (lf 44535523123217) (lf 44535523123217)) (node (lf 66528306159701) (lf 855758700152291336) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 113260302033030) (lf 13087703092) (lf 882798990016839722) (lf 113260302033030)) (node (lf 66524279136309) (lf 810734797835272222) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973385289) (lf 116007603994632) (lf 5973385289) (lf 5973385289)) (node (lf 140204578824383) (lf 8781388846397831544844) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 972861642219094152) (lf 900806791724777488) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819325111) (lf 113254932529192) (lf 12819325111) (lf 12819325111)) (node (lf 1843297) (lf 1004396186398179364) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 8707601871202370748430) (lf 3309867) (lf 3309867))) (node (node (lf 88859811120685952352403462) (lf 83565568294936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035209) (lf 927853678659469356) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282196222757368004680) (lf 1071984269629177960) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391835) (lf 9003074038853966594068) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79791760605869320014209028) (lf 107212987154460) (lf 855774093315080228) (lf 79791760605869320014209028)) (node (lf 29140480991253) (lf 109955994943516) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101206729) (lf 9371954895824997842998) (lf 15101206729) (lf 15101206729)) (node (lf 1117027414004367540) (lf 7674728314962298044424) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 12013707411) (lf 954873085252239432) (lf 8781713122063677227050) (lf 12013707411)) (node (lf 33539064487979) (lf 954849988058644510) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711885001) (lf 950352989259120652) (lf 16711885001) (lf 16711885001)) (node (lf 3285391) (lf 8707628891700623392780) (lf 3285391) (lf 3285391))) (node (node (lf 10478164998020038606868) (lf 102258474057744) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 565315) (lf 900822184887795752) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 1004410480183771174) (lf 1876163) (lf 1876163)) (node (lf 3178809) (lf 7010609502809062080526) (lf 3178809) (lf 3178809))) (node (node (lf 57728185999369) (lf 7822131139562495524888) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634004080183119200394) (lf 1144013269854748718) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 8707493781512778776584) (lf 7315742763) (lf 7315742763)) (node (lf 3260777) (lf 846768000148668454) (lf 3260777) (lf 3260777)))))) (node (node (node (node (node (lf 155655) (lf 3244397) (lf 801734202898137130) (lf 155655)) (node (lf 90068884478223274941366282) (lf 810731499300388888) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 918836583665713198) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846282987) (lf 7010402333927667777544) (lf 16846282987) (lf 16846282987))) (node (node (lf 900803497552822404) (lf 102265520603164) (lf 7010609514903689986084) (lf 900803497552822404)) (node (lf 64325524332597) (lf 100059182366748) (lf 64325524332597) (lf 64325524332597)) (node (lf 1745107) (lf 112162668904506) (lf 1745107) (lf 1745107)) (node (lf 8121147447) (lf 8707908112678497615880) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004497941) (lf 1144024269602144328) (lf 1071954575231483954) (lf 29139004497941)) (node (lf 105016045559987) (lf 819741997224280094) (lf 105016045559987) (lf 105016045559987)) (node (lf 1007709) (lf 855760900584882188) (lf 1007709) (lf 1007709)) (node (lf 3326217) (lf 846753699786588172) (lf 3326217) (lf 3326217))) (node (node (lf 10551960965571011592206) (lf 360464) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1613893) (lf 954873077803057192) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 1062972118746890278) (lf 1990891) (lf 1990891)) (node (lf 3440955) (lf 8781496933888400261134) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 103364830920760) (lf 7158066364012550996100)) (node (lf 59927477723173) (lf 10200907800) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306960629901) (lf 1008919572671741998) (lf 130306960629901) (lf 130306960629901)) (node (lf 13503516619794991923246) (lf 1062937482117349384) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 15944059559941) (lf 900809546275553310) (lf 7010528451209908797478) (lf 15944059559941)) (node (lf 103915996881045) (lf 139646432821276) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 136352864600136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121131113) (lf 6567707499954620760076) (lf 8121131113) (lf 8121131113))) (node (node (lf 954862087250813060) (lf 16644595832) (lf 1044949469739221048) (lf 954862087250813060)) (node (lf 9224227824150620029082) (lf 7379517371482252951582) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826971) (lf 1004417075643023374) (lf 1826971) (lf 1826971)) (node (lf 3490073) (lf 7674701295563557027852) (lf 3490073) (lf 3490073))) (node (node (lf 123156108132504) (lf 1008906378532012048) (lf 123156108132504) (lf 123156108132504)) (node (lf 8412670170696942895236) (lf 1144037459110920232) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 1071979318270083114) (lf 6778560549) (lf 6778560549)) (node (lf 3375433) (lf 6936714443421567451156) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13221601413) (lf 109964249595920) (lf 1071964474192019524) (lf 13221601413)) (node (lf 11142112669538808283150) (lf 7600959361861928157208) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 131405532717199) (lf 9371765743541136310324) (lf 131405532717199) (lf 131405532717199)) (node (lf 1908945) (lf 8707610875103090622472) (lf 1908945) (lf 1908945))) (node (node (lf 25840603766799) (lf 123158389325868) (lf 8781496947082539794470) (lf 25840603766799)) (node (lf 93696104730989123407855638) (lf 927853678659469340) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023635) (lf 9372063005305799114848) (lf 2023635) (lf 2023635)) (node (lf 17114816747) (lf 1062937482385784844) (lf 17114816747) (lf 17114816747))) (node (node (lf 31337759285257) (lf 102258473926672) (lf 9003056046445689634876) (lf 31337759285257)) (node (lf 34638576148527) (lf 123155906297886) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305037) (lf 116009886548010) (lf 15101305037) (lf 15101305037)) (node (lf 3227941) (lf 747685508603494414) (lf 3227941) (lf 3227941))) (node (node (lf 88255274414894044026257412) (lf 1117005965339246608) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259970569) (lf 927841584031383596) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 1044951124644003900) (lf 16040927463) (lf 16040927463)) (node (lf 3375445) (lf 882786895388934164) (lf 3375445) (lf 3375445)))) (node (node (node (lf 7305658333200028598407) (lf 900809545872900120) (lf 6936741473815424745508) (lf 7305658333200028598407)) (node (lf 8929043885775664726162) (lf 86864103194652) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750363153) (lf 7527172402059630149686) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724904574675183108148) (lf 1098953083654176776) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 44531361882121) (lf 12215148598) (lf 7231970447087142141994) (lf 44531361882121)) (node (lf 66524279119913) (lf 954849988058611742) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510288921) (lf 1004417075240370184) (lf 6510288921) (lf 6510288921)) (node (lf 1148553160883421374) (lf 7010510422517748121612) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 3959660571) (lf 3087335440) (lf 3959660571) (lf 3959660571)) (node (lf 17114325151) (lf 139646432821288) (lf 17114325151) (lf 17114325151)) (node (lf 8302034753247350751392) (lf 1004407181514620964) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195187) (lf 6936741461720796839950) (lf 3195187) (lf 3195187))) (node (node (lf 1035927981061849222) (lf 837753097467166744) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560262138234951729288) (lf 1117005965339246636) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282196222757233557544) (lf 5239505895649074839560) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3408225) (lf 846766900637040676) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 882798996190953514) (lf 1204357)) (node (lf 102266058326154) (lf 1008889885857480728) (lf 102266058326154) (lf 102266058326154)) (node (lf 100344827939109294114947084) (lf 1116994970222805038) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 666607515399782408) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885787659) (lf 116559171977244) (lf 8707709969688055742500) (lf 2885787659)) (node (lf 33538661720085) (lf 113254932512796) (lf 33538661720085) (lf 33538661720085)) (node (lf 1744981) (lf 9150593969139103825978) (lf 1744981) (lf 1744981)) (node (lf 17114800375) (lf 6272532573176966791180) (lf 17114800375) (lf 17114800375))) (node (node (lf 46732801187861) (lf 1144026468625399884) (lf 855787287454646328) (lf 46732801187861)) (node (lf 138001394393267) (lf 1116979577059917854) (lf 138001394393267) (lf 138001394393267)) (node (lf 679963) (lf 1044951121422778380) (lf 679963) (lf 679963)) (node (lf 3375377) (lf 1044912086343680012) (lf 3375377) (lf 3375377))) (node (node (lf 86441664369572064459407374) (lf 112155286683664) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681115941660810297348) (lf 1144024264971190312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 122606955462698) (lf 1990819) (lf 1990819)) (node (lf 3195197) (lf 747685509006147604) (lf 3195197) (lf 3195197)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 129753110380600) (lf 4630585349)) (node (lf 11068532865973856059404) (lf 10200924184) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8707854109071898132620) (lf 1117009263874179118) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911055) (lf 738665109437841416) (lf 16040911055) (lf 16040911055))) (node (node (lf 42334217805837) (lf 954870333990141982) (lf 846767993437749286) (lf 42334217805837)) (node (lf 846776247694688404) (lf 12080021532) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 729111) (lf 123158993305676) (lf 729111) (lf 729111)) (node (lf 8120901689) (lf 7674512144379207122956) (lf 8120901689) (lf 8120901689))) (node (node (lf 3691241495) (lf 711652306021711888) (lf 1099008059235991608) (lf 3691241495)) (node (lf 1548349) (lf 7822257243650597011486) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 1071979316391034894) (lf 2056395) (lf 2056395)) (node (lf 3440925) (lf 7674728317161321299980) (lf 3440925) (lf 3440925))) (node (node (lf 417827) (lf 1116994970222805008) (lf 417827) (lf 417827)) (node (lf 6912860231) (lf 98959536537644) (lf 6912860231) (lf 6912860231)) (node (lf 15638241445) (lf 1044951123972915250) (lf 15638241445) (lf 15638241445)) (node (lf 3539273) (lf 6567806583544469602324) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1105927) (lf 1335312) (lf 1099005863165591656) (lf 1105927)) (node (lf 1466419) (lf 109961363914776) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125265038) (lf 112162266251316) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846332147) (lf 7674611221371986198536) (lf 16846332147) (lf 16846332147))) (node (node (lf 81605370723237347941498886) (lf 102265520603182) (lf 8781587019075087368230) (lf 81605370723237347941498886)) (node (lf 855784546461073558) (lf 14227767324) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1826967) (lf 1004379691844468744) (lf 1826967) (lf 1826967)) (node (lf 1144052310303654074) (lf 6272631652368769122316) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 84628054252196339615170568) (lf 123151744991248) (lf 9003056047545201262654) (lf 84628054252196339615170568)) (node (lf 69823216705583) (lf 98959536521256) (lf 69823216705583) (lf 69823216705583)) (node (lf 778319) (lf 116011094507580) (lf 778319) (lf 778319)) (node (lf 3162407) (lf 1071944681774759950) (lf 3162407) (lf 3162407))) (node (node (lf 125355399856260) (lf 1117015860944044048) (lf 125355399856260) (lf 125355399856260)) (node (lf 99135754527527676485877768) (lf 918836583665713196) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911047) (lf 1071979319478042684) (lf 16040911047) (lf 16040911047)) (node (lf 3490133) (lf 1071938082557067284) (lf 3490133) (lf 3490133)))) (node (node (node (lf 40134926016521) (lf 927848735823216664) (lf 8707628904894762926116) (lf 40134926016521)) (node (lf 33538930286643) (lf 900806791724777500) (lf 33538930286643) (lf 33538930286643)) (node (lf 14027448525) (lf 112162400469046) (lf 14027448525) (lf 14027448525)) (node (lf 134706483601589) (lf 8560136001704948105224) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1225023080250851336) (lf 918841538850160698) (lf 8781496949281563050026) (lf 1225023080250851336)) (node (lf 11511308765289750364184) (lf 86864505962526) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 15101272277) (lf 1004380791624548364) (lf 15101272277) (lf 15101272277)) (node (lf 211114689232992) (lf 8781397853597086302220) (lf 211114689232992) (lf 211114689232992))) (node (node (lf 12550660251) (lf 116553870016528) (lf 12550660251) (lf 12550660251)) (node (lf 140200551833759) (lf 1144013269854748712) (lf 140200551833759) (lf 140200551833759)) (node (lf 843877) (lf 1071979317867429924) (lf 843877) (lf 843877)) (node (lf 3326259) (lf 8781451897892126474254) (lf 3326259) (lf 3326259))) (node (node (lf 57727112241189) (lf 1116976278524887064) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302231115) (lf 15033172012) (lf 5302231115) (lf 5302231115)) (node (lf 16712016101) (lf 6272523563778688778248) (lf 16712016101) (lf 16712016101)) (node (lf 3539297) (lf 1044925284241702948) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 1071950180540858410) (lf 1204359)) (node (lf 1053944578863022218) (lf 819738698689380376) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130305886871693) (lf 13422362670) (lf 130305886871693) (lf 130305886871693)) (node (lf 1639370194860933164) (lf 747685508200841224) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 11476770955) (lf 1597468) (lf 8707718976887310499876) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 100059182383132) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 139650460008506) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880247) (lf 7231763265011608305676) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108257235077) (lf 1008922877850550356) (lf 1062952873400696888) (lf 117108257235077)) (node (lf 105015911276699) (lf 6862999530218191224862) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608356753915930) (lf 1098994316951322636) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3522833) (lf 7010609501709550452748) (lf 3522833) (lf 3522833))) (node (node (lf 8191210140627843104918) (lf 376848) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 112713432342661) (lf 13690830888) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 1004407181917274154) (lf 7852597349) (lf 7852597349)) (node (lf 3547567) (lf 846764700808478740) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 13086457872) (lf 1044938478381236284) (lf 4630683653)) (node (lf 61026049810471) (lf 7379517368183718068248) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028331806735) (lf 1144037459110920238) (lf 61028331806735) (lf 61028331806735)) (node (lf 1144045712696983758) (lf 8560027915313891016712) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 112159649513604) (lf 107214597963816) (lf 1062940778772758566) (lf 112159649513604)) (node (lf 1098981675319459988) (lf 918834384642424860) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 974871) (lf 116562057658446) (lf 974871) (lf 974871)) (node (lf 136905708437736) (lf 765699906978791436) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12282175639) (lf 900803493189845008) (lf 8560172059089269456956) (lf 12282175639)) (node (lf 33538661785629) (lf 9150485867354883948574) (lf 33538661785629) (lf 33538661785629)) (node (lf 1810525) (lf 116008409301012) (lf 1810525) (lf 1810525)) (node (lf 3359007) (lf 8707800028486463782924) (lf 3359007) (lf 3359007))) (node (node (lf 1466531) (lf 954873077803057168) (lf 1466531) (lf 1466531)) (node (lf 13490512007) (lf 113254932529196) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 116011630624824) (lf 16443547845) (lf 16443547845)) (node (lf 3539277) (lf 801722101290909716) (lf 3539277) (lf 3539277)))) (node (node (node (lf 9597689991) (lf 734173610880778264) (lf 747687701855387684) (lf 9597689991)) (node (lf 92487031319406406334308386) (lf 7822347312344609701912) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53331750412365) (lf 116560312827956) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846315699) (lf 6936777487219280986120) (lf 16846315699) (lf 16846315699))) (node (node (lf 927828394254614662) (lf 1597486) (lf 9002812842170206535722) (lf 927828394254614662)) (node (lf 1107989974220062870) (lf 16643981340) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798002143725928598) (lf 950352988990685192) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523735103) (lf 7674584201973245181964) (lf 8523735103) (lf 8523735103))) (node (node (lf 88520954912905) (lf 86864505847824) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823216672799) (lf 100059182383144) (lf 69823216672799) (lf 69823216672799)) (node (lf 1827023) (lf 129757338665068) (lf 1827023) (lf 1827023)) (node (lf 3162411) (lf 738668407972724750) (lf 3162411) (lf 3162411))) (node (node (lf 30239724216359) (lf 1144050653250650128) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502109321) (lf 918844280247222316) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 1071979319612260414) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473751) (lf 8781496937186935144468) (lf 3473751) (lf 3473751)))) (node (node (node (lf 79791760605864921497911300) (lf 10939990040) (lf 6936777502612443775012) (lf 79791760605864921497911300)) (node (lf 33538661834789) (lf 10603446300) (lf 33538661834789) (lf 33538661834789)) (node (lf 123709085556937) (lf 116560447045686) (lf 123709085556937) (lf 123709085556937)) (node (lf 134705544077493) (lf 7674701293364533772296) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 82814444134824463330082835) (lf 12483584058) (lf 8707800044979138199594) (lf 82814444134824463330082835)) (node (lf 1531963) (lf 900806791724892190) (lf 1531963) (lf 1531963)) (node (lf 15101272265) (lf 1004392886252634124) (lf 15101272265) (lf 15101272265)) (node (lf 3219847) (lf 7231889365801174908940) (lf 3219847) (lf 3219847))) (node (node (lf 33537050976269) (lf 139646432772112) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564833) (lf 1116992771199516712) (lf 1564833) (lf 1564833)) (node (lf 1892581) (lf 950362886608748582) (lf 1892581) (lf 1892581)) (node (lf 3408183) (lf 1044913185855307790) (lf 3408183) (lf 3408183))) (node (node (lf 31338833158153) (lf 6641539518842936737816) (lf 31338833158153) (lf 31338833158153)) (node (lf 13758980235) (lf 819754091852234798) (lf 13758980235) (lf 13758980235)) (node (lf 1117020816129425608) (lf 7010393326728413020168) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3178857) (lf 765703206855852070) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 855781796473192498) (lf 1335435)) (node (lf 33538124898317) (lf 927825091356885016) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306155323533) (lf 1117004865827602478) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307833233612) (lf 846764700003172360) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 13624270987) (lf 107212987285534) (lf 9003056033251550101540) (lf 13624270987)) (node (lf 134702859460787) (lf 113254932529180) (lf 134702859460787) (lf 134702859460787)) (node (lf 9003002018649834406084) (lf 113263120072776) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9372063017957968363702) (lf 8781289767206029213708) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 954846693886673028) (lf 14228676692) (lf 936853181466918968) (lf 954846693886673028)) (node (lf 102816351084699) (lf 9150395795362336374814) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056413) (lf 1004396184921784334) (lf 2056413) (lf 2056413)) (node (lf 3375385) (lf 8707709956493916209164) (lf 3375385) (lf 3375385))) (node (node (lf 10805829785) (lf 12080021520) (lf 10805829785) (lf 10805829785)) (node (lf 125907840311429) (lf 1117009263874179112) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315693637) (lf 1044957720505810986) (lf 7315693637) (lf 7315693637)) (node (lf 3260741) (lf 1062937482922655764) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074084997) (lf 13086605328) (lf 882809991307231294) (lf 11074084997)) (node (lf 34637770711055) (lf 7379535382582227583000) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929432590) (lf 7527091336166825705524) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958121) (lf 6936723444023752441864) (lf 1958121) (lf 1958121))) (node (node (lf 13691363460) (lf 1335336) (lf 7231970444888118886438) (lf 13691363460)) (node (lf 34638441930791) (lf 12482723868) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777863) (lf 123159530176596) (lf 1777863) (lf 1777863)) (node (lf 136905574121688) (lf 855771899526365196) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 12282224791) (lf 1116976278524854288) (lf 8707800054874742849596) (lf 12282224791)) (node (lf 1423171020843745308) (lf 9371864810638310735902) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 6241820749) (lf 1062965520469164052) (lf 6241820749) (lf 6241820749)) (node (lf 3490079) (lf 720657313769357326) (lf 3490079) (lf 3490079))) (node (node (lf 88253503491431971867082756) (lf 1144024264971190288) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 12080021548) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 130856849883192) (lf 1892455) (lf 1892455)) (node (lf 3457359) (lf 8707664924895688933396) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208351879) (lf 107212584615960) (lf 8560036937906308562980) (lf 11208351879)) (node (lf 133603213631667) (lf 9150593950447406153752) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750412305) (lf 136351522422836) (lf 53331750412305) (lf 53331750412305)) (node (lf 66528306045013) (lf 936823494652919816) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 927828394254614662) (lf 837769597188259894) (lf 1044928579018096682) (lf 927828394254614662)) (node (lf 31339772715033) (lf 819741997224230942) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120901717) (lf 122604673761288) (lf 8120901717) (lf 8120901717)) (node (lf 140204310388927) (lf 9002749775282748817420) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 972865490711134344) (lf 1008893184392282128) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12819325087) (lf 116553870065704) (lf 12819325087) (lf 12819325087)) (node (lf 12986944728738600517712) (lf 122606552809508) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457325) (lf 6936723447322287325198) (lf 3457325) (lf 3457325))) (node (node (lf 127005875298439) (lf 83565836730392) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107668906121) (lf 1008918473160097836) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282196222757368004648) (lf 1099005866588143720) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3440987) (lf 747687708834709540) (lf 3440987) (lf 3440987)))) (node (node (node (lf 110511187370119) (lf 13086588956) (lf 1044925280483213348) (lf 110511187370119)) (node (lf 64324987412517) (lf 113254932480028) (lf 64324987412517) (lf 64324987412517)) (node (lf 1008921229322191048) (lf 136351656640566) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1103514964915290292) (lf 8560226073697495678984) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1220629) (lf 1008916280780783688) (lf 9003074050948594499626) (lf 1220629)) (node (lf 34638576115755) (lf 1116979577059901470) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564270233) (lf 950357387305697292) (lf 14564270233) (lf 14564270233)) (node (lf 3318163) (lf 8781415867995595816972) (lf 3318163) (lf 3318163))) (node (node (lf 10478164998020038606860) (lf 109955994976272) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 581699) (lf 12482723880) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 950373881725190182) (lf 1876131) (lf 1876131)) (node (lf 3227961) (lf 7231970431693979353102) (lf 3227961) (lf 3227961))) (node (node (lf 1400875) (lf 9150296712871999160344) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 837769590141796398) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 6051171642093026263048) (lf 7449960491) (lf 7449960491)) (node (lf 3309929) (lf 855775199403425830) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260781) (lf 93469226237994) (lf 77978150488493595035746308)) (node (lf 90068884532266470469812234) (lf 837753097467265048) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59928820162573) (lf 927843783054671918) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 7674485120582419595272) (lf 16040943819) (lf 16040943819))) (node (node (lf 109961364447366) (lf 107214866432028) (lf 7231970443788607258660) (lf 109961364447366)) (node (lf 31339638464533) (lf 102258474057756) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728707) (lf 9371864826031473524794) (lf 1728707) (lf 1728707)) (node (lf 7986896951) (lf 720654015100207116) (lf 7986896951) (lf 7986896951))) (node (node (lf 46731190542357) (lf 954875284275494988) (lf 1098976173398360114) (lf 46731190542357)) (node (lf 105016045559979) (lf 837756396002197534) (lf 105016045559979) (lf 105016045559979)) (node (lf 761883) (lf 1004407179904008204) (lf 761883) (lf 761883)) (node (lf 3178765) (lf 855760899175546892) (lf 3178765) (lf 3178765))) (node (node (lf 10551960982613777399830) (lf 100059182383120) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 46734412161093) (lf 1008916274136809512) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 1071979318001647654) (lf 1925315) (lf 1925315)) (node (lf 3473723) (lf 9002866869972572291086) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1089541) (lf 3383707) (lf 104464342564920) (lf 1089541)) (node (lf 59926403915789) (lf 837753097467314200) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132676) (lf 1117005965339246638) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718443) (lf 1098966279136378888) (lf 17114718443) (lf 17114718443))) (node (node (lf 24740957921293) (lf 900827138461597726) (lf 8560054953404329705510) (lf 24740957921293)) (node (lf 134702859460773) (lf 819754091852234780) (lf 134702859460773) (lf 134702859460773)) (node (lf 729171) (lf 139651399532616) (lf 729171) (lf 729171)) (node (lf 8121131065) (lf 666609714423037964) (lf 8121131065) (lf 8121131065))) (node (node (lf 1237015) (lf 17046986878) (lf 1062977062656868408) (lf 1237015)) (node (lf 9224227824150619963546) (lf 9150404802561591132190) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1728715) (lf 1044957718626762766) (lf 1728715) (lf 1728715)) (node (lf 3522841) (lf 8707718963693170966540) (lf 3522841) (lf 3522841))) (node (node (lf 303139) (lf 12214255632) (lf 303139) (lf 303139)) (node (lf 8412670172895966150788) (lf 16643981352) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 1098994318964588586) (lf 15906709733) (lf 15906709733)) (node (lf 3408201) (lf 7674584206371291693076) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11074183301) (lf 112163272884240) (lf 1098986071956291652) (lf 11074183301)) (node (lf 11142328850567594852390) (lf 7822320290746845429784) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8781650092566125297862) (lf 102266661453876) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130857723298000) (lf 765686707202113544) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 43432789811215) (lf 1335340) (lf 7674701309857208188966) (lf 43432789811215)) (node (lf 93696104730989123407757334) (lf 1117004865827602460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728663) (lf 139653010145376) (lf 1728663) (lf 1728663)) (node (lf 17114816699) (lf 1071944681640542220) (lf 17114816699) (lf 17114816699))) (node (node (lf 10330428896601853558792) (lf 109955994845200) (lf 8781713131959281877052) (lf 10330428896601853558792)) (node (lf 34638576148511) (lf 136350046027806) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832804045) (lf 122606956314666) (lf 14832804045) (lf 14832804045)) (node (lf 3260709) (lf 765699907113009166) (lf 3260709) (lf 3260709))) (node (node (lf 125906229436549) (lf 13825064976) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874249) (lf 1116992771199516716) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 1044957721713770556) (lf 16577798375) (lf 16577798375)) (node (lf 3391829) (lf 936830091722686484) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122313) (lf 900827138058944536) (lf 7010528450110397169700) (lf 1122313)) (node (lf 8929061900174174208146) (lf 86864505847836) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12396576851988690042896) (lf 7600959378354602573878) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13724918087123332661300) (lf 7010609499510527197192) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 1224988445433233416) (lf 13087719478) (lf 7674692304856976687146) (lf 1224988445433233416)) (node (lf 66524279119897) (lf 1116979577059868702) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120901705) (lf 1044957718224109576) (lf 8120901705) (lf 8120901705)) (node (lf 9408965512754617893054) (lf 7674593209172499939340) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3959676955) (lf 100059182333968) (lf 3959676955) (lf 3959676955)) (node (lf 105015911309471) (lf 1008905279020367912) (lf 105015911309471) (lf 105015911309471)) (node (lf 1013431976714764448) (lf 1044957720103157796) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227955) (lf 7674611224670521081870) (lf 3227955) (lf 3227955))) (node (node (lf 1035927981061849222) (lf 900803493189877784) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560262142083443769480) (lf 13825065004) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16712016103) (lf 720652915320127496) (lf 16712016103) (lf 16712016103)) (node (lf 3440993) (lf 855774099891798052) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3178869) (lf 936842191719497770) (lf 1335429)) (node (lf 128655344099490) (lf 1116976278524985368) (lf 128655344099490) (lf 128655344099490)) (node (lf 114912724082829) (lf 12482723886) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023324234301610) (lf 7010429355525432049672) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885804043) (lf 116561319460892) (lf 8781496945983028166692) (lf 2885804043)) (node (lf 64325524299813) (lf 116553870049308) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327135043605) (lf 123157785346106) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130791) (lf 639588116658765836) (lf 16712130791) (lf 16712130791))) (node (node (lf 83418980840614172431630340) (lf 954876383787122766) (lf 882808885621522488) (lf 83418980840614172431630340)) (node (lf 103916399583387) (lf 10603577374) (lf 103916399583387) (lf 103916399583387)) (node (lf 1007691) (lf 1062965519932293132) (lf 1007691) (lf 1007691)) (node (lf 3408145) (lf 1062926485121597452) (lf 3408145) (lf 3408145))) (node (node (lf 88521357615247) (lf 113254932529168) (lf 88521357615247) (lf 88521357615247)) (node (lf 97926681115943859833552900) (lf 954875276826345512) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 950362886877184042) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244349) (lf 765699907515662356) (lf 3244349) (lf 3244349)))) (node (node (node (lf 2483134469) (lf 3178881) (lf 134151156957240) (lf 2483134469)) (node (lf 11068532865973856010252) (lf 7822230218754297856024) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8707854107422429315212) (lf 14227767342) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718415) (lf 6936714436824497684488) (lf 17114718415) (lf 17114718415))) (node (node (lf 81000833945388945089052676) (lf 10940039198) (lf 855775192826708006) (lf 81000833945388945089052676)) (node (lf 1098981675319574692) (lf 1144013269854748700) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 680007) (lf 136353133035596) (lf 680007) (lf 680007)) (node (lf 136905775554793) (lf 9002677717688710758412) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10268893331) (lf 83565836697616) (lf 8707718990081450033212) (lf 10268893331)) (node (lf 33539064504365) (lf 9150422816960100646942) (lf 33539064504365) (lf 33539064504365)) (node (lf 1663131) (lf 1099000914155307022) (lf 1663131) (lf 1663131)) (node (lf 3473693) (lf 8560172032700990390284) (lf 3473693) (lf 3473693))) (node (node (lf 1351843) (lf 12482723856) (lf 1351843) (lf 1351843)) (node (lf 98531217785703672605851654) (lf 100059182383148) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 1062965522482430002) (lf 16443613413) (lf 16443613413)) (node (lf 3375437) (lf 765693304271880212) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1006706695) (lf 1597456) (lf 1071986464424575084) (lf 1006706695)) (node (lf 32439284441139) (lf 9371846792941266337816) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092016033906830) (lf 7822347327737772490804) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 8560054936911655288840) (lf 16443662515) (lf 16443662515))) (node (node (lf 113810124955787) (lf 112163272884270) (lf 8707908129171172032550) (lf 113810124955787)) (node (lf 1107989974220161190) (lf 1144030862041055260) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2023623) (lf 1004380791356112904) (lf 2023623) (lf 2023623)) (node (lf 2089087) (lf 738667308461096972) (lf 2089087) (lf 2089087))) (node (node (lf 10330573028832560988168) (lf 136347495137296) (lf 9003074061943710777406) (lf 10330573028832560988168)) (node (lf 69823216705567) (lf 102258474057768) (lf 69823216705567) (lf 69823216705567)) (node (lf 1040479) (lf 122608164274236) (lf 1040479) (lf 1040479)) (node (lf 3211559) (lf 1098966279539032078) (lf 3211559) (lf 3211559))) (node (node (lf 1026919682161262724) (lf 15033171984) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99135754527527676485861384) (lf 927843783054671916) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 1098994320172548156) (lf 16040911015) (lf 16040911015)) (node (lf 3539285) (lf 1098959680723943444) (lf 3539285) (lf 3539285)))) (node (node (node (lf 40134926082057) (lf 954870333587488792) (lf 8781415881189735350308) (lf 40134926082057)) (node (lf 31339638579237) (lf 918821190502694940) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085573321) (lf 9371864823832450269238) (lf 123709085573321) (lf 123709085573321)) (node (lf 136905641205973) (lf 8707709954294892953608) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1225023080250834952) (lf 954870335869190202) (lf 9002857878166480322602) (lf 1225023080250834952)) (node (lf 94300641405253634983526424) (lf 810734797835304990) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14564368585) (lf 950340894631034892) (lf 14564368585) (lf 14564368585)) (node (lf 25770786912) (lf 765688906225369100) (lf 25770786912) (lf 25770786912))) (node (node (lf 12550627475) (lf 123151745089552) (lf 12550627475) (lf 12550627475)) (node (lf 1144019321196298398) (lf 837769590141796392) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 942183) (lf 950352991003951142) (lf 942183) (lf 942183)) (node (lf 3391797) (lf 846754799298215950) (lf 3391797) (lf 3391797))) (node (node (lf 31338833174537) (lf 10200776728) (lf 31338833174537) (lf 31338833174537)) (node (lf 7181295691) (lf 16643981356) (lf 7181295691) (lf 7181295691)) (node (lf 15638241481) (lf 6567671468958578475016) (lf 15638241481) (lf 15638241481)) (node (lf 3162467) (lf 1062939682751217700) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335431) (lf 3309941) (lf 1098971778305130538) (lf 1335431)) (node (lf 33538124898341) (lf 837753097467297816) (lf 33538124898341) (lf 33538124898341)) (node (lf 130306155323589) (lf 1144024264971190318) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429720636300764741676) (lf 765699906710355976) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13624254603) (lf 139651063988252) (lf 8781505953182282924068) (lf 13624254603)) (node (lf 93091568025198314593222676) (lf 102258474074140) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771093) (lf 112163608428616) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783975) (lf 7674485122781442850828) (lf 17114783975) (lf 17114783975))) (node (node (lf 117110136316053) (lf 14227767331) (lf 1071960072789655608) (lf 117110136316053)) (node (lf 138001528610995) (lf 7379508364282998194206) (lf 138001528610995) (lf 138001528610995)) (node (lf 1827037) (lf 122606285078542) (lf 1827037) (lf 1827037)) (node (lf 3358995) (lf 7231970430594467725324) (lf 3358995) (lf 3358995))) (node (node (lf 8191210140627843104910) (lf 139646432821264) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125908377215173) (lf 954876376337989672) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 950367284923760682) (lf 7047258181) (lf 7047258181)) (node (lf 3178821) (lf 855771900063236116) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 107212987154448) (lf 1062952876890751036) (lf 4630814725)) (node (lf 34637770743823) (lf 7527091320773662916632) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929465414) (lf 16643981358) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960209) (lf 8707601867903835865096) (lf 16040960209) (lf 16040960209))) (node (node (lf 112159649513604) (lf 109964249595944) (lf 1071947978161717286) (lf 112159649513604)) (node (lf 1499191) (lf 12214255644) (lf 1499191) (lf 1499191)) (node (lf 103367511432038938879508502) (lf 123159127523406) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 136905708437720) (lf 801728703997820940) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10671546515) (lf 918817891967762448) (lf 8707746011679214305340) (lf 10671546515)) (node (lf 11658617006051033448476) (lf 109961766567966) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 6510321749) (lf 950362885400789012) (lf 6510321749) (lf 6510321749)) (node (lf 3408159) (lf 8707908114877520871436) (lf 3408159) (lf 3408159))) (node (node (lf 1351717) (lf 1008916274136809488) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 376876) (lf 15503843527) (lf 15503843527)) (node (lf 16443547813) (lf 127557509644344) (lf 16443547813) (lf 16443547813)) (node (lf 3359055) (lf 6936777493816350752788) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10134560903) (lf 878288798956634136) (lf 6936723459416915230756) (lf 10134560903)) (node (lf 92487031301390908245950482) (lf 113259898847256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523155985) (lf 9371900851529957670964) (lf 44535523155985) (lf 44535523155985)) (node (lf 9224480056519836713138) (lf 7674647250169005228040) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 113259295359110) (lf 12080021539) (lf 846770192461004842) (lf 113259295359110)) (node (lf 31339772813353) (lf 17046683676) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777753) (lf 1004396184519131144) (lf 1777753) (lf 1777753)) (node (lf 115457101795695841518534718) (lf 8560027917512914272268) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 720660063086346376) (lf 819741997224149008) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823216607263) (lf 102258474074152) (lf 69823216607263) (lf 69823216607263)) (node (lf 2089183) (lf 1004393987374891044) (lf 2089183) (lf 2089183)) (node (lf 3244331) (lf 6936714440123032567822) (lf 3244331) (lf 3244331))) (node (node (lf 88859811084653856798556166) (lf 17046683664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595131529) (lf 1008916274136809516) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 1062965523690389572) (lf 1908841) (lf 1908841)) (node (lf 3539287) (lf 9002857866071852417044) (lf 3539287) (lf 3539287)))) (node (node (node (lf 79791760605869319544422404) (lf 13087473688) (lf 9002812838871671652388) (lf 79791760605869319544422404)) (node (lf 33538661834773) (lf 1144001175226662940) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027432137) (lf 9371900852629469298742) (lf 14027432137) (lf 14027432137)) (node (lf 1117027414004498644) (lf 8560145008904202862600) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10134659219) (lf 13087752250) (lf 8707908131370195288106) (lf 10134659219)) (node (lf 34638710399027) (lf 918821190502809630) (lf 34638710399027) (lf 34638710399027)) (node (lf 16711950553) (lf 950350790235832332) (lf 16711950553) (lf 16711950553)) (node (lf 3227907) (lf 7674611223571009454092) (lf 3227907) (lf 3227907))) (node (node (lf 10478020865789331144716) (lf 3087368208) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548449) (lf 12214255656) (lf 1548449) (lf 1548449)) (node (lf 1925349) (lf 1004406082137194534) (lf 1925349) (lf 1925349)) (node (lf 3424567) (lf 1062927584633225230) (lf 3424567) (lf 3424567))) (node (node (lf 57728185999397) (lf 6862900447727854010392) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772278987) (lf 918833285130780718) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 7674476113383164837896) (lf 1925227) (lf 1925227)) (node (lf 3211625) (lf 801732003874881574) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597579) (lf 3187075) (lf 882803394237464626) (lf 1597579)) (node (lf 59927477723179) (lf 954846689523761176) (lf 59927477723179) (lf 59927477723179)) (node (lf 130306960629957) (lf 13690830894) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 882793497022201864) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 819744752982736926) (lf 8781713118765142343716) (lf 11476885643)) (node (lf 99517816152213) (lf 123151745138716) (lf 99517816152213) (lf 99517816152213)) (node (lf 8117540287063797563540) (lf 9371873840927309676616) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2039929) (lf 720657313635139596) (lf 2039929) (lf 2039929))) (node (node (lf 954862087250813074) (lf 15033720928) (lf 1062953972912341048) (lf 954862087250813074)) (node (lf 138001260109995) (lf 98966650126366) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810587) (lf 122605076414478) (lf 1810587) (lf 1810587)) (node (lf 3408153) (lf 8781496932788888633356) (lf 3408153) (lf 3408153))) (node (node (lf 123705863954585) (lf 837769590141796368) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670172896167502018) (lf 14227767336) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 1062965521945559082) (lf 7315693605) (lf 7315693605)) (node (lf 3293509) (lf 1098966279941685268) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221568645) (lf 100066497314832) (lf 936856485370658884) (lf 13221568645)) (node (lf 61027123585063) (lf 102264782405656) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644899552838074382) (lf 8264961099116549947444) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958097) (lf 7010510420318724866056) (lf 1958097) (lf 1958097))) (node (node (lf 1171471) (lf 1597480) (lf 7674692302657953431590) (lf 1171471)) (node (lf 34638307680295) (lf 1144016568389681180) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023641) (lf 136353669906516) (lf 2023641) (lf 2023641)) (node (lf 2056315) (lf 882793497290637324) (lf 2056315) (lf 2056315))) (node (node (lf 12282159239) (lf 10200743952) (lf 8781587031169715273788) (lf 12282159239)) (node (lf 12685107381) (lf 9150512888952648220702) (lf 12685107381) (lf 12685107381)) (node (lf 6241820701) (lf 1098994317488193556) (lf 6241820701) (lf 6241820701)) (node (lf 3522847) (lf 666610813934665742) (lf 3522847) (lf 3522847))) (node (node (lf 88255274414894044227608610) (lf 1117004865827602448) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 44535120453701) (lf 837769590141796396) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 134154579509304) (lf 7449944167) (lf 7449944167)) (node (lf 3539279) (lf 9002812830075578630164) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13355835527) (lf 107212584632344) (lf 8707610890496253411364) (lf 13355835527)) (node (lf 133602945163411) (lf 123155503644696) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750395977) (lf 139650057355316) (lf 53331750395977) (lf 53331750395977)) (node (lf 66528305913909) (lf 1044909887320424456) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9346855575561) (lf 900827140072210486) (lf 1062942977796014122) (lf 9346855575561)) (node (lf 66524279136297) (lf 837756396002148382) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973385241) (lf 950362884595482632) (lf 5973385241) (lf 5973385241)) (node (lf 1148555360443678942) (lf 6272640659568023879692) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 972865490711117960) (lf 1116979577059786768) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 17114325179) (lf 123151745138728) (lf 17114325179) (lf 17114325179)) (node (lf 123709890896033) (lf 950362886474530852) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359023) (lf 7010510423617259749390) (lf 3359023) (lf 3359023))) (node (node (lf 100066766635142) (lf 83565970948120) (lf 100066766635142) (lf 100066766635142)) (node (lf 8560262142083443769540) (lf 13690830892) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282128667113555558440) (lf 1071986467847127148) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3539291) (lf 765702107344224292) (lf 3539291) (lf 3539291)))) (node (node (node (lf 83572078723204) (lf 13086605340) (lf 1062939679261130788) (lf 83572078723204)) (node (lf 64324987412501) (lf 136347495235612) (lf 64324987412501) (lf 64324987412501)) (node (lf 696403) (lf 139650191573046) (lf 696403) (lf 696403)) (node (lf 1117027413064843444) (lf 8707800026287440527368) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 15944596496403) (lf 1117002669690388552) (lf 846774590507515954) (lf 15944596496403)) (node (lf 94905178124558541550665754) (lf 10603560990) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711884953) (lf 116007872430092) (lf 16711884953) (lf 16711884953)) (node (lf 3350935) (lf 801717703244398604) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663780156267462668) (lf 112155286667280) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1614019) (lf 1144016568389681192) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 1004417077253636134) (lf 1925351) (lf 1925351)) (node (lf 3277113) (lf 7674692289463813898254) (lf 3277113) (lf 3277113))) (node (node (lf 32438747504683) (lf 86871619387416) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388921925) (lf 12214255662) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960235) (lf 6272532570977943535624) (lf 16040960235) (lf 16040960235)) (node (lf 3342697) (lf 882796797167697958) (lf 3342697) (lf 3342697)))))))
set_option maxRecDepth 524288 in
private def p32735 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a0c72e81af0676010c0e685ad1cfa1aa45dd51b99cae192c40091b18cc61d8c8d7c81f101d2eee708848f0b4200d41bd8667102a1bec3ce838f07fa02d219dcdf716a238445d98e7b066e3a0c24785a11cba2a0c14c8e6b236205d419d878f0df2204c33386a90c8239f2541c2b10f170ddc710433796a2384472e81af0b6e07340e5800b00860a841538df71cae39ac0ba80f305ee0ae412987630de61e2c19b8229043a39fc726833d8c06084202fc1af067a3a0c2db805f1cd60a9c0e5480181e6094a058c2311002393202fce4100be02c47268b511c222eec6fb817515060cf474185b7233f06bc2ca47698df61da2541c1af1cea200410886031cfe08a45414801847e08f44004bbb867a3a0c401c5b7040706bc10147078422182474040b180be39d4720833d1d0616dc0d48b511c2206bc11882f9016237dc101c043039902c60ba808d043a0cdc10187550f15017e19e8e831c8206a45a88e111cba200c73f91af1cd6017c726821f2372009c021804b1bee39ec2158175011a16742048bbb233e02c472b870701e60aec17d86f30ec6094a8dcc33d1d0616dc8d9c1af0399017e19e8e83100646bc73585b71c8206bc0e68e7f035e002c021804b042237dc73d842b0c121024114805f1d0146be73f85b7035e0a9c0e8800b0086012c6fb8e7b085610245dd82211c9a0c1c106480390060dc47354803a35e0cf474185b71c8239740d786411cfa07c435591b3100639328d9c33d1d0616dc72081a916a2384472e81af043a37dc02181d10542395c07982bb05f6094c175877b8ec6207c3bd51af867a3a0c2db8e411cba190431c8e7d1d0207c48cb8e4d046a2d2a8cbc1af1007180c10885958016073219ece4116a239740d791af1cae46cc15b82bd1cea1654735833d1cfa16b45d981cd008619048d84595835e0a648cb433d9cba1aa42ca81f10b820cf42ee478d86fe012c2dc83a28deb12342478e7b0ae30dfc02585b907490cf672e86a90b2a46bc72b8b511c2206bc3fb86f50f1a200c40886670cc2123424785710c9239ec1bf804b0b720e9c0e883fd05320cf43098e7e867b39ac15b84231bee05d419d833d05ea08741348e4d003646de3018212a36746cc72051b589e2128a8d9ce5d176639ec2d091b31cfa1aa472e81f10b8217743fd86fb0efe0baa38dc10f0dfb1bf438d51b396a238445d991af1cae06bc2d681cd0396010c14c8df71cd605d48d951b19bee38440ba91b11cf51d5640f8754a36739ac6fb8e7b0c8246c673f842b081208a454551af83522d447088e5d01e6192c15d82570ec61bcc4078bb31cf6168424791ad8d4e198a5a8c1af008e2d4473f85b303991d96410876496a3011c72e81af16a237dc8d4826b054a0a7c1558e6b1cae3a0c0d6864b0b3607342ba85770b5a39f43548661101e1bcc3a6876307d239048d6825505ea0bec7268095042546b615b81e087d306b40f882bb07d146868ca874d0de61fd42ee4b51808e06bc0e491a11c9a011c1528e6b04522ecc5a843e987d2001412b4b51814618440d78e7b085610240e68e5d035e15d42bb85ad1cfa2d440f88e412357078c0098210a343023411091a923420a9473551a9808e46960d781c88863130416a442b8862146c21551a184d617ec0d5829f1cae0bec10387550de61e2c19c519f80620dec14f82a11c223a0c0ba848f01620e3c384c7090f37206c3cd4bc38c9e099a0e3c0471c22010c6fb802700160dec0d785770b2216cc2db81c71cfe3a0c204848f071e1e5c3cd86f30df21d5438482111c9a06ac2fd808d0442081c05882f502ea0d047354bb3835e012c2dc81cc91830dd4710405f9766230411a82411c9a381c02f809b0419017e3048e810c1a33941058bb3233e4694720823f1cea0c4c72b91a917860da48d08be100be18842238bdaa3530aec72e51a7900a206c3a251a58c1218345d9919f0afe23048d1c05d03c546861b380d2a33f3a046728e070896090c5ed8e750c42032c5f0836b15ed46762cf80330389466e30680a1042546661848e6a9003381c740809b0c12084230bc6170eaa207c4005197860a0984131800d0af207428cac1ab00a608cc0eb51938e1a39e6413873481b712dc39c881d0fa5036606c801301b5394e02885c103ad392e05085329c13193c2d486769c0b38147258e09046e394a725c243047237fa702ce4b1c0a08ec73c51918aa6158436f852d088d1eae40687aaa31f154c27b8566a31b154c23583f1089145c62aa9170a31702540595189862609a42c282148d3b182c108465189aa14cc328858f0d8a1a728c3c329230b1b2c364858ea307457c0cd918182d600921f4c5c103b10f8e1f484bd07c527e606289f88c0f181c302853293f327cc06489f8a2ff13f40ae45e590461f1a2f1c5e50ada178a8bec53f092605e48bdc7c9103a1cb28bcc53b02f215748bbc72b10461f928bac3ed081545ce2aa83b107e211a42245171876211328b7c6c70dc511d62a984750a8a158a8b6c3f1084d385670d8e15057638628b5c6c70caa099a8b4c6090429459e0a791658e6a209c38e516389fe0572416c73d0fd620b2191c16506620bfa0afc60d0a65055e0af84c102ad0c861918531064145862df85fd0c49457e09b8169033545760b68194a2b7093c1625159825a061a8abc093012e14ca8aac0fb04c9) (ReplayFast.packedGroup 6 0x48163178446a3bf155c1b281950a621b828eec54b02ce15743f1882702520d2c8ee4735a3be1cd2901c6c50d86163a8dac485236948062428547094147fe24284a0893b0e4424e51fd890a12728fdc17b23f31cac38f51f782c604a45a78186811345940a54087810e00240444e078bda381a8fac5d70d7547ce33586710b1d47c60838e7d88fe39f28f7c6bb0b5219f28f6c55709ee15ac34685670a3a18fc36f51eb84b20c828f4c2590649479e31391e58c56163a8f1c4ff02b1478616c82c4a3bf209c3f151dd8e6a061a8edc55906c2476609e819499cb13fc67251cd8aa647328dec4df08fe46f28ebc69123ab13ec2f986ba904b209c41251d381be05e28e8c25905a1473e1b3813d22b9473627885430acd472e1b48756a39302a40358de6a38f11ec2b551c5879e1f1e3e391c390461e9a708c4ff1c211f2640e87c8a3830a7416851bd892a052c8ddc7c710461c7a8cec6c70d1a3a0e2ab835f0dc139fe3e388230e6d39f624a8e4d8f922074396817a9c23067409881589c0f1a342ab85e70b1e1b1431386de99cb04d40ac4ce3890a19bc303858e8e7b1fac39e472b90461caa5d6c1350d320b425a7c17b169b1cd4413872896971a34541c673118313c435b481589ca15723f9c16b0329070601b81c08f1f151c1c8849e8f17174c2e884d48eaf1b1c3a2c6990dc107960d885d303c91c962c4857f00b2078a383c04101751bfe3f58724867300bc3f98e5686171c643a042058b6a126c33f41c789f61ada0dec5af0c3900be460802e817b027c29940b18c06083a017c0b1005e071c6fb804d1c66338c67280bd1cd60c24186830b1c9a086c73f9199017102f6017804d1c66085c72680b1005e071c6fb81b5009a38cc18480951cd6089419e8e7e817302e400580bc805f39740268e33005e0a043c5402f816200bc12c8b4d016200bc12c8e751cba06d40268e3303d207dc7208e7d037e381c72e804d1c6607a472081b5037a2eb4009823704861c1c726402f81620bd437f820504d60cfc735802f0e8a206c3c78338840b39740da804d1c6608145a646ff9cba06d40268e3303d207dc72091bb1cf9185627f815a840b0a1c1448e110dfe3a0a058ce751cba06d40268e33016207a40fb8a831c8239f472681bf1c0e08dc1028e6b0eae0be45d842059cba013471981f71cfa081440a40b19cea06d40588e4d0f161d5c17c8b4e816306d473a80b10c2a1e2e3c58e6a816306d45a5820d041e02c4009857f03c63902541ce5d036a013471981e903ee390473e85cb23851d5e0268a831c6508160268e33237a39740da81a703d239042e581bf1c0e47048e18e4d0bf6023c11b82050eae206c3a2919d1c220a6c1a051c3841a004c0f151c1809a38cc10d82271c9a37dc8dfc095041946f672e804d1c660a1c1448e110b463a0a8ddc5cb03c1168e0da91ba8b2b16d433c41bf8b96468a0dece5d036a013471981f70b2a078a017c04d1c66069c0df85a3037a167c741802f1cfd464625e84bf232146ee07d82a3178546e62a184a0a36f026c10851b186f610241c7479f8fc21e7a0e3c04d1c66086411181c6a35f0b2c3a05199882a10942994e7b81f62d46020811a8c471b543114615809a38cc11182250c2a37da541c223042e08946fb8e4d0c2b39fc04a91b6876b0ed401243a786f6123c1c6402f8b5e01347198027006e00cc0178e7b1c2237dc1bf849b074d168e0d385a3051e06fa2fcc5f90c29206627784d4902b190473f47f98092126c09147f3809a38cc1378e5c83cb018c0f246ff8c9e455235ec6ff10311ad635a84bf0d791d9e40d87f88ec705c40b780248de31bc4003474d83520aec12a4727902220843fb43a788460e9a20fc37b0b42123c1c741d1835e011c15281d08823107c20885328e33207c3b147018e021c9a37ec6fd102d1bee1bf83a68df30dec1c786650deb1e74379c80b10290cee079864b035a1e5c3ce86f30df61d8c38c88150676095a30bc2e10cc50cee33182e1021d07260d78043039102362fd81ab011a102419d421583be0784009857f042916562e58e7c8677185c1024337802a048a165c81f0e99081e0d7804b0b72073a0eec5730dfe1fca0e3d1991c99017e2c7802503ba163c012869b027e0b52026c04d04d6071a026cb511c2239740d7805f176639ec0e391bb2356393419b8e75009a073400481e303be172c15b82cb1cfa395c2cb80f3040e0bec73582a71d06123c354864b2362095a103c05f2356393419b8e75035e01340e6800903c6173c74085fd03be0b2c72b80431bee023415b91bb038e2d447088a8310020a9c3b38e6b0df208743ab8206866f017c8dd81c70b2a0cda026cb511c2216dc741805f176616b41f186f51cba39f435485910aea46ac72691bb038e39ec01a837b035e07840f1804d00ba381c04791b9067639d41658e5701e6192c0038663235e1bc28dcc2b716a238442db8e8300be2ecc2d683e30dea397473e86a90b2246ec0e383371cea0b2c8dc51ab835e2eec0e685750aee46aa8ddc1c7035e06ac0d68e4d1cae2eec0e685750aee078412c820e9777002400581e30afe08422cac1c7035e0bd419d8e4d041e08342bb859486770be417e833a838f2ecc73d81af0396071c0e4433780be06bc19b800b002607342ba81e28677395c14c8e6a866f2d445d98e7b066e)) (q (ReplayFast.packedGroup 6 0x14ec951526384b20b3292bd1fd23fe04641d1520f899e1aea902c049074547de33986b4a3e34a6c1e651dd8b560e7a8d8c3b107bd46262a18566a3070b7494a517d807600fc24f5179827e016e02d84d49ca70e648fe4ce3808e128a5ddc66919c5209e2a69296904713fc93f471188b61c42410c53f24c5207e2a891f6903b14fc8f846f98b421be219dc2730675206e2ac9182902311fc8be480d8a9645e2405c68924ad202627291dc8c4716fc311408d84420232400c1b523111ffe14892908fe311c490247ef8a96483a0e0c5a5038108560d98214816306cc05847eb8b3a46c23f0c1ad10011f7e0f98e528fbb06cc5dd420f8362083a0c4c5510311095e0d6825684ab06b412a4253835a094a0ebc1a903ad076e0d481da841306ac104438b86f60e2a1c6c37b07190e261bd8388871f0dec1c741c5834e071221cc54d0871125623f8494892311fc248418d8aa206320c2c5510309062e2a8818a8daf153c36b443f8a9a10fa21ec54d087910de2a684368877153421d41c3834e070a398c7eb0e61001e40d80068efb206c3be47db904220423ccc8210f311d0e41087428f6720343d9475d901a1d72389c80d0e251bde40e86f68f47208c3d147b190461ec23b7c8230edd1f4e41387d281eb209c07a4781904e1e023afc8270ebd1e4e3c987fe8f431e4c3d043af8fc20eba3e1c7e10f851c2e3f0870a8e071f84381479190161e423bfc80b0efd15ce40f85728de3207c37847d9903e20222b9c7ef0ae51f5e3f885728a2b1f7c28a47d58fba14523e9c7d90a291e8e3ed8514896f1f5425b47178fae12da37bc7d3096d0ebe3d183ae81eb1c5c07a40078dee001a953c5c103b306a40ec52a5825a061e2a88186a54713942aec54b0ab91276277854709394a860988194a4f313fc93c47f38ab21fca20fc035083d46de0d991b6a34706c48d14bc3836a2f0a34ec1b30d3945be2ab916ea2d706d48b55169836645a20e7c1af039d0e7e1bf839e874b0dfc1d246578912195a0e5c1af0395079e0d881e6841b06cc10645698aa615a22b3c5530acd15962a985648ac7154c2b141e38362078a0f0c1b103c1077e0d881de894b1214252449f890a127a251c48509450fee1c183fa87430dfc1d043a386fe0e8a224c555089115ae2a9856a87770e041dd529f8366083a109c1b3042508460d982108897155422544478aaa111a226c5550899113e2aa844e8dcf155c37346df8aae1b7a371c5570dc538ce0268e329caf00bc72b4267836a099a134c1b504d109960da826484c306d41304263836a098a8aac1b522a9490609a9162833315640cc41938ab2064a0cac5590329065e2ac81968dc3155c37046e58aae1b921b3c367248106fe0d881bea33706cc8cd447589ea11d28afc55922bd4a7601f807ea537175c35a52998d8a1b0c3158e0723e61ad20cdc55903350ece1d984d4a52f06142888438a52b04ac40ac4e50a96053c9048814a52700e403f529185160a4c83c528f8d1a1adc35d928d8cd2381a945c7830e6d4a261e884d4a50f04f416851bd85ba04ac8de51c78aa613ec8e352858d1a1aea941c6590d69485e2a99216a3870eac8ba83cb23861ec2940c13502b549fe34686b70d7619ac703527d8f8e0f2293dd1fb028d48462a88129030d1ea60d792108f2b20743d447338f2a1cca4bec06f12f92f762298bdca4f31a4435d52778d820d24191527581523b02388c06d0e211d162ac836d0e8949ce3db87a4892711fc2495271815205f2937c1050a7e197c8de526d820e46f2927c06d01dd1c4692780ed0f522074388526b87560f32934c7b70e1948ee2a0923a9cfb14fc73e526789fe1ada932c1af055d498e0868e7ca4c31a3435b5249821a05ea0e6c2af039a0ac2163c7390eee0b1a1b4c3692491497e094814aa2b315441aa9158a397155c8e5525d88fe03f424a41cd808e073292dc55106a24562902c3b124091c3e395870e8f9b1fac3e647158f2a1c5292cc71d0f6f209c3db433d807202ca0a8c1b30679051e0a884ad028d495e1a99246a453154c0cf9228a4ab117429d854b07da49443868713104e20343db87e9087212a42ae525388fe1374086865f0a7e125224ec48509394946054845701d51e3e242878ea49f1764273806d0756116c1e6524d8982134c35b524b8d1e179c359524984b22eb290ec4df2439491e0ea82c6a2e311c48b8482b90561d864068760a48b041c0bd44a1890a1282921d1f9029549062ac813d02da066a91fc165066204140bd523d89a2133c168523b815205e23abc10d0a7e197c73e42cf86b6154c3ab42cd859a134c1675239826a48de2798158a46b147428f8324a39f15648e752338aa648a28ecc51f0a2e4762918c4fd02b148be162922d85fe1dd63ba878390461e0a915c039016d1dce4138772a45313e42b347d1904e1f4425b52278d261a5c2c752258aa611ec27a8562a44709d47f1522190561ef640687bca43f01ac0a7521d820e052a8adc68505b6456a90dc3650ab21b1c90686e08647093c19144a1822e128290cc6910d6d485e2a284790ac548562598148a42701ac0a452118b5a072a8aec55922b9483e27084650ab9483626584d322bb0d748ae51b9890a46e239fc7950e7d482e812903b05123f923bbc81d0eed48263f38721903a1c82903c68f0d16163a409c81b1025) (ReplayFast.packedGroup 6 0x15a23bac12b049e0d2434492770eea0b12167c2cf17d547be2f991d50d6a133c33883e70df60f7a5dfc10527390b3e1678a24975f0d6c19f825924691646395817c859f16440d082cf1521260e0948be90e721a9c390921c859f0b3c57f812902c6137c083853f130a260c90887370e721cac3908179029202a4035930493070d5c5db483986aa0d5c5d742cf977e0b3c5f791d30cb220e45808899113647ba41cc98310710b3e57f8bbf130a260c5f982cf0d320d8c5e886e50c5e2edc06c80c506961a9c7b84bbfa76a2fbc27b8bbf17e54ed69da8afea76f39e498c8bd0a76b2f24094930b0e3a39e44c29373176d4ece3988788a7631cd49c253af85d204960348146823f0494006811e92fb01a44be538b88c602a440651f185c22bc2510ce7922b116465488591144a28845f693af17924e2c5f681070a7e1a448ea8bd9130a01ac3f7846523e14ebe5f6854f0d124e2c09581070a7e4ebc90e82dd16a54ebe23f871d0e3e1c843e885e50fce0ea4249855d070a11441df8bd9275b13ec2f983de8b23164451252998d1a1b8494c86e48b232884548853f020e16445f688c711922fcc2a5869923960d8c37086e517a2147435f852d0d8618bc8f3816517ce4eb42ae845108b211545ec8bdf270f0e4c9c353ad8a7e11fc3f187e50fa61cac2f283ed02f2124c5ef80a3070a186c21753878c36109a2c8ca91020e288429f847f0b222fb45f78bf31792152c342930b0aae04ac38e871f0e421f442f287e7092615741df8bd9270e2612375d25b176d16465f68a9114421a7c083853f034a231c46486eb17e62614418919d0d1a0d943cd8bd10dca1b840b28bb70c3e18ac317920317ce164422e80c9270a20343f187e5015202943db85e5087a124c1d5838a84bb097412c867ca703002c04051ef8d320d8c37086c309ee47ba8e9c4f72431260e094816309be041c29f9215092a1f143e78e790e66474c0c24839930604a40b184df020e14fc27b86910d6e1aec32c85a9242a12543e287cf1cf21ccc908818517e605e41a180df0dc21b9441c883b26f539fe0c38e7f09294c165ef847517b12efe26f81070a7e46743468bbf260a1ada5dfc7c51cf22efc57f931917912efe5798bbf12f604a49c053ab808602ca9d4c09b00494e9e1b0833f02da0d9c12c8321064a026c34e53a58c1208429d1d2ed08794e8606c8351018a3dc29cfc51b0ac547c63f291f10fcd4e7616c814aa737025410853998ee61c729cbc46d08954e5602c9292a727190435a46fb807e1bea9c8c3830a654e369c68beca71f16dc33b538d97e64e2e3748beea713032c0c2538788c611745ef8be707e21fc29c2c5370ab94e0e3178446a6fb39e43f187eea3df1a649be91ef24c14e069b9931917614dfe73c9318a6fb1a4493083630d761b84372867126f71714901537989a6066a9bbc6e10dca49849bac6bb0d8a1b0c2e285a90b1d4dce1a880c503154dc690186dea6df130425f835b23a14db60b3936b869606229b4c043039d4d9e73c8be88faf1f5c3cf838a8c671a643199306a62f031c98b843aa6cb031c0c2530786c6480c3704be982ce4c1a510ca21143e13945f44a2189be1364510536380d2460a9b0c7a10e9518c631986310b1d4d7e1c3810d10214d7627c9216a2b3058c8ac535b82c6061a9acc3bb09a94d5e06392c8a6ab14f48ba87b309214d4e05483871d7d4d463e987aea69f1ca473c87b726374c6c0c2534d8b6a0e7a9a5c64d0cf14d260998082a68f02440595345826a05729a1c3b1088d4d060b1817aa67f18bc36f533d87da1f4a32bc68b0cad4cee02283a0a673134c0ac5337818e062299ac3ab25294cce1d285b108594cc602e81e6a2db11b48b6532f8e6a1572996c68d0dbd4cae2dc86faa653118c2ae5327855a382415a532589a60572991c13102b94c7e98f8494a643124c98fc5e5263b1f942ae531b896610e298cc34702ce4a9298bc511030946262769188a62b13d423d856aa6271cac0bc53118a8a463a987d20925214c36267844e881702a4205530b82560b8490e530986da06528e2c3870a7a47142495307869e4842982c65909294c0e02283a2a60304a4063814925ff1c8496a52d189a60652954c47125a10f361d580c7079a4b5290ad2a909290f363ca83cc879f0f3c1e6848f24294bf627a8566a5f70f2c3ca92d4a5f314b42175297a52e051a97bc129018e209a97ac36b25dd4bce04092f1802a046a977c6c70dc14bb63de873aa4bb196492e52eba41e0f92974c091008a02ca205c5410e561ec40bc851108154b9e02080b2a5cb1a5412d8656a5c712dc3d583cca5c3163c96fc3f70c52111a96ec16d03354b6e00d811aa5b3160433b47c78f8e124296bc6f725ab1ce43dd8826a5a700e405b801301011116303844507f54b461d88448a59f0ea421e52cd8b6a1bea965c12b05c2053a964c3ab08714b1e01f83a0a58b0fcc29952c389ee158a960c12902c6061295fcb4d030910de91084368f671ecc3e5527d8a7a0e1c93e8492a57b175c35c52bb8b6a0e8a8f8c5e50f2a1c8424a81490cb212cc8f852b98c3e19fe1f884468cf719fc2bc867aa56f13dc2b552b58a2210e2959c7c707954ac6252878d05694abe017804d055d4ab634c86e0a55716ac1d152a9a376052294dc54309da158a94bc6a709294a561f68436a523))) (q (q (ReplayFast.packedGroup 6 0x337666e81f91b7152966b082291ad5528e3748ad6a943155429085530a2e11442018427195232b422c8c96a93f4f54649549d92521ba4490408d8b3a0232a4dc5cb293301640f354978d6e5242a4ac5570aa64ed69da89d2a927173c0f054918aae154ca47cc39186652363748c36a3d3155c2a98d7198fa31e43748c7e9a4f155c2ac8c39161e0d545ff4d1f86ea351a675cdbd03ee07d46ed948519d5333e68f8d1903ee07d46939485199d34766b88241046a34726b8cd1b047635c2608c4cb099a0b52600c05d03bd2c462ab855916462c446088c00a2c310d48b04ce78a4a148c8f44cd399a607ec0fa8d6699a7339c0fb8cd2a91700ec04154798b9651e2a44c05903c5521e02c81dea90b0164a41c5cb03c552062aa855916c62e640658ae8a8ff154ca3f947b974e1ba45d14d2f9a3e132c25d8d2f0d6e51ea56ecadd15d60d445bc4add86ae0d4c56e547f8aae2eaa416c82d0dad51be2ab946f28fe0d5c1a58b7ea8ff155c2ac8aeb069a2b7a571c0c9018a2b8aa3ed47d1a3a090c6d2547d847208dc696547b8d4e2e9a8d7d1af03ad51e60f180190b1d51de02c94758b9e078aa39c5550ab20362a38c05103b1075e029824103ad30461a38c10a8df155c2ac946d96ae2d941a78ad883af170c0eb4c2b8aaa155c2ac8b111856031c4cb4b238aae15645914b078aaa15645838c07018e2622a35c5550aae18242e78634a2d3026c8b4546982c614ec0bc54678fc64e12a32c4cb0976518e35d86b70bce47ca9c2c4d9270951862ef945f8f261d4aa2ec5cf2345424e2aa85590136017406e4e7789fe1aea579c283050e4242161c2c303ee07d473b4709869a0d5c57942c3a12607ec71842c1858612d416040af80620e2c38480aea8b7018c02e8448a8b3180c8db50b3a1663ed41469072a16709dc13a8fa28eeb0b643ba505d89f2068c0ac4e5f8c9e0992316c62d076e111a721c54707e211b430d8399084d03e61eb85ab007e0e9204cc0f90132009271ac4a90966157439a81868e9b192c3a643a3807e16ac1eb83a2921f07541a990ae917318e4371486d909241f482e81ef1c69212642481e903ea390a424ce5f03d642ca388c8b9115a212447d8711121d216642c885710da219c4198711818e1c42a2bc00f003a02caa2ac6092735514ea29908904323c62a29c21d042e3b52a28d0e71dee088c8345437856a03ec134506da0da50dc778821b1da150de1109436a0db3c74846821921d53bee77d821d044641b277dcefb042e3b62a27c00b00360472a26c009002a04720c7c18f0132034a05dc01f002202eaa25c2fb21b12f364bd8a8701522f32a24d449289643c410e8f26a897087c1148ef2a89344bc87182211e29511e0aa807ea88b16cc8d9531f89b24c7aa21c6ab1e09510638a87eca87f06740ca53b189b24ec2a1ec331104150ee05480eea87311ac2b149ab8b6e072a4a2c945015a029c4d54abb9d6a085c7584945928a02ac55d49a3815a029c4d15437844e41922c8c5910e6d50d6997818496070d1c1a28b02a1b7123c86d5433a2ae4b9aa18d17702f94c76395931ca85f3ff415d9026a85b182494f542b84363e72a14c2d703aa3fe2a13d02704de3f9aa12c12b2487139492154238036048aa10d15727ee02ca7dfd4211f7e41dc1458fa09f7f0a241438fbea843441c7da829320e5507e26e8756a83b16cc0e5541b8082048a998c541015a05fa0c0c5cf266105de0bb85070301506621d94178a061572a0ac0fd0f1d504e37186e50d2e480a068c4c123f9033e06880cf004950463fe85dea81f011c252540d808e012c24f540b8afa003c2c6811b0cf247fa285c73b0f7a1ce42a880c707561bdc2858438a6274c4c39b54098e6e02a42a09312a80f13ac0a554058c9e500e2d78678a7fb47f49fe91fea80305b40d253ff8cf216d424f53fd8092046a9fdc51d0a3e0c9a1fcc3f900494fe6297819a8f1f13bc3c7443786a610da9fbc041008a127a21bc62107560fb421b86d6a30304dc0cc8197027646029fad2270dc93e1e1a88f86a7e7024406b530fa61e487240ac46510293a0e3638e82a7e314b421353ef86ba05b41924a41898213441f24a3b94820d1c51d4169960a28ea09bc169026e06529f6c27905894d869b0838aa7d70d740cb4771a4a60434198824f0ee14fa651c824f147d4f9e2ef80750e061ff2921c1050a76490c91f515ba2b64f6498c53e58a5a1b8a0b7c16f04c9022608384df02c60222916c24f068e48b48ad53e3825a0eac1a893a2a5a34b442b393e1897e13048ef52d18a3e14741b292d127bf0d9437053dd8662318293bc54524ed4b8e2a683ab25c549b629f812b24d94f6e0b19210a59713ac03592caa2b704b48ad53d98e7a1de29d1c0cb274606328adc34722b50226096808925494f5e1d593008ee31dc414a53d5992a1ba464753d381ee05029e8c047279f16dc0e74b23a79a2c165828357069a2c8a582cb05069e2ff29e6cb3306920d545834b3386a20d141a98b32a7970d1c80e53c982520224908481580d62052980c06b2601171e2e485c709a94f1e29b8494a78b16cc0e753c398ea2d0c1aa8cc0a78333241aa8b46a77f0e1c24953bd8cbe26729ddc0c51f0d4ee63748c3306a631e29dac9d70dd2273a9cec3250d3a0c82982c00b04211f3623985688ee31f343b8527788f2) (ReplayFast.packedGroup 6 0x2bce1458af29aef04b49b94b05960a120e36793cc875f14ec9a040f5890603d21bec37d075d348e2ab8d22936316d44d84d738a8a50e26b6c131287d35ae01e91a49acb13dc93047f1827a4c220e0c5570fe1069e0d381c08fd700c43f54d6189b214dc9904d2d826234b2576c4ed15d935760d092d09ab70aac9e84d57826a41721fcc44d08960ee41fc4d2f83464622696c19d22b934ae34b86932406479c3714819890a2062222c533013a1112693c2b5055a193c33b4d23890e0e0427f868d09a9232e1a3834b119534866908d23050a0a3c83f4d23a22a4524144908c9a4344b485082812291347e276854323f934762a285669a371a3473b4d1786fe162c2bd84f3093e47f408b86788d9b1b342994d139f7e3f3c1378fa89a0f0dfc1c084fd07c92906520917e9a07514ca284cf9a6ce1f1267ac1b720da089477d4ced863214ca675c6ab20d505fe399817e966714fc5994bf18d322fc2673c34f266d338679986a51e5d335e1c183812705333e1bf83812759318e0b38bb49857059440e4c2589e2127a608c4ff090e0e043488bf1826a13525f2c13123c52f2e198816502f52ee69489177247d2ed69d88186966704340b18e7e965704247da4b23827a0b52588c4ff24c12c2e04a8212960f46141924b0188e246c2576c543093d26c624d83a492ef4f4c07b80090235207626f881c8c0b1714302858e91ab13dc34693768e131b949ba86e08aab15545da80c51301155606589768a43002400980b68a2f26c41a389a88993132429285230a2e0d0c1938521182251cc0d884cb099a0b4412d870928de155466788d51b1a356c0fa8d9103ee335c6ce87250b4e51e246ac5250a460d0c193946f046e235402c81e30b962bb417c8b0695db36cc6e381f71ac1235666988d5042e33840fa8db291ab358410f86411ad5155626485250a46145c1a183270a423044a398b0128fa2ee2290c5570ab22c8c5888b2b16660d2c63144c9899214841ba85550ab2036468b45218aaa156406c8d228993132428b852115da235411d8d1f1b292bb629084cb097618f435d8d2f292923566d28dcd043a085c10f8d131ada52e46f045218a2e2bb42918521099612ec58586b70d76179c2d4866b0c82183c469c8d311aa163a585c5550aa615646158bcb0dd22c2c4c880c718492f2e2aa8559184e2c34063899295db132c25d863d0d765242264c5170aaa15642648bb515da25de0638976899302fc2aa84cb0aae12ec2648bcb047634746c68ce70d7636743558be50c422fc2673c5cb17a6078c5a98d5b00b207d466b4bcb9b4a08cc6c38bcb17a635b46758b5297a7172c2d691b30012078a5e5cdbd0aaa132c2ac84bb1bb61aec3558be501962bf2264c6390c7e18f45a98bcb099208cc6c681f11b392f2e6ab947719a5132626484bb17660f7c5808d851afe52846bd4b018aaa155c2e781e30c6a0024a5b45178a2e2c04a2c86030c724a7c1088ce70026002c04a9445179635946e08d231baa341c1118bd30482077c6bc4bd38c7237542aa8bb5086a190c6e84bcb9602180c28b82110016511404a94590e122f4c5e58d19044633b25e5cb010c72180c10880950a2e002ca22870917a633d41218bca99eb344c1118d6c97a718e4a2c8d211b9a2f4c5e5c6d518552c0628b8b0128e62f2c6908bb917a7090c11e8dcd28d635da5e5d4731602145c5e58d2b1772090c11e8de128d636125e5d4730a2e2c043848229044a2ee45e58d1919da46aca2a8d1b047e34b25e5c243047a2f2ca2a946b19f12f2e6b691ab1b0d2ee62ab85591a4e2c3c61c8ce7069e303a580c5230a2e149426584bb1b82374c5808cf5044a0254a2a94731aca08346ea8d2323560c946bc82a10482525a580c5550aae15645db8bf317ce2bfc31080cb1baa348c41cc609236d1c262ab85590e122bb45dc8839069e339c5d847098aae15645e58b011a06339c3844bcb8aae0d5c1a5835117a6339c5e54cf59a0e33d46e04b2b8aae15645888b3316462caa6a7c29f0649340e2ab855916022bb41a98af099eb08a46e94cf1841a4a7c00594b68a2f0dd467885170162180c108801306b6077a678c5172356424c0d98cf119ba02548df835b1ae533c62aa855916a62edc57f8be70196333a28bc5550ab203646dc8cf50a2e002c106835b19e22d4c4c28bb71aba2f22678ccf11a9e08a46aa45178a2e33d46dc85211a0647a46ab8cdd0c8a10b42aa8553130a2edc5488bed17ce2f7c6979254a3d3340c0d991b30aee15ec94f946506b647a4a4a94911abb075468d8d2f8aaa1564688c0c501922d02681cb5319ba46cc2db94811a5d33d66dc86030422002c6ae944529622d4a66eccdd1a0633d41128d10a8f751ec5d54db9836646fc18984cb097652ec35d94b31b7152ee28b8095042216142bb81b3237e0c4c25d81cd0cee4fdc8d981b3237e0c4c6dcc2ad0082462a6d0c09502a136466d08d910436372a6d0c217044a36826c0c60f0b1d1f7e0d487de9ae707846b3c57f0421357632094451aaf35746ab8d6703d236026abc1f103ee355a6aecd731b7207b46ae54b980865112a5bc577236552d604a820ca96716b410154b199e2350c1118d4ea95f172c0f0430b8616070aa56c2a90d6d52ae0b39210a95316b4a52c03d23653376a5282270446372a669ccd319ba3572a53c7d90fe9)) (q (ReplayFast.packedGroup 6 0x54fe1e2838aaa7b3f047e7828f1f4554ee08683351d51339627f81352482339434892792432168ca4282d2a87b0594a1e460d8c1a08429c7d38f056154e65888d1b0dc21b9432785a90c09541e8b586e0a6e70b342c0869526e553de09f82d08be3041c40f45eb8be217ac90145078316062425685068f7b1edc73c950689531ceca7b87bd095210f298bc0c71cf21edca8d83430dca187c98b4e538cde13c472953c789b24f1a248c4d909212f3626d8bcc879f13a41e75421890a5082a05c021281547be27d91ee8a17116c28544378d1210da9afc4db26bd4c1e34c9306a42b137c90a51c388a6470a986d30d0dc9505e2708465018e505a1f9c3f30c1d54de15095358c9e19f2907c4bd241d309e06380c5184d519e22e953128cd535e06394d7087554ce363932ca82f0eaca0b553188ba546aa97c1091af154b60628c2e867311940358338904f117406384e10fde0eac3f194170f6e209a4b6c96d00d62e12182c30505a954ae2d7867caa5325c40358b88aa4f122c2448264aa4b0b74405552180d25482a91c4f12401460e0379182aa430b740a7551f8032007c1c080d3089154762f686b4aa371edc73c80c7256b062c0c484b325695466094818a9cff138c73f45e98bde17a42c75391890e4e42a8bc62f272d4e3e9c782acaa2b0ea49c15513a2f2020a797c1b51e5d54461f8844a9cff14dc73f44918a6e1242a87c3f108da10b29cbc3f1272d0e6e1cd849eaa1b032c4e3550b8dd2298aa84c7990fed541e0639317a62e12cc21e536b82ce4daa234c3f108d24d0aa82c06b01d9505e39d8e790f7a1f8ca0b8438849303140ff834b031209243b0873aaa07117429c855d0fc639e43db931aa65314e499445078a0e1572a80cc6129ff1a641b186e4a6370fb4063931aa9fb01ac07454fb830a4c5c28394f98f6e1f8c95154f78e7639e43de87e328314e0e1f8846d270553d64d7845d19114dae062936aa9e70fc40e053a38756059c9d14b7185d20b845b854f1866a4cc2a77c35102c64a92992c4bf264953b60838494a4df04a4173926ea9d7003c010811a81130d5404454e98666532aa73d1ff094a13bc3c64d2b9a561b82a72c21b2011538e015859f038526c602489b0a9c30e1c55a54df836a06cc19054dd8756114c1e55247825a0d4492354db8b6216bc8fe42c7825a0d4492d81d5058d5366020811ca9af1efc39f8184a943151c299528b877e1f421ffc3ff2941459e094916703090c069458300a9ab112c63954d3825204b451c54d1983e305405483871021533e5668ac3070e2b22a35cc8328d63212a66c9cb13760e1c4e05333a66610a2a65c541015a05f28c9d19301d9532661480c713295196a3281888e371f84079871aa98f1194077476b8cea0e64252471b8e361daa673c16719cd5316053817c87930eac1e454c380ba034a3e5c3870f964cd2a60d1910c5e11cc28d851d088e133c36f533588a64cd2a5fc3991a3d4d2e33d852d0a3a4d2c1cc85af084d165624f859523fd4d3e06383ed269e05f2a5ec12d07561ed23e5c7cb294152ee1c394a0a9631c543e754a189ba14f424843fb87f614ca1d9c69b07651ed606383ed0f69525e2d8839ea92b07546194a2b818a031c515548188e64a6a3dac18b25da5202206c7b508190fee3638e4b064e18341fd549188ae45d2899d13308123c62a3cc06728f1520622b8438a6af11841f69356a8fb131436f51b989da46e2a3cc4f5076211bc1f043b587020ed2a39c46101dd1ed607587150f6951be38680eca8d70e1c6455465a32603aa8c8c62f08e61f348c885629a4f15441f680c708ae374c0c284af0f461cda373c2b50b5e349a34bc6970dcd1f2e3de87caa52b0fb43db87d3095e4a52a29d119051a420a859d0b320f243fc13d8fc0a8a315ec2c58678a88f1e2c0f346cd8b16161c1c186cca87f449c7868409224150e6048943780aa034aa08c2d5059a1a541334939941601b449c532b80964caa9e9c6f70fa94f4617382e11885073e02381cea79b03140c253bfa86e0aba9d8c09101a54eb607d8266a6eb077c0f080610f154aee27691b925762bb29b9c1e300c20b42955c3d32555267e2bb85850cf1145e28b834f06aa267a9b3c05500fd4ab61b192aca66f4cdc81653418aee161433b5339a24e41fc0fc8e60a66f3e740a28e24a6430b3416a813904cd4b3696683e2a63f04a49b253098d321b927dac64f1f694b462d785b109494ac62d78676a4fb1184938c3ab1ba50df61be9410a45b0d7c8b751e9869652aa8e2cc6900d6269a218c4bf086146fe1af8378a3630d8c1bc515d818a03aa87ec52d0dbd424e02c80829f6b16dc33c4e4b8aae1b1c72583269e673ccc8ff4f6b85c2497a799c4ef25613cbe0d782ac9cff197c24a4de1865e376e0ff83009bab002400580d29ba70fb406381851ba34bb421c4dcd812a00926e3d0fd2292085c8504dc19f063d6c10b8f6a9b7b0e0424384d49b7315dc2bf85f49b6712fc99c4da5836a06c41694d9d80aa00e4041488d88fe14f43d14883911a223c01247c791062204012407b8f8e0f2203cc079000201ea450c2b5055a193c134489f913e22840124d95915e22c40124bcd8a7a4efa4a2c945179936460b3922c9b1b15049384bbf82562efa6c3c4db2389361626d927c9af700eca23474d84e61d326bcc537263d) (q (ReplayFast.packedGroup 6 0x5836b069013043a40dab06c22904424022b05d609205e1aac82656098d4e1a9481549bf937e02b44a756078b661872b02d5090bc5580e2c2861cac03195413355ff854e4f3aafecbb30945577e27a846f273e4d0aa07c1a32bbd4ad63dc873725694bae27d92ea8097012ca0747f18fe214c43a245c9890a13c426a82d50d7617248d155fb8d320b520c6c12d0d120d540c655f98756116c21e55f78a524cb2afac107092557ce1a68ddaa7cb05b429952ab8a7e53b208cc11925554c369f2930cabe319cca9155ef8a7e041c0bc55ed89ee06842b552aba5561ad2af5c6210dad52462a080a9292157a634692f4a6770ef41c384611d824cec81f4d878d6a499c2eb8d86abcf0314af2c3570311578e28e86e2a69f058c0548457269d578637e8728abbf0cfc8df55dd814e03baa63c06b298d576e1a686210d821b5a575c4fb07cd2b7e56f834b069a2baa56fcadf06ae2dfa9bcc5b726f20c849fd82a10c9e081caa955d9836a06c416655d7847e1b545b2553f8b2e54faaeac16d0d8e0dac19355d38ade076234bc1e129261a5aae8c5470722109a177c27305dd361e6d9932501fa019c6c355cf84b20d6c931832123560abaae6c0df0291572e00b801d01ad5726ae18b1eab8f04d416a815d02b20164a4555c58d0a04b41a384e7018e059c0c6c50b0319570e5a3865f1685544e3d0870500e52fc62ab8bf080b704cc02d53bd93a64ef44e552bd85fa08c415f8bfc8f571a44541472387561534274847f020e14fc90a81490cb21c7439187d10f561a0495e926aa48302a48e151c7a48204d48f1803b0d2213e42a9918f238e1464a8955c1a39656feaa6942d0dbd56f626f812902c60434aa593c9050a2cca2c8c0a70b2156ee31e9598ab73003413455b7810e386aadacffb03de3872ad9c35d06c209a28a2c6ab228954f60fa81ef20ad514e85f81e921111ffea9e87ff28a556c61479072ab5f09e413a50ffa1fe09cc1449074a1ff41e413e90fea28b1a9c8a255ad81f645541ad8266aa0f0d8c34c9507175918a63149342ab5739dc2d48b10a49314fc924477b833e1bd2177c2ef0ef61c2aad4c77f0ff54fae1848266a5c706849f546a389ce116c3ca872124d61a8c90f4717875613ac97187170d561c0490f55a78d220b42583c35b23a204d4931869104b24dbc19f921906f21aec33894010b962c1aad2c69106b604d416884ff243249e42d4825cab4715d42e5867d0d7102661b2819d026235b404c8198aab355640cc55a18106056a5e1c691026a499c73b82d505a2179c0f180151785376e0b283331bb512d62a887bb0f7e1bdc39f84b4a58b4b142c751d18d224742acfc06303c5567631f8562ab3713dc94255999c0e1b0c996407d826601f48bf559782560b840a546b389ee1a343595595898e12e40ad55938c36163aac8c54322fa4aeaac7c5a70d691f5e1bd87d6a5a340949688fe3044a085c111902d200e368475c5445808e5112968d58f1f2605d475c804325a1563e02392d1a36616cc816821f0452401c8c58eb89b031a343724a47a5a212948ff842309de4c0a4dac4870912149c2948d8092db25b47ca903b051640924b6c96d1f260a147cf496d85060a448174939927225b40378069136924e649c8a46874b16ac1d2558d88060f0c1c546f589f215aa331c48f074e1bd4331558b9e863f9c11b8fdea34f10d423346bd81e6192c385859b0eda1af433045f98b3e071611285f9234e07128d7d1af03853ade74f810f1d6d5626059809303252da6009800b01052d9e5b38b68aa17542c530506d8026002c03f4efba0da3bec114821f1d991d6e01c918a8e17192c12b40cd819a1c2c3ad55878b32070aac2c1e90385560e298819aab0318bc9139370a43f13a490f43b589fa0ed4012807d07c155fe29c846325454d2602a93f2a637068c91946fd8f6e39e40b1931a8ccb05649a48156821f03cc247864b021e1bf4332557d85464552abdc3f7089d55e600a801b01ad05fe0bf87ceaaef150465652bf82c64afca34543582c6138c29d9434aaeb51040754b6d86d605b4977916f09a620e40cd4b6796da1ba45b35573833a04c434691de8133477c25f8098aab313fc04cc15d02b2015401d8098a14b0d148524c5baab255b462d557181360832ab7c48b090a048aab6c6e918bd37766db86a71bb955ae2a48532aad3193c131556782ce04b41a3818ca6f30aac0e75109a4a604343e7873302ed441e02a80812123002c06b4445888a4de26a7c06d08c2013267cc2a51a9d128627984a09307137c29f898319f253b283bc60b042509d613a907722120a04883427584ea4244137911884eb09b413a908298c704b4631556586b63392ab1c4511769558616b81d5049e42aaaafc32f049e06e483a53ff86c20de2900c4f30a8e4ffc900537786c61a642789376aabb12fc267868b0d1e2f642f98b0108e21ad41bf92df0b6a231c2c7555b83aa092aaacc6e918b1555e223844b0772034aaaac01303c5554e33e8c250cf1554602c80849f473e8c13f9082aa9f3fcc7c5848f1fd15536305929eaa97041440f55498a9a14e499e554787da115c064843b24d24942aa2c485091219f2a82c4652a09550e231932f1aed144e34282df248d12d6286818c887f062c0c484b3096a1444289843f24421b5aaa0c45d2a6212a4283c7e30a0d) (ReplayFast.packedGroup 6 0x1674a3087de80631844038961d2c1a010c001821f234a52cc401903500623e54812903b04d61aa407881bb806a16740e186630f3e15bc3fe85da836f07c45ce4031843e200c81d8043236615d4a599035234a09ac14f9025203600c4078c3bd078a1af470e40318c961aa410f80311c3a03c42f181f129123fea078c64b0d5216743fb87db0cc100c6354859d03f6198439385e28007401c0dd900d0b3a00c41de80711fbe18441779017000603c48d281cb008e00f42d68f8f1c2e2904808828b03f6051450240038c2201c47ef8031077a06ec806859d05de405cb069009008652cc14291b3234a40442ba86a9036e3e3c14f90050c961984407881705961c643cf83e91fea0e9c1c58003005a1c2c70b82b729310e9e30896272c1906dea599011006a06da177c9ab0b6e03c48d980432c19070e01a83a681e303c415280351f1d06ee0388bb31fbd03c615282a71f1e405c07883a6806300c470b80711fbe18445d9900d0b3a00b40dd90110b5a1ea4a5991b32c1a3ad402382a708123e3c80b80f1083d06ee0188e1700e23f7c5d9900d078a401c0fd8b8a81e30a9c80b848f01e106de5d9900d0b3a010c40191a5202e09ac24783a70f3a1bccb07866681e30a64802833b200d00c60388fdf295240442c9803d0c2235aca5285b70b72405c80686bd2c1a3ad414c82a5006101c610d82271d6a01c470b80391a8e18446a987eb036e5884078826b0386000c01b80330376410c7c782a9053602e4059961b200a004c00d864b061653943548b69077a12741ea85e3023a1fd40a1815305961c6417783e9056e511c7fa430b87ae2da20e1c0f104d606dcb10821b044e3ad40388e170072351c2cf86111aa6126c7c780b30026070c8088b6920da0f7418581530b8e1e7c3a4958503c63fd20e1c6110fd603c410d849b1f1e0aa4b0d82271d6a01c470b8039016609ac0db96210b3e07dc35481c30e961e4c2f18617877a2da224dc0f104d606dcb10821b00e2385c1138eb50b3e184407e87470e961e4c24d94e503ee1f841de86170bbd316e00980b28fc300e435ecb690165126e2cf821b044e3ad40388e17036e5884078826b0e8e1d243cf80390616020c6ce80591e8e3fd40f491af0c7a4052185c21b00e2385c2cf81b70c220ef41eb83db2c46403c201838a816f00e4043906d077a0f5c05b962307fa0e2a078c1b72c42086c1138eb500e2385c01c859f0c22354c3f580f1285600cc143830b201e126c35e962308061d1c3a4879f071e0e2c24683bd078219ec80886b10cca021a3a3c039038656140fb8ff52022526c02c9395026a020c1ee81588d7b0a1c01986bd038656140fb8ff52022526c9ca923901f11af614380391a8e1d0438c80b901660d04210915706e20bd4186900b200a0ae43f0449b8c2206dcb10849b2c35185e2de85c129123fd224dc6110b3e086c1138eb500e2385c078830b28560a1c01c8d471aa61fac05c80b3093610848ab834106e20c3480590050d4e0ae435e449b8436089c75a80711c2e02e401c80b307ea18440db9623084e123c2a38c54861750ac01980391a8e354c3f581b70616586c05c80b307fa106420d801b22ae588c247841f067640141869600861700e4a1582870066351c6a987eb017202cc20c841b22ae19341a0955306e20bd418685a920164014a7282b903ee0c2c3f040f18436089c75a80711c2e00e46a3859f0c22354c3f581b7017202cc1fe801b0246046c24685470286455c07884192c4600dc1c783410f3a0dc498d86c7061a1dfc8059005057209bc62d82ec81e3086c1138eb500e2385c01c8611016602e41fa95d116d101c610d82271d6a167c30881b700ce00ac03896232c4207d407896251f1e010424d900f2b1a1e7c3a480b90166070c00d83f50512048c2138499202d126e02080b901660ff420d801b0246046c24684f3071e05748fe879f026a1d2472f81c304de4012078c1b72c4207d430880712c4600ac10d82271d6a167c13594e30e921e7cac6900f2c4e54fc322901080e3184410d962f00e203c4a158145200d03c630887eb0436089c75a962f00e2011401580670b3e06dc8bf81c30e821d1c379962101e2405c154849a81e31c640a180f10536401430b848d023a46b600d80b28c2f192c8d640f18286047c08d848d01e203ec802864b0c2e1c2a038c21b044e3ad4022802b00ce167c308962d1f1e58ac8bf81c30e921c0cb148070a2ff09ac24d961b0512401a24dc045093626c4091811f025e45fab16c21b044e3ad42cf962d04d65892b16c045005658b40e1562f83ea401ab16c7490e0658a4038962b808a02e49a384191e8e038c8075625836e5892b14c04f268e3d1ab13c3fd01715896b108145050e07d407e806702ae2812b11d0431fd158867f1821b200d587e3d0870500ed5836b068ebb1d6a087c762561d9fbe3fbc10f8fe4ac37405c10d90509aa7351410d8d52a087410c10d900ca85750ac7c754e5a022086c82547eb8fd60894a7247eba026085c81b40319f1e4014803848f00620cec3f556199fe20dc47f382390daa264c6c08996ac2f101407289b2ac2b58547ef82232011585610e82191fc92b1e2c2867c926f24dc05580ad125524de49b80a713d126fe4df80a701562b1ab08d611138202b44a85613ab764a12b08c0a701562b22b07c6a9200d))))) (q (q (q (ReplayFast.packedGroup 6 0x455c1b88fe70d561a9c7f68ff30b560c2c14e864d055219dc7098fe11f1612340a2802905720bf438d4079816e01c400182211d6258840188fe900ea3fac0798fed006b164c0228d431a824d1c05c80b31e861084009801b003a024c8ab80351c2603d403c8b691fe20ef42df823b0bb6529c8b040f58b8207c48d04079a8ea3f7201ac3fd0b260dfc6a18d41078e07ec07180350bc63f743fe87030f8601e48d38467028605147f884331f16173c303811d0c6a0e6490140f380e2000c05b86112c3a0884758962100623fa407980751fd601141bf8d431a8216ac9a380b901663d0c210801d0616455c70980e304423ac405c83fd1fc209ac2fd80f505523fcc2cd864b0cc21bcc403861281eb0acc32686052c3103ce03a829b01e63fb47c58feb008a4d1c0598f430616384c0ab814501c624fa079c0751fd60a747f9859b053609ac02285fb017202cc1fe8613100a1d9c40980f30cc207ec2b78e130c2e176a079c5e30bba0f1c2de85c11c2608047ee40b78062000c11080b717663afc81480432bfe411ca5990410d5203cc81f80f50532407c1b8833f0d6a40f417e8c9281eb40a402195ff208e03d47cc828b296641043548d6b1c3e055c0a286b5146103d602195ff054a0bc2079c2211d7e043c1108ebf2966410402195ff208e40a4354859b1f320a2c0e491b3053215d480f864b01e603d470f82011ffe17040f881ba81eb07ec07a41bb8576177412b87650fed03d635483c7028a178c3fd877f05e502de0188003043e2ecc8184075883202e2039c5bf0bbe1fd416582350fbd00d62e081f30bbe517c8ca4031806a01d403880312c423fb40398f8b028a03d47ee81bf1e8602dc0d5c04f005a16741e1958d01c6544a07acf8b028a00b42ce805103de19147f583c32c3e563205bc6451fd501ce03a807100623fb4001803504423ac402093471e8646b405c80b3012e1914027802d0b3a0e143088feb084e0f0c071958d0a8e1e8408e8705028601ca02bcf43011e0d041b880f4806300d403a80310006088402b8ec3016e043e15281c8816f010caff904d205600b403383851f36055c0a2828b091e02dc81082992c160bba05bc59d021d015e01a802d0062167400182210b5a0744a598eb91d3e1ea40a2826b054e0a6475b8ec8806b01d40188003044200d402b8de72966388a02bd4a9007a3b0c81595ff1ad6413415282991f3606ec810403580e2000c1108eb11c2600e49a3807100ea3fb400185fb0b3a00c41108eb10fc20f6c7f58403077a00e41c2837b03563d0c04780b700ae01fc0a98135025e3e2ca4d80351fba0e2c02982330f2e1d54378820901e60bd47f08261053a09a41358ff32a9e192437c41b7807241b405940b780ea01c47f680030bf6167401882211d621f841ee8d4107a2350c26a85c71e860f6c7f580392c42184431e85f322e23fc421a823b036e3e2c6d98201006a3f7405b85c30f2e1f6431241b78c2202e4059801b012e574409182a91fe61a9c65c407580620e14001822100e201d41de83c5078206dc19d8eb11c26010435e433b854a356c0238d6b1bce3884178c0b90166106c00d81230236094627991fc836f01d41e283bd0062000c1108071036e3e2c7058f931d3e00f46b58803010e020c33282991f3e36cc02c813309fe3e443548f8d05a607c415d8b74836f01d41e283bd0006088403881b71d621f8470941b780ea0f141c28003044206dc4d58251091e09442eb8d6b1bce386c354828b05e21ad462942f1894a151c05c42ef946246d451742519ad6389a0dbc075078a0ef4018800304420a9c0db8e2704a23b220dbc075078a0ef40018221036e386c75c8251807a1af20dbc031053209ac01a8075078a0ef42ce8003044206dc6f3808702863ada0dbc6a9091e010c0dd8e190106021c33280590266478c27981b71fed06ee24780350b3a0cecb13838e80eb00c400181bb00e9080602c939503ce020c09a9230837708841008251037646946b581cb0012379c2ba81e31d6603c60f980f0837709ac15282a71d3e3b240dd8eb884a308040d780430392200c8d982a50af609ac2eb83712c161ad49a380b91326304c128918122e6309c5864201835e175c11081ff0402010c0e48803236609ac152857b06e20cfcb0586b5268e26b41289181018a2cba128cf4f1e7a3d240ddc6a90375080610083711d7908061188239046e3acc763945d1d0d04060f98ff880eb000c11080711d6202e41fe807481eb562c17a820880eb184401885d700e2000c1108eb100ea3f7407a859d0bf60dc4b108fe72b161aac08080b30026078c2de85cf0bb63fc43fa87d90c4504060048027008200e40ef838b1f16384c15b879d028a07ec3bf82f081eb024402e80d728ba191c23680b880eb000c11085fb035601c42e0810104a2384c0f980f501e24654100823500e9094603880031fc6088475880390b8207c407a919503874d1c7a141018b8201c400182211d6200c42ce8027006a3e2c05c80b3268e0ff400d8f432c4207c48ca874f0ea61e643c983890bc21234354812305523fca07ac59d28c101de01c934680eb16741bd805103861fd43fb87fd059615cc37887990e0651c4240958d2a7e0e3403b807502560944343840109be0404075870d0e261edc07a843b0a120df425b41c38b3a177a078c5c1078a) (ReplayFast.packedGroup 6 0x28843f145f18be64baa0c5c05717da28949c685f117e62ef40c58bc9176e04ac5a995250ef21bfc1c489848c0f0b7440a418b89ca1a448eb8a8317b22fac29b86070cc22bfc0c586488cc301bc5a946078d222a0c1678361027a4ffc8e086068c9304a490a81490cb21c7490c8e7926de2fa45e84625a3f205222f8c05717e6015c5f68a25271a2d4c2f885f317b201bc1718a910a7604140a387210fce1fbc4c245f1944a17c45a94617825654922f8c2e304d62a4408285f109e21aec3488bc902560e3438e877310162eda2f8c2cf0be1184e3b7871e8c0f493435a869106c20b5446082cf037e06622fdc2d9284917c608f8f928adf386ca438ff889434064911902486b3160434d826705a10cee01d92f284af197c16d877080eb047c7e1405797da01d402b418b820e2a4203ac537091a062c5e4807506762894167825715fe0d9490d93e117a22edc930834517de0b848134257867628944c2848d0a6e062c5e4812b04ae1a043428e8317de2f448ea834702ce2f642328bb48677123429b818b00ea2f2446388c901322c4457f8bef0d0a261412bc25717a248b430f862f176e15545f383512a81095e09684d908fe152c1a3816726322ed439c845d08c61bdc5f3951517bd062e46388c923961a641b18bd10dca1b845db861f0c5e14c45f3898508ba03240c5809915fe0d2caa0418b944a0b3c40491db15fd01d6246853700ea2f240c5833f1d0646748df8bb70d022fbc1678b531a5a261416f835915fd062e5e4848d0a6e01d432c88c711922f440c586710b5e16a45f7825715fe02645128a9105c249b212bc12d068e059c19d8257176d0ceeab1864684af0d1c30f862f04ae2f9a0c5c48d0a6e01d446388c9031619dc9a085810c9a1a4cac093df0dc21b7c5f38aff06862edc30f8257819655044c2418b918e23243469299104647541a18365144a062c57f4075918e23245de867b0d1a46748ea8bd1176e2f6403a8bc92ad20d1412b867d0b021614326958127be4cb45f38aff0c3e116409693a284af46745e8824f0d1a56ac51282cf0be101d634691d517b22edc8ce8bd1118e23241b1859b26122f0c2f6862f144a2f9c22c88090add015e46488c717d62a4412b91cb0d324ddc1b18bd10dca1b845f786c30b3618ac3178bb717ce015c33a8bbd26420d041988b532346261417280c91edd015e12b83630d321b944648beb118e18bc5f3859b0dc214b428e861f17da0cec2d585a70bde18ec8fe842717b213cc5ef807500ae289219dc2570d3223245f588c726ee57045db83630dca18ac37086c317de472c5e88a9106762ef49908341066245148d190d7221a08dc7b7433b84ae0d8c34c86e511922fac46393770dc214c428e8bef0942582c0d283630d3204f416a945d0335095e5f68a9117920cec57f88c711920264512825713090cee5e48beb0bf6181c19d8bbd17922a445e883410662456c1278bef20361a34460866904c5181e5488bed17d614ec4c28607144a095e12b8b528c0f2d2c5f784e3022e36cc3098e83276e1f8a2fdca9117da058c5e4853b17d617ec3038b4b022e2fbc27189850c261f8c73c86ea8c271fbc2ae8bd908c61e3c5ef460797d62f242fd84f3118e23245de928f15222fb45f784e322b62f444c2922d0c5e2edc5f3845d0bc117ee0c181a48be30b6480c45e38a72550a2f0c53b02c64cbc92d45dda3f248722dfc02d2a7d166e1b193090c564c1a2b9c63d1b0115be2b7868d0d6a1aec32c84fb09e20b3c9f0889911362bd457d8b5312a611948c1952f15e22bbc1b192988adf1a344f885730d7613c416793e0831704a42b794ab03162ec4062897a8ae7217442d95ba8adf39e43f187390e4213945a9897d029e0b745e087ef12f1142624f84b78ce6046a255c019004605046de449b86c60b52076c06b0756032422d80ed24d210f2240c68d09f617ac35d44679cc6391c11d8e00884346741a0441faa7a38f2209c2b703aa0b5c12783d5215510060c287e307d312b42ae43dd8d1a36049bd86e087b71a34acc8e7687af0e1c8e143d58aae524cafb937480af14e402b43d180920e821d3d315244a0e3e2a182ce871b13945df438989ca0df6095952086b3491c9ec8d7686772d4c363921b06be1a5c5db8aff03aa0d447fe430b83c2524c2e886e485fb1cf498c42f38332065c269853127bd0bc600f802302e64e42177c47126850b2e1988756857316a433b85810be90ace231936284af14ec09584e52a421c843f3957f17be4a443f7845d17b253cc5f3420980d249ea0a6d1bb0299080628e92ac837701a40dd41d18342473a0ddc16722cd012e4d5804b2349043e272806908ba0324076870d0e261edc3f4941881eb14fc2f840f38a824d3a066c47317cd02de0b193c88127153422d806b0e2d023e255922e80eb01d422c8bdc80eb2f5c22a8bd480e314e42ae4057a9f24cd201ac6212a8d00c62398bda8053555c06c40038c2201c40018221006202dcb0e96211fd200a475880451a8635042fd934700ea0d0402b8feb05ea0dc43ac8fe72b161e4405c80b30842104c8ab8569061a1b1c3658fe105720d6436a8ff1011e18f47f693b90069023e166923d0b9e112431a4079811e08ec21a80cd041100a613580710006088405b8eb100623fa402296210c2258746a18d4100f21a7c05c80b30842)) (q (ReplayFast.packedGroup 6 0x1c0433080cd09ce27742a080a9238601b45a9440b80ae102c38591890eaa06844f847559a5e015a385c7010cc20334273870b00ae4c6c29a8a9117d6124c3d994908e17116c3808661075603342738a1f13ba361405486a526a91c0602b87551436151423c870a8817198402b840b0ebe1d54380475fa6ae1ee43d885e529222f34547440b80ae4624276929b0a86116c330875f26ae4c6c3dc840b13b9198602b83850cc246242a1929b15da114407e876526361d9c3b889dd0e4e24ba3b8c0570cc246240668767070a2bb407e929b08a2139c9eb89848ecf068457f476580ae0e143308aed01fa4a6c27691890ebf1d5422883ab019a139c02b81a1242e286c57b930112fd198602b87590cc22a3c1c382cf24ee2a2a3acc755070e2faa3aac0570346015c919874b8a8a2f7a330c0570cc2287c1c38701859e49dc50d466197d61984380845b13091c0606686f1820e14fc27386f124d61aac3528147237653b2378c7a70f5a179438092968da714fc27492b32be918de6fb92c71e59033631b8bef0da61bc406646f382ba1ab602a948a819b015c95b8451231213dc90b86fb17be2a445ec898517d603345128d8701521ab2378c0570da6067c51246d38da6015c27b92170df62f7c5488bd9130a2fac23086f08da7015c0d091888d5b19641c384db26a918de5f78aff00ae13dc31b921717bd0636063818c8a1b142c37b850d26c918de4c286f30a9e015c31b81290e961ab42a1929b08a21d540639225151213a41d587b51ba64b54369850d0ded1d5602b929b08e62a32356c74b0c6e04a40a18057059e2a3c95b86ad09be114454680c708f62a2403583ab070e4bea3a5c6f30c6e058c3a587372bce2eda3a5c0a907fa1cac6c6923b2bde0cb407e810500ae2fac5de85430ce63cca257c54102c6153c1f684571ba64d94a6b84af0e6e1b443d1463787fa015c37d86368e4f058c381d5e124751bee27b922508f617cc8ea85430d6a133c37d463797b20ff431b80b9152202a438140cd80ae033495b470387fa015c38181a31a5e4adc1e88ebf08e60e1c5f1470380ae2874239929b059e4ada356c0570d4311cc95b4637a6ae1efc39f87150f76031c1d586f319ce494402b86f30a9e27745438d2f2b4a2a3c542847f09b61556344812d0ded0e3e274921284032614356820100ae357435083a7071e1c0c2738727176e036431b85550e962874035916702c62a323a5c6a1071e1c9c02b8d5d04020e9c38186ad09ce2edc06c874b0c6f187c02b8af913e20eac22d80c900d610f47b98e010f7611e431b92d30f2a2bdc7bb8e8f08125372393c0571aba2bfca7f922d0d420e3c38182010e4e1d2e35087030402289439ec0c708b60eac09492ff243d1c9e50e8bc5179e04a498c9165243d1c0e02b86a1074e2f62350c20100ae35740d186f508e61c9c57f438f8c5e0e3a1e8c3d1258e055a100cb530d5a0b7c10094ff179108065a986a10d5a0b7c02b8d5d0d9e1bcc31f862f0dea15a4100873c8d5b1b3c3798bee8d43015c5db8b530d9e1bcc0d182cf253618fca7f86a1178e0b7451146a18d5a1a84a7f922d00ae357436786f3074e1c0c1c7873d0e9604b417080cb1432285cab3850b125d1cf602b83a70d5a1aac39e8a14871f015c8c8838f232211cc28e856b097e1b7a3a5cbc505c228723a4c0a91d0d1d1e35586a71f111cf63818bc1178a25e4094806b08b60f32393c0d90aaa3d2238dd40d279d1c2e02b929b059e15a2382c4e900d60f32381cafd23e227c237fc53f24891bce3798bf28df70f7c57585b50df51be6267868b25c11bce02b84f71192231cb09407b89b60e1c22983ab00f51bc6083806b179a52c4a1d46eb82c6207235ec00f29d64aea0c3c163075e2d340c342c582c602a43449159025a0d5439b87390e561ddca348d8d04ee0a0c162469b8d16499a0afc15f0655015e02b8bec8d2f04d4169835b0b451926327957c838b1474307418ba00207dc7ee407d826a52240ae405780ae062c9c68bf300fa071432484ff0cce1a1e322927903c119260e2845117b22d4c3228643176e261473b92790d6a2f240ea864909a626145ec84e11b664c9407e89b129162da401d80550d0e2bfc0c98a910166147c0b0852f101a10bc0548bde8d0f03147a24507818e505ca988506838b07144c246678d1e179c35d42a7854e26aa0e2cbd909c22d4c46388c909fe119403681c524ce1ad490c924b099e1a2c2eb85ed1792163c96f8be724d61e943af8bb70cc707541a986210192092a0e2cb5317b201b42328b5309fe2edc33185e70d5e190431e86670d0e522434b8bc903aa0d4c85890cb219a416c6be8d7f218e0b5c2cf805b06e2020c85f802703891a5e09a82d506ea5592343cb531d0238cc72e86d503d239d47208375268a0782333d4a90099198e5db8b5309fe39dc93c84d3098a132c5e4937503aa0d4c86490b1218e07dc1ba905b1ab6478a03ecb5300ae062c9c684ff077a47542f991d72aba133c3478bc917ce01f41ef8bb3176e07844c281d508ba432482d81f7216101f602b938d23aa0ef4aae8be723ae2f242f986b50d1e134c5a98bf30316114423b898517be198c8f1807d1ab6079c31f8bb703aa188483090b703ee4342331c539033a2a4457f8163025a0d5471a8dd28c93192429d8a908c9306743f78a9115fe) (q (ReplayFast.packedGroup 6 0x3e8a3afc7e300e11a5e0a68d5084cf213c34b819d2ae60bd4011858b04ce0adc13481731226161c00f858300321f1c3af821303ce035c31a80c911363d1c11a8f4491373db47bc82bb1ec11a5e34b8019003e0354489884f112a1ed40638011003e02cc01880a706663a4244cc03110c333d477d485f8f66230a2b9cd1b06e215ca34bc69706ee0bd4008801906820aa46d981571cee21762f980828d2f493435a83770d2d132e26586b690b709d442095b121fd210613a828521fd1ab633e86b48d2f13fc00880190be6020c0ae426789fe0bd4008858b0046006434b87c70d5a04d434891d724320b4404182670546056a356c583003222d40f386ac8f8f007c00c819d0262035c0cc46ad908205cc47189130022008c00f801901aa227c46580c708ba3dc47af953103de51ba34bc17312260044011801f00320d0c34b88e31082117435684d30262475444f850711bd1ab634b884102e6238c1a189130022008c00f80191a4623a4360885b0106333c23b88e10f46227c35680c924aa1f1a3d1c53907da11742a68167018e4ad4a8184a70f45216e22e84ff0022008c00f801902ba067444f850711be17cc683469789fe00442c18019026a1a448eb92190106078c34b815a90274cbc9ad480f850e40623dac0110046007c00c8d948e93248429d889482e705cc98d85451216244c0b981a32636147c17885450022008c00f8019016a03546ca86cd912a213c21bc0c70e910bc600f80190262035c0c94173896e2474489817310261b341f683fd002212dc011811d0aa60bd42a6801f08fe14f421b81a110f602d441b8165020e115c054923b1d5a1ca42af87d30d7e0bc221bc1730022008c00f80191b2a244c0b992b708a213dc40986cd0022008c1bf801f003235743da880f10b61f1c44b8349101620d40408889070e01ac21b814d1ce5216e6ae880f0a7a11fc1f6854d02ca041c3ea87c9179a202c48146cd87da12dc27b854d10de214c42b81651aba1ed4407887910c2223434488292bb6217a0b9c91302e6204a243c541102d05ce43b8023003e060c17a817307da059c2a9848710b6203c3668535102e213a42dc12902ce060c27b85530d1a216c255851d29fe158c30f845129ae213a42dc4f70aa61a3495684aa902f04a469348139012242a407c6c11251202e23d8cce8a130dfc008802309e2151c28491fc80e31154038480989ee485a403c06b087112de1bf801100462bb425b8d1e900b058c8fd925e8fbf1a443ef47fd8ce619823fdc4f3093d0e9e00880231aae0e9c09147f78a86345a3fac0a71d75198627986608fd73efc689827104f6420a3efc55309ee36f23edc7eb2c391f0e7bd83751e951efe0378e0c8f6b1a443da47b98c7a1aea3dac559027a36f23d9c16328124d6a291c5290a4613523d8d5750ab91eb619994c48f4f5104a8247a18a762ee23cfcf690d563d8a382c1290e091e7605680a713851e6678987978d563ce23c8c6d518710a9602382a523491dfe2db95368ef7011c8d94607822e1e3a0a6c35d06c2181c0d0931524ee4624356898917fa300c6028c090ef6289c095806b0efe13dc60682e1029a041c551477fa4ee30148c48c090a7a4c54601838709b615ac54b84730152470c603477ba4ee30148c48c090a7a4c54601838709b604c43bd84f9152e11cc0ae80a9180e019c8e1414d89b605345e647718246002484846ad8c0e068498a877102624c6c82e84f90a3e057435681928eeb02b4055894288730eac1c383ed29ba49cc21c4771932a181c0d0918924ee4c543b88a2d0eea2a846098c1d185a1de60b284e9070e02a408388108eeb2a8c2758165185e041ca6847718c0e068495b86450c0e06848c7851f09ee4adc23987710cce147428d927706ba1aec26981932b960dc431f8643176e02e4ab88cf50c1e3bec4d585b7236600448f947718c0e06848c7851f262a13dc95b8473010e14641b08559249a1adc9ba81930d1655e4ad987710eab1d54501806b16b11dc670a8bfe8eab01a40368a288c0f30cc3af835d06ca303c3aa819d145a0d845ff8aa306ca1dc44ca8c390a761dd45fc86730c0d1dc64ca853b185e041c3038659237a2d8a303c12b0d6a2d8c2f986068ecf045c91b475f8ebe30cc1b287548ebf2a8c4ca875f06e20d843b3813109fe05745f2803b00620ccc0538ebb268e56223b3cb6317fe28b416e90250ecb0ccc018475f86ba303a303c60718291d6616c81051f25073693281cc8eab523461c41a98352170c0ee474b874a10aa385c3630d32120437047018256093c8f04661822e128a205c1172be10f3633991b8877b509c80e43a7867e573a02bc4730ad500c6018805717b20e9c066c1a3262900c602b80cd00620ef40a18be729020b3a1dec03100ae068c5124031952200c438083fd00ae46241de8a250eb226141e880a9079702e475f403180620f3402b8a91019a2f9c2a28473130a02e41e543cd8e96015a1e5c46124e900c602b9189019a0ef42b492770f9a02e40188a8d13022f8c054838700d6379c9638ebe840301ac2738129079a1aac39e40cd87560334273820100ae1984205898508b601ac1e587a51cf21edc97b870b24ee2edc064843d087218841f68be08e171d9c02b440b930a1c0420580fd0e16198406684e700ae4c6c0d1853502ae2a4403392408e17) (ReplayFast.packedGroup 6 0x467464740a58a7e029408581788103020405a949d10be0d7c8e585830176060c489801f003203fc47180dd03ce234406583511ebe075445d40ff810202d4a4e885f245a187c44a80bb122605cc427400781fe001a05ac58b0af6020434f83a70cee1fdc05d889512260dfc57680fd0e8a02d494d84510da613ac3a483ed0e4e211441e83ab019637443e346d382c620cc3818868874f02d41bf8d1f123a0dfc68f889510be244c04080bb0da60e9c2a6847f09ba240c1d588e70d0a04b43e886f70f8a1ce4929915911b6503c49446d38da61d1448546d386fe347c1fe86d28e93211c43488f90a13116c9eb40bb90be142405d89208da721dc4278895123a242c48188b508ae0eac1c386d28a13142445846fd8c8615aa05dc0bb116112de8fe82ab093d12a614f82a1094903561bf80110046046ca2884a2817702ec47b80810dd224a41ae816d003e006497a84d301ae066a05ac4f506fe00441c08019262a11ec1f081a300fd020604087b5016a217c25489251226467444b816301aa2024405890d0dfa24141d58dd310a10356093812d0fbe23a205ac85f096e02d428f851d06ee0dd42c3801f04220c9a05ac4a9096e004400f8545016a006404080d5124a1b3c489875f0c421d2441e843710fd1d7e48985870af6201c30e875e900f161c2c186348ebf0dfc7a6904f208a3b1c0638409108d1bf627b837f00220e0400c8451256e068c47086fd108e116c47c46fd88ae114c42244b7924a12a4489931b096e1bf44e5886f0252202444784af120d1bf649284a909ee158c228931b12261bf4429883509be031c3af888b1016201c44446fd909e058c2548925263613dc2b1845112261d7c48586fd01521ca4af788768ebf12a440489248e932024467472382c60622378c3550d1220b48ac4081924a020440588090176244c0088023003e00640d095ed239a11443788835110e222c44488830e2234b426d80bf100e214a378c1a1239a004400f8809016a202c05d837f0a1223b442188eb26a623ba284c01f0032035c38840818102224405d88f306ba34b44258011003e231405980a70e924b7426981270982020444888731096249448991d511fa116c03586f10e46142448a4749803e006406b44a98102248221fc4e1266a1edc3af4081924a02ec489884f010210fc30f891310f61ed221fc45d0b0e162c2c1857b116223dca998929087e234a040c0811216217c6968877109e14e425488e7056622fa343c4fb07c912a600f801910cd10fe065862106ae12a421f4081909e244c492885f0ab6007c00c808110ae03548ce88610e9221e4063845d0b0621644828507104e0d0c093812d11d21a4460882d50d0e349243cc8611226216443c887b82e6225243cc45d0daa141c48148618f6a215e696885e810321dc49288570032217c040801f10c2219e06b836690c3244c284885f0102239c272845d0ab61d242ae87e70e421f8c2a680110046007c00c812b10c2220c444847f075657a43e88689112d21862728861020e2472430c12b2a420e3c45b485790b22492040c55b12261d24284885909ca11742ae87e31cf20044011811d0ab6069400c808110ae04a49b2882702c6222242bc8a710f622b4035885690bf02ec47b485988ee333a42bc1071c1520ee06595e4906f151c61247b989fe1ee23e3c12902c64e22388c16d25c5100609480c708ba12a4a7d41738a76058c22e80c709521ef420040bb82e602ec49242138a76491205dc21301762482378c84b10e6004400c808108fa23f40358df68427213c44a82131226117443b82f1918600c2109c0bb1242244c427821305e21bc443d834b10fd1bc6178845d09c614ec2ae87e30de222c41a393170d32239a378c6e912510bc622e84e3112a14ec2ae87e32a3622c2109c84f033a0bc43e3819d05ea244c2c3801f0b0600640a683610192079c10980d70c6a1b367a28f47046a3d32178c01f00320bc22d1c3651ad90bc61b280d705e502ee008801f0176068c93b80b512164c6c28f81a31226007c00c82f101aa1b3445840bb8176244c2a689530e8a168c429885710d2219c41981650a8235740d083ed10f24624360886f08fe0e1c46345a392a6004400c80810e8a007c05a80bb1226168c37881a110f620dc06a88a700d602a444e8de48de3004400c808106fe008c00f9189023a1bc44448883106a0e1c0358e1e8de31bc44e591c911f51bc61bf81071f323a7c1c380a91089168e44588a911f2211c0d0806b08b646243788906817702ec3a28011003e02d44a9818305ea0dfc2c385830af600641ba837710b2084c8d981e302521c445768d1f01fa168c30e82cd10c2232c43e885f10751c46008857b23660bd42c3801f042602ec1bb8745016a0b3c30e88608177059c0c189130022008c93b93152312047405d871110b204a44bd81071112222c93e883492f73a7c4bcd611006102ee93b80ba913b032444e495386fe00441c0801909ea11ec470492f8a8e345a470c07f07c106ee27582e90375237e065936c91932bb46ad8d1e918f4d44a48474580220e0c00f8545242e11d423c84ed01664cca133c36d0e8a04f4ac14173909e099c48981730062117443b88951187059429d9291014e0ccca1848b590ee01ac481417382e6248244fc3771d79226e0b3931e8fd71fac7df827304fa)))) (q (q (ReplayFast.packedGroup 6 0x142c58f85311ada28cc6ae8c59133a1d94625852d03811d9636386a3188d1c26a7f8181933a14c46b68a331aba316429d86c30a3a310c09581811b0231749e88709102a1c8462587e72afe4a8c626845d08d23142384cc5d2596212c985888f18950606621899d0d8e311c0c0834517f1060636c85311ada28cc3638c4703021e9c0cd84c111b2236c1bb876518ba1c249264765a7a21d9488647a79aba31642988d6d1466060436386c304c6236446d8c47017e45a41bb81971896120462e93d1221a512c88041978f4e171a0c0c53118861b1c3618263032e40740c0942e9113133c372450b9116312c55686c7188e14744ce850b263631642e388890fc5142e519899d1116312c55686c7188e142c62c86a388ca0bc2285c88b189628cc274899d00d604a444388d911b61b1c62394c118a2116c1d580c711364b5428586a311aa3172445c6c7188e2ab40b286bf0a3a222c23a84f5263631342b1899d1466150440b846f18a1223e07e8c5509de1652445cc590d8e311c4ce8aad0a7605940188333014e05f439488899cf24dac5fc4887955a26741a186c7188e2fe435f8365163e4dac441c7370f06376c01845c78a761fba1eec5a90d75064634686c30d8a14a428e8557023e53ac2788023118219bc2c786bb0b8e0f740c8897690ff47949fa46df8dbe430243dc4ed0b291fe609a93ad05a10dfe27985948047008c008837f023630923a7c131033e06523a1c233047643123a0d45d26111c662d985af0ffd0bf617e87888dbf07e482b45f989fe48622cfcb6506aa2b620d3c1a71bb115b669e8de3091e375a0d3cde30d5236ea019c52928f90016a8485de800300cc66a80011ab2131c25c80051ab634cc15388031b1e33ec0ba8d8b02b605144ed81ef03f635bc5e98d9a800b00cc6d38005000235640238da719aa130c26284b9176646cc6cb8d8b0b5a366c35c83e50d5207ec12940059b1600cc69984c70972056c0198cd5028a00046ac81af090a2ecc6cb848f141607bc0fd8d6f1b3616b42e580048067362c0008d59098a12e40d38d5b1b4e5294a5485751b361ae43548033174d069e6998d8b0002356424284c509725294a548bb30aea16dc6cd8d971b4e1ae424786a9173a00ce0f894891add00ae2cc81ed0b82177a002c6410c7a26d2000cd8b0002368c0d38d8f0c7221ec01840018c3e00046b785290a4e130c26284b9000a00ac22781bf1b3607dc36f86bb006500ae002861f000235bc29484c509721b7c01594890b96366c35d81f700671aac5d4402b834e363c30f8529098a1b7c01984c30a3212e466a802b03ea17e45cd8d9f0c8619044ba8d990ac60f9c22d845d170d001636a80051b250bde32286ba84a70f145c441a786ee3512019c26b050e0a241378d331b4e36241298d9b03ee095467d848b0ff200cc6cb81a719a90956020956e834f21a46cf82531b360f1411381a684a716a4aa24033890a122c01d82a30245009e242848b007621fa000c001000b0dd46a240018002167c2cc8d9f0c82366a000c0010e9e1d0c26284c703a60b541299585004e00ac0198cd51a66220c6a24001898a131c0e982d504a6364c15e81e9090a001438c874100024a9c0ec8d9b0ada561401b802b1b2e03e466a400183d2121400080512b0a561c66a85a51b3603e46cb425384d609bca938d88800b351400283771b1d00166c982bd098a131c0e982d503d214ac294848909160cb4140832704d2362417b825304aa0014ae94883890a122c43fc155023921f643d8d69043e356243dc225042e367a43ccd37028a337a2cec0e308061672439c78d1ab647f2437c461194121a62d795448033006400f80d28e6b1cd49b546dd899e1b7422348618786585a42dc09b01a51ffe3ff886115e63e941448fd684eb216c87f827490cf005400d80d290b756bc42d48618ffe2bcc14082851f51069e20481a68f830c6c676479b8f36028422582ef00aa026cab880871a5a034a3cdc839274a02849548b688b3b16741e1879b0f82469a42fcf1f211e089c8a3485981f6047242bd4c9018a5432429c53f2b7921462758f6a834f00dc0d3484b89d6565a03dc53d00f514262748508856714e4159450788b6141a179c36505e5211e09a95fa908b137cafa484389da564241ec6992b8116762ce958c906b1a34ad54833818e5502314c4df25550fde1fb8628905b00f4aa847f78a7655da306c3830fed0286050860c904f151c729481399ae0202407d1a30afe46da02fd5d900bd202e2a692948c6718cca7f480782e2392a3fbd51f01011f7e91095f88f8f2d346c647b58d1e172c73b475f8a76204a0d3c5a526c2069a3a4c14d06dd1d1683e86a521051c0e83e81f320a90e6e2a3839a857f0afc83946f78aee2b1a369d571041a05ac0cb458ba092102481f45839d4e3abc1398ea4874f128c2a4427b84f6203a12fc13d282105e653c81d5154d042e2678aea81bb13fc0ce9322811f0cc4127834702ce04b416c954b016e141404740bb939e2b4c0c181a50176323c06e8e7926d630ca06ec1630176323c198826b123e248439480b5197a13cc6c68cad01ba330c58893772ad231e407fcc3308262e8a06ecc8f04d61a7c8ad8c7906c62eb4a83825f275a480205dc18323960d7c8ce922d18f2330c3178c3305b64e8205ac7c50e52492492983311986) (ReplayFast.packedGroup 6 0x4a1c51c93e90176008c1c78a610d8e28fc05286db05b6049c516438f8176008c43a88770db2155c1c784558a62147427888c10d7617145dd438f8176008c05286c701aa297c1c793e914721b0c1318a3f0db6047c52c810d1f720d14516438f8d8e28fc0b2833110ea21dc36c86db0d861b149bb932114b2173c086858f09b239f432c951c817702ec31e8d1a81771b6c2988d6d01aa029436186c70d7e147405d81c102960e3c5948c7d18c2058c27183310eae31d41bf80fd075e1ca473c862f17fe237c0c0438f8d8e029406a86db0a6235b405d838f1662324c16d8c0f06a2409a1c7c6c7014a035436d85311ada02ec0e086c304c6093c9e5901d068a2c3a0a5cc8f168a330c0a58c788383211ca838bad01f603dea3b815681771b6c2988d6d01ee02ec5a240f78db614c46b6861f0d8e0e3c0e080f7021a2d0c220c173086503de36381c10c3e03dc220845519162d0c19883ae88ab1b1c0e0861f01ee11041f78455287a18bc6444455ab86197c1d783311925110639687c9086639fc3178cb8886718bc65a43ef89c6136465f41c1935e272c26c81c0871f1b6436d86c30d8e1afc28e837f01fa1fe41c789af12c2274c0a589a6871f187c36386bf01ee18bc0c0cc89197231cc5a0814b8662364207bc53b08ba05cc5988b4706620594271931d02f5035601186db0a3a4c6c43b887511aa1474011931b1aba27fc3638a3f02ca029419886c301ee28b449f936b0e6e1cac9248d8d02ee296452880a309da4a6c23580d481ef03f4086887b14b1008e3638023181e008c363814b191e357459888f511ee1b6c05280f711aa324a07bc12902c604141d6871d1cf24f344d740b58f6602dc64284e908ea320a011c14b0046247c49080a50db61b0c36380f7186602d465e937704c631e416c824f024f0d1488040b582ca0cc436c86db0d861b1c29884df249202d43968e790e4247a45df8b4518f204f40cd945d264103de0a5802301ee273a06ac6d90d8614b428e85570b2a0354a6d8455040a10ba07bc023029603dc3178cb681ef008c0a58165198613ac05283310eae32f41738181020a050c36d861f0a621afc2438481195a2d1407b84c109de066c65180bf00d657e492c814681ef1b6436d861f0d8614b4294851d0aae165406a94db073210bc05193f702ee046c39480f722be1edc26a80bf259d008e0a186d9014a1b0c28e855707de13b494d802310f603542ba94db0866049c6b983990965049e08286d90962150491f872d0e42049c65c84eb05ce497c6ae8b40824f11bc2208523024e0eb44e9838f194912c6a608ca8886714741f784ed0286008c361887b01aa536c2ba81810db2187c05286bf0aae10cc22a8205090e12cc6ae84b0896713b429685290a3a11d421793f70236005407b935889632cec24089c0890f05942a0880b0e5248fa240c12902ca1ef4a6b87290a0648fa22ac5750a5214749fe91fd002a03dc1cb935881ab1474a0580d50db21b0c33c920327fa173407b852280470fbc94d8165014a050c36186bf0a3a008c6b2866f1aba120422a847923ce2424457848710991206237863108d61af222ac10516822444047937718e510f604789a687df060405286d90db61b0c363851d07de11548c7856727c210f222ac51d0d8e1b0c05286db0db206041f7856102ca0cc436c86db1aba10f422a891d1232235222acd5d0286155c26f9249103a1cb432c87950e42474c3598bbf095623942eb85eb18d247141e7443d887a070426f89ca887b059419881050c3e1afc21e845508ea11bc2408cb516861c9c65544818a7e137c3ab9249197232bc405872888ab05941988ca1194a137c3ab443d82ca0cc4274843d16861d5c5a3443d82ca0cc40828129071e1c7438f8e790e5647a49248c2e87df050c08f81050ac6135c27a84f7038219ec7e38fd905ce0b641398289194a31f47dd8fa700d64c84416802e875b0b9ca0342cb89be0594165418188a2052c052810502861b6c3178181196e30a46ae929b1682036442b811f06963d020c0c451014a052c28e818109d2116c4e792c3253607060b2833113a61d5c4e5418188a2052c05281c10302115c4e741c188a214746ae922525864a6c0e08ca524de32820c0c8130d8614b428e891f195a060465141c18a3a2d149128b3708b625820a5c6db014a1b0c36385310a5a1afc28e853b038218bc040814b024e12c4094819b115e2d0459891e7247e05943d087292a92114422c8b3b270e2cda0a5c0a50c5e052c92182e3173202940a5924305ce1e8422c862f0102117436d85fb07dd052e31786c71912303c21e814b075910f606489ae87df0fbc4dd848113a50fbeaec88e4875b1b1c4d741c18d8e070431783ad0f4226ba1d6c08103821b0c296851d08a221344e391e708b211544dd93871381070605f862f0297187c361852d0a3a02040a5845108ca11742318c9d122232a40c0d38723cd052e04084e5020a1b1c94887a10fc61f9c47a8c890f6e1c84afc843d071a320c2598c610e16052c1738c92814b1b1c29886bf0aae311c46b8aad11b623640b288870a162c7c6b68d5d1466316429d899d03021a6409e819b017e1c2430f876518961c2c62e81c118a2117494887e30fca1edc405872b0bca10f421d83a9075a0fbc40c8c55014a18a4422865b0cba1f5a0e0caad110e)) (q (ReplayFast.packedGroup 6 0x47542f9810a888b029c92743e9829a35b20c2c70d0e2639e43f483e90309110e363832a887f047c42c82ae887b0844050929f02e214ca209d1570e0d0f7687086a521b90ebe2628444875b0d7419f8378871f45ec5e6437f8136035a191c63d0c7e0f9a181c0031d8a404c10c8fee85fb13c426a42db8b163b02165c67523fd093e581824f16250b063ff93ad04e90a5636186c510fd095e9a3800927e5093e1a3834b17e908261a380f4838300249784139820a0b8c10440ff8e6a171a06ac165169e4daa05ac4ff0ccd029636f8e3c811f002c96d40198702020400c862f089d02161b181c129fd008e07f869901aa1b0c36393210046224c44a852d0a3a53fc2e79307011e16d42d780850c7e109a042c023010a023c33d851d0d861b1c29680b501aa03fc34c80a513de2b541738893112a4c84a7f85cf260e16d42d485af02724eb42ca84ef158621ec5698ac90c3e18bc21f8aca82732b54168923d098204e42ca811b27ee45f421783e515922b0ca1f85d91501023e011808515aa03fc34c80d5016a27bc052851d011e0b44260813927fa047c0a58acc811f03fc34c80d50d861b1c990916b002a023a0a5c2e70212197c7e7408581fe1a6406a8023016a27bc4498895014a1b0c3638d8126ee1c2c990811f159a2b0c2e78109260e052cad3916b002a0034540808505c61efa0c8c3dd2431052e26083dd249903fe06a8023016a27bc3638abd014a1b0c1318ab705b2093c07f814b1b021a3444988950aae115207fc0a5004602d436386c304c62af455b824f032227bc56a80ff15a6152c34282d9025603544a88257097e13bc3728ac3102a119403585010e2e18bc565425780461b1c55e86c304c62adc052824f016a27bc56a81910d0a04ac28e859501fa0eb438e87730e020d14551419193de2adc16c814b823e2cac56640ff80462adc3638abd014a35748ad8a7481ab008c35f80a50d8e2af405a89ef06861b6c361836304c62adc551836514ea059c12782d924221cdc39c87830eee0c0c1608235220902d601186c7157a029436185310b4629d405a836304c62adc551915b15aa13fc2098a80816b008c44a889301aa14c42d18a75014a1b1c05a8ad5157a456c55b40d58d86360468d88350c0902d6011851d0a62168c44988950d8e2af405286c30d32541c3fc8bad2a722b541bf867b159a197c4a88a751546219c1a593ba811f51d4a7f40238a62023c2d1808f0046029405a86c30d8e1afc28e94ff2636098c0a58c79191e13fc07f40b5814a1b0c36380b501aa0d8c13186c716620d8c594824f06620dd41b8901a81ab029436380b51662023c01186c30a3a36045a380d504c62ca412b8b4306fe04540188341234a557c57441898b5616a48fe40d59b022d1c27186c71662059419886c30a3a1a6409a82d1275a0dfc3ab8b42816b023c01180a529fe06240b186c70a5a1afc06a87291cf202d40c880bb06962ffa0c8cc6124b6303a06ac6c70a3a1afc3618d8101a9062636186c70a5a1afc28e834306c602d406a818911ca239c1ed41898d8e1afc05d88f711ea0f6a06ac0d503030cd401840d582c60ebc92480fd06fe32fc6458d9118e902d60b1853b0e521cac73c87e50e464d6c95280bf095a2ffc2ae80cb08a25352047c08f0312035401180a50302139429d81050d8e0d0c1b180b5016e207c16c93dc830336040c082e705c62e9a0c0c4e5020a1b1ca7f80b5025202dc9218c6106a2303a05acb310bf62ca2047c189014a035408280230d8e02d46478b45011e53fc63c40b58312029406a810500461b1c35f94ff03220cc45988c61135e058c09482d9016a0d0c6c082db10a21c7473c818526ca02fc9868180816b04a405a41918596008ca7f8189014a03540828557052a1a346c084f706e612ac0c886bb1f820b644729598852b53fc08286c70d7e0b6c27582e706ea1b9414a81630252497c38e8e79030a02fc986818126ca10f44d7429585ce13ac08286c50d8e22bc4588b31165225849138165049e2efc12b871f16861cac3b78d8d052a2cec32c94be85b704146498b47011e31f2165c02329fe062406a80a50a3a463c8c48567023e19ec25f84d70dca0d0c16582e705b231f2165c105016e570c7e7418981aa3574052802303120d943638c8f1b02330c1658cbd0662247c49081050d8a14b428e94ff0dca4fd463c84bf29b6212c38f872b247e05dc3fb80a3073210ba0c4c6c70a760624395923f05b61f9c390838d2a010b6e1b286c70a5a4a4422886e5099e111ca7a41898e3e1f941c6929108a214b41b294ff0dca133c223812798e611744d340d58046029406a89ff1aba297c29d8127147206243f28d5d14be0d946c08a6109c614b42ae84510dca133c2238a5708ba24fa0c4c6c7147e03544ff83651b02298412b8a591aba297c29d816506621b0c28e872b02f603f42ca84bf0dc9049e01194fe81ab1b1c51f86bf29fe28e405dc34705fa0c8a011c0a50d8e1afc01180bb147e059406a89ff0c5e295c51680cb0696062439b87831bc200c206ac02301aa02ec52f838f14c2138c29d86c7147e0594052833110ea21dc36d861f0d8614b428e812704c645ac9d6915f127e02fc3ab8a590b2a13bc52685c70fc61f943db872b2bf205f46c68a57014629443198443073210a2093c0bb00461b6436d80a50d8e) (q (ReplayFast.packedGroup 6 0xebe22b880a85e3058c0b28b2c81d72b340758a58824b0b8c09240eb85e203dc6558549197a03ac1d789cb0152118cabf87ed0e2a224463a82b3173d22463f4836723ae02fca7e8ca081d732f407b8cab139602a4231957f0fda1c54075952d1685223e296852f06490bc65668c8b197a03dc6558a591396118c178488786fa4e6430b487f80464ab224dc16529d103de1fe849b10fe4d7465e408581ee021243fc88724ee21fa445cca1111632d23efd5db0c4203243ef488790fe11d40d089cb1012221c65a8a5916863284445c201197d221e90b84bd08f211d42a283f1110746346ea9347266521fe1fe849b197921ee21581b707c521ce340885985be0b1a387c1ff06010a5614a8d2a81df1c3c0774815aa9a4cb224dc0b71599066e28e852d085102de0cd80b7102a32aa07bc1350d32126c1b18bad261246c414d80f690a31a8c5a6936a902b20544288131033a477c48c84cf2706020404c4851902a2d0c42883632612110630f84411395214629d87ad0e6e1cac41a89ca908f1cdc39588358d4600c240ac8150fd120b617a80310c661af60ff86bc902b20b40ce81310a760bd406e8ce518ea272c01886330cba1a8c05387291d6a1e040ff8814905b1fa441691d713962d0c07fcca101fe30ba416c62b18ea2d0c98c87370f0600c44198815905a30c23d6cc7526322d0a351c1650f5918ae3608cc08337205405b8c2f14b21a8c34c836326121b8431586bf0a6220d45a1813d0936468c0cd4835a3d20d2c44146a38fd2475c65086a313951dc61b1877090670d146ed4815816e32ac41987e918ea29644e5853b025632fc1708815194253cc65a845d05e120ce05b89cb02ca14ec419868d23aa00c419980a702fa1cac3f285c7194120ce63a89cb02ca14ec0188333014e05f43948781198220b636083491bb630ba05bcacd016e322a40fd37d2bcd100630c959281cf16b42db86b8816f32ac05b840101ce20668e587e888035694073cd2d01ce1fa4916861f0c5e2d0c12e89cb106632d212ecc7506a230ba073d19d198234b429d8c751686456439d8e790e261f8c61789cb0fde0314650810b00ce039c0538030816f2b346458401016e09748e58cc084bb04f41b386cf0fd20d6c34895a705aa040e8d181bf0aea097435a40b7880202dc52c40078206001a3fcc1a506f102de1ad91cb0fd21a4405b926326de474435d813f29051fa666086e9197d02de8e58cc109ca2d0c62a8c2f020a0d5c05b82e3173d100620089cb1916330452c922d0c3e10cc617810f173d10062008c8b18ea296461783530fd20d744e58b9f05ba01a448794871cb51fa62ad81a48faf2db4aea4759a40e4752200c4010eb20eb4645475988021f5c645811f24361d623ebcc8b18ea0d741d68acd14b2047c62a81051f2e0d4c61747c7814e05da200c7c71982322c916861f0c5e272c3eb861f1686100421947d793d627ec0b98a548eb3296c63b8acf0eb2315a3e3c6cf1686534c9e18c75159a29649ad87390e42272c1c48b9e8f7f117446147a7814e0cd40be44458fda1c542224771a53212c21d7c6c7075d0bde0ca84d305ed080622d8200875f05b42ac836b25ea0ebc8b7475789ee49fa085c477021514e63ab85388edf1dbc3b8908b04523b5a3b8c225044e3c6a3b7cf372136088c8a0476583da38ea3abc78d096d04de8e781368a73503443993cf29cd103629c80ab08c6103239acaed08324a6a130c55904ca0984a93865527c91c9e0f690ac8e373aa47e982211f611c5e1108e608e1b39940f990b88e17147c194470980a217049f34707897a12fc2ea438187020e0c22380808e03111c2fec8390142112203cc5fd00f104760078021023a3cba2eec16302521774af746df8e6e1cacaf746db88be1d7a36cc28b1fe51b1612695a682ff043429f817f24a51b0e001902c8d7b000c80946b385ba243a32ec03900ee562232dcc3f188a1ba46204633841a55c404f81928b2345640b185908c6318c47d790e104fe434a318c6311f6609c486a4631851609cc7d646058e3647f22f5c34f01e91766348924d05a9173600d800d016501c6a65917700e1167e00594228b1704d4ad3430182ce0c0498c456f8dd22a7a291c38708be3582285c57525b1140e1b188468317140c0c58ff88a07140c81581e91fd9140e0f681f11fc514068128e1d03f640d2250c06905ba15ba12fc2cd0b9e097a0b5c05501b2035c0b58d6d20d9073e13b81cf0a0225b40068e5e839f09dcad686490af2073c1474279a312048a13bc27704f2406c2818281050a3f846ad902284f309bc139826d04e240ec7f28d5b1f2909de8129019094209dc13c8f931ab640ba281d01920360a0c7c8450192da4f3c146c28d204a3f941438f94851b14047f1828d1f25140614082831f150a3e9058501051e0a147f14501a05e0a047f9435995d22d8c1ab8baa84bf07840f1869929ed02ee05d8b6a826f04dc09e819904be0d648d144d795be51b2259c4b316aa2d5c1a48b64896712cc1a6834516f112ce5b7835316fd12c634680230dc112b656e859f16a912ae3e39158890f2b945b989cb170a2e3c5cb812d24e112060ce81312ab24a8205dca8116fa2ba45d18b77066217ec09680bb068e28443608187175604345cf88bf117a346c9468b1088d7098cab4865324cd1156abc87708217) (ReplayFast.packedGroup 6 0x67e3748b48830b067c0c248ed95aa528c56948eba6560f4c94d48e99be639bc2048e6880b7020c04384ff00b5169627b86ba8717373c6e1848f1a6d00de56c896516be2d6ca338b5c8057169401b838b2a1200aa471c1b3230a41da470c6090645001600285be815f16cca52408b811603841e084050b2e02ba46fc5b12605236e4a089db00d629ea46bc2bd254d0fee36383fa919f2a6c54e8453153113d603488ce818713d406141858262061246acc9118f60d1461a48d3931601bc4b248d1941a233e0358b86919701bc4db48c7927601b4524473d9282276c53e873d14f5231645d894b0196250a45dc0c5018e2a7245bcb37070e2d0a45ac0a7015a2702456ce9f1d7e123c76448a9a7e210ac21385272865229e0018f9c913b1734a6c489b800640da44bcf0520f2086486b4433a06e10cc7f248919e0a222e83c82272229128e4d584a3234921be2bc9602908f03eca0d4845a11e3c7c10c90ec90872d3c960483581fa041ca9180069033068c6724817a07208d4804480b8172151ca1047e9946a0e1c51b47d38a7e150465547b3820e0daa0d4c1a90ea506160c2922886770cec42147ad80d601b450943f987020fe22cec02d0b390646348819083771b1c0dd47a385423ed23b8c53f10890e6e279839a87ef11c41fb45c98d2217223a7c48d26751cfe2c095a280e707cc03946f98d1e1be2382c45b0e091c4e3c782a909391bee10388c88de7309c58680c9167d0ed618e85328177188405d411187ea1e3c1c8847702220ed2378c46311851bbe88b90d704763dba34bc6730d2d0e6e08a839a82df0c840b783268d2f493434b41898312495a35fd57922bd06260c486b48d2f19cc20581170ffa18541d186b48c57121441385470bfb4614962454d983e31b40ea8b948947081c6714397872e128a28acddb2766126a1b5c53f06d513562538728895f02a49af443989b6114c21c44a78a9a4cf21cec39d055d121e0b18165165d11bea338c8888d7481ca314457a69a54741cf444186da0b521c7c107071d10de054838e8867089c75d440f8be62c021c7c38f02ed0fbe89d908903da42fa1eac8090df50f3e20780b881df03bc351414982920394af743af8bae0f3a1ced25d05590db626a878b2b3d0dae7268bcc81b71a242a79159025a036a19bc39d084d0cae29f921d23762112191d19f04210bc634c836d16450bbe7ca9031091e40ea12ec6e50dc6134cac141cf89a64b720ddc36b02da0caa0d5ce59222a443c88881ab1edd065631e928480330e0c00c41938d6a179c2f68e0724064b920c2c51f032503fe228844a81ef48a428f874e81770324afc4007800e2b3201ac1a306f1001e01a8007017634b45a140c1a2ba03140c24035806a001c05d80f71956030407f919d18ea272c0dd8c55058a06520ddd19d18ea04b40b18cab0a8206542578c2f196a207c650847123dd065623180a918ea058c61880c506a2519207fc0bb006a1fa4220922c8183569440c4035800e02ec69680f7195632f40d186f508e6272c06080ff01b22d0c01a83790172073c21b8c4e806b272c00380bb1a5a036407b8cab01520cb401a80b9018a3a1a07fc1a301d74c5427c8d57268a00ec19b8082818303dc655800703461bd44e580a908e648cc28c931509f2154c05d8d2d175e02e43228eb91d864dd40dd81f11d6502ee6458165000e02ec07b8cab01d6030470880dd01fa019c4e580a908c603bc91d40c181d6001c05d80c10fd103ae00380bb033a04c465e92330a3e064c98a84f90de64172060c5a306ca14c4371862f0102246404c40bb9916001c07b8cab0176068c98a86f508e6272c0608b431982328465a935725da339a060c00703461bd44e5847309f2159c28e931501ee32ac9568b43194232d463a825d297902ee17880f7195615044e580bb0c562d0c6608cbd0aa20d3c23187a3196a030463a87ad025a1bc439f875f0c3e129c270851519420fac17740c18fd2475c07f40bb93960bc407b8cab0a82001c48e8919197a03ac27f8771104630bc63a83d50176030462a40eb88c62d0c1f795030aba10cc3f194ff1cf21eb2060c46b2ac100d658480f31845001e5668a5901d6001c07b8cab006a05b41ae81a10e22065498a84c1027615ac23989cb01524fcc88389391bcd00d607580f7195600d498a89cb0152030201ac375006906ee65589cb03762b940b184868377115c2308c98806b03dc65580eb000e02e401a837708e6272c05481bb1272021c4378df6837711cc91295df076217f49fd403581ee03ac05c8cab139602a406c80350df624e404381bb1bc900d607b80eb1956272c0038377075e13d491293fb0646330465a8035185d0c8e741922d099e4e948368322875f272c4458b428377215c5a140c1817224e406040c388de15aa060c0871bcd001e07b8cab01d6001c0d08a5919164c5465089cb08c201ac0608473196a357431581651982150406187291069030e2a781a107da0ebc3e986d50c421a5a060d27525a63882003c0f719561504075855b05e2245c48d8a5919162d0c09481bb0d3e1bbc4e5883101521afc65a94c108e633045f4834f0e761ecc389810518aa47bc650846100d603a406180c1000d1afe09483ed102e115ca6b86bf0c56187c99641bb8a82272c0dd8cb5298233044238be8837732fc06381bb173d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9761af825799e258320d5c375000a028c5d98965085600c456480f919e202840d58d4d04ae191c35a85b711c1095e18985ad0f5213240e687c10ce615220d5c7f5276903e600283750809028e01880051132252c0d580a3000a22640508031129610ac216854704ba276c12b80f916c5095e11f823d10be20e44ee40f992da03e420f40a3806200144a58899014606ae31f885f13d6276c4d8823f0f21028e002889904ae028c0d58d81233a50b20d5c031000a028c4ed8031000a252c0d5885f0c7a25b45124257806200144a5889904ba276c1d189b112a618f412b43a3a76a523c47680a7144208fc50f863d10bd0976018800513d506aeaeb86d5047e0e8c61040a393d600c2039c51d25f1011622e8cb8805707c44be4005800a0254a2a80b9275602cc97383fd0022011401c80730c8e02941e7841b14f64e6ca5a869d0aee161405188370d6a19f426482ad063a14cc0158cde814751fc05182b50ffe2d9a051c5850afe15dc0d9867926820ab4242831d0bf901ce0028095017202cc01c804525ce4eaca2a8645296a02842138547000e01cc6ea835d1a5a107c5408b631422041c7d58fd5047e3f42039c41f12e624545b187c311a500160028031008646cc2bc8803268e469405185cd11f201cc0d584510c7e1d0c91694ff154609a444d837504ba0ac40d280fd022e05dc003872b0fca4e1461941ab800a52cc5d98043268e200c8d98031275602e41fa88f900e6004c2bd81af084e14744798375046e1b845b184bf09a6133c474841910360f7c0d28b6902860f0c0d591451825106685f911103e244ea039ca31291d0016039863d0062001429c825792da2d8a002c0b907fa01dc9a380a5143a01140024073817200c420c864508da01cc12b87428833191c20c85f30fc200c450e8911268e375406e85990ea9244650e890d130a038c20f8972883300c4323838128ae10645028911122e00e414a80b30bde2da2502c0b9268e095c0228dd522da0d94af149118e86107c5b14419940a00c2039c0b90c8e11dc20c89110fc201ca4a9c953285a20e45144a7d8d7613ec0434a67a8ee53fca434405ac1a00c21d1c96d083e19141d1840514cd28a61af8a2913b9254e916957112a529eea2a922d296921e643c8db094f300e48494a67a8a64442532ce491c7a399c95e8e5494b7435c88a821b20f129669df8262883f296420f90ac94b329640f5953d20f1296671781e91cb1295644c8a5513ba523c9da8a1315c5295602e837e9493055404345398a7208da520c9ad0c8e11b420c80f1122226141e28a13146b2d645c180c912d128c648b8236805735d46af8dc31b8a0f140154a05a91e1666343853986ea1f6a002c9ad0a7224442cc85c1078a00124b6c96d140a444c0f4908a945f423c10d90ec943725ac5c0806b141124c62ba81e2921739ac6f980e11c05234e48590be8eab1d54469893081e301749f94073935a14e40788073078a39ba078c0f1142b286c7174911922244da48cd14121d2088478d4405923244dc48c8404846f08dc50a48e9a26a42f40f8910e809b0f8c4748c970786013489d43c387820f0c736404d809a07cc85f4a29847a276a512c0310c7e25cc510cb95144202ac78c4a2388c2118c5c34a21972a118c5d1491b9236287c0708f8103da3d5a50fced103da3c6a2ccc5930b3242324d6c9ad228108de11b8f5d04623d9211bc23d046e428a50ece2f1cde286e10d8e489433285c83a82711f49285e13782871f6d28567bd90bb0466438a502ca0512d92436486913c9427284c8458e2f03f641e2509ca1303ea07dc7364a13a22607e472c4a0da28643a411d8f809417438c842821b225d28160f881ed20f124ee49d8ee2940746dc6ea94b693f7468c6ea8575236525de0f081df0aea00248d949059e3e3b8c11a8ef091d325dc47489052185205e3438375102d259648c913d12ca3c72202c4051e3927c689b8f1704424392474c97711d207cc8a084091e35023685190c31dc6023485e497da1ae3c1488a808d221d02964be80a493d70dd421949dd9f063a441138f5693b7421489789b7844e3c524dac1df03c2004c6b349539276254c113914704823e0a4d8d16f2a9a1b8a40ad5331029252e4a590c28a7314e486149ada116086c874497d92fa07b40f98e2e80e7451c8a0908d21d639bc861859900e5262642b8b0e930b3e0c4c0cf5704363d924bfce491ce208ec701497da11639b40f590c085fb121417e4977a26a39a40f990bc902f205c7fd468792ee1a1c862823121d925de8719131046a42ea019c0330aae4c2437284bf26e925b6860905703ee42b2343c23f0472428a23ec44f0d0e11f24b2c405226d254e84782411ead252e771822720ad24ee78f82411d2124e689e891da112089c78c491b9dc603847ae4919a266101c2018f16922f0dd444d47c38f863e140718e70922b42fc71e80e31eb91f0e11f82410f851d0e3a190c5214608ec7ae4743922a1d0c11a8f84922b43b41208f64922730644c6845d18352446843821b21c92436873821b2111242e89f82411efd14e682b821b214513b62768538920f2a0455181d5156d15be550856f154924162048ee291fb19a4460473d8e7a299247dd1890cf923e6a5991a5236619c435a48f3913600c2477c013042117d62e285ad0be922ee53388bb1285) (ReplayFast.packedGroup 6 0x3e4216864100c600cc321818f000a10b4051864101f2018c4b994ff12ee284a031d47b276a190c50994b900c5063e1ba818e885b028c00280f90c82190c34f847d00c616646d094b914262d8c4bf842d0a42078c29cc5750a7111f64b989950c8200c42de897f141a11f40fc94b909c116f61ec8a128b333e0473680e3227515be1d987588a7315fc30e44e189c2423a23eca0d0dde07ec0fb897f08fa2114270cf5704764192216c3fd08460f0c89c8f7d0476439210ccf6504323d5a1f7c3ef1be5109e8728fb1091e43ba01fc08726ce13ec01f83de87df392410c8e2e8147028c07cc6390009028e051800501f2180c916929e8147001407c80a307b316cc8cb40a580264e02051c0f9000a516432183d90c36109c30181b3014a0fbc051815087df51ec9da83ef2736246a1ecc00501f2180c30e94590c86109c1d983d8814b03e400294590c86109c30180a512e64e6c03143d9a8f602941f783d912364ed2051c01f014641b2202c35b253d0f6604a922a81f303e400280af084e001407c8405297216cc0d78643236650741c0800900161ad490783d901ae1be496f85d523e5109e320800488373aa478b848f1e410ede22386dd076e4dc2202c00501f2190c1c085b3035e46cc004800b0836034c20283652825101607c80050b6646cc004800b083652e406980af0c8619045d983e30062109c0ce88170eaa10142b780a71be5109e20d80f9000a16cc8d980090016034ca0e93ff075a0de440b87488837001407c94b90c8602bc1ecc74300c626521d9c5af2b1d0bb68458f1b043243a2118d08521c6086478a420f883a02e207cc0f9102e2d8a0d5d6151d7500de08f8036831f109c70e40f9800a19044b640a3a40e39da03fc18f1c39018e07c890a800b00140d5820f0146451c6e48dcb000a06ac3ee89b5231620f4118864700c639bc02c9489212601fc2e883d9026a0db2118c80f1f0626d405094850c8a520c737913d01f2516c0098435041a27241ad86d5225d028e00281ab0146083e2e795552749028e00281ab00621f744da80a30462018a033c5750aee23bc0f1406380ce00140d589b5107a02843ee8031101e46ac8c589dd10be083c0f1801300c60bb4106420f800a06ac01891ab0fba462c42f880f13ba019c4da883d014215fc2e9820f05db113c1b3835b14aa276c93c91d704bb090c3aa40a3a356462c66e80a300b25224041807f09fa04d41d98d5f044e3402118c1ab000a203c4da87dd006246ac32294830026083411880a10896462c4ee885f123a03e41ad843513b6090c4c74231800a06aca4280312356106405141ab8356001420d889917a645045d9825d28ee18fc737913d078e08c212ec005083622644bb81ab21d62f4c323914700622ecc4f891411e3a11f4a7f8e6f078a09747c1805d234627ec2ba83612366512400582390daa035c2388c1684bb08ec06f8775131611dc4c641ab800a106c44c81ab28ee00c45d98bd3123209744f883c5046318fc4b2842b07c6325a0d5c41b0062001444c842d08fa097448c897729fe08c40f18009236616dc35a81ab03f651ea118c2b7006222645d989f1078a164c2ba85bd2366072c023826b0e3606ac118814505da56a42ed447da94a15d4a44442d883622645e98004883710640029475085a106c05c8031000a11f4323847714f22904737442d800a106c05c847d085a173c20c81e288fb4eac1018013126110b6323847714f200c45208a14884f3d2c071903283cf49e43da81e688370014a4184198012316a202c99313221ba44cb43fb812a4eaa1fac4e10db50f3e30a84d31ced0f0e1e296050b7d06ae0d58f0484bb37cc1108e4884631aaca2181ab8442435a0c7cebb01be3d2a07cc0f91e32037c7bf40f981ca038c74840a39c5e089c6f9408d807a4f3a02dc6af0d624a2402d4073a94a52a4026c5b70d6900de177800680573b8c78281ef1be50016002803101462ecc026863f0c8a00dc03989b1005501ce01b804d0c8a18fc0518bb3006200140398cf101420e8c04683790d6a483c2db82a12366529491a8009001610bc9ce818f08f902369da948f11da029c7718f15047e3c7a039cbb3006200ae48c8687011a00ac5b14037814600c4002837504ba0dd402686450c7e028c5d98031000a03e4236808100e633c4050835d085e280c2a382310d6a16dca528037127606ac053850112e506ae2808a80806f0dd41a18501006d01ce5d98073035e00c40d583f30d6a483c2db89ab0cd6163c90385d481f30134322863f01462ecc018800501f233c4050835d140608c435a920f08fa0e9e2db94a484634ed4a4788ed014e24ea0d5d3b5291e23b40538904809b028c5d981af000a10ac0d582310aae204c14a85770b6e16b4323862f009a33c41d182110d8e3a0c04f8cf9097e13141d383fa809b00c40518bb3000a27c41188813035606bc14a85ad0c8e18bc2bc8965085606bc1e1823701b255e40b595d505e20264134804d07c6286c53243c396c6244c20c4231835600140518bb312ca10ac0188ac9046233c41d192630a9a22d477143a3839646942bb93048463028c5d980050856259460f8ac9035600c44f8944904621a1c31e86b5123216dc4d582a10ce64de4a5291ef059a29941e28c9684634ed4a4780a71dc608c477841ab800a028c01883750356)) (q (ReplayFast.packedGroup 6 0x31e4a883ed01760ddc8c48007256e114417382f70a7a031c350847f0a9e2b0c4f78a751596136c8e383ab26ae2adc2aa87ba818f1a844f48ac114de2b148e384db018e0eac55a8689025a0d540c684b50a224b221f6c4390a7a02ec27b82f70a9e0b9c1bb92b708a24624003847f09be1a8422a8ac3299e2b2c03583ec887314f405d84f705ee153c1738377256e11448c4800708fe137c350845514da29c40358439019222ea22acac114de2b1409480c70c5a0eac34092d688a74a6c003443782c6210a216c7890e621a8a17bc0bb034213dc8c7851f2bda0dc417b43d38d462d348ac41898ce60f4c3398188881b0d5407a418989ee14f42a1818887a74a6c68f83d30d69053e16e806f0c2e4e640a7407b8cb201ea1f6c6250f4a5372173c3d5017505860a1806911b503c63608abc817703c405d89d281ef114c25387af22e903c605d89d7017603dc29e832d0d0627042a080f113964a6c8c48d2f08f611cc0d08373127e26ec4e3896109d60fb41d5812902c2267408282e7100905860b189c10a82153c19f89af006202e4360834f015a34149e940f181ee02ec29e89c10a82153c23f848d081a4c544dd81610cf64ef4a5d87c9085a13e402b80f1138e25841f687cb02c61b443ea442d933a1234216893e82c314f42469315299a26ec26e89c1065a0cfc4d7803101720594056829b127e13e437a805707a211440b089c6881b03dc05d81a30aca24fa0a5c11f0cf6052a14dc387020e1dc48bd933081ef254405dc0bb01870ddc8c440bb81762b54061853d195e068c27c832d01ee2d1c07980571971030e05d8ad5000e14f43e9832d0186001c3e98a61195e317408384df015205dc21b872d194a1c843e48bbf0c52124c63e8385053657240d0836123b24bf214dc107086e329407985bd28f232e2061c47f0a7a0cb419f8a61199232bc2068c930062126c0d086c102ca1de43948ca5094e030c65c40f1830a04c422a905c819b4c542398b3901e6327a05dc29b065a033407880070176068c27c856b07d20614098905d08e611521f4c0a908a2137498a847307ae03cc8848c5087af572445b9355168103360788007053602ec06681a309f215ac196847301ee32ec0798b48819b03c414d80070176033429e81a307a200c405c833f0152001c27c856b263614d423983d681ef0dc407b43d788fe3afc1c3946b193a1b040b284d5093502ee0d184f90ad6114498d851f0a7a32cc1eb8c4d24a64c5423987c5192e32a43db80bb07d2189459d43d7834613e42b5853d067e321498a8473192e32a42908c1e853703c429e8ac9034613e42b58451000e137405c803101564c5423994cf07a22b2c0b0cf090d4e4d52078c16101e202a4003832d05360f5c1ffc007221228ca1ebc0a9065a041c0bb91090e5a1c849d78b6a85370f5c14d8a6287af00c429e80f1067e001c23f816101521f4c14d8a3f0d8205941eb9315149a0e1c3588a5708e61d3a1ebca3f0d8206841eb851514590a6e01880f102c202a4003832d020e05dc39687c90c521a9c121832d01e2001c0b080a9020e05dc39687c90c521a9c0f38721275e068457440f195ae001c0b080f10cf6047c14d40f189ba153c29e833f13de2af405c80310d8202ac078931508f606841b98a7517d20d3c0b387371e4a3c1c44685e50d4e0ffa078cac3299e01ac23080f10c6e11cc56541618a7a32cc36d853d19560cb40b08163283e294462685eb067e32120b0c53d0db632ac1968a511676041c0d09315192e01ac357816123b631b4170824300611b6e29e8ac88d63129c3d794908d5f001c3e98107103a1a9c93d468780d651ca2a8c691026a0b4a286c0bb25da20ea273c3ab09ce154409686850a1a4b5233ccc4b04023142316d1f50e0918963de86d52a35177690c87ab0cb21bac00345db891a042403a45cf949a295c4ff8a3f0062116cae286a314721ca434c93168b7f2c7c9e881e68b7b058c094847c8b33068493b4565800e0cb40d089d70aca0cfc33d811f277a052c3758b1e8acb25842f589ae8a7b0ddc93b45218d061f7a270c96116862cdc59d8b4109ba02ac078447d89be1bfc083862481df029c077442d823e052a206cc9314c217ac5a343eb868e409a1ebca3f069e27fa14dcaad029627ba121c143014e3ae444e8f9283cf04a40b1853f020e47ec90e418f84b60b42080c29b05a103c629e83d681cb0ba405385dc8147028c6f840df9c36040481540a38e2e391a04ec44d089612f428d856480f301e4034806d149501e64dc806f127901dea948a0e80b31eb45c6404f809e01e2019c0331dee038c746403381be03947b340058146016401994890ba6521c00280af28ee51640df80bf0c22299c07c8643013a00c41b08077046205ac17688450daa18b433f83eb112e1aac66289d5081a32c204ec0d929860274223405980b200cc0029459014606fc0d886390c860e048d18c01006215d42bf85d30b36187433f80f101b22114681836104621b545098975174a11745cd406388c625a202cc0a3006600148d185d30afe16cc8d9800b28ba017430e86430cfe035a019c0330146521c3928005015e51dc53380f9291e4ed4a3d803100b2368420288ed014e3a4478a82431e3d016602c948328ee018a07cd4890ba20164a4181e714f9018e2708a0d03ee1bba019c0a3000a) (ReplayFast.packedGroup 6 0x4c7424d4071808a0cfc03d807113a6330c3788c9280e301142a0833f00f60cb4275814b139e213c4d7884d02ca126c038872d0e56271c39087e50c5e4a8ca7f845f134e26ec985884b07ee001c07e837127ea19d405b414b815a0cfc196814b08c655fc46187e50fda23dc47a872b0e2a36340bb816301fa041c598800706ca0a5433a80b70d0e320a0a5c0ad07fa02e403d891f12420ddc0a5859b18f20b8475c414b8296001c33a8ec90d4e3ae20a5c07b067e323c0b2807b065a041c1b5881d19461a9c35285ef1e1901160228030816f13bc1cb4045808a24fc0228a5114c20cfc05b853b09c628fc351872b0fca15742e3845d149a53cc52b40b780f6297a022c04513820ddc0bf80b713a503ce30d8477072617bc43d40b786e20cfc4d78165109a213c1968295029603cc05b85ef2c1220720bfc07b139d052e2a38557052a186c33a839923fa129425f88a90dca18ecb0540f3935e139429d817f0102059442689c713760a5422c855d0fca1cac0bd821301fa001c074c5470ed5011619f80f302960ddc0748045031a320423285c700d61fb438a95dc831b230c228845d08ca204c64d88ff07e218bca8b817f076e55c4609861b0d79011629d80a7065a1c4ca7980b7020e05dc39587e5008a4a8a074c53b014e0cfc19681e7031a11942e3806b11861f943f6872b0e2a05f40748163017e0bcc598418d831a320c481890107e218bca8b846d02fe0edcab8861b0d7a30520f3c0a7065a1c4c05b810702ee1cb43e486290d4e090a0c6cc830f7e32720bfc62f11124e0a0a5c0b906ee32bc05382cf1d7103ce03d80f319860ddc19f807b191e247c490816502fe328c035818d0296151c7218675073232dc8fe820127c22d120c6c07b065a001c2de847d168a04ac3f88c7882ff01ec19f8c8f02ca0cb438980070a7e041c37f8c3301aa1cb45a287210fe24c2c63c414b86e20a52079c07b1959031e526820918d102a60b19249169a1c8a03dc031015201ec210807b01525304063832d03ce0d040c680f302c602b46ae814b1a5e068c00386f502fe001c1f4899c8297058c0568023255a35740a5800702fe16fc1ff414b829648b20c6c0a91aba2d1c06381e7015a02a46ae807b298214f41968341245a097c0c68d2f0346001c98a86f509ba11441eb418d815a35744fa91090319097e0c68143015a357424681070cf6572408f80b91d5d079e29e81e7195e02a4063807b00464ab4a60853d065a0d04916861f04be294469781a3000e4c5437a84511952058c14d817f17ee30f44cc8c490196139a14dc163014e268c4c693e31365097e0c6926f1899079e0548d5d0a7a2cea0c6c007029718fc94d40c3828612340a5407b8152530417380c3000e097c0f384f72b36063417b92610bae17cc0d1886500f621aa0f3c0c70536079c17380a929820cb4079ccb901e6274a14dc25f0152357414d818d05ee068c42a429b83ce02a46ae8b4684bf079c06380c3000e0b9c054832d04be1bac20686591aca0e3c652425f8186001c0548d5d05ce530412f84f72b360bdc93085d70be6229403d88aa84bf079c06380c3000e0cfc0548d5d05ce0cb4243838f05362cd20f3c0c70186001c19f82e7015a02a429e832d071e079c12f83ab034602e405494c11aba036442b8e8687573574a6085410b9e24fa12fc00703ce357405689ff03460f4405c88b71d7d079e12f81e7081a0ba45c5425f9aba530424681430d3e097a1c7c37726290b9e29e890905ee0b9c65742f781525304040875685cf14f40548d5d1676031c19682f714a2030c173800685ef53046548d5d167613e40d1856b262a02144e08451192e215c2738c6c85cf079c167c2e91729097e4ff8961166e2d1c03584e0818f0ddc8c480c703061b6c054853d29824c5400380b904be0f4446280d915860e1c74a80310156254212fc377031a4c5405494c1019a031a0c6d1ed0151062612f94fe81ef50b44d840cd95aa2b2c4a88ac3040227ba063c0a90177357453a40a981ee14f40638377019a02a46599189000e02ec0b189d7095e317a05dc2f7018e2d22054c0c713ae03dc1bb9189000e0334054833f019a14f407b837723121f4c05d8007018e0bdc59e89c307da321c5f08a530d462064394937f18dd033606389d706ee0eac07b80c701764adc17b832d019903de56b80c7818e0f2c1bb9189000e0e3c0c4816301ee06344ce810d179a1f3c39994f1006106260c682e7137503de29e80c7031a0f2c19f80bb0312001c23f838f02c60b9c16789bb070e1a8407b440d82c61eca07bc541138e26bc01888b50d8203da1c7c2f7031a2582167c0bb0312001c29e82e708ae0cfc1e5818d018e0bdc27b832d03460dcc05c82cf015a0e3c0b194cb0e5239e48ac840d070e0a6c791834f1265103649a85dd13410e3e4ad838f12590f2e0c6853d13810636063818d081a0ddc8c4800701530e1c05482e7231202ec29e8457079510360c680c705ce0bdc05d832d06ee4624350840d0872058c07984ab148a471c633443985ce0bdc59b440d800e02a427b84df020e05dc39687210f9218a432c9219087203cc2068c6688732c941be8ae0831b031c1d580bb06ee462400383ed09b614f421c81630d4232a4528818d238e31b221cc53d05ee2cea1f6c2f70a7a0cb403585bd16750eae173853d192d))) (q (q (ReplayFast.packedGroup 6 0x754772841925260dac022413f932a25cc30b89a681db00c400c813f0dd2156c0768389192a26bc47b8b7d11ea0d9413380a707320a546308c8301e60acc642413f80320e0c1b0836506ea04fc531814b071f4b44018414b98fe0b745d5413f806204fc1c183610032052c00c8389135d04fe018838306c204fa1c1c383006200642ad838f016e324a1c7c019000a0ccc64a88f711ea4a621c1c383072e0e3c0188019029713941c48c610296303a1cbc383071e00c400c855b014e00141998399072e324a178d57f28820bc21ccc5c72882531a1cbd1d719050e3e4d7803100320e262ad80b6870700642ad80ed800a03b401843738f1e2e4a087c621021d0bc6231943a84cf0d94178874104cd0dae02188f882230e0c088434180324efa19fc01911410c0600c92ae839b00640e6404f81c6013a17bc54309d90bce1408a1685cf23ac3c6403580f600d208ec01902390b3e03d91be856b1a2c47e42b1803247aa157c01927d50ab600c82b08553006415a429d80320aba14dc01905590a6600c834084bf108c46f4255803221a2124c01904a9090e00c8d6a845b0064797421380320722104c0190991079e15b84a082230e6c088418f80320e720bdc1f30e11057e365815e82ef1a3c39f415980324e3a09dc0190dcd040600c932681e330040ef813b25b903b61998a3e816f0ccc00240718c4203b200cc07b003201c4663833f191e1b045698031065a30cc1a681ff2be61e1c3c487830eba1cc441489cf014e08b430885150d4605dc65685350a7e03f400395f10e26330c65186830a421b5c65b861f2a1e11b48b692e92a2101c600c8071016e2d2419f8c9500622b5c29d89d70d461ca473c936b187102de0388019065a0cfc64a803115ae14ec4eb80a70d461cbc395875d0fca1fbc65380b71992138c2ae932908a211746598cbb07e20ec461c870103fe08b4063c377000502de00c807115ae275c29d833f192a00c4351872b0fca1fbc653832d23ae17cc27d91d5016e1ad42698a63055206740ac4071867e01c2040c4910cb20632038c0c7003200c4038817b00f614ec374948f276a324c4288b4680e300c4038832d01021a5c58280070a6e040455180f1157a29d43878ab682032c140808b31135e164463041018d8204040ff95f30f121cc435189610602269a080cb0f17fe0f4c4ca40c7867e031c0808071026206743b380070a6e00c400c807b0d8205eca47818f2769031e19f803100e2067406341938dd231f2080c6e9192501c60808031067e006403d813f00e2527c03d86c102f61ba4a478c7d2be61e143bb8617174d05ee03d88ec80e30cfc018813f09ca01c46078c61135e052e4438b7c80e30cfc018813f09ca01c455b8aa312a2221c540407180620cb429d816500e21ad42f9814b02fa05ec41a88b482971b04394872b0f021f94af99291132a119460a413f947e28e44f78a2d0d8220cc29d87890e621a8c49f410182021ba461b8ad5067e14ec64980310d8257cc3c4873102950406018869123ae1eac0c9800708ae0dc41bb813f010e02e408082d1053a0a6435a88ad2a9e190449b8227266d064e34891d70f560dc409f82d505a20a7435a94830c82191400484190e9504fe260813f249a199c14e81e30599063e21695f2831b499c35a85ed0df1020619f808119c903a609a91d0818f031c07485f329522da419e8641041a0c0a0c4c695031d03a673b86b5055236ca063c4ff264a52b40ab40b78d46230c038872d08ca1ad439085f318d60e245c6408186e617e414e858a80e319643398c2b000d0066038801916220aa4040868d23aa13fc1bb86648103003c0088822808b42bc82c81f51c7d00660228081003202dc0c68363053a062205bc0450102006419f80b7018e218c0f340c780322d2c003833f065a079c45188dd110a03a446640b7808a020400c807b016e031c43881e6818f02dc022868d23aa2d2c003807b065a2e8c56980c7168902de05b8045003221d40f340b7808a006434691d51696001c19680b70326031c44981e786e24a62040c3651b0218bc04092992b960ddc17940c782ce04a4063806f08f9064e540820916ed02de1968b2915d229d409582dd02ca02da0c6c699032649346d2417f890a13c41b6416ba85a2052074c35101e902de90e91f90425024e09586850125026608b80e880e300c402280b7124624940388099168d01c605b807118fa2b5419f8c9300f6330c29d93190e6e1cac0a5c6a313a501c60388044816f011419f80b7157a25444498895013229d40a58ab7068e4c6439d8761154607fc06289070489052e0b394ff12a22a8c30f8248816f011419f814b00e214ec1968085016e26bc6308b31014e058c0be87291cf235dc60740b7810a138c29d80b712c21a8c39587e50fde157459b846308ba2ceca798b40816f0ddc1b880b716c62ffc16f83ea816f07fc1a580b68297011419f807b123e248404c8b45139e01ec647807118f24c6439b872b0f061a8c2828833186502161b285a3033a04c40cc91df0a624c94371862f02d501c61bb8084808b00c4022814b13de2b5453a8365067e2af41bb87f115461b4c55b81ff00e1052e0c18045067e01ec0d28abd154607fc1a58371016f03dc805407185c20d1486c4045806201c45308071008a150419f807b14be24fc51f84e308c6) (ReplayFast.packedGroup 6 0xefe30f955a824b0cac040855b024a53fc30f81730c5e00c405b8c88824b156c1cc812502350e661958163010214ec2ad91d7024a0e5e64a8c0f103e320a125c37519c90526040800709b20e5c0b183bf049628cc09483992522052496080c517f1092e0b1855b007e02040d2800709b20064125812907324a440a4921106860de20a4c1070e6e1ce439587210291092e00c855b007e069412591bf2a15092e2ad803f0102069443a88770032001c26c847f233a2c1c531837929a628e41a1915901b6284451694670ebe1cec1d480c50bc6075452b84510ec2092c95c8a50877f156c0b28019072e156c01f8081034a001c1bc834302c600c405380b7147e1b7c9ed43998fce1c843f2872b0fc639e40b1810702524b04ae695ee872f156c01f81a506562c7c00c8397237e067a1cbc0190ab600fc04081a5000e13648ce837906b627fc5948b49161e221c574432b807e156c01880b71661020619580810756001c2ad93bd0732058c1cb810d278e4ed43e291cb1cf2269c92d8994872f02044ce432b87320eac8ce8081000e13644ce810d13ae0e5cad2832b134d0e5e4eb893f10a60e361ab8994865745641aa8689025a1ce459981870eee0a149f642c989b211fc01f854b13fe04ac16c838d261e0cac164871d08a20e1459b87d10be613ec1d483de8593136423f854b072e4872040c3ab007e156c040896102c60b249da91cb1d06269c4ca887312e50b2604089d2831f00f401d82a881030eac003919d0102275a09fd1f30319020601f896109b211fc29d855b0796269c096868901b645641aa875f07521cdc39c84510bca1ddc30683b7027e13fc4ca897303aa0b24126818f010226ec2f9807307cd02062288459077e02044e3413f827e24fa1e5c35b2bb2213c58340e986b603a21dbc1b5035e063a1d7c4d9188e324c6308c0f0cbe04b41a88b328757065c4d7419f833e2d1a1ccc03f12c10e5e987832b25161c721c1c2891f150a8e151861485ff0b5c48742b3821a0e5a102c10d0a4504463038110821f11740648621270a1f8c3db88250876143c08741c188ba03243d841bb8cc620ac087411189fa11dc2a38391093a0444214934b101503b608b86730ffa102c3c682a8810b06d40d7829c807f00fc04280ec832f156c09241938a76119422287ee81db00fc0cb80ed1a5a156c08d84ff01ba199ca4c8193188e34b40ce8c61181e50a45be419381ba067427f8667293234b40988193006219740538c61181e2df40ea8eb2832f00fc2ad8d2d0249064e00c80050062049e19989ae8237156ca4f40ed807e06741b08d2d01870a641bc403f807e03b401180c306ca06ea061c03f01da0d9425880230566139495693df0dc6064c0cb862f0382030c003811b024e31846428bbf241255fa093c7a10bf6049a0e0cc930f4217ec22e8c70832f26bc2fd89a68327156c0b2cc47024b02dc018411b8d7e1a4c26984bf0a8e04949fe81c1011e046c102940301ae4fdc9fc842e824b12fc3498594816f0a6405b4103832631fa076c0ed05660594081810509ca0edc0828bbf024a2dda081c0ed0566059427289a7177e1c743b9813f13ad03b61598165020a03b401f819702060bfa1b3c6e919710bfe2ad947b020a0edc092410386ce04f41ae85590d220b54ad385c90205065e1b3813d06ba15642ad93b50b92156c9da869105aa001c08f89d712e60e6417186d50bb5059607682b309ca00fc4ce814b02ca310c62f83af17f105961b391d7017e065c62540ed856613941d5810505fe0e0c076816518c22efc1dbc71f0e560e5c01841658a7605942fd833102722dda1c1c53b0ab60e0c9ea8165066204e4a3d43838ab60bc464940ed820a14ec1c191d7000e0edc0768c82876f14ec0b287a10662119409c8b8a85ff14ec2ad93b5132a26bc4eb8165247e17ec19886c1069a1ca44d3878106c204f436282fe87570acc272803f133a052c6238c5f17f20d341d58c43075f221c5b543ab807e26741598361027a0e0c8eb8691000e047c62582d5020e01ac07c8e0e873325cca2e82e31f990e5e19a87c685670acc1ae803f072e008c0ddd2ad27be1b8c349862f0d7e09945b681ba872f0acc01f855b1466542c49f839714c621d443b8a2d14720d4c1d5835d00620cd40538005073202e444f43ab947228b41a9835d000e047c0868f9700620cd41cec37700090e660b6855907110e5e49f950b007e28cc159835d0ab204f41b3869105aa01748eb85c9000e043452684651af21964a4186b4871313c415a86670c550e0e09e83610ab205fe348817f05a90ace51f82b30ab60bc6198829900090ace01f8a3282ef0cd4002414baada3172087c68906a657aa079d37503c212140bb40ed88ca01ac3f78d790fce19643ca8721075e1ad2022c5f323ed00fe00c80ed06ba4e9c3eb80f1006200fc5318bab187231fc0a581d513ae029c0348ee1036e38ea01fc6e901da0d749d380f1008a139400c94df0a760acc1c180a7073200fc45f8b8b23aa17cc269868f0d6a4b748f980bf07ee1ec422e8b98807f03b41ae93a701e20e0c272801929be01a4178803f021e221c63988e718d231b41fb84fb01e611aa01fc35d182a307c8ea85f308ee042c26984cf007e4b721c1c99512e61acc4d342b398fa30dc4e98887174d011649f80a714c228e45168a1106a6)) (q (ReplayFast.packedGroup 6 0x7fc3cf4207826a17e42c58207054505fe09a8a81006221fc55688ed03721a4493c8bc32b4a0b543d481bf1a3205fa0a1c37700f9030e01781430ab61fe45408019155a0b8c43f88ed23ae2b0c03783772b6d00be2ad8361027a030c0ce895113de0ea4ad3826715ae475c561846500d62a04043802f07560b8c55693a70f562af43228aa30d6a0d343bf82c28757396c36a863f1cc50ea613388ec81870d848e780c2873307bc759427d84fa3f8a1a3c0a71d61081e09a869101f20b52102cbb3096d06ae1038604829f585455d81aa80b301644ba412b8256053a0cbc205032e2ac2134c26915720d1c53b42f382c64c4c9ed426da1660bcc141826d1f410cae5828a3a82930524195439794ba27f401f89ec8727253c01f89cc86fb1ed40f04369a326546210ac2dd00de07540438e3b042a524c600846686cf42c489281f31cb90d16386912885cb0d1417282d7164d0d1658982df16390cc6556808118b10b1634586b682930b144aa835302910cae4d4896306a2265a178c2a901f60a72165c9e513be27644f489e726d60314230806d2325070646a81c10692302a164c1d506a242ba163c6c70ec60c9a162c35502910ace7b88f5f03d23d6213ccb45010229d2134c34f069229aa102c197152a0d3455c41c186a623520cbc197068a0d4c55f4197952e0d24552418d991e0cc462c418981f609e20b2c57904c905264c3835712ad04fe2728d7722ca0df209ccba1007e29fa092cba1010229fa08dca4d0a1a295a089c26504e9044608b84f304b22ebc940829b05965292087c67301330aa404c82ac821b2dc45c9410385ba0b1a04cc29f2bf901160cb8045013200fc5988c851926138c0878103008a21fc08d4103808a324c271803f16620264642810f0102040c0228c9309c600fc5988099190a0434087cc61181e178c4d7410d808a00fc2ad811b034a0432081c103022e13cc9408135090a155c34c850322f21e2c0f14103808a046a074c3710009011604080451696040a022c099010200fc0cb8b31192a32140748c61025a0d541fa8c83008a311c16289ae81d3156c04087ab01d1036e7f082711fc5026608183ab0102036c195819711ea046c649855709c6303c08781110132320c63084650bc1043e1d5832b032e02042ad803f01b6046c60780c51926138c0b181a5147e04340948c61286a0b841a8846527925054641410d803246c2081c55b01d30a64054816481b7209c3d586732be2073415a811304d1026628184f3090a2fc42e9892f01324c1a054c1810009020601f80070102036c135810d01d2043c092867b0152040c1af922d0c3e18bc0b980d910ae32e46148c730cbe3e1a081c4d9021a058c9c5855b0206523c09685e106a203146bb846508ba2ccc39d83670cbe1d8409f40a9807e001c04080db04d60434074810f024a058c2ad91cb291e03140c0941f01520d5c6644125ab9235e40cf845d245a18bc5a0410f800e136406d810f02c604940c08820824b001c04080e9233a043c09280db0cb21ad42f9803102c6043426c80a70566203439484651cf231a48ac8ca6824b043c0b180e9233a001c06d810d04d6020401f853b0ab60d6cad291d7034a047c1bc8f9700620cb41ac813903262932087c0e9233a00fc5a4800701b6043404084d90a762c3c0928b290d12043c1648b410292196424a87cf0e660acc0184149807e22bc45886b5031a17cc2368b37040a2cea092c0e9233a001c06d810d04d6020401f855b06b656948eb81a5023e2cdc0188f9703260d62074c00701b60434135808109b200fc29d80e90292008c9568189024a0eba0c4c26b2b9250f4598414981b603a42ad82f1023503a600380db021a09ac040853b01d20524011868d09624ab499f8343024a11ba0a4c0e902c6001c06d810d0102136401f853b0732049464a839718c2120c2f9812d25062cca092cbcb06621ca406a8e7926322ffa074c0db007e156c1788b3081b7020400384d9007e052409280db163e03a46218bf9018a35dc2f083510bc61cec232845d189a1d846258c5108d20efc5b540e9a39656940a540db824a0524040800709b200fc29d80db06be1b1c8ce83690dc248b434080310c3e18bc05380e902c605cc6398c29197221645cc40e9961e07045a040db8292020400384d90a76156c074839302c60f4406d948f018a35dc2f085e306a21ce439d846508ba1ddc3b08367027e144ca3d413f995e0f2c65240db800e136404084ff01b6249c4948c390bc2119422e8ca7031232ea06dc4ff0cce04b4040800709b211fc01f853b06aa456406d94670ebe1cdc1d4845108ca179430683b703c20f4c06283d725be04fa1ebc0d9173207547a283751ebd0f4e614818918290f4663f88e511ce040c5ff8357103e13fca338c69031231ca1c9c007010200fc45888af1692067c5878b29021e13fc5a08189166e00c401f819315d106268ea840f08e247bc1c986f881d30524092825906b603a409a82b124c60624033867703990f2e234861f2ab651ea092c55b024a05921b3c36719750496092832b0102001c26c83cb032e303c63083510bc61784a338c8508ca3224a798c828797049419581630292020400384d908fe14ec2ad8031014e02dc47b88f502363254607839718c213fc06d810f018217cc33383a91912114435a92df23e5) (q (ReplayFast.packedGroup 6 0x5ee2cb83c502f5043e278810e85630d6c15840b785ea02da205c41901660e5404a832687db0fb40228ad4821b0434504440184b20a721ffc8db015a286a165c0790666236c165892a80f324cc503806d147901de03c807687fb33841fb8ea7091e3c4a1fbc6a70f2d0fd601887551cae233c199894516ae303451382e91be10fb6646833315a10bbe17788ad043a40347c7848f202d0fae6ad85b7294a055a1f4c35b056246ac93143e78372000c7f742878d86000c7f78287114d0f6e4b7803f12810f5ea858a5e87a748b43138210819f182414640118022033a1c4c01107110f46008856e879b0044a0943cb8022238a1e3c01108d50f0e00885fc8783004420043bf8022481a1dbc01109010a560088294875f004437c43ab802256ea1d4c011160d0e7600885e8872b00443b14383802247ca1c0c011244d0df6008918486c70044328428f8022461a146c0110b1d00960088024831f063c057843f027509de13b828f0c920a321a3ce2b20a607bc83142c783d60b1c020833f03eb08a483f905f03de38da0f5c22503d639840f48e4483d707d40f590b4858f00441b182c703de41fc10a821f068e418a163c01120be08a410f82c7068e414a1b1c0111c6e08a410f82c71c560d1e0d98dcc81cf039c3bd433f858e08946fd81f51e1d0b1e6f48ecb03de3b3a161cde903d237aa15fce2d1cb2085c11182251c8e37c46d0933885473a147368229043e37e49cd8e4e852743048678229043e3ba49cd90a684f709ec84d821721ed09ee112821f20d509b60f88eca83db07dc0f68ee084cf099c0fb872684cf415c0f890788497081c49c422b80220b1a103c207044a08a476a4215844a08a476740a98152085414386d8842b40bc1498fe281b7085413d80da842b3e447c9826f1f1502a60548f9e82d716bca9a414d814e052e7638eb504723af209fc4bb099503a60a58c5881bb0a64008824b01ba0dbc346816b01d239dc32095bb28ae2262074c13f049603741b7868d23aa05ac1158343006203a410a87db04ce18e487e814c84cf021c10b81ff0eaa384a0a6c0870c82190c907844704ce05348e28e1684cf24fc4ff8a4d0a0e295a0a6c0d9200e385c808900f1e8e0b741e38a34827f092c06e836f0456053410a8b7d18c226bc6078b31027e28fa0a6c68d0f720a8a06ec22b057e0534115824b006207fc133837d01ba04c43198005066600c432e89071dbe088c8294267829a00c40ff824b05862ddc133826d296a401c0f48fde858700c411580e906662a04018814d03fe0754136c24b0062099ca5a8ff504da17440f042bf991e011455e422b84964adc988822b23da190c05c836f113255c40c242a380220f6c478804511090856619824b042a0a8c2f984fb250a0dba151cc3304960dd41b88031042a17cc27d920f054611dc08583df20da0e54059826685470dd48ea84d30c660dc401882978172053a10aca5f18f22e8c10a8ca28457092c1ba8371256e473498880b9052e08ac106929f0c66006ca2785770b0a493419f867c852f47b41b7425fa0de088c77e424b86b6092c1ba83710062099c01894b50fb61a4413686430c82475495b808704be001410b8feb1fc63fa47098fed07821d540fd81ff16f5099e13381b484db00c4a5a87db1fbe401c34f86430c82475495b900f2022021c12f81f71c2e40344b98a110786118c27a42678162053a117c1b50061081e84c82231e6906d60618432836309fc817405f80be06c4881827f225906c602f828b04e2442a02fcfdb1f7a09cc7e5402184da2862007c8d9040e06c4008858900420dc4007801d0afa163402f8377006206bc41f88b3037202cc1a38880836300c41038371117a06bc0d881b503720b5c83d82bf20a9081e10388d90b1a06cc0d7800f003a15f40da82750cfa4a6c059822b8c862262103c03111b206cc0da82070642001419788f4840f23641038031000a0cd4449420791b216340d7857d036a0dd447d827483fb00440d993a882f305e45494181844641aa00fc341039a56e48d940118b0e007c1088011016600c42bd81fd236606041bb830283fb190c31c83808333190c21441818b0e007c108889882334a6c1e68673023105fe09e83610331059e9a0944f0421051e0a3905304763d420a3c241046a3d4a088c21f1ea5031e0638e8904523d6a063c22504463a6a061c0c3044a088c76240c39d6208a47f740a987063e4a03ececd1dde07dc77c402f805e01148e5855b00fa4ed401780450102030c08891cb00fa052c0c0855b015200fc0cf81630a7600c405387a70e5e1d740a580310ab651ec0dc822f045607f4063407d805e01141ad80c3026a020408884f300621a448eb866705aa01f40a3818102fd051e2ad839c818700bc022835b239600fc04080310ab61fe4196801901861a448eb88c10cb2051c5088a4d032624fa0a3d1d7008a472c29d803f00621394103810502ce2cdc574806f05c606e40a38613052d081e8eb803102ff2dac62581931339059e082954b100a0b8c1ac40c38a7600fc2ad819f0296542ca3d84e5020a0b8c402402f805e29d42ad803101860d8c1ad8ad711da2a8c14c8abd23ae0014197816715862ab43d580070a6e207c4a840c3805e29d42ad8031018627bc4a88aa3018a05fc10388ed15aa1a6474185030dca03dc55e863d28ba) (ReplayFast.packedGroup 6 0x3ac0b9832117f205c40188639283a064c1188223042e3bca049c03101d6018403880b50346190c94d845308fe2fe43208639034226740b9886f02d6098c13286b527f6219c912844101ca01ac04940b582a2006c437826480c3063408180eb006205cc030832127f6549c0b280b50caa193c193852501d21f6c0a79433148e0cc2074c18d020605cc0308321016a195419386531d06193ca00926701d102d60e980eb02e606340818061027a003c0b781d10d8e0df40d280b501d1074e0758173031a040c03083210af2099400d800d016615e40c6810301d601840b9816f0d8e0c840b28899076603a20e8c173031a040c030832101d6099401881650b9a053a0b2d1a5039600340b24061820600c40b9837500c250740e4960c80c306341af80eb03a2074ca5781e503be078403085750b0217445b580e919a60bf435641d386ea040c01881730fb619040c58b6a83a30dd45fc8103027a03ac018899d02e6521c3ed814f0c721904a1c818b03a63d140628ada831b05cc0c680048327419c84b823b046a3d64600905882f305e410f8217212905e6833822521e105c65fc824f162a0d4461d4103827a03ac0b98bf9136a0e8c0bc81030162180c0a8863928b2006c0b8922d03a22d9c0c98b1316420b94487419381d6267406282b306a2196a081c10300620e8c07589b501422fe409e8173000a064c04d943702fe2daa0c9c13d0062267406380c501922c6c5348adb1632064c9548b1682f30dd4081817883eb00e402081568207040c8c580b907360cc2081c13d034a040a0e8c6410c72003c9c983b3241e397c1df83250baa0df20bfc33f03d607d2081c179012a52d41e9813d020505e65fc80eb02e605fc0a8800b01364f1431c89b5000a05e47598e8704823b1a0bcc0eb00622674053822302f23f720bfc031074606d209ecaad007e3162075c17301d600bc62c813d06c201c40d081d1017205fc8ec86d30fe61f342b480d70c8600248d2889881d70b041ab81a31a5e03aa1abc2c106d22ab41ab847b08a603940184357819a4a6c239822c819b00c4072800680d72674062807113c22aac5578aa906ae01ac066436982e608cc160c02f18b108ce348807109ee474c05c81910d7626ac322929b0cfa54d42c2886f26e6101444c418d831a0114556410397f22ab462c8c5f163e28cc017816318862dac3448102845b28cc4ce8b1f0cf23172102c071017106a60d481da83a7074c11941c184d60b020bdc2b7038104ae274812a805b00b40bd420183e2235a0d5c2050355033e0d980ce823b04740074085810a003a08dc22d001d0336230836881771bcc4e2895f0196264a044c51d0e1501c6038880913a602ec066807108f2254490b84530b322584044898324de269c4d7936f13390226170808908a502ee03880bb13ad03360388545263624fa038c59908ea01c423c83f10a8a4a6c2b184bd1105024e5388a7314da27640498a6a80e302ec2a2880908f2158c23a84f900e22d2465d8cc9194e08045314071901211d42a284790ac613e421b845300620bcc0388357019a058c39180a70e6e1cacaf7811a886f30dc5878c29182a080451640718a8a2d0498d922513fe01c459b42f39a222622077ce03043e37fa06ac9f9145627ca05dd217097e11e494d8545244a530405d80070a7e1134083843700623a0c6ae80d5182a30a42848b0e81ab029c06a80ef168232241a582f281ab320c59b833301a903be284806b08b603bc59844378062113490b8479253602ec00384bf020e14fca608e831aba25844d78857066610da226d21709f224fc01880bb242e13e46ae89ff242e12fc74180a709f2151491294c102c628ac5168a3f149a295c1a5845b28c902ee05d921709f2151491294c1101203321d8c06500490db603d87ff15da19ea072cb1f16d628cc4ce80e518b90d9e7d790db21c10d1652d834520c6089486f4345842e087c83f421b90fa00046e4821b1abd029616a84730342029216ac08b07e211cc90b84bd0e0107ce268813310b61122052c0a10e0212f42b5408b889a11cca60807b0aa600c405080b925361c0400384bd09a2133c26183b90762015c2b1885b0346112c9d2942d0016513c05283a106ea18e491a836d241e0b540f9877f08aa11140a484ad08ae11641b3834501161a94247912088b31aac35382df05d21fa48a84445888a1aac353914c88af029c1fb8e8f1be2038c7854455974e274c6528d4f195d07ce05c81f30ede12b422286ab174d113623980a10e020ee442d863d089507ce4368267089a07ac0f981fb20a911360f5886d1c5a07c471444459e0e396c88e886122351106226844b097a4e7a21fc395065110f66d782711a7910ee6658ccd0a65033e2e280ce887304d434884ff088110ce137884106ee3f82137c84104de0a241bb9022865b350c6a5826f1a9108ce366823304824052045cfc51d4e3f240458f3e84fb40bc13e9018860b0a2c453417d860a0b4a0b9c07b02e6006462c417380322ab414c817d087210cc00c922d0c3e18bc4ce817318a105f600c8aad087600644ce84390866058c29d803100320cb4053817d0e5239e4a77915917f510ee0178019188510e600c803f155910ce00c8b1e885b164c2e081f30bbd10860af843c831b0634569440f832e33c48988f29043a43ca206c333191d))))) (q (q (q (ReplayFast.packedGroup 6 0x8f48164227845a40b206fc0df296608dc113823da04a08a475c4227844e56d211bd02d200607bc71240df8a02037c113822da00607c48254227800608a41fd83991bcd086626384c309160ec20bcc179141504466e08981044a044210ac345083e07ac0f2834703de087c82f4207921a081c10f822520d1081e87a821721310796715821f1c6d04460888dc0831b086409e4167831a2242030c2ed00c208740b341d3a0c63bbc11190d683a33b640f48eea832743ec8a38217213d05ae8508f3b044645220b4cdc91a1e088c6b4409d8aa612142a1809c827b3a3474482171d2103d601880f50d560bb207ac031027a03d20b3c2171dad04f60188223043a33aa086c9b101ee1b849d284c5100d040605c81b481d302843e0809c81cb371c10f822520e1028e13d89ac805700ac03d8071006202e405180e52c1619040da40e5814600ac07286412c150396015807b014601c401880b9262a1a7cb058db90b5a0c8cb0640c7818e3ce43538f0c818f1a943cc40a3805601ec038803101724c548c4869f018e03a4051960c818f00ac03d8071006202e498a91890d3e0ae405180bd832604f2058cbb3073e525c1d08577260a02e444c40a390de4ac204fc6032c0d00ae03880310172068c34f807b00561914320929b08a6027c07280bd016236e48ee80a30b5a46cc19180470836088421340a38d3e36e403d88990422513c080836d0045027e01586452536190431e837500e200c405c81a103461a7c03d809f1132081c16a89b101b2031c0c686a70146043476e82251e75043633d81670201028e1148223126e038484f909505d21b544ba409f834600ac322929b023a114c320863d06ea01c401880b903421a7c03d82e717a652a42d687a9052a46cc0238dd508820434a24809f0862498c166856309ae0934150825b0a361474307839d07ea381416582e9020608741b3409fa89212b40a480a3013e0ba416f937902d1028e0518103043a00ca086d1b3008e1a7c678832324c64d0404f8103045244b4891848f1f95040e7878f111d1e3c246f8859d1e15027e34f86a7013e12b40868f2b229e10248a5409f85d20b7c51c402b86ea01c401880b90342068c03d802b03660b54081816b17660e8c67888c9013e5134a27829f008e0e5434e8324813f2ecc46483a319e246ac93183d901b202840d980710d3e154c04f91b311c20c8c004800d0c8e15fc2c293410282157c23d856102b207441dd831d1bba0d8a04fcbb3119233c41d191ab07b2028434f807b0aa615dc2bc85b70422056404f906d063e07446ee82a3052614cc2af83e30eaa111411e87471ee9074635586a5225a08a4789416b820600ac03880310172068c34f807b02d6064c30181510c3a513c38c813b0045064e3b786ab031b0854787822320fd05ae08181a100560b5406c837500e200c405c81a300f6150c94d9225010e18fc321876f018e1aac10a912b223e09747304103834200ac16a8071006202e40d1869f00f602d405880e902064a6c321813d8ede510c355888a8207021c50980b5006202e434f80070cf6059c09d876f28861aac49b8fc1020e1cf2074c5b705ee4d04191402b86ea01c401880b90342068c34f807b020602d4058808701d206bc2db87a326f20bdc33b82950a1621bc9b99449160a065c25981e10f3a00aa081c37500e200c405c81a103461a7c0818bb31192001c09e816b10de50742d992b1039a0a7c1fe416b82d63bbc0c0c21f1e1d05ae0b5821f0d563cda0b5c6ab1df104f605c8229043a24dc09e90f70d56437a09ecbb3035e1a7c321886f0a7218e4a0e80af0b664ac41f183cd236611141ee800905d2078c256926309ad040e038803101721a7c03d88990c8621bc94d92b10206088c10e87450d4e41c2081c3f701d503d63558ed7042e3be2075ceef042e3b3a074c0870172284c17683ef07fe510a072c64525361a7c05882b8817b02d432091150d4e4522058c0710d3e01ec91280b10a8621bc32092b1016b451488986a5223102c691285430a3a00c403880b90342068c34f807b06ea02c478e9115225e24dc35586a705d245048a4863d0bde3824371867726e612b2058c47b006201c405c922500f602c478291110442089c20390d720f246ac1d18cf1215a2ebc2a640b186ea48942a1851d006201c405c81a103461a7c03d80b1126e510c78a8f1b0d4e18f42f78f210dc619dc70489ff26e648d419540b186ea11ec22992250a8614740188071017206840d1807b05d20b84058944927f6135ca6086e3255a0364a49823716a902c617480b1274a18f4005906d259a4512058c9b115022ba41ac80f4813b0284aa680bd041901ae0bf841e80c3060477c402382e600c40358023283a46940e581c9001615dc108960c8047018403880b900d600c40b98023029d024e014847301b1008e0b9803100d606d4011806100d64c5437e80b10c8618e4a2c84f709f20d7404e822c80d70dd4011c02300c201c4075803102e602e403581a1016a05941d18321012502d64ce806100e200c405c8bf902e6226404580d9016a033606389dc816b03140648b18812705c4a24406b82e60de2011c17306f201ac01188b880d7024c03081a100e202e405a8603034605cc5fc929f02a248d4005808f244a4aec03580cd0c864b0a035c0610342068c0358a68816b) (ReplayFast.packedGroup 6 0x10c0d7852b0a52122c26184c704920ca40c791ab012a15dc01294a5268e0192013c0312966121403c8571098a12e40de8001033a09246ad86b9034e087c6d88dc31b8a373c354820f004e094c66f40278492009a107c1fb03e2337c53c8d74834f131425c94b30d7206f40008daf034e372417d8c92833b06f400094b30086121403c857103da56541078dd71b7634f46d7856d1bb233a4aff83c5028a067417d8a3c841f00c4109821f033907b640182ad1ad506f602181af2356025458595710aee529410c419d890a01e42b888030715063e295852927360ca20bac48500f215c407a4079976601e2063c1751b92088468040a99a2a08a46f14027804e353203cc031018e02a414f82ab098612e40e383e5015e12e406380a905560a7c0e384c50d72006403c819d031e08a41108dc31b9e36c46e2800108121aa48d58b9303e235d20c7c0c701520aac14f81c7031e00646e481bd02ea46ac00041c78b5a07320dec0c7015236ec14f8daf1b060aec26284c705a60aac25c86b9034e376411e8b74833b031c05482ab0032063c14f8079098a131c68a8d0119fa33fc6848d0f02ea00048d582d319ee0aec63681c7080631f468586a90c8a34320bac21f043a343a054c1750972130c0544175874e05d40c7c079017105d625c84c3015202bc063801901eb03d401841599a1e37240ba8d3c81eb03d40c7838b0ada05641148d14831f121456640f5890a03d40038159871615b41148cef091e342207acd3f1a2a05d46e740eb81d634fc1418dbe81d70a141488d3481af33bc68a827f19f9031e26184b91ad602a61f2864507c101e623b84c309720f84a5483de80cf12e428c820f0ac6019c016807906ea515c6d084c50a521b84002852b091212e40008327042e358c17c949f0cce0f0203cc4b90a32083c2b18067000a350410b8da10001019e0b9825504920ddc054403d807a419c111818e809f04f41118f52807b08c410e818e805b25e4016403395aa2adc17089ee805b013c01685ff0c3900b6075804f00ce00f405c83750c8203d48d985390012078c0168efd1df23bcc7778edf03e2575a016c0310172019c075803d06ee0dd402780f50c3a46cc004800b005a14e40f18641015e00cc7708ee51dd23bb46f582390d5607ec5b04033806202e403380eb007a0ddc1ba804f01ea18748d98009001600b429c81e310de19045d980af0c860f8ca22941d00661e8c063845480670c840ac82cd2536067403c82e7174500b629c81e30c822ecc057864307c65114a0e9393241e19cc1e7937905424b7c16680d703da00b40de840f1e3e3cc4199946a805b3be46f68ef5006600b20f6cee11dca3ba46f581fb096506f611a87551bea4af46f7419d9dee3c9477392bd1e0105464a18991005e00fc0a440eb809e00f41ba863901d603d61e685890c3903ae01e8067017200c41bb80eb0c8203d4030804f0c72097c1ba818f0daa14e430e85f7033a054401781e1049e2de20cec2b7057a07847658ee3042e3b7a0c7c2311de6085c76941518daa1bb4418882f0efa1f64311823900fa3b34778828105d5013e01885b10b5e169c2d9857500ce00f405c837706ea190c9c980c700c20ae402781510346347c08f818f05462e9a0a8c0311a061fe40aa82a307c625c45118b92809f00c40d08139009e0012033c03d0172180c0f681830342067411b81bd0c3a16cc2d39393018e04e40a88067072e0e4c034906d058637c20dec603037908de30180310c3a16bc2d385b3007a02e41d989bf06ee08da0f6c1ed00f6180c30e85b30b5e0ae40f686030c3a16bc2d88d1f007a068ca27815083db00f41bb86032c0e180c01e94590c8218e41ba89b10c8602842258151002607b2126c9bf01763a6474e8e891d1e3a4c36a81f7175107b605c80310a7218740f185af076608dc05d89bf1d123a640f6947a846f02d4063822303a71d1435386ab213903ee15c82f101f609d4011414f886641ca0a5c9bf04b900f601e86030c3a019c2d785a70b660ecc0c5960b174d01e60228079158211944a4407988c6117c4a3403d829e00f4018814b0172190432180af17660934a2283e32c2208dc4bd8de71d6a05143aa81ff00f1053e018814b052d013e127948903a500f6018814b0172053c2d991b3029616cca0e81af0a720df417a803d05d20a849f78639017200c43218dd52c223ad46f38e871d82013c76342e9817200c42d9861d283a002c30086390c82190c9c983ad1baa555cb08960b04bb02ec743414b803218e405c803105d219041b8853910de0a64916814b0d6a54ac27886bb0d2248340f0818b2c2209720a5c639053248b405c837100f600c4b08814b291d0ba600c941c84bf211412f821d042e3b6a173d49518f10b960c5947a85971a9c87c42bf909207dc0fc82be8583045c3fd42b985521ffc01142b3862e0c548cc42a380c2284c0e9c2a303ee085c0e942a38546087407581fb1bd10a8e0e981fb1c550a4e500834d13e509ee12c802281d703ac782426da12a3c9c111912e84cf0bcc42b896084c7059c3b781f703f637a450982291c6d09762568ebc84b744541108f04846f4094803821d1d71089e1748cc283d340b48018227046e07a4a548fee849f099c1278223043a074c0f89052849f03ac0f6826c849b02bca228156847b36ec0f88d82845b)) (q (ReplayFast.packedGroup 6 0x435a084ca2f0325041628d81c481eb09b407a8229044a3b4a07ac9b7210903ce10180ef812a4b9c15c40eb89fe0f1a073c29d0045035670981fb1fd9033e00183031aaa202a063c07b004e274202bc1f103f638a2021c7530f260f14216403580f2081402180570d2600d406780d5097e01ec44c80c70a8606aa06ac07b296a027406340cf806a015c2678d5d0062010c03d86c706be48b416780cf14f6028408688390a8648d42af8e090f46112405e80778176033201ac0570d321a4c262807b0aae01dc06a86c706be48b401a80e711324fec0b794330551039e363807b021a4e942a192350036513c154826481ab01dc02b86990d26133c25f8d5d0062010c03d8341038205c406a919b2ae229eca16844f019a035e01580ba81ab00c403d889902f202e41ba8d1c80ef01c40428057097e133c6ae8031008601ec05c80770d8e0d7c91682cf006a033c30491b7014204341c0855f0b7216b422483df010e00ac4df80bb01a9033e03d835f245a015c25f93fb2b3901de06781a300ae12fc267837501ee035c94d856326561474371802b006202e402189bf1aba00c4021807b298218f406c80bb07be3a6c043807701dd035e06781a3006202e46ae80430abe00aca609225137e036405d808701ab01dc6f240cf806202e403d8256818f4d0433b929f0b6e2262056c07b040a2262054c0b500ca087c16583dc80f301c4016405780e202e46ae94c101b2010c01580bb00e200b4018807b137e00c474d8e91043e015c746407581aa24fa032c065225a1a9489340658d561a9c8a940579d0656fa029cc0f135e03145984021804242ca021c4f700864b0c28e81952659010e3229284804b015401240278d9e009c02180572769009e013893e8087009c021805300ca06848c7851d0a364c4401691892bda13dc01183ad0cce0474322863f0d6a1aec1c184d30c66183a032c053008613dc4a8899d12c2019494d87ab0ce611444d38d1f0d6a45641c281190722175c39c8d7313761e544e384e90791019603889511396041c26f81630062584440883d52999014e0218173004e00c44a880050046049c4e7884d075200fc4d381a5071e0b744b940438086014c4a88961007e273a029c03100ca010c135802700f625840d0805280cb01c4018895102ee0ddc0218961006225440bb829900ca473c4d340658d9e01941a9815080cb0b640218961006225440bb829902da0d742ac8027020a09ac007838900e9010e0188129008601949888951066a041403c89a706aa061c4e74079805e273a032c043004e00c403289510fee0cd41c6954a80cb09ac03d8053a312272c08f80b912a25844a9d4043804e1b3c0c181a509ee01ec2a9826b006208cc038802d01720f541ba8087029203cca2483a302ce01ac16c8966804f00c40138d2f09e6010c34b8065005e008c4a889a7007e05dc029896080cb010c01380310d2e13cc697894d133605dc14c80650d220d6c8eb83772b8d01960138d2f0062010c34b899b129a05dc14c8d2d12ba13cc4d2805386aa25cc25182d703720dc483d4043804e34bc0214027804e014c02bc02b13a5014e01380438d9e4ed2013c02709fe273c0d1935d0dea00c4b0880b900f6015c1ea863f138e02c4a6689950c423cc2013c08112a1000624280070002009c24280790ae2149c28c81990059009ea5c8001890a122c0138053004e121403c8571015202b415080f50152121403c8571004e02b4150838b00ca06bc0218031043e00048d58095018e52940c740c7812a46ac02181af0aee46dc19e8218815b121403c8571015202b43bf8026815b0e2c075802281530194013848500f215c4244848b003200c410982af000208846848cef1356123c68a4065804e121403c857100ca1dfc2b64065890a122c029c047053e048a013c0651b7636bc0138173087a09cc6ad8de2804f01946d78dbb090a01e42b88dd70a4e1464013842f098a131c6e480c7000246ac1698d830576014c0ac94e11565014e8d58d83019e36ec15d8031035a121403c85711bae0dec6ad80a90b42192c05682f50e9a1db43b4875103ba014c2fb91b71a51033e24485c30b82377c6ec85ad019d014e6c1805300f2131425c81db03b2090411e8ddf01ce17d46ec40ad8c960aeca1695711bbe34a42e1824100a606a42fb929e80cb009c03291ab000202b4063c0c7006102b60b98031054a0a9c11080d680cb121424580ad008e019400c812280cb00c426284c705a6149c28c848500f215c4013842f00ca06740d382bb021208a46e1840918d9042624280790ae23424636838718d102b601380ad04860e9c0ba40ad804e149c28c848500f215c421780312b2a131426382d3090a01e42b880ad003205cc3d481451b6a33fc66d8d351b6e10241e28109148505160a282d903da06f467e41ed84e20aec69841bd890a01e42b88dab19b236b420483c51485051624280790ae205140de810904e21fa46d541bd890a01e42b88d391a76334420483c518c9051624280790ae2342467781090fd102b6aca84c5098e0b4c29585290a4e1464032819d034e0aec0568879045233bc0a2843a815b121403c857113c628dc3f480ad1a11069e67f82291b6106766d4822919f901966ba822919ed009e0d7852b0a52010c013806503da084c19491ab012a063e9a3821880cb) (q (ReplayFast.packedGroup 6 0x11e006821b027e0ae4042829d008e499c075868b020a29641be83f30825011e00680fb29b20ae2013c00d057203ec2fc94d8803300342f985ed00321914013869123a6013444c8cdd0572230435b84b901d2011c2158548808f01241d240278c8a003400c85f30bce17b401394a5113203ec5b488010796073432b8112804f493400c85f30bce17b41ba81e1256e458c0238057004e02945b58a1112e62e2c19c8ba280af003406f806a808f00342158bb30369009e00680271766481415c4027943601bc16d4019810a17cc2f385ed052a015c926863d0c8a078403d94a923661ea45d98047021e0564215801906fa02340528059143601d401380ab1e463c9c2018f24814b0c045ca897308c22e2a046c00d00f62ecc000813f06f202340d092c31baa146c225808f8856584413381031bca07bc745408d801a10aca008327014255aa03dc00d06f203d415c8075149201aa03ac4ad2bda064a02bc00d0bda1a440268899057203ec92685d90bf2230416887dd2906048412c8013041901368d987a9008e0ab412c801880770034783910d0452447a00cc5ad035e46cc3d480090756520c00691b30016083400c84f7003e0dd42ec817b2891007e006960c80334864162801e801b0ddc0068031003200ec0b9941d054e0a940bc400d801a00c201cc05710da00e43b28e2c807307e4381400d807200ec1bb830306ee00e4006803b050e05ca006c29906e20ddc026804100760064007817300f610642e6839516a2110c00683e728f5013601d8019061a39ec42384f3019d00e601c804d00760064007817300f60dc40168639033a523ca3d81b920c6420411c907a809b023401cc3b300720064007817306ee00b421286412726186412a804d077e01d435d952b09761934a1980da811b00e400c800f02e601ec1bb8371005a0674a3d93b5291e06e416b82e31ae20f5c09b81f500b603140e1403980760064007837706e200b432086390c3618640ce808f00722a040a68b62807305cc03d81b91d62029c476808d0071023e03d93b512a2031c03a8080811b0064007800d02ed00e606a8fe2804b00e40488024809b0064a0280752a6900ee0b9829906120234026803a811b0a6400c830906ee0a9c0528211011e003433d848506220232047c1730032023c06d40a5803215dcaa286f7054e0ddc1888309011b05cc19680db093205ba03ac019001e0ad4278814480b7067c5a2404d861205cc1bb82a5030100ee1bb814e806f009c4eb401580f600ec00a9311009a02e4016822e802b008c0188015066a00ac56a4015802a072c01d91890cf601ec01d805b005a15142b4841726ba462401b405b80f600ec01881b500b600549b4803b00f609d43ff80410311016e01d91890cf500ee018803b0df6150c24681a3034200d403d80710056114c912847300b600b419d864506ea18fc13180f501b212b4093824c80b700ec0d185cd02a202e2026c015039500ee00a81cb0346047c03d82b90346047c00a807b2a6a04a200ac03b00f6005437d80710056008c01891a90392001c4df953b15a900ee0268015802a003c2ba857900b5005600a85a90b56347c01d81a3023e01ec15c403b80f600c408085450ace12e401d4015840a02340d181a10aee15d401a803100f622641ba91b701ea059c05e80cd00e20294011863500ea093417180150959023604685bb231201ec98a8071016102368c48577006201ec0468899236e033401580a5253e0844388801b0b3e02ec03d8015024502368c480b9262219ea01dc03100f6154c1bc80e90fb5005627b8190801b13fc006869124f204d414c817d0b96050a006c00d0032005472f812f0c920ddc8f14015801a006401d80311356023437b801506ee167c99292e7042239dc3208302811b00640068299007613fc333800f0cd219bc146808d06ee055a046c4850032003c08a849906ee0dc40ae84cd02660e540af405b878200b201dc29900320034046857309fe199c0b994890aa200540aa8d2d06e200ec25683bc80770064006808d09fe199ca44801502aa062c00c800d011a005401d956f02aa054c0b9832d00b500560b9837701b50036933800d06ee4c92006c17300321ad43d4800d02ea1faa006d2670d16493435a85f909fe00641329155002a003442e815a833b186c14a4199911e466a0cac35d0641017602e93b082f7065c022817b18f1064e540803f1745063e2a384a880d3063c46380691195063e46883da830f4f0463e4183852627da0bcc00302f21b0a0c0c18103063e7c1389022830709cc1458f9082e33a947518eab257a3a8202bc86d03ee015a02fc1710c62088402f4181a03206c47c94179860a41420bbc3d1010d05d60aa814e82e305c42c1414f84fa053c1378ff2829f0a24139814e82e305c478182711e2505c6145827f1dfd05be1838309061e10820acc61529520aa20a8cb510e6900f601e823082930c9c29794df113202e419b840a828b199c146401180224aa2037ca2300c6117c4b7405980b201bc4de8069149d04260c98109043e0894837412980420a6c0114063970e018c5c040e3943a079411282171ca101be02c87ad00de24fa070c0e301c237ec1128de8824f1a442d2404d8b5a0132089c0fb0226008a091c0231cbe008208cc1190246437c1148eee824708740c0411984b6) (ReplayFast.packedGroup 6 0x3a4a01bc031015e0ac40c3401f80da02146494003806e000c0188bb3003e00b40328005007602243218429033614bc04e4065806201e400f4037813200541ec8065000600c48d58cf100560eb450182d5006e2ecc0a592b700e6044431f864501be01fc6ad83eb013608a499b893681373acc7618ebf1d8a3b1c7438de70086075a04cc0030096082400280930636000405083190a660f641f489b500ca152400280bb0006012c1f4803b006203cc04c81c70222582c08a8d70813316dc33994a5013101960188003176610ac0498075235633c41d183ad062601c42368477140601940e681110aee08445b4809981be51ea032c003006216dca5280df12e62a0413380a71d0d000e1fd800280af019405a4003840616dca59836b2972024c102800506b625dc01880032c16015a03ac03506be0012014c09b0051016605480970d8e03a2022c005006a01140cb8171020e0cac0c1404580620114053851712c6255c1a489588077012c00282590062044c04f803b06ba34b403a80331ae223b4082803f235630cc0c9890f198d00ee002804b04b2044c150829f007601640718d71156e3a0c04084bf0131038e01d811301c62b5416f8a8081c700ec02c80810096044c15080e3022b2ecc02b866105ba2982071c2a105c20b7c5d9866114210166002804b04b2044c63c8cc305be2e8a01dc0050096096404f803101e604141ba803b00b231e45a283511865016600280d523560a8402c82a104b22ecc3308081156e2a8c1648a8080b309e45d98660806700cc01f8058813f00b402582a1053e0014018820900020f6404f8375062a0c5c20880e3031e001a04fc00507b200b4055809f0a5e045204fc02d0156027c29681158c862ecc214411380960a8401881118d6a190400c404b804e012c018816500bf00bc026404b800a017c02583a30111017e0188027009a00bc0b28031004e0134040941d00621ea400291a5135646a400586b5004623b41e9805e801b00340cc410f801a0652086c00d0291042600682be820b003408c4103801a097a080c00d025103fe006812281fb003415140fb801a098a030c00d00c1037e00680de817b003405e40cd801a033207bc00d049d03d600680f481e7003411640ef801a0d12076c00d02cd03a6006810c81cf003410a406b801a01aa044c00d01110396006843e81c7003417740dd801a08aa06dc00d0495035600687f8819f00349f740b5801a02d201ec00d007901fe006807e819700349bc40c7801a537a010c00d004102fe0068806817700348df40b7801a0442058c00d19b902be0069448815700349fd40a9801a48d2052c00d051d028e0068898813f0034193409d801a0ca204bc00d0641024e0068378809b013462c4003800607a2042c085161e0d3c61c4085869a0d2c5a4406d801a512467880f480b331e452f82e1198501161348abc800b00340028059008a2af202cc00d000a00c4199832f155a2b4c540802f156e0214036834306ca29d45518907263207fc39c873b1cf21ddc3b087e30a2609141238059017e032c30f8b4b15964cb4566852d01fe4e12042c00d000a00c41998ad3005e23b4540808506f20dbc4a8890715462adc0f389ef09fe04c40ae80dd015e20b2042c00d000a00c41998ad312a2224c476832f155a2b5c360802f156e2a8c0dd8acb011a2b0c232834906ea04ac4f783b7010902368ea85f309f62c0423883af0b6a1ad2042c0ed14ea318c566404f801a04f40c6821d001a013a041cd47042e350a03dc00d04ed00de01a803680ab00349a4805506fe226203bc071013d01d600687d680df0204661406380de018c4b58465172101b60068035000a011401a8ad3005e2adc55e803101ee2a8c0ff830b120e4292022c031008a1032032c00d01520194355821f07b901661f6803080af00c45d08b6112e229fc09c8125005e14ec0538ae716ea058c062812d01824afc232846301fa0dcc5c440538142026c41c8092808f00340da401b801a0ae2008c00d0572003400888990032015c1069571003600ac04e8059030a513a00dc01100ae00640068899041a004c94f857f03c6006c0c981b5001a35ec035401b801a2264ab880cd041a006c005942d0142014c13380b7008e2b5432280bc80af0034008805703690166006889905aa016202bc00d0022226400c805700e200ac0d0808b00b3036403b4057801a00440b388990032015c0b58d210d4e008c5d389d315aa100405389b503a1015e0068005044a08a476e82850d4e008c6618ad5007e020408b81a4809300340b48225045233ca00ec00d04ea039a008c0490022003402b4011801a0044322863d040a0014059800d0212081c009800b00360074048948307f2044421a8c29028e090411d82252151004600680190092028c102800500b201d4009800b0036007404880970d4a044461b8ba713a603140648b47197200440418ca500da038a02cc00d0092028c00c800500ea1a945d3833d00b101d600680e480b3003407180a303f60d1202bc0410571013619a8ad28093003407740478366111c1fc83b903f9006600c86b4804f00340024019801a0064a5980850bce17b409f802709e2230415a869102260d041be880a804f003400c94b3057201042f385ed0c7a009c0248047001a03ca024c00d01f60ae4089869b0241)))) (q (q (ReplayFast.packedGroup 5 0x13c4a9a811f0041001e0018643005a18e4320920f0cfe18641d98031000a00040038d2d01d6515c06c81b304ce013a003c031022219cc33580030c82190c31c802d0c320ecc0028001000e00341d483c7051a1c1c4da81df0012004c05980fd0031003601881110ce60472003d20f010e13ec1e883df002e4a72001c001004a0034011802b000603e40138005233a001c00f402b806200040128005233a0d740138007066a03c40c98ab715460bfc56b400d806200040128005075200341ae83b701e2009c015819302fe021c04691d500aa073a015c03100020094002800d06ba0edc01383a901e2044433980b9036e042c0c9803903d618f40158951154627bc0b08e311c5208fc71c402b800a0d740788001010201a41738e28801b0004012800d004d00960d994570145007e000803100460cd403d8aa315ae2adc1ba82ff150100360008031001a007c0d280c2803f000400680a3006204443388003000a03ac304820b286e0334133879b2af61914907400d80060004018833d0b9a009404a8b69016e023413340038062044400080270006515c20c85cd2762001c0ef800d0ce6006401c80e703d6191431e80a10896099c7aa8f5103de37f200cca8101022e8a006c0ff00460b1c19a8a80800f001401883a900bd000e0138005233a00c402480b100060d6c21c80d48007028c01889b502fe12b4061837501e900060188bb3000600ac00f800700020dd410491ab00e60dac01b800502260f6400680a9085e17c400c85b71ab60c8c8d988e10c16082c0af8009019e500406984ff079e056c32281f3011e099cb0880631d2d00de0038cf10056000c1ba80072356007c0d08a03006201dc1b58073176601c400c808b054202a4961864504ce58447478e8b1bca3a6c74a8e991d2601440218200800f007c001803117660dac01b88c90346068403884f7000e00b4333801906ea16dc6ad877f015e032c8d9800903c60b340224037803e0dac0018375000a044c04b402b802a0724025401f803e00ac2d9941d297200ec0e6801f0056001400183d900ad00ae00f8005000600ac01b805786ea032a01bc02b0b6e46cc005801f000a26ac3d1800317660c8c34e9341019e06941608375015100ae00f8005000600c45d9800106ea00ac0e494b307f64eac05c80970156015c05f818f006b01bc476402b80060dd40028031009600ec0e682ad038e025c02c85772356084493180131af651ec47693b5291e35c405381d51bd63ba40fd8ee0803f00c40018071017200b401581a1006a0dd400f800306ea00c403880b9005a00ac4df81a1006a005401b82d500a646ac06b9263030e) (ReplayFast.packedGroup 4 0x1c0049459000a0dd40638003005a0004018819d0c721904007d397001b523c9da88ed28f6029c0068267019200fc65b400d9d123a3c0fb8e98801300140038375018e000c0168001006200f40ce86390c82523c9da88ed28f6040c053823900f9001e0068007000a36840048375012d00260068009000e000c0168001084610542128031280a003c017804d004d003e2e68261034a0944a0d801a801b001c002802d00023684018809300ce003418a83172332020c013400d800e001420c8009001e000c01680011b42107400680e500820402006d34b00390026000802d1b42001c0028009001a01040498075075a0ac41048003084a00c4a2b85cd0832019c1ca94330d920c5c14e92b10b5e125c08b80a50c8205043c582e4801b024c104802d00620a6c03382b28013001c0028da1056200041048003005a108c212800902360aa409d85af0cda1214160849f280212f425f83c30c7219042ea841903bd002600380051b420ac4001802d0002108c21292e728ae1064048800902aa0b041ba8041000a0ac404b80dd0c9200c447680350c8202045d181d303be0422004c005034a513c1ae810f25ba19240684007805a000420e8425002a4d74961929b113a04ea001c00100620444001802d076618643208007001e008c1df8e770d76)) (q (ReplayFast.packedGroup 3 0x191c228875b017a4ed402d88ed291e330c0b180a70a760302006c63f0c7a20e4a2a80db001a033401393b50f360382005c031000e0004008800f000a00540d9835f25de45bc8e583d300b20a5406a84bf09a6133c31f863d0026002c32485b507be568200ac00f000a05b4696803116da15640018007000200440508015012a02e49cd869d26821214a50401581da23b41eb947b007e089a007c007000202b40008007006201c405c8047000e01c400080310172068404580530013099c0664007805a01c4002800901260d6c03a8003000e00b400080310c8251ec007806101fa521c07b400f8c8218e4a2c800e8013) (q (ReplayFast.packedGroup 2 0x141af916f0d8e0a54055863f0219002e05193b500b6523ca3d80c5016e50e402e80e68013002c018800f000a0284003800100220054001800d0012004c04a80b927364b9c34e9341133e040424282090a8e0ed2009d3b500b651eca47806b01f603140df80cc8013028400986450052112c3ad80088027) (ReplayFast.packedGroup 1 0x380010012003c0028031004e03bc001800d11da002c19a8d2d021e09ec019400d8002001c0128009001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32735 : (runProg 6 (evenMask 217) (s32735,get4 s32735 0) p32735).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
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
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 30] [40] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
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
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h62 h64 h78 h88 h92 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u96 (R u88 Z1236 88) 96) 120)
  have u86 := (R u120 (R u96 (R u88 Z1242 88) 96) 120)
  have u84 := (R u120 (R u96 (R u88 Z1245 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1247 88) 96) 120)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32735 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R Z7315 u16 16),(R u1 Z3 1)⟩,⟨Z1045,Z4936,Z1045,Z1045⟩,⟨Z1949,(R Z5531 u87 87),Z1949,Z1949⟩,⟨(R u113 Z2713 113),(R Z6738 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z189 u72 72),(R Z4142 u78 78),(R Z7450 u92 92),(R Z189 u72 72)⟩,⟨Z1318,(R (R (R (R Z5086 u62 62) u78 78) u84 84) u126 126),Z1318,Z1318⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5722,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2999,Z6871,Z2999,Z2999⟩⟩,⟨⟨Z463,(R (R Z4614 u62 62) u126 126),(R Z7689 u92 92),Z463⟩,⟨Z1490,(R Z5221 u86 86),Z1490,Z1490⟩,⟨(R u45 Z2298 45),Z6066,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3339,Z6986,Z3339,Z3339⟩⟩,⟨⟨(R Z697 u16 16),(R (R Z4806 u72 72) u86 86),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5382 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2512 113),Z6384,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3589,Z7140,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R Z7348 u16 16),(R u65 Z31 65)⟩,⟨Z1105,(R Z4961 u86 86),Z1105,Z1105⟩,⟨Z1987,(R Z5565 u87 87),Z1987,Z1987⟩,⟨Z2807,(R Z6773 u16 16),Z2807,Z2807⟩⟩,⟨⟨(R u65 Z239 65),Z4208,Z7484,(R u65 Z239 65)⟩,⟨Z1342,(R (R Z5112 u78 78) u87 87),Z1342,Z1342⟩,⟨Z2204,(R (R Z5805 u62 62) u126 126),Z2204,Z2204⟩,⟨(R u64 Z3059 64),Z6903,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z509,(R (R Z4704 u62 62) u126 126),(R Z7749 u92 92),Z509⟩,⟨Z1513,Z5246,Z1513,Z1513⟩,⟨(R u109 Z2319 109),Z6136,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3434,Z7007,Z3434,Z3434⟩⟩,⟨⟨(R u96 Z813 96),(R Z4840 u72 72),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z1779,(R Z5409 u84 84),Z1779,Z1779⟩,⟨(R u49 Z2530 49),Z6436,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3641,Z7191,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4004 u72 72),(R Z7378 u16 16),(R u65 Z66 65)⟩,⟨Z1167,Z5011,Z1167,Z1167⟩,⟨Z2028,Z5595,Z2028,Z2028⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6800,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z302,(R Z4338 u86 86),Z7534,Z302⟩,⟨Z1381,(R Z5157 u78 78),Z1381,Z1381⟩,⟨(R u107 Z2230 107),(R (R Z5862 u62 62) u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3121 45),(R Z6926 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z559,(R (R (R Z4752 u72 72) u78 78) u84 84),Z7787,Z559⟩,⟨(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R Z5296 u62 62) u126 126),(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R (R Z1570 u78 78) u86 86) u126 126)⟩,⟨(R u45 Z2338 45),(R Z6234 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3488,Z7045,Z3488,Z3488⟩⟩,⟨⟨Z906,(R (R (R Z4881 u62 62) u72 72) u126 126),Z906,Z906⟩,⟨Z1849,(R Z5445 u86 86),Z1849,Z1849⟩,⟨(R u49 Z2579 49),Z6572,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3691,(R Z7248 u92 92),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4076,Z7408,(R u65 Z128 65)⟩,⟨Z1301,(R (R Z5054 u62 62) u126 126),Z1301,Z1301⟩,⟨Z2062,(R (R Z5661 u62 62) u126 126),Z2062,Z2062⟩,⟨(R Z2968 u62 62),(R Z6844 u92 92),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z357,Z4484,(R Z7595 u92 92),Z357⟩,⟨Z1423,(R Z5199 u84 84),Z1423,Z1423⟩,⟨(R u43 Z2247 43),Z5996,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3260 u128 128),(R Z6949 u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z618,(R (R (R Z4782 u62 62) u72 72) u126 126),Z618,Z618⟩,⟨(R u96 Z1604 96),(R (R Z5337 u84 84) u87 87),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2479,Z6316,Z2479,Z2479⟩,⟨Z3540,Z7092,Z3540,Z3540⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z4908 u78 78),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1885,(R Z5487 u86 86),Z1885,Z1885⟩,⟨Z2652,Z6692,Z2652,Z2652⟩,⟨Z3756,(R Z7296 u16 16),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R Z7323 u16 16),(R u65 Z19 65)⟩,⟨Z1068,(R Z4944 u84 84),Z1068,Z1068⟩,⟨Z1962,(R Z5536 u87 87),Z1962,Z1962⟩,⟨(R u113 Z2720 113),Z6745,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R Z4156 u78 78),Z7455,(R (R Z193 u72 72) u84 84)⟩,⟨Z1322,(R (R Z5093 u78 78) u86 86),Z1322,Z1322⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5736 u62 62) u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3018 43),Z6886,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z475,(R (R Z4642 u62 62) u126 126),Z7703,Z475⟩,⟨Z1497,(R Z5229 u87 87),Z1497,Z1497⟩,⟨(R u45 Z2305 45),Z6074,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3375,(R Z6994 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4815 u72 72) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1752,(R Z5387 u84 84),Z1752,Z1752⟩,⟨(R u113 Z2517 113),Z6406,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3595,Z7165,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R (R Z7355 u16 16) u92 92),(R u1 Z37 1)⟩,⟨Z1115,(R Z4970 u87 87),Z1115,Z1115⟩,⟨Z1991,(R (R (R Z5570 u62 62) u87 87) u126 126),Z1991,Z1991⟩,⟨(R u120 Z2816 120),Z6779,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z262,Z4224,Z7497,Z262⟩,⟨Z1352,(R Z5118 u78 78),Z1352,Z1352⟩,⟨(R u43 Z2212 43),(R (R Z5821 u62 62) u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3067,Z6908,Z3067,Z3067⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4732 u62 62) u126 126),(R Z7761 u92 92),(R u43 Z519 43)⟩,⟨Z1517,(R (R Z5256 u62 62) u126 126),Z1517,Z1517⟩,⟨(R u109 Z2323 109),Z6154,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3451,Z7013,Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4848 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1784,(R Z5416 u84 84),Z1784,Z1784⟩,⟨(R u113 Z2550 113),Z6498,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3654,Z7200,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4028 u72 72),(R Z7384 u16 16),(R u65 Z70 65)⟩,⟨(R Z1172 u24 24),Z5024,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2044,Z5617,Z2044,Z2044⟩,⟨Z2893,Z6809,Z2893,Z2893⟩⟩,⟨⟨Z310,(R (R (R Z4364 u62 62) u86 86) u126 126),Z7552,Z310⟩,⟨Z1386,(R (R (R Z5170 u62 62) u78 78) u126 126),Z1386,Z1386⟩,⟨(R u107 Z2235 107),(R (R Z5872 u62 62) u126 126),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3150 109),(R Z6930 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4760 u72 72) u78 78),Z7792,(R Z587 u16 16)⟩,⟨Z1585,(R (R Z5312 u62 62) u126 126),Z1585,Z1585⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z6252 u16 16),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3495,(R (R Z7058 u16 16) u92 92),Z3495,Z3495⟩⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R Z4888 u72 72),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1858,(R (R (R Z5452 u62 62) u86 86) u126 126),Z1858,Z1858⟩,⟨(R u113 Z2604 113),Z6586,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3710,(R Z7252 u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z158,Z4092,Z7417,Z158⟩,⟨Z1306,(R Z5060 u78 78),Z1306,Z1306⟩,⟨Z2076,(R (R Z5678 u62 62) u126 126),Z2076,Z2076⟩,⟨Z2975,Z6849,Z2975,Z2975⟩⟩,⟨⟨(R Z375 u16 16),Z4512,Z7600,(R Z375 u16 16)⟩,⟨Z1433,(R (R (R Z5206 u62 62) u84 84) u126 126),Z1433,Z1433⟩,⟨(R u43 Z2251 43),Z6014,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u64 Z3270 64),Z6954,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4790 u72 72) u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1611,(R Z5349 u84 84),Z1611,Z1611⟩,⟨(R Z2485 u128 128),Z6334,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3559,Z7102,Z3559,Z3559⟩⟩,⟨⟨Z991,(R Z4913 u78 78),Z991,Z991⟩,⟨Z1889,(R Z5494 u86 86),Z1889,Z1889⟩,⟨(R u120 Z2660 120),Z6716,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3761,(R Z7300 u16 16),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3843,(R Z7327 u16 16),(R u65 Z23 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R (R Z4950 u62 62) u84 84) u126 126),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1975,(R Z5541 u87 87),Z1975,Z1975⟩,⟨Z2734,Z6758,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z221 65),(R Z4172 u78 78),Z7459,(R u65 Z221 65)⟩,⟨Z1326,(R (R (R (R Z5100 u62 62) u78 78) u86 86) u126 126),Z1326,Z1326⟩,⟨Z2176,Z5746,Z2176,Z2176⟩,⟨(R u107 Z3035 107),Z6892,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z489,(R (R Z4666 u62 62) u126 126),(R Z7735 u92 92),Z489⟩,⟨Z1501,(R Z5234 u87 87),Z1501,Z1501⟩,⟨(R u45 Z2310 45),Z6088,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3394,(R Z6998 u92 92),Z3394,Z3394⟩⟩,⟨⟨Z756,(R (R Z4821 u72 72) u87 87),Z756,Z756⟩,⟨Z1768,(R Z5392 u84 84),Z1768,Z1768⟩,⟨Z2522,Z6416,Z2522,Z2522⟩,⟨Z3610,(R Z7177 u16 16),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3889,(R Z7363 u16 16),(R u1 Z42 1)⟩,⟨Z1159,Z4988,Z1159,Z1159⟩,⟨Z1995,(R Z5576 u87 87),Z1995,Z1995⟩,⟨Z2827,Z6785,Z2827,Z2827⟩⟩,⟨⟨Z272,(R (R Z4248 u62 62) u126 126),(R Z7525 u92 92),Z272⟩,⟨(R Z1356 u92 92),(R Z5127 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2218 43),Z5836,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3092,(R Z6917 u16 16),Z3092,Z3092⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4737 u72 72) u87 87),Z7773,(R u107 Z545 107)⟩,⟨Z1525,(R (R Z5266 u62 62) u126 126),Z1525,Z1525⟩,⟨(R u109 Z2327 109),Z6178,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3456,Z7019,Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4858 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1815 107),(R (R Z5420 u86 86) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),(R Z6534 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3672,Z7218,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4048 u72 72),(R Z7393 u16 16),(R u1 Z91 1)⟩,⟨Z1270,(R (R Z5034 u62 62) u126 126),Z1270,Z1270⟩,⟨Z2049,(R (R Z5636 u62 62) u126 126),Z2049,Z2049⟩,⟨(R u113 Z2930 113),Z6814,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z344,(R Z4404 u87 87),Z7558,Z344⟩,⟨(R Z1409 u92 92),(R Z5184 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2239 107),Z5962,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 Z3213 64),Z6937,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R (R Z4766 u62 62) u72 72) u78 78) u126 126),Z7825,(R Z591 u16 16)⟩,⟨Z1589,(R (R Z5319 u84 84) u86 86),Z1589,Z1589⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6261 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3503,Z7068,Z3503,Z3503⟩⟩,⟨⟨(R Z934 u86 86),(R Z4897 u72 72),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1873,(R (R (R Z5462 u62 62) u86 86) u126 126),Z1873,Z1873⟩,⟨(R u113 Z2616 113),Z6608,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3716,Z7257,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z162,Z4102,Z7421,Z162⟩,⟨Z1310,(R Z5066 u78 78),Z1310,Z1310⟩,⟨(R u120 Z2081 120),Z5690,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2987,Z6853,Z2987,Z2987⟩⟩,⟨⟨Z406,Z4534,Z7608,Z406⟩,⟨(R Z1438 u32 32),(R Z5210 u86 86),(R Z1438 u32 32),(R Z1438 u32 32)⟩,⟨(R u107 Z2271 107),(R Z6040 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3317,Z6962,Z3317,Z3317⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4796 u72 72) u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u96 (R u88 Z1653 88) 96),(R Z5355 u84 84),(R u96 (R u88 Z1653 88) 96),(R u96 (R u88 Z1653 88) 96)⟩,⟨(R u49 Z2499 49),Z6352,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3569,(R Z7129 u92 92),Z3569,Z3569⟩⟩,⟨⟨Z998,(R Z4922 u86 86),Z998,Z998⟩,⟨(R u109 Z1918 109),(R Z5507 u86 86),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2668,(R Z6721 u92 92),Z2668,Z2668⟩,⟨Z3773,(R Z7304 u16 16),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3849,(R (R Z7343 u16 16) u92 92),(R u65 Z27 65)⟩,⟨Z1101,(R Z4957 u86 86),Z1101,Z1101⟩,⟨Z1982,(R Z5559 u87 87),Z1982,Z1982⟩,⟨(R u120 Z2763 120),(R Z6768 u16 16),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4194 u86 86),Z7475,(R u65 Z231 65)⟩,⟨Z1338,(R (R Z5106 u78 78) u87 87),Z1338,Z1338⟩,⟨Z2200,Z5796,Z2200,Z2200⟩,⟨(R u107 Z3044 107),Z6896,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z505,(R (R Z4686 u62 62) u126 126),(R Z7739 u92 92),Z505⟩,⟨Z1506,Z5240,Z1506,Z1506⟩,⟨(R u109 Z2314 109),Z6112,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3417,Z7003,Z3417,Z3417⟩⟩,⟨⟨Z775,(R Z4830 u72 72),Z775,Z775⟩,⟨Z1774,(R (R (R Z5401 u62 62) u84 84) u126 126),Z1774,Z1774⟩,⟨(R u49 Z2526 49),Z6426,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3633,(R Z7181 u16 16),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3990 u72 72) u86 86),(R Z7367 u16 16),(R u65 Z62 65)⟩,⟨Z1163,(R (R Z5000 u62 62) u126 126),Z1163,Z1163⟩,⟨Z2018,(R (R (R Z5586 u62 62) u87 87) u126 126),Z2018,Z2018⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6790,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R Z4292 u84 84),(R Z7529 u92 92),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1361,(R Z5137 u78 78),Z1361,Z1361⟩,⟨(R u107 Z2226 107),(R (R Z5850 u62 62) u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3102 u92 92),(R (R Z6922 u16 16) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4745 u72 72),Z7779,(R u107 Z554 107)⟩,⟨(R (R Z1541 u32 32) u62 62),Z5284,(R (R Z1541 u32 32) u62 62),(R (R Z1541 u32 32) u62 62)⟩,⟨(R u45 Z2331 45),Z6206,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3463,Z7029,Z3463,Z3463⟩⟩,⟨⟨Z894,(R Z4873 u72 72),Z894,Z894⟩,⟨(R u107 Z1828 107),(R (R Z5430 u86 86) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2558 113),(R Z6552 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3682,Z7240,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4060 u84 84),Z7403,(R u65 Z117 65)⟩,⟨Z1281,(R (R Z5045 u62 62) u126 126),Z1281,Z1281⟩,⟨Z2054,(R (R Z5645 u62 62) u126 126),Z2054,Z2054⟩,⟨Z2946,(R Z6839 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z4462 u62 62) u126 126),(R Z7589 u92 92),(R (R Z350 u72 72) u87 87)⟩,⟨Z1416,(R (R Z5194 u84 84) u87 87),Z1416,Z1416⟩,⟨(R u43 Z2243 43),Z5986,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3248,Z6942,Z3248,Z3248⟩⟩,⟨⟨(R Z614 u92 92),(R Z4773 u72 72),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1594 u32 32),(R (R Z5331 u84 84) u87 87),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6298,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3522,Z7074,Z3522,Z3522⟩⟩,⟨⟨Z960,(R Z4904 u78 78),Z960,Z960⟩,⟨Z1881,(R (R (R Z5479 u62 62) u86 86) u126 126),Z1881,Z1881⟩,⟨Z2648,Z6674,Z2648,Z2648⟩,⟨Z3733,Z7281,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z166,Z4120,(R Z7444 u92 92),Z166⟩,⟨Z1314,(R (R Z5075 u78 78) u84 84),Z1314,Z1314⟩,⟨(R u120 Z2089 120),(R (R Z5700 u62 62) u126 126),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R Z2994 u126 126),Z6860,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u65 Z437 65),Z4592,Z7625,(R u65 Z437 65)⟩,⟨Z1468,(R Z5215 u86 86),Z1468,Z1468⟩,⟨(R u107 Z2275 107),Z6048,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3322,Z6966,Z3322,Z3322⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4801 u72 72) u86 86),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R u96 (R Z1674 u92 92) 96) u128 128),(R Z5362 u84 84),(R (R u96 (R Z1674 u92 92) 96) u128 128),(R (R u96 (R Z1674 u92 92) 96) u128 128)⟩,⟨(R u113 Z2508 113),Z6372,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3578,(R Z7134 u92 92),Z3578,Z3578⟩⟩,⟨⟨Z1005,Z4930,Z1005,Z1005⟩,⟨(R u109 Z1931 109),(R (R (R Z5519 u62 62) u87 87) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),Z6726,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3795,(R (R Z7310 u16 16) u92 92),Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3811,(R Z7316 u16 16),(R u1 Z5 1)⟩,⟨Z1063,(R (R Z4938 u84 84) u87 87),Z1063,Z1063⟩,⟨Z1955,(R Z5533 u87 87),Z1955,Z1955⟩,⟨(R u113 Z2714 113),Z6739,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4144 u78 78),(R Z7451 u92 92),(R (R Z190 u72 72) u84 84)⟩,⟨Z1319,(R (R (R Z5088 u78 78) u86 86) u87 87),Z1319,Z1319⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5723 u62 62) u126 126),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u43 Z3005 43),Z6872,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z470,(R (R Z4616 u62 62) u126 126),(R Z7693 u92 92),Z470⟩,⟨Z1492,(R Z5222 u87 87),Z1492,Z1492⟩,⟨(R u45 Z2299 45),Z6068,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3357,Z6990,Z3357,Z3357⟩⟩,⟨⟨Z724,(R (R Z4810 u72 72) u86 86),Z724,Z724⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5383 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2513 113),Z6386,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3591,Z7141,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R Z7351 u16 16),(R u65 Z32 65)⟩,⟨Z1112,(R Z4963 u86 86),Z1112,Z1112⟩,⟨Z1988,(R Z5566 u87 87),Z1988,Z1988⟩,⟨(R Z2809 u56 56),(R Z6774 u16 16),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z247,Z4210,Z7492,Z247⟩,⟨Z1343,(R (R (R (R Z5113 u62 62) u78 78) u87 87) u126 126),Z1343,Z1343⟩,⟨Z2205,(R (R Z5809 u62 62) u126 126),Z2205,Z2205⟩,⟨Z3061,Z6904,Z3061,Z3061⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4722 u62 62) u126 126),(R Z7750 u92 92),(R Z510 u78 78)⟩,⟨Z1514,Z5247,Z1514,Z1514⟩,⟨(R u109 Z2320 109),Z6140,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3436,Z7009,Z3436,Z3436⟩⟩,⟨⟨(R u96 Z822 96),(R Z4841 u72 72),(R u96 Z822 96),(R u96 Z822 96)⟩,⟨Z1780,(R (R (R Z5410 u62 62) u84 84) u126 126),Z1780,Z1780⟩,⟨(R u49 Z2531 49),Z6438,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3649,(R Z7192 u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4008 u72 72),(R Z7379 u16 16),(R u65 Z67 65)⟩,⟨Z1168,Z5021,Z1168,Z1168⟩,⟨Z2032,(R (R Z5596 u62 62) u126 126),Z2032,Z2032⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6801,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z305,(R Z4340 u86 86),Z7535,Z305⟩,⟨Z1382,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1382,Z1382⟩,⟨(R u107 Z2232 107),(R (R Z5866 u62 62) u126 126),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3143 109),(R Z6927 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z565,(R (R (R Z4754 u72 72) u78 78) u87 87),Z7788,Z565⟩,⟨Z1572,(R (R Z5301 u62 62) u126 126),Z1572,Z1572⟩,⟨(R u109 Z2356 109),(R Z6236 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3489,(R Z7053 u16 16),Z3489,Z3489⟩⟩,⟨⟨Z907,(R Z4882 u72 72),Z907,Z907⟩,⟨Z1850,(R Z5446 u86 86),Z1850,Z1850⟩,⟨(R u49 Z2588 49),Z6574,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3694,(R Z7249 u92 92),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4078,(R Z7413 u92 92),(R u65 Z130 65)⟩,⟨Z1302,(R (R Z5056 u62 62) u126 126),Z1302,Z1302⟩,⟨Z2064,Z5662,Z2064,Z2064⟩,⟨Z2970,(R Z6845 u92 92),Z2970,Z2970⟩⟩,⟨⟨Z360,Z4496,Z7597,Z360⟩,⟨Z1427,(R Z5201 u84 84),Z1427,Z1427⟩,⟨(R u43 Z2248 43),Z6006,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3261 u128 128),Z6950,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4783 u72 72),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u96 Z1605 96),(R (R (R (R Z5338 u62 62) u84 84) u87 87) u126 126),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2482 u128 128),Z6318,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3553,(R Z7097 u92 92),Z3553,Z3553⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z4909 u78 78),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1886,(R Z5488 u86 86),Z1886,Z1886⟩,⟨(R Z2653 u56 56),Z6694,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3758,(R (R Z7297 u16 16) u92 92),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R Z7324 u16 16),(R u65 Z20 65)⟩,⟨Z1088,(R Z4946 u84 84),Z1088,Z1088⟩,⟨Z1965,(R Z5537 u87 87),Z1965,Z1965⟩,⟨(R u113 Z2725 113),(R Z6748 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4160 u78 78),Z7456,(R u1 Z195 1)⟩,⟨Z1323,(R (R Z5094 u78 78) u86 86),Z1323,Z1323⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5741 u62 62) u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3028 107),Z6887,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z477,(R (R Z4644 u62 62) u126 126),Z7728,Z477⟩,⟨Z1498,(R Z5230 u87 87),Z1498,Z1498⟩,⟨(R u45 Z2306 45),Z6078,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3388,(R Z6995 u92 92),Z3388,Z3388⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4817 u72 72) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1754,(R (R (R Z5388 u62 62) u84 84) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2518 113),(R Z6410 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3598,(R Z7173 u16 16),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R (R Z7357 u16 16) u92 92),(R u1 Z38 1)⟩,⟨(R Z1116 u24 24),(R Z4972 u87 87),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1992,(R Z5571 u87 87),Z1992,Z1992⟩,⟨(R u120 Z2818 120),Z6780,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z263,Z4226,(R Z7512 u92 92),Z263⟩,⟨Z1353,(R Z5119 u78 78),Z1353,Z1353⟩,⟨(R u43 Z2213 43),(R (R Z5826 u62 62) u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u64 Z3070 64),Z6909,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4733 u72 72) u78 78),(R Z7763 u92 92),(R u43 Z522 43)⟩,⟨Z1518,Z5257,Z1518,Z1518⟩,⟨(R u109 Z2324 109),Z6156,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3452,Z7014,Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4851 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1789 43),(R (R (R Z5417 u62 62) u84 84) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2551 113),Z6506,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3656,Z7206,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4032 u72 72),(R Z7388 u16 16),(R u65 Z71 65)⟩,⟨(R Z1173 u24 24),Z5026,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2046,(R (R Z5623 u62 62) u126 126),Z2046,Z2046⟩,⟨(R u49 Z2902 49),Z6810,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z320,(R Z4376 u87 87),Z7553,Z320⟩,⟨Z1397,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1397,Z1397⟩,⟨(R u107 Z2236 107),Z5954,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3151 109),Z6932,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4761 u72 72) u78 78),Z7801,(R Z588 u16 16)⟩,⟨Z1586,(R (R (R Z5313 u84 84) u86 86) u87 87),Z1586,Z1586⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6256 u16 16) u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3496,(R Z7059 u16 16),Z3496,Z3496⟩⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R (R (R Z4892 u62 62) u72 72) u126 126),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1859,(R Z5453 u86 86),Z1859,Z1859⟩,⟨(R u113 Z2605 113),Z6588,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3712,(R Z7253 u92 92),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z159,Z4094,Z7418,Z159⟩,⟨Z1307,(R Z5061 u78 78),Z1307,Z1307⟩,⟨Z2077,Z5679,Z2077,Z2077⟩,⟨Z2976,Z6850,Z2976,Z2976⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4520,Z7601,(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1435 u32 32),(R Z5207 u84 84),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u43 Z2252 43),Z6020,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64),Z6955,(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4791 u72 72) u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1614,(R (R (R Z5350 u62 62) u84 84) u126 126),Z1614,Z1614⟩,⟨(R Z2486 u128 128),Z6336,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3560,Z7103,Z3560,Z3560⟩⟩,⟨⟨Z992,(R Z4915 u78 78),Z992,Z992⟩,⟨Z1890,(R (R (R Z5497 u62 62) u86 86) u126 126),Z1890,Z1890⟩,⟨Z2662,Z6717,Z2662,Z2662⟩,⟨Z3763,(R Z7301 u16 16),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3845,(R Z7328 u16 16),(R u65 Z24 65)⟩,⟨(R Z1093 u86 86),(R Z4951 u84 84),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1976,(R Z5556 u87 87),Z1976,Z1976⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z6764 u16 16),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4182 u62 62) u78 78) u126 126),Z7463,(R u65 Z225 65)⟩,⟨Z1327,(R (R Z5102 u78 78) u87 87),Z1327,Z1327⟩,⟨Z2177,(R (R Z5750 u62 62) u126 126),Z2177,Z2177⟩,⟨(R u107 Z3037 107),Z6893,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z495,(R (R Z4668 u62 62) u126 126),(R Z7736 u92 92),Z495⟩,⟨Z1503,Z5235,Z1503,Z1503⟩,⟨(R u45 Z2311 45),Z6092,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3395,(R Z6999 u92 92),Z3395,Z3395⟩⟩,⟨⟨Z772,(R (R Z4823 u72 72) u87 87),Z772,Z772⟩,⟨Z1769,(R Z5394 u84 84),Z1769,Z1769⟩,⟨(R u49 Z2523 49),Z6418,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3613,(R (R Z7178 u16 16) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3976 u72 72),(R Z7364 u16 16),(R u1 Z43 1)⟩,⟨Z1160,(R (R Z4989 u62 62) u126 126),Z1160,Z1160⟩,⟨Z1996,(R (R (R Z5579 u62 62) u87 87) u126 126),Z1996,Z1996⟩,⟨Z2830,Z6787,Z2830,Z2830⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z4266 u84 84),(R Z7526 u92 92),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R Z1357 u92 92),(R Z5129 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2223 43),(R (R Z5837 u62 62) u126 126),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3099 u128 128),(R Z6918 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4740 u72 72),Z7776,(R u107 Z547 107)⟩,⟨Z1527,Z5267,Z1527,Z1527⟩,⟨(R u109 Z2328 109),Z6182,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3458,Z7020,Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4868 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1818 107),(R (R Z5423 u86 86) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2555 113),(R Z6536 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3675,Z7225,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4052 u78 78),Z7398,(R u1 Z100 1)⟩,⟨Z1275,Z5035,Z1275,Z1275⟩,⟨Z2050,Z5640,Z2050,Z2050⟩,⟨(R u113 Z2934 113),Z6815,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R (R Z4414 u62 62) u87 87) u126 126),(R Z7578 u92 92),(R (R Z347 u72 72) u87 87)⟩,⟨(R Z1410 u92 92),(R (R (R Z5185 u62 62) u78 78) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2240 107),Z5972,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 Z3218 64),Z6938,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z593,(R (R Z4769 u72 72) u86 86),Z7844,Z593⟩,⟨Z1590,(R (R (R (R Z5325 u62 62) u84 84) u86 86) u126 126),Z1590,Z1590⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6278 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3506,Z7069,Z3506,Z3506⟩⟩,⟨⟨Z936,(R (R (R Z4901 u62 62) u72 72) u126 126),Z936,Z936⟩,⟨Z1875,(R Z5463 u86 86),Z1875,Z1875⟩,⟨(R u113 Z2617 113),Z6616,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3719,Z7261,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z163,Z4104,(R Z7434 u92 92),Z163⟩,⟨Z1311,(R Z5070 u78 78),Z1311,Z1311⟩,⟨(R u120 Z2083 120),(R (R Z5691 u62 62) u126 126),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z2988,Z6856,Z2988,Z2988⟩⟩,⟨⟨(R u1 Z414 1),Z4536,Z7609,(R u1 Z414 1)⟩,⟨(R Z1439 u32 32),(R Z5211 u86 86),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R u107 Z2272 107),Z6042,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3318,Z6963,Z3318,Z3318⟩⟩,⟨⟨(R Z665 u78 78),(R (R (R (R Z4797 u62 62) u72 72) u84 84) u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u96 Z1654 96),(R Z5357 u84 84),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u49 Z2505 49),(R Z6364 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3572,(R Z7131 u92 92),Z3572,Z3572⟩⟩,⟨⟨Z999,(R Z4923 u87 87),Z999,Z999⟩,⟨(R u109 Z1924 109),(R (R (R Z5508 u62 62) u86 86) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2671 120),Z6722,(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3774,(R Z7305 u16 16),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R Z7344 u16 16),(R u65 Z28 65)⟩,⟨Z1102,(R Z4958 u86 86),Z1102,Z1102⟩,⟨Z1984,(R Z5561 u87 87),Z1984,Z1984⟩,⟨(R u120 Z2772 120),(R (R Z6769 u16 16) u92 92),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4196 u86 86),Z7479,(R u65 Z232 65)⟩,⟨Z1339,(R (R Z5107 u78 78) u87 87),Z1339,Z1339⟩,⟨Z2201,Z5799,Z2201,Z2201⟩,⟨(R u107 Z3045 107),Z6897,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4687 u62 62) u126 126),(R Z7741 u92 92),(R Z506 u78 78)⟩,⟨Z1507,Z5242,Z1507,Z1507⟩,⟨(R u109 Z2315 109),Z6116,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3418,Z7004,Z3418,Z3418⟩⟩,⟨⟨Z776,(R Z4833 u72 72),Z776,Z776⟩,⟨Z1775,(R Z5402 u84 84),Z1775,Z1775⟩,⟨(R u49 Z2527 49),Z6430,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3635,(R Z7183 u16 16),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3992 u72 72) u86 86),(R Z7368 u16 16),(R u65 Z63 65)⟩,⟨Z1164,Z5001,Z1164,Z1164⟩,⟨Z2020,Z5587,Z2020,Z2020⟩,⟨(R u120 Z2872 120),(R Z6796 u92 92),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4296 u84 84),Z7531,(R (R Z298 u78 78) u86 86)⟩,⟨Z1362,(R Z5140 u78 78),Z1362,Z1362⟩,⟨(R u107 Z2227 107),(R (R Z5852 u62 62) u126 126),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z6923 u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4746 u72 72),Z7782,(R u107 Z556 107)⟩,⟨(R (R Z1542 u32 32) u62 62),(R (R Z5290 u62 62) u126 126),(R (R Z1542 u32 32) u62 62),(R (R Z1542 u32 32) u62 62)⟩,⟨(R u45 Z2333 45),Z6214,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3464,Z7032,Z3464,Z3464⟩⟩,⟨⟨Z895,(R (R (R Z4874 u62 62) u72 72) u126 126),Z895,Z895⟩,⟨Z1833,(R Z5435 u86 86),Z1833,Z1833⟩,⟨Z2574,(R Z6554 u92 92),Z2574,Z2574⟩,⟨Z3683,Z7242,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4062 u86 86),Z7405,(R u65 Z118 65)⟩,⟨Z1284,Z5046,Z1284,Z1284⟩,⟨Z2056,Z5646,Z2056,Z2056⟩,⟨Z2949,(R Z6840 u92 92),Z2949,Z2949⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z4464 u62 62) u126 126),(R Z7590 u92 92),(R (R Z351 u72 72) u87 87)⟩,⟨Z1417,(R Z5195 u84 84),Z1417,Z1417⟩,⟨(R u43 Z2244 43),(R Z5990 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3252,Z6943,Z3252,Z3252⟩⟩,⟨⟨(R Z615 u92 92),(R Z4775 u72 72),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u96 Z1599 96),(R (R Z5333 u84 84) u87 87),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2435,Z6300,Z2435,Z2435⟩,⟨Z3524,Z7078,Z3524,Z3524⟩⟩,⟨⟨Z962,(R (R Z4905 u78 78) u84 84),Z962,Z962⟩,⟨Z1882,(R Z5481 u86 86),Z1882,Z1882⟩,⟨(R Z2649 u56 56),Z6680,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3735,Z7288,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z167,(R Z4124 u78 78),(R Z7445 u92 92),Z167⟩,⟨Z1315,(R (R Z5079 u78 78) u84 84),Z1315,Z1315⟩,⟨(R u120 Z2092 120),Z5701,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R Z2995 u126 126),Z6863,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4600,Z7627,(R u65 Z440 65)⟩,⟨Z1471,(R Z5216 u86 86),Z1471,Z1471⟩,⟨(R u107 Z2276 107),Z6050,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3324,Z6967,Z3324,Z3324⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4802 u72 72) u86 86),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5364 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2509 113),Z6376,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3581,Z7137,Z3581,Z3581⟩⟩,⟨⟨Z1009,Z4931,Z1009,Z1009⟩,⟨Z1939,(R Z5520 u87 87),Z1939,Z1939⟩,⟨(R u49 Z2688 49),Z6727,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3797,(R Z7311 u16 16),Z3797,Z3797⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3813,(R Z7321 u16 16),(R u1 Z9 1)⟩,⟨Z1065,(R Z4939 u84 84),Z1065,Z1065⟩,⟨Z1956,(R Z5534 u87 87),Z1956,Z1956⟩,⟨(R u113 Z2718 113),Z6740,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4146 u78 78),Z7453,(R Z191 u84 84)⟩,⟨Z1320,(R (R Z5090 u78 78) u86 86),Z1320,Z1320⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5730 u62 62) u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u43 Z3009 43),Z6874,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z471,Z4620,(R Z7694 u92 92),Z471⟩,⟨Z1493,(R Z5223 u87 87),Z1493,Z1493⟩,⟨(R u45 Z2300 45),Z6069,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3359,(R Z6992 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R (R Z4811 u62 62) u72 72) u86 86) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1731,(R Z5384 u84 84),Z1731,Z1731⟩,⟨(R u113 Z2515 113),Z6388,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3593,Z7142,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R (R Z7353 u16 16) u92 92),(R u65 Z34 65)⟩,⟨Z1113,(R (R (R Z4964 u62 62) u86 86) u126 126),Z1113,Z1113⟩,⟨Z1989,(R Z5567 u87 87),Z1989,Z1989⟩,⟨(R Z2810 u56 56),(R Z6775 u16 16),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z258,Z4218,Z7493,Z258⟩,⟨Z1350,(R (R Z5114 u78 78) u87 87),Z1350,Z1350⟩,⟨Z2206,(R (R Z5814 u62 62) u126 126),Z2206,Z2206⟩,⟨(R u64 Z3063 64),Z6906,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4724 u62 62) u126 126),(R Z7754 u92 92),(R Z511 u78 78)⟩,⟨Z1515,Z5249,Z1515,Z1515⟩,⟨(R u109 Z2321 109),Z6148,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3437,Z7010,Z3437,Z3437⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z4844 u72 72),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1781,(R Z5411 u84 84),Z1781,Z1781⟩,⟨(R u49 Z2532 49),Z6440,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3652,Z7193,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4016 u72 72),(R Z7380 u16 16),(R u65 Z68 65)⟩,⟨(R Z1169 u24 24),Z5022,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2038,Z5597,Z2038,Z2038⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6802,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z308,(R Z4352 u86 86),Z7536,Z308⟩,⟨Z1383,(R Z5165 u78 78),Z1383,Z1383⟩,⟨(R u107 Z2233 107),Z5867,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3145 109),(R Z6928 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z579,(R (R Z4757 u72 72) u78 78),Z7789,Z579⟩,⟨Z1583,(R (R Z5305 u62 62) u126 126),Z1583,Z1583⟩,⟨(R u109 Z2357 109),(R Z6242 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3491,(R Z7054 u16 16),Z3491,Z3491⟩⟩,⟨⟨Z908,(R Z4886 u72 72),Z908,Z908⟩,⟨Z1853,(R Z5447 u86 86),Z1853,Z1853⟩,⟨(R u113 Z2602 113),Z6582,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3707,(R Z7250 u92 92),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z139,Z4086,Z7414,Z139⟩,⟨Z1304,(R (R Z5057 u78 78) u84 84),Z1304,Z1304⟩,⟨Z2067,Z5672,Z2067,Z2067⟩,⟨(R Z2971 u62 62),(R Z6846 u92 92),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z366,(R (R Z4506 u62 62) u126 126),Z7598,Z366⟩,⟨Z1428,(R Z5202 u84 84),Z1428,Z1428⟩,⟨(R u43 Z2249 43),Z6008,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3262 u128 128),Z6951,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u45 Z628 45),(R (R (R Z4785 u72 72) u84 84) u87 87),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u96 Z1608 96),(R (R Z5339 u84 84) u87 87),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2483,Z6320,Z2483,Z2483⟩,⟨Z3555,Z7098,Z3555,Z3555⟩⟩,⟨⟨(R Z986 u84 84),(R Z4910 u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1887,(R Z5491 u86 86),Z1887,Z1887⟩,⟨(R Z2654 u56 56),Z6713,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3759,(R Z7298 u16 16),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R Z7325 u16 16),(R u65 Z21 65)⟩,⟨(R (R Z1089 u86 86) u87 87),(R Z4947 u84 84),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1967,(R Z5539 u87 87),Z1967,Z1967⟩,⟨(R u113 Z2726 113),(R Z6754 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4166 u78 78),Z7457,(R u1 Z200 1)⟩,⟨Z1324,(R (R Z5095 u78 78) u86 86),Z1324,Z1324⟩,⟨Z2155,Z5744,Z2155,Z2155⟩,⟨(R u107 Z3031 107),Z6888,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z478,Z4648,(R Z7733 u92 92),Z478⟩,⟨Z1499,(R Z5232 u87 87),Z1499,Z1499⟩,⟨(R u45 Z2308 45),Z6082,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3392,(R Z6996 u92 92),Z3392,Z3392⟩⟩,⟨⟨Z750,(R (R Z4818 u72 72) u87 87),Z750,Z750⟩,⟨Z1755,(R Z5389 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2519 113),(R Z6412 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3599,(R Z7174 u16 16),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R (R Z7358 u16 16) u92 92),(R u1 Z39 1)⟩,⟨(R Z1119 u24 24),(R (R (R Z4977 u62 62) u87 87) u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1993,(R Z5574 u87 87),Z1993,Z1993⟩,⟨(R u120 Z2819 120),(R Z6783 u92 92),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z267,Z4232,(R Z7522 u92 92),Z267⟩,⟨(R Z1354 u92 92),(R (R (R Z5125 u62 62) u78 78) u126 126),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2214 43),(R (R Z5830 u62 62) u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u64 Z3071 64),Z6911,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4734 u72 72),(R Z7764 u92 92),(R u43 Z531 43)⟩,⟨Z1519,Z5262,Z1519,Z1519⟩,⟨(R u109 Z2325 109),Z6160,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3454,Z7016,Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4856 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1801 43),(R (R Z5418 u86 86) u87 87),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2552 113),Z6514,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3660,Z7216,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4042 u62 62) u72 72) u126 126),(R Z7390 u16 16),Z88⟩,⟨Z1254,(R (R Z5027 u62 62) u126 126),Z1254,Z1254⟩,⟨Z2047,(R (R Z5630 u62 62) u126 126),Z2047,Z2047⟩,⟨(R u113 Z2924 113),Z6812,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z323,(R Z4378 u87 87),Z7554,Z323⟩,⟨(R Z1407 u92 92),(R (R (R Z5181 u62 62) u78 78) u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2237 107),Z5956,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3153 u126 126),Z6933,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z589,(R (R Z4763 u72 72) u78 78),Z7810,Z589⟩,⟨Z1587,(R (R Z5314 u84 84) u86 86),Z1587,Z1587⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6258 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3498,(R Z7065 u16 16),Z3498,Z3498⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z4895 u72 72),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1862,(R Z5456 u86 86),Z1862,Z1862⟩,⟨(R u113 Z2613 113),Z6592,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3713,(R Z7254 u92 92),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z160,Z4096,Z7419,Z160⟩,⟨Z1308,(R Z5064 u78 78),Z1308,Z1308⟩,⟨(R u120 Z2078 120),(R (R Z5685 u62 62) u126 126),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z2982,Z6851,Z2982,Z2982⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4524,Z7602,(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1436 u32 32),(R (R Z5208 u86 86) u87 87),(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨(R u107 Z2269 107),Z6032,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),Z6956,(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4793 u72 72) u84 84),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1617,(R Z5351 u84 84),Z1617,Z1617⟩,⟨(R u49 Z2490 49),Z6340,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3561,Z7125,Z3561,Z3561⟩⟩,⟨⟨Z993,(R Z4918 u78 78),Z993,Z993⟩,⟨(R u45 Z1892 45),(R (R (R Z5501 u62 62) u86 86) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2665 120),Z6718,(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3764,(R Z7302 u16 16),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R Z7329 u16 16),(R u65 Z25 65)⟩,⟨(R Z1094 u87 87),(R Z4954 u86 86),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1979,(R (R (R Z5557 u62 62) u87 87) u126 126),Z1979,Z1979⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z6765 u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4184 u62 62) u78 78) u126 126),Z7464,(R u65 Z226 65)⟩,⟨Z1330,(R (R Z5103 u78 78) u87 87),Z1330,Z1330⟩,⟨Z2178,(R (R Z5752 u62 62) u126 126),Z2178,Z2178⟩,⟨(R u107 Z3041 107),Z6894,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z500,Z4676,(R Z7737 u92 92),Z500⟩,⟨Z1504,Z5236,Z1504,Z1504⟩,⟨(R u45 Z2312 45),Z6094,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3399,Z7001,Z3399,Z3399⟩⟩,⟨⟨Z773,(R (R (R (R Z4824 u62 62) u72 72) u87 87) u126 126),Z773,Z773⟩,⟨Z1770,(R (R (R Z5395 u62 62) u84 84) u126 126),Z1770,Z1770⟩,⟨(R u49 Z2524 49),Z6420,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3620,(R Z7179 u16 16),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3980 u72 72) u78 78),(R Z7365 u16 16),(R u1 Z44 1)⟩,⟨Z1161,Z4993,Z1161,Z1161⟩,⟨Z2006,(R Z5580 u87 87),Z2006,Z2006⟩,⟨(R Z2839 u87 87),Z6788,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4268 u84 84),(R Z7527 u92 92),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1359 u92 92),(R Z5130 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2224 43),(R (R Z5841 u62 62) u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z6919 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4742 u72 72),Z7777,(R u107 Z548 107)⟩,⟨Z1536,Z5282,Z1536,Z1536⟩,⟨Z2329,(R Z6194 u92 92),Z2329,Z2329⟩,⟨Z3460,Z7023,Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4870 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1819 107),(R (R Z5424 u86 86) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2556 113),(R Z6542 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3679,(R Z7238 u92 92),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4054,(R Z7401 u92 92),(R u65 Z115 65)⟩,⟨Z1276,Z5036,Z1276,Z1276⟩,⟨Z2051,(R (R Z5641 u62 62) u126 126),Z2051,Z2051⟩,⟨(R u113 Z2937 113),Z6830,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z348 u72 72),(R (R (R Z4416 u62 62) u87 87) u126 126),Z7586,(R Z348 u72 72)⟩,⟨(R Z1411 u92 92),(R (R (R Z5190 u62 62) u78 78) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2241 107),Z5978,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3220 64),Z6940,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z602,(R (R Z4770 u72 72) u87 87),Z602,Z602⟩,⟨Z1591,(R (R Z5328 u84 84) u87 87),Z1591,Z1591⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6280 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3517,(R Z7072 u92 92),Z3517,Z3517⟩⟩,⟨⟨Z941,(R Z4902 u72 72),Z941,Z941⟩,⟨Z1878,(R Z5473 u86 86),Z1878,Z1878⟩,⟨Z2626,Z6620,Z2626,Z2626⟩,⟨Z3721,Z7262,Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4114 u62 62) u126 126),Z7435,Z164⟩,⟨Z1312,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1312,Z1312⟩,⟨Z2086,(R (R Z5696 u62 62) u126 126),Z2086,Z2086⟩,⟨Z2992,Z6857,Z2992,Z2992⟩⟩,⟨⟨Z429,(R (R Z4546 u62 62) u126 126),Z7619,Z429⟩,⟨Z1466,(R Z5213 u86 86),Z1466,Z1466⟩,⟨(R u107 Z2273 107),Z6044,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3320,Z6964,Z3320,Z3320⟩⟩,⟨⟨Z688,(R (R Z4798 u72 72) u84 84),Z688,Z688⟩,⟨(R u96 (R u88 Z1659 88) 96),(R Z5360 u84 84),(R u96 (R u88 Z1659 88) 96),(R u96 (R u88 Z1659 88) 96)⟩,⟨(R u113 Z2506 113),Z6366,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3574,(R Z7132 u92 92),Z3574,Z3574⟩⟩,⟨⟨Z1003,Z4924,Z1003,Z1003⟩,⟨(R u109 Z1925 109),(R Z5509 u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2678 u84 84),Z6723,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3793,(R Z7307 u16 16),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3861,(R Z7345 u16 16),(R u65 Z29 65)⟩,⟨Z1103,(R Z4959 u86 86),Z1103,Z1103⟩,⟨Z1985,(R Z5563 u87 87),Z1985,Z1985⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z6770 u16 16),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4200 u87 87),Z7481,(R u65 Z233 65)⟩,⟨Z1340,(R (R Z5108 u78 78) u87 87),Z1340,Z1340⟩,⟨Z2202,(R (R Z5800 u62 62) u126 126),Z2202,Z2202⟩,⟨Z3047,Z6898,Z3047,Z3047⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4688 u62 62) u126 126),(R Z7742 u92 92),(R Z507 u78 78)⟩,⟨Z1509,Z5244,Z1509,Z1509⟩,⟨(R u109 Z2316 109),Z6120,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3432,Z7005,Z3432,Z3432⟩⟩,⟨⟨(R u96 Z809 96),(R (R (R Z4836 u62 62) u72 72) u126 126),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1776,(R Z5405 u84 84),Z1776,Z1776⟩,⟨(R u49 Z2528 49),Z6432,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3637,(R Z7184 u16 16),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3996 u72 72) u87 87),(R Z7370 u16 16),(R u65 Z64 65)⟩,⟨Z1165,Z5003,Z1165,Z1165⟩,⟨Z2021,Z5590,Z2021,Z2021⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6797,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z4306 u62 62) u84 84) u126 126),Z7532,(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1365,(R (R (R Z5146 u62 62) u78 78) u126 126),Z1365,Z1365⟩,⟨(R u107 Z2228 107),(R (R Z5855 u62 62) u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z6924 u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4748 u72 72),Z7783,(R u107 Z557 107)⟩,⟨(R (R Z1545 u32 32) u62 62),Z5291,(R (R Z1545 u32 32) u62 62),(R (R Z1545 u32 32) u62 62)⟩,⟨(R u45 Z2334 45),Z6218,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3465,(R Z7037 u16 16),Z3465,Z3465⟩⟩,⟨⟨Z904,(R Z4875 u72 72),Z904,Z904⟩,⟨Z1837,(R (R (R Z5441 u62 62) u86 86) u126 126),Z1837,Z1837⟩,⟨Z2575,(R Z6560 u92 92),Z2575,Z2575⟩,⟨Z3684,Z7244,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4064 u86 86),Z7406,(R u65 Z126 65)⟩,⟨Z1293,Z5048,Z1293,Z1293⟩,⟨Z2058,(R (R Z5650 u62 62) u126 126),Z2058,Z2058⟩,⟨Z2960,(R Z6842 u92 92),Z2960,Z2960⟩⟩,⟨⟨(R Z352 u87 87),Z4470,(R Z7592 u92 92),(R Z352 u87 87)⟩,⟨Z1421,(R Z5196 u84 84),Z1421,Z1421⟩,⟨(R u43 Z2245 43),(R Z5992 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3255,Z6944,Z3255,Z3255⟩⟩,⟨⟨(R Z616 u92 92),(R Z4779 u72 72),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u96 Z1601 96),(R (R Z5334 u84 84) u87 87),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2457 u16 16),(R Z6312 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3531,Z7086,Z3531,Z3531⟩⟩,⟨⟨Z982,(R (R Z4906 u78 78) u86 86),Z982,Z982⟩,⟨Z1883,(R Z5483 u86 86),Z1883,Z1883⟩,⟨(R Z2650 u56 56),Z6682,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3737,(R Z7293 u16 16),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z176,(R (R Z4132 u78 78) u86 86),(R Z7448 u92 92),Z176⟩,⟨Z1316,(R (R Z5081 u78 78) u84 84),Z1316,Z1316⟩,⟨(R Z2097 u72 72),(R (R Z5705 u62 62) u126 126),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R Z2997 u126 126),Z6869,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z459,Z4604,Z7628,Z459⟩,⟨Z1477,(R Z5219 u86 86),Z1477,Z1477⟩,⟨(R u107 Z2277 107),Z6058,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3326,Z6968,Z3326,Z3326⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4804 u72 72) u86 86),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z5371 u62 62) u84 84) u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2510 113),Z6378,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3583,Z7138,Z3583,Z3583⟩⟩,⟨⟨Z1042,Z4934,Z1042,Z1042⟩,⟨Z1943,(R Z5521 u87 87),Z1943,Z1943⟩,⟨(R u49 Z2694 49),Z6733,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3799,(R Z7312 u16 16),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3814,(R (R Z7322 u16 16) u92 92),(R u1 Z18 1)⟩,⟨Z1067,(R Z4941 u84 84),Z1067,Z1067⟩,⟨Z1959,(R Z5535 u87 87),Z1959,Z1959⟩,⟨(R u113 Z2719 113),Z6742,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R Z4148 u78 78),Z7454,(R (R Z192 u72 72) u84 84)⟩,⟨Z1321,(R (R Z5091 u78 78) u86 86),Z1321,Z1321⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5731,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3015 43),(R Z6885 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z472,Z4628,(R Z7695 u92 92),Z472⟩,⟨Z1494,(R Z5224 u87 87),Z1494,Z1494⟩,⟨(R u45 Z2301 45),Z6072,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3372,(R Z6993 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4814 u72 72) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1742,(R Z5385 u84 84),Z1742,Z1742⟩,⟨(R u113 Z2516 113),Z6392,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3594,Z7150,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z35,Z3881,(R (R Z7354 u16 16) u92 92),Z35⟩,⟨Z1114,(R Z4968 u87 87),Z1114,Z1114⟩,⟨Z1990,(R Z5569 u87 87),Z1990,Z1990⟩,⟨(R u120 Z2815 120),(R Z6777 u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z261,Z4220,Z7496,Z261⟩,⟨Z1351,(R Z5115 u78 78),Z1351,Z1351⟩,⟨(R u43 Z2210 43),(R (R Z5816 u62 62) u126 126),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u64 Z3065 64),(R Z6907 u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z512,(R (R Z4730 u62 62) u126 126),(R Z7759 u92 92),Z512⟩,⟨Z1516,Z5255,Z1516,Z1516⟩,⟨(R u109 Z2322 109),Z6152,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3439,Z7012,Z3439,Z3439⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4847 u62 62) u72 72) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1782,(R (R (R Z5415 u62 62) u84 84) u126 126),Z1782,Z1782⟩,⟨(R u113 Z2549 113),Z6442,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3653,Z7196,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4020 u72 72),(R Z7381 u16 16),(R u65 Z69 65)⟩,⟨(R Z1170 u24 24),Z5023,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2043,(R (R Z5606 u62 62) u126 126),Z2043,Z2043⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z6808 u92 92),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z309,(R (R (R Z4362 u62 62) u86 86) u126 126),Z7540,Z309⟩,⟨Z1385,(R Z5169 u78 78),Z1385,Z1385⟩,⟨(R u107 Z2234 107),(R (R Z5868 u62 62) u126 126),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3147 109),(R Z6929 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4759 u72 72) u78 78),Z7791,(R Z586 u16 16)⟩,⟨Z1584,(R (R Z5310 u62 62) u126 126),Z1584,Z1584⟩,⟨(R u109 Z2360 109),(R Z6244 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3493,(R Z7055 u16 16),Z3493,Z3493⟩⟩,⟨⟨Z929,(R (R (R Z4887 u62 62) u72 72) u126 126),Z929,Z929⟩,⟨Z1856,(R Z5451 u86 86),Z1856,Z1856⟩,⟨(R u113 Z2603 113),Z6584,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3708,(R Z7251 u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,Z4088,Z7415,Z141⟩,⟨Z1305,(R (R Z5059 u78 78) u87 87),Z1305,Z1305⟩,⟨(R Z2072 u56 56),Z5673,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R Z2972 u62 62),Z6848,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4508 u62 62) u126 126),Z7599,(R (R Z374 u16 16) u24 24)⟩,⟨Z1429,(R Z5205 u84 84),Z1429,Z1429⟩,⟨(R u43 Z2250 43),Z6012,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3263,Z6953,Z3263,Z3263⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4787 u72 72) u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1610,(R Z5347 u84 84),Z1610,Z1610⟩,⟨(R Z2484 u128 128),Z6332,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3557,Z7101,Z3557,Z3557⟩⟩,⟨⟨(R Z988 u87 87),(R Z4912 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1888,(R (R (R Z5492 u62 62) u86 86) u126 126),Z1888,Z1888⟩,⟨(R u120 Z2659 120),(R Z6715 u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3760,(R Z7299 u16 16),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3842,(R Z7326 u16 16),(R u65 Z22 65)⟩,⟨(R (R Z1090 u86 86) u87 87),(R Z4949 u84 84),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1973,(R (R (R Z5540 u62 62) u87 87) u126 126),Z1973,Z1973⟩,⟨Z2731,Z6756,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z206 1),(R Z4168 u78 78),Z7458,(R u1 Z206 1)⟩,⟨Z1325,(R (R Z5096 u78 78) u86 86),Z1325,Z1325⟩,⟨Z2175,(R (R Z5745 u62 62) u126 126),Z2175,Z2175⟩,⟨(R u107 Z3033 107),(R Z6891 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z483,Z4652,(R Z7734 u92 92),Z483⟩,⟨Z1500,(R (R (R Z5233 u62 62) u87 87) u126 126),Z1500,Z1500⟩,⟨(R u45 Z2309 45),Z6086,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3393,(R Z6997 u92 92),Z3393,Z3393⟩⟩,⟨⟨Z752,(R (R Z4819 u72 72) u87 87),Z752,Z752⟩,⟨Z1756,(R Z5391 u84 84),Z1756,Z1756⟩,⟨(R u113 Z2521 113),Z6414,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3601,(R Z7175 u16 16),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3887,(R (R Z7360 u16 16) u92 92),(R u1 Z41 1)⟩,⟨(R Z1121 u24 24),Z4985,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1994,(R (R (R Z5575 u62 62) u87 87) u126 126),Z1994,Z1994⟩,⟨(R u120 Z2821 120),Z6784,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z269,(R (R Z4246 u62 62) u126 126),(R Z7523 u92 92),Z269⟩,⟨(R Z1355 u92 92),(R Z5126 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2216 43),(R (R Z5835 u62 62) u126 126),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3080,Z6915,Z3080,Z3080⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4736 u72 72) u86 86),Z7772,(R u107 Z542 107)⟩,⟨Z1524,Z5265,Z1524,Z1524⟩,⟨(R u109 Z2326 109),Z6164,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3455,Z7017,Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4857 u62 62) u72 72) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1807,(R (R Z5419 u86 86) u87 87),Z1807,Z1807⟩,⟨(R u113 Z2553 113),Z6518,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3671,(R Z7217 u92 92),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4044 u62 62) u72 72) u126 126),(R Z7392 u16 16),(R u1 Z89 1)⟩,⟨Z1255,Z5028,Z1255,Z1255⟩,⟨Z2048,Z5632,Z2048,Z2048⟩,⟨(R u113 Z2928 113),Z6813,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z341,(R Z4392 u87 87),Z7557,Z341⟩,⟨(R Z1408 u92 92),(R Z5182 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2238 107),Z5960,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3211,(R Z6936 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4765 u72 72) u78 78),Z7813,(R Z590 u16 16)⟩,⟨Z1588,(R (R Z5316 u84 84) u86 86),Z1588,Z1588⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6260 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3500,(R Z7066 u16 16),Z3500,Z3500⟩⟩,⟨⟨(R Z933 u84 84),(R (R (R Z4896 u62 62) u72 72) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1863,(R Z5457 u86 86),Z1863,Z1863⟩,⟨(R u113 Z2614 113),Z6594,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3715,(R Z7255 u92 92),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z161,Z4100,Z7420,Z161⟩,⟨Z1309,(R Z5065 u78 78),Z1309,Z1309⟩,⟨Z2080,Z5686,Z2080,Z2080⟩,⟨Z2986,Z6852,Z2986,Z2986⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4532,Z7603,(R (R Z379 u16 16) u24 24)⟩,⟨Z1437,(R Z5209 u86 86),Z1437,Z1437⟩,⟨(R u107 Z2270 107),Z6034,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64),(R Z6961 u92 92),(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4794 u72 72) u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1624 u87 87),(R Z5352 u84 84),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2496 49),Z6350,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3564,(R Z7128 u92 92),Z3564,Z3564⟩⟩,⟨⟨Z997,(R (R (R Z4919 u62 62) u78 78) u126 126),Z997,Z997⟩,⟨(R u45 Z1904 45),(R (R (R Z5506 u62 62) u86 86) u126 126),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u120 Z2666 120),Z6720,(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3765,(R Z7303 u16 16),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3848,(R Z7330 u16 16),(R u65 Z26 65)⟩,⟨Z1100,(R Z4955 u86 86),Z1100,Z1100⟩,⟨Z1981,(R Z5558 u87 87),Z1981,Z1981⟩,⟨(R Z2757 u56 56),(R Z6766 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4188 u78 78),Z7465,(R u65 Z227 65)⟩,⟨Z1333,(R (R Z5104 u78 78) u87 87),Z1333,Z1333⟩,⟨Z2197,(R (R Z5794 u62 62) u126 126),Z2197,Z2197⟩,⟨(R u107 Z3042 107),Z6895,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z501,(R (R Z4685 u62 62) u126 126),(R Z7738 u92 92),Z501⟩,⟨Z1505,Z5238,Z1505,Z1505⟩,⟨(R u109 Z2313 109),(R Z6108 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3401,Z7002,Z3401,Z3401⟩⟩,⟨⟨Z774,(R (R Z4825 u72 72) u87 87),Z774,Z774⟩,⟨Z1771,(R Z5397 u84 84),Z1771,Z1771⟩,⟨(R u49 Z2525 49),Z6422,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3632,(R Z7180 u16 16),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3984 u72 72),(R Z7366 u16 16),(R u1 Z45 1)⟩,⟨Z1162,Z4994,Z1162,Z1162⟩,⟨Z2017,(R (R (R Z5584 u62 62) u87 87) u126 126),Z2017,Z2017⟩,⟨(R u120 Z2869 120),Z6789,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z4280 u84 84),(R Z7528 u92 92),(R (R Z296 u72 72) u86 86)⟩,⟨Z1360,(R (R (R Z5136 u62 62) u78 78) u126 126),Z1360,Z1360⟩,⟨(R u43 Z2225 43),(R (R Z5845 u62 62) u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z6921 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4743 u72 72),Z7778,(R u107 Z551 107)⟩,⟨(R Z1540 u32 32),(R (R Z5283 u62 62) u126 126),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u45 Z2330 45),Z6198,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3462,Z7027,Z3462,Z3462⟩⟩,⟨⟨Z883,(R Z4871 u72 72),Z883,Z883⟩,⟨(R u107 Z1827 107),(R (R (R (R Z5429 u62 62) u86 86) u87 87) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2557 113),(R Z6550 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3680,Z7239,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4056,Z7402,(R u65 Z116 65)⟩,⟨Z1278,(R (R Z5040 u62 62) u126 126),Z1278,Z1278⟩,⟨Z2053,Z5642,Z2053,Z2053⟩,⟨Z2942,Z6833,Z2942,Z2942⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4461 u62 62) u126 126),(R Z7588 u92 92),(R (R Z349 u72 72) u87 87)⟩,⟨Z1415,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1415,Z1415⟩,⟨Z2242,Z5980,Z2242,Z2242⟩,⟨Z3237,Z6941,Z3237,Z3237⟩⟩,⟨⟨(R Z612 u92 92),(R Z4772 u72 72),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1592,(R (R Z5329 u84 84) u87 87),Z1592,Z1592⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6296,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3521,Z7073,Z3521,Z3521⟩⟩,⟨⟨Z959,(R (R (R Z4903 u62 62) u72 72) u126 126),Z959,Z959⟩,⟨Z1879,(R Z5476 u86 86),Z1879,Z1879⟩,⟨Z2628,Z6638,Z2628,Z2628⟩,⟨Z3724,Z7263,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4116 u62 62) u126 126),Z7442,Z165⟩,⟨Z1313,(R Z5072 u78 78),Z1313,Z1313⟩,⟨(R u120 Z2087 120),Z5697,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R Z2993 u126 126),Z6858,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4548 u62 62) u126 126),Z7623,(R u65 Z434 65)⟩,⟨Z1467,(R Z5214 u86 86),Z1467,Z1467⟩,⟨(R u107 Z2274 107),Z6046,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3321,Z6965,Z3321,Z3321⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4799 u72 72) u86 86) u87 87),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u96 (R u88 Z1665 88) 96),(R (R (R Z5361 u62 62) u84 84) u126 126),(R u96 (R u88 Z1665 88) 96),(R u96 (R u88 Z1665 88) 96)⟩,⟨(R u113 Z2507 113),Z6368,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3575,(R Z7133 u92 92),Z3575,Z3575⟩⟩,⟨⟨Z1004,Z4926,Z1004,Z1004⟩,⟨(R u109 Z1930 109),(R Z5513 u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2681,Z6725,Z2681,Z2681⟩,⟨Z3794,(R Z7309 u16 16),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3866,(R Z7346 u16 16),(R u65 Z30 65)⟩,⟨Z1104,(R Z4960 u86 86),Z1104,Z1104⟩,⟨Z1986,(R (R (R Z5564 u62 62) u87 87) u126 126),Z1986,Z1986⟩,⟨Z2787,(R Z6772 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z237 65),Z4206,Z7483,(R u65 Z237 65)⟩,⟨Z1341,(R (R Z5110 u78 78) u87 87),Z1341,Z1341⟩,⟨Z2203,Z5801,Z2203,Z2203⟩,⟨Z3052,(R Z6901 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4702 u62 62) u126 126),(R Z7744 u92 92),(R Z508 u78 78)⟩,⟨Z1510,(R (R Z5245 u62 62) u126 126),Z1510,Z1510⟩,⟨(R u109 Z2317 109),(R Z6132 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3433,Z7006,Z3433,Z3433⟩⟩,⟨⟨Z810,(R Z4838 u72 72),Z810,Z810⟩,⟨Z1778,(R (R (R Z5406 u62 62) u84 84) u126 126),Z1778,Z1778⟩,⟨(R u49 Z2529 49),Z6434,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3639,(R Z7186 u16 16),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4002 u72 72),(R Z7377 u16 16),(R u65 Z65 65)⟩,⟨Z1166,(R (R Z5010 u62 62) u126 126),Z1166,Z1166⟩,⟨Z2022,Z5593,Z2022,Z2022⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6798,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z300,(R (R (R Z4308 u62 62) u84 84) u126 126),Z7533,Z300⟩,⟨Z1371,(R Z5147 u78 78),Z1371,Z1371⟩,⟨(R u107 Z2229 107),(R (R Z5860 u62 62) u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3105,(R Z6925 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4749 u62 62) u72 72) u126 126),Z7784,(R u107 Z558 107)⟩,⟨(R u96 Z1546 96),Z5295,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u45 Z2336 45),Z6226,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3467,(R Z7043 u92 92),Z3467,Z3467⟩⟩,⟨⟨Z905,(R Z4880 u72 72),Z905,Z905⟩,⟨Z1838,(R Z5443 u86 86),Z1838,Z1838⟩,⟨(R u49 Z2576 49),(R Z6562 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3688,Z7246,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4068 u87 87),Z7407,(R u65 Z127 65)⟩,⟨Z1296,(R (R Z5049 u62 62) u126 126),Z1296,Z1296⟩,⟨Z2060,(R (R Z5652 u62 62) u126 126),Z2060,Z2060⟩,⟨Z2962,(R Z6843 u92 92),Z2962,Z2962⟩⟩,⟨⟨Z354,Z4480,(R Z7593 u92 92),Z354⟩,⟨Z1422,(R Z5197 u84 84),Z1422,Z1422⟩,⟨(R u43 Z2246 43),Z5994,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3258 u128 128),Z6946,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4781 u72 72),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u96 Z1602 96),(R (R Z5335 u84 84) u87 87),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2476,Z6314,Z2476,Z2476⟩,⟨Z3536,Z7087,Z3536,Z3536⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R Z4907 u78 78) u87 87),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1884,(R (R (R Z5486 u62 62) u86 86) u126 126),Z1884,Z1884⟩,⟨(R Z2651 u56 56),Z6690,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3741,(R Z7294 u16 16),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4136 u78 78) u87 87),(R Z7449 u92 92),(R (R Z188 u72 72) u84 84)⟩,⟨Z1317,(R (R Z5085 u78 78) u84 84),Z1317,Z1317⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5707 u62 62) u126 126),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2998 u126 126),Z6870,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z460,Z4610,(R Z7688 u92 92),Z460⟩,⟨Z1489,(R (R (R Z5220 u62 62) u86 86) u126 126),Z1489,Z1489⟩,⟨(R u107 Z2278 107),(R Z6062 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3328,(R Z6982 u92 92),Z3328,Z3328⟩⟩,⟨⟨Z696,(R (R Z4805 u72 72) u86 86),Z696,Z696⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5372 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2511 113),Z6380,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3585,Z7139,Z3585,Z3585⟩⟩,⟨⟨Z1044,(R (R Z4935 u62 62) u126 126),Z1044,Z1044⟩,⟨Z1944,(R (R (R Z5530 u62 62) u87 87) u126 126),Z1944,Z1944⟩,⟨(R u113 Z2708 113),Z6735,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3800,(R Z7313 u16 16),Z3800,Z3800⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32735 ok32735)
