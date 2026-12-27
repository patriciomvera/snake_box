import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s32924 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8389566525) (lf 7674638258362913259556) (lf 57349)) (node (lf 990895282853200012) (lf 112163273277516) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 94905178124558541550600218) (lf 1080966172667019322) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023575) (lf 6936723444023752441864) (lf 2023575) (lf 2023575))) (node (node (lf 9740205143287027277828) (lf 3375385) (lf 8707718980185845383210) (lf 9740205143287027277828)) (node (lf 12416589961) (lf 927820696397660176) (lf 12416589961) (lf 12416589961)) (node (lf 35738356260913) (lf 1144024264971386952) (lf 35738356260913) (lf 35738356260913)) (node (lf 876647) (lf 6936723446222775697420) (lf 876647) (lf 876647))) (node (node (lf 927828394321764490) (lf 3342661) (lf 8781713142954398154832) (lf 927828394321764490)) (node (lf 8707709976289488437388) (lf 954849988058710046) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 1098994316951322636) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 8707709957593427836942) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671562903) (lf 107212585041944) (lf 10671562903) (lf 10671562903)) (node (lf 64325524299827) (lf 109959484866606) (lf 64325524299827) (lf 64325524299827)) (node (lf 44535388905489) (lf 1098994318964588586) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194289) (lf 846766900637040676) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 1204363) (lf 8523849849) (lf 7231970443788607258660) (lf 1204363)) (node (lf 8191210140627843104918) (lf 10939760736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7010609527555859234970) (lf 1144016568390221882) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16711885001) (lf 7231970428395444469768) (lf 16711885001) (lf 16711885001))) (node (node (lf 2885787659) (lf 3309861) (lf 7674692308155511570480) (lf 2885787659)) (node (lf 129204227498123) (lf 9150296712871999160344) (lf 129204227498123) (lf 129204227498123)) (node (lf 97926681079912863791333380) (lf 1144026463994871884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 6936777489418304241676) (lf 1990851) (lf 1990851))) (node (node (lf 79724190736521) (lf 3359063) (lf 79724190736521) (lf 79724190736521)) (node (lf 61026049810447) (lf 1144001175226941470) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912724033677) (lf 950362885400789012) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792233005) (lf 6567779561946705330196) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10330573028832560971784) (lf 13087014958) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 93091568025198314593337364) (lf 100059853537332) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912724066449) (lf 1099000916571226162) (lf 114912724066449) (lf 114912724066449)) (node (lf 68727329415221) (lf 936842191719497770) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 4630814725) (lf 8121098337) (lf 7674674288259443916838) (lf 4630814725)) (node (lf 1466531) (lf 79171280027664) (lf 1466531) (lf 1466531)) (node (lf 68723570810925) (lf 113256140750912) (lf 68723570810925) (lf 68723570810925)) (node (lf 1810587) (lf 6936615359831718608908) (lf 1810587) (lf 1810587))) (node (node (lf 9887797121270329483274) (lf 3211569) (lf 7674692309255023198258) (lf 9887797121270329483274)) (node (lf 59927477723179) (lf 819738703387082776) (lf 59927477723179) (lf 59927477723179)) (node (lf 15503843527) (lf 1117009264142909524) (lf 15503843527) (lf 15503843527)) (node (lf 16443547845) (lf 720657313769357326) (lf 16443547845) (lf 16443547845))) (node (node (lf 114910844690577) (lf 3178861) (lf 114910844690577) (lf 114910844690577)) (node (lf 62125695672337) (lf 94564442816556) (lf 62125695672337) (lf 62125695672337)) (node (lf 100949364644900102929465414) (lf 950352990869733412) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994217999302828) (lf 9002776801278559600660) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7969822190145161560200) (lf 900827140340645946) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015642841239) (lf 112158508154932) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632900) (lf 5239505895649074839560) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147447) (lf 1098976176351641650) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 11208302727) (lf 3227913) (lf 8707655929791062081578) (lf 11208302727)) (node (lf 15503646887) (lf 79171280175120) (lf 15503646887) (lf 15503646887)) (node (lf 34638576148527) (lf 1144046255204073536) (lf 34638576148527) (lf 34638576148527)) (node (lf 8389369933) (lf 801728703997820940) (lf 8389369933) (lf 8389369933))) (node (node (lf 1171471) (lf 3391803) (lf 9003074058645175894072) (lf 1171471)) (node (lf 95119232770189) (lf 1080947480969609240) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455598217) (lf 1004417075240370184) (lf 114912455598217) (lf 114912455598217)) (node (lf 16711999689) (lf 8707610878401625505806) (lf 16711999689) (lf 16711999689))) (node (node (lf 10182836929063844724740) (lf 3187075) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 92487031319406406334308386) (lf 8321925166) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8781650092566125297806) (lf 950352991003951142) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144046262788341966) (lf 9002839851673342902292) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10403094669) (lf 136350381572160) (lf 10403094669) (lf 10403094669)) (node (lf 66524816023605) (lf 1116992771199598646) (lf 66524816023605) (lf 66524816023605)) (node (lf 974919) (lf 6936642379230459625480) (lf 974919) (lf 974919)) (node (lf 16712114393) (lf 1098992669026058320) (lf 16712114393) (lf 16712114393))))) (node (node (node (node (lf 155655) (lf 114852565098911132447113276) (lf 6936777502612443775012) (lf 155655)) (node (lf 10551960965571011592206) (lf 113262784905294) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 103916399648939) (lf 900822188377571386) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973385289) (lf 7010528434717234380808) (lf 5973385289) (lf 5973385289))) (node (node (lf 10268778631) (lf 3490073) (lf 6936777509209513541680) (lf 10268778631)) (node (lf 828759099600830600) (lf 1080943082923098128) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 4362592305) (lf 1144024264971616328) (lf 4362592305) (lf 4362592305)) (node (lf 1892581) (lf 6936741460621285212172) (lf 1892581) (lf 1892581))) (node (node (lf 9346855575561) (lf 3375437) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026184060971) (lf 819741997895434270) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928551661581) (lf 950352989393338382) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 8781713106670514438158) (lf 15906726091) (lf 15906726091))) (node (node (lf 12282159251) (lf 107212987285534) (lf 12282159251) (lf 12282159251)) (node (lf 33538930286629) (lf 113258019799086) (lf 33538930286629) (lf 33538930286629)) (node (lf 62128917192777) (lf 1004406082808283184) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057660081) (lf 1062939682751217700) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1597587) (lf 8523817073) (lf 9002857874867945439268) (lf 1597587)) (node (lf 10805829785) (lf 131954482577520) (lf 10805829785) (lf 10805829785)) (node (lf 9224218816401005428890) (lf 1080973869248479296) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 761931) (lf 9002857859474782650376) (lf 761931) (lf 761931))) (node (node (lf 11476770955) (lf 3227943) (lf 8707718983484380266544) (lf 11476770955)) (node (lf 1053936882281627786) (lf 1080947480969199640) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 117111478853765) (lf 113258019946574) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 7674674273965792755724) (lf 1876069) (lf 1876069))) (node (node (lf 88520417992841) (lf 3359067) (lf 88520417992841) (lf 88520417992841)) (node (lf 61027123585039) (lf 918821193724297246) (lf 61027123585039) (lf 61027123585039)) (node (lf 130306960629957) (lf 116009886548010) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824881924623227781164) (lf 7231862348601457147924) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 101715631349911) (lf 139651063988270) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638441930791) (lf 102258876825652) (lf 34638441930791) (lf 34638441930791)) (node (lf 941365585509941392) (lf 1062965522885083192) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 68727329300533) (lf 801737501433020464) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 13221568645) (lf 3162371) (lf 7231970444888118886438) (lf 13221568645)) (node (lf 10773348923200854310916) (lf 79169132593168) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12685099180) (lf 1144027563506122816) (lf 12685099180) (lf 12685099180)) (node (lf 2056403) (lf 6272559594774731063308) (lf 2056403) (lf 2056403))) (node (node (lf 95117487743115) (lf 3375413) (lf 9002866889763781591090) (lf 95117487743115)) (node (lf 59926672416805) (lf 83569326686232) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 131949717749856) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 747685508603494414) (lf 7449927719) (lf 7449927719))) (node (node (lf 7674638256168252850316) (lf 3309933) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11216124826914795126800) (lf 1116987273641459756) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 100949364644899552838074382) (lf 950357388916310052) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110621361578709332567834670) (lf 7674638249566820237332) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1302683) (lf 102265521143866) (lf 1302683) (lf 1302683)) (node (lf 9076653869361651925142) (lf 131948912312372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307415701) (lf 7674476113383164837896) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130803) (lf 1062950677867495480) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 13355835527) (lf 3195149) (lf 8707664936990316838954) (lf 13355835527)) (node (lf 12416508069) (lf 1143993478645547024) (lf 12416508069) (lf 12416508069)) (node (lf 69823216705567) (lf 7600977402648716738632) (lf 69823216705567) (lf 69823216705567)) (node (lf 794719) (lf 1062937482385784844) (lf 794719) (lf 794719))) (node (node (lf 43433863667727) (lf 3178813) (lf 7674728343549600366652) (lf 43433863667727)) (node (lf 130303739125901) (lf 1080947481775046680) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027399305) (lf 950349690724188172) (lf 14027399305) (lf 14027399305)) (node (lf 16175112393) (lf 6936768483318561112078) (lf 16175112393) (lf 16175112393))) (node (node (lf 10268876947) (lf 3506557) (lf 10268876947) (lf 10268876947)) (node (lf 133603213598867) (lf 102258876825646) (lf 133603213598867) (lf 133603213598867)) (node (lf 44535523156041) (lf 950356289807319082) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946257) (lf 8781496937186935144468) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12684894357) (lf 8322048064) (lf 12684894357) (lf 12684894357)) (node (lf 11511308769138242404404) (lf 927841587118587958) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1777875) (lf 765699906710355976) (lf 1777875) (lf 1777875)) (node (lf 1121531563521802424) (lf 6494019616045590200356) (lf 1121531563521802424) (lf 1121531563521802424))))) (node (node (node (node (lf 1138821) (lf 140204578889919) (lf 8781451909986754379812) (lf 1138821)) (node (lf 86441664369572064459407374) (lf 116561319788628) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 138001394393259) (lf 9371900854828492554298) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120967257) (lf 7010555456314998652936) (lf 8120967257) (lf 8120967257))) (node (node (lf 10268778629) (lf 3440927) (lf 6936804530807277813808) (lf 10268778629)) (node (lf 58827831894059) (lf 9150666003643397701648) (lf 58827831894059) (lf 58827831894059)) (node (lf 4362543153) (lf 954875277631717452) (lf 4362543153) (lf 4362543153)) (node (lf 1876131) (lf 9002776796880513089548) (lf 1876131) (lf 1876131))) (node (node (lf 44531361898505) (lf 3440975) (lf 44531361898505) (lf 44531361898505)) (node (lf 34637904994319) (lf 9371783745845017919518) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724082885) (lf 1098994317085540366) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943787) (lf 792721505279934484) (lf 16040943787) (lf 16040943787))) (node (node (lf 6715326495144419672198) (lf 107212987695134) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 64325255864357) (lf 136347495694382) (lf 64325255864357) (lf 64325255864357)) (node (lf 101553901283135817486237712) (lf 1062972119417978928) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7852679219) (lf 828753601639153702) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1409359877) (lf 8523751489) (lf 8707800041680603316260) (lf 1409359877)) (node (lf 88521290481808) (lf 139651063988348) (lf 88521290481808) (lf 88521290481808)) (node (lf 35738222026797) (lf 927853678659469376) (lf 35738222026797) (lf 35738222026797)) (node (lf 679963) (lf 8707800026287440527368) (lf 679963) (lf 679963))) (node (node (lf 13624270987) (lf 3195179) (lf 8707800048277673082928) (lf 13624270987)) (node (lf 26941055131685) (lf 918817891967991832) (lf 26941055131685) (lf 26941055131685)) (node (lf 7822338331541218279556) (lf 9372062995410194464846) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 7231970430594467725324) (lf 6778560549) (lf 6778560549))) (node (node (lf 88520417976457) (lf 3408225) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737416622125) (lf 9150539910550412492830) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898132676) (lf 122607493185586) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823949) (lf 6936723450620822208532) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 101715094446217) (lf 13087014964) (lf 101715094446217) (lf 101715094446217)) (node (lf 93696104730989123407757334) (lf 113254932676660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1080978823225868432) (lf 950373883201585212) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 136905641320661) (lf 882802294725836848) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 9002857875967457067046) (lf 11074183301)) (node (lf 1026915284114751620) (lf 1116971880478572560) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356244511) (lf 116556554731584) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056347) (lf 6936642381429482881036) (lf 2056347) (lf 2056347))) (node (node (lf 9731940485) (lf 3522869) (lf 7231970454783723536440) (lf 9731940485)) (node (lf 33538124849165) (lf 1143997876692058136) (lf 33538124849165) (lf 33538124849165)) (node (lf 99135164195684672269221896) (lf 139646433460320) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892519) (lf 828750301896310798) (lf 1892519) (lf 1892519))) (node (node (lf 3422724115) (lf 3285391) (lf 3422724115) (lf 3422724115)) (node (lf 16174686381) (lf 1080958476085887020) (lf 16174686381) (lf 16174686381)) (node (lf 114912858267791) (lf 950362886474530852) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735783) (lf 6936777493816350752788) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671579283) (lf 112163272884288) (lf 10671579283) (lf 10671579283)) (node (lf 1515577) (lf 131949717749812) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406084) (lf 6272532570977943535624) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783987) (lf 936852087324147772) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1122313) (lf 3162383) (lf 8707691958588081111082) (lf 1122313)) (node (lf 1450151) (lf 8855337954478412857360) (lf 1450151) (lf 1450151)) (node (lf 105015911309471) (lf 918844283468480584) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827023) (lf 6567779557548658819084) (lf 1827023) (lf 1827023))) (node (node (lf 87420906365063) (lf 3408193) (lf 8707800054874742849596) (lf 87420906365063)) (node (lf 103915460010125) (lf 837756396002197534) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214667) (lf 950356287794053132) (lf 5302214667) (lf 5302214667)) (node (lf 1876169) (lf 6936777490517815869454) (lf 1876169) (lf 1876169))) (node (node (lf 117108257235077) (lf 107212047761424) (lf 117108257235077) (lf 117108257235077)) (node (lf 1089973376418857106) (lf 116553870213166) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53331750412361) (lf 950362886877184042) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584194641) (lf 8707800032884510294036) (lf 7584194641) (lf 7584194641))) (node (node (lf 14832607393) (lf 927851487487967304) (lf 14832607393) (lf 14832607393)) (node (lf 136901614297241) (lf 1144014369366736950) (lf 136901614297241) (lf 136901614297241)) (node (lf 1777815) (lf 846764700003172360) (lf 1777815) (lf 1777815)) (node (lf 8523833403) (lf 7010528450110397169700) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1138823) (lf 1148555360443547838) (lf 8707691955289546227748) (lf 1138823)) (node (lf 105014166282383) (lf 131948912312387) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015911211163) (lf 1144016568389992506) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901657) (lf 9002812823478508863496) (lf 8120901657) (lf 8120901657))) (node (node (lf 13490135177) (lf 3178789) (lf 8781478938181588418608) (lf 13490135177)) (node (lf 90068884532266470469812234) (lf 9372062961325334003728) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1630403) (lf 112158508318796) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 7674638245168773726220) (lf 1892515) (lf 1892515))) (node (node (lf 44533509398541) (lf 3375445) (lf 44533509398541) (lf 44533509398541)) (node (lf 25841409253391) (lf 86867861569566) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713566560397) (lf 1004392886789505044) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 1062937482922655764) (lf 1941613) (lf 1941613))) (node (node (lf 10330573011789929414664) (lf 107214597963822) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 64325524299797) (lf 131949717749806) (lf 64325524299797) (lf 64325524299797)) (node (lf 132505178595529) (lf 950362887414054962) (lf 132505178595529) (lf 132505178595529)) (node (lf 16577880243) (lf 792727003643379754) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2483134469) (lf 8389599297) (lf 6936768496512700645414) (lf 2483134469)) (node (lf 417827) (lf 9150296708473952649232) (lf 417827) (lf 417827)) (node (lf 68723570860077) (lf 1117004865827602496) (lf 68723570860077) (lf 68723570860077)) (node (lf 104576584825608356753915930) (lf 720654015100207116) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1155085) (lf 3359023) (lf 7674674294856513683506) (lf 1155085)) (node (lf 33538124898341) (lf 1116976278525083672) (lf 33538124898341) (lf 33538124898341)) (node (lf 1630279) (lf 116556554829908) (lf 1630279) (lf 1630279)) (node (lf 1876133) (lf 9002857861673805905932) (lf 1876133) (lf 1876133))) (node (node (lf 114909770817677) (lf 3514795) (lf 114909770817677) (lf 114909770817677)) (node (lf 62126769446959) (lf 86869740879902) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854107422429315212) (lf 122608164274236) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080994218402152652) (lf 6789167512429386874900) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7969714099905612644488) (lf 107214598307894) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 135802102669491) (lf 136347495432244) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990867) (lf 1071979319478042684) (lf 1990867) (lf 1990867)) (node (lf 1117027414004498644) (lf 1098975076840013872) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 6789194546121779052586) (lf 1006706695)) (node (lf 10847144912193109418018) (lf 837748703850086416) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 69823350956087) (lf 8322285632) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321741) (lf 9002677717688710758412) (lf 6510321741) (lf 6510321741))) (node (node (lf 112711552868493) (lf 3506487) (lf 9002857885863061717048) (lf 112711552868493)) (node (lf 103915728511147) (lf 927825094444171288) (lf 103915728511147) (lf 103915728511147)) (node (lf 110514274869385) (lf 1144050653250683000) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 1071944681774759950) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013756563) (lf 3277173) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 1116987273910353964) (lf 1466419) (lf 1466419)) (node (lf 131405532717199) (lf 1062965521542905892) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773452495) (lf 9002812830075578630164) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12550627467) (lf 10939531328) (lf 12550627467) (lf 12550627467)) (node (lf 35737953558553) (lf 900819985864589366) (lf 35737953558553) (lf 35737953558553)) (node (lf 729159) (lf 7010402333927667777544) (lf 729159) (lf 729159)) (node (lf 16577781943) (lf 882809991307231294) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9739988966106397196292) (lf 3522833) (lf 7674692304856976687146) (lf 9739988966106397196292)) (node (lf 1450149) (lf 918813497142902800) (lf 1450149) (lf 1450149)) (node (lf 105015844192414) (lf 954873080487510088) (lf 105015844192414) (lf 105015844192414)) (node (lf 12986944728738600517712) (lf 7231862344203410636812) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 113810124955783) (lf 3547567) (lf 9003074060844199149628) (lf 113810124955783)) (node (lf 8707709976289488486564) (lf 86869740470302) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772278987) (lf 950362884863918092) (lf 15772278987) (lf 15772278987)) (node (lf 2040009) (lf 9002839848374808018958) (lf 2040009) (lf 2040009))) (node (node (lf 2080579607) (lf 107212048400400) (lf 2080579607) (lf 2080579607)) (node (lf 31339638579221) (lf 8322023470) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750412305) (lf 950373881993625642) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194349) (lf 765702107344224292) (lf 16175194349) (lf 16175194349))) (node (node (lf 14832607373) (lf 109964250021960) (lf 14832607373) (lf 14832607373)) (node (lf 33539064487979) (lf 900822184887844922) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023647) (lf 1098966279136378888) (lf 2023647) (lf 2023647)) (node (lf 16846315707) (lf 6567833613938326896676) (lf 16846315707) (lf 16846315707)))))) (node (node (node (node (node (lf 90117) (lf 8389500989) (lf 8707655926492527198244) (lf 90117)) (node (lf 990895282450497676) (lf 1144026468625399884) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 105016045559987) (lf 1116994970222854202) (lf 105016045559987) (lf 105016045559987)) (node (lf 9076798002143725928598) (lf 7674593206973476683784) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 84122371432583) (lf 3408153) (lf 8707800044979138199594) (lf 84122371432583)) (node (lf 1515697) (lf 954842292282884112) (lf 1515697) (lf 1515697)) (node (lf 4362592317) (lf 1080973870054113352) (lf 4362592317) (lf 4362592317)) (node (lf 942183) (lf 6494019602851450667020) (lf 942183) (lf 942183))) (node (node (lf 927828394321764486) (lf 3408201) (lf 9003074071839315427408) (lf 927828394321764486)) (node (lf 26941189349415) (lf 1116979577059967006) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162629) (lf 116009215311886) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 8781496933888400261134) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268893319) (lf 89620399226904) (lf 10268893319) (lf 10268893319)) (node (lf 29140480991253) (lf 1080976068271767598) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192781) (lf 1004400585250062384) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507191877809) (lf 855774099891798052) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1335435) (lf 8523849841) (lf 7674692301558441803812) (lf 1335435)) (node (lf 8191210140627843104910) (lf 13087244384) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9224227824150620029098) (lf 927851479636181056) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564270233) (lf 7674692286165279014920) (lf 14564270233) (lf 14564270233))) (node (node (lf 2885804043) (lf 3326245) (lf 8707709976285125509168) (lf 2885804043)) (node (lf 129205167022219) (lf 711652312329994264) (lf 129205167022219) (lf 129205167022219)) (node (lf 97926681115941660810297348) (lf 954876379022393422) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 8707664920497642422284) (lf 1990819) (lf 1990819))) (node (node (lf 88520417992845) (lf 3424599) (lf 88520417992845) (lf 88520417992845)) (node (lf 34637770711055) (lf 7600977379558972555294) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306960662733) (lf 1062972117538930708) (lf 130306960662733) (lf 130306960662733)) (node (lf 110016824881924623630630956) (lf 6789140490831622602772) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 88520954929301) (lf 131954482479150) (lf 88520954929301) (lf 88520954929301)) (node (lf 93091568025198314593222676) (lf 918834384642424884) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 132505178579089) (lf 950362887816708152) (lf 132505178579089) (lf 132505178579089)) (node (lf 68727597867093) (lf 1062942981286101034) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 9463472261) (lf 8121098305) (lf 8707691956389057855526) (lf 9463472261)) (node (lf 1351717) (lf 1080943082922688528) (lf 1351717) (lf 1351717)) (node (lf 11658630518499585720364) (lf 1080977167783411776) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1827019) (lf 7674485122781442850828) (lf 1827019) (lf 1827019))) (node (node (lf 9887797121270128132100) (lf 3244337) (lf 8707709977384637136946) (lf 9887797121270128132100)) (node (lf 59926403964941) (lf 837753101896597528) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893165191) (lf 9372062998708729348180) (lf 13893165191) (lf 13893165191)) (node (lf 16443547813) (lf 6936642382528994508814) (lf 16443547813) (lf 16443547813))) (node (node (lf 6493974569610265067656) (lf 3195245) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 62126769446929) (lf 819749693805723692) (lf 62126769446929) (lf 62126769446929)) (node (lf 100948774286038799349235726) (lf 1004396186398179364) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 6567833605142233874452) (lf 1957999) (lf 1957999))) (node (node (lf 1269787) (lf 918841538850160698) (lf 1269787) (lf 1269787)) (node (lf 135802505322675) (lf 116554675683380) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762089264516544363790356) (lf 720652915320127496) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986896951) (lf 846777895753318456) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 13355786375) (lf 3293449) (lf 9002803834970951778346) (lf 13355786375)) (node (lf 127005875298439) (lf 1080943082922835984) (lf 127005875298439) (lf 127005875298439)) (node (lf 34638576148511) (lf 136347764326464) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832804045) (lf 828750301762093068) (lf 14832804045) (lf 14832804045))) (node (node (lf 25840603766799) (lf 3440955) (lf 7674701321951836094524) (lf 25840603766799)) (node (lf 130303739125925) (lf 1116976278525444120) (lf 130303739125925) (lf 130303739125925)) (node (lf 14564270277) (lf 950340894631034892) (lf 14564270277) (lf 14564270277)) (node (lf 2040039) (lf 6936741461720796839950) (lf 2040039) (lf 2040039))) (node (node (lf 83418980840614172431630340) (lf 3219847) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 92487031301390908245950482) (lf 837769590141796398) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8781650092566125265038) (lf 950362886608748582) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144045712696983758) (lf 7231970434992514236436) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12684845205) (lf 136352529055808) (lf 12684845205) (lf 12684845205)) (node (lf 66524279119897) (lf 100063880151094) (lf 66524279119897) (lf 66524279119897)) (node (lf 581655) (lf 7674512142180183867400) (lf 581655) (lf 581655)) (node (lf 16712114361) (lf 1099008062188847212) (lf 16712114361) (lf 16712114361))))) (node (node (node (node (lf 155659) (lf 2089087) (lf 7010564478907416199204) (lf 155659)) (node (lf 10551960982613777399830) (lf 116561319559252) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 103916399648923) (lf 9371846811632964010042) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120901717) (lf 7674611221371986198536) (lf 8120901717) (lf 8120901717))) (node (node (lf 110511187370119) (lf 3522841) (lf 7674647272159237783600) (lf 110511187370119)) (node (lf 1400875) (lf 1116971880478933008) (lf 1400875) (lf 1400875)) (node (lf 35738222010417) (lf 927853679867445324) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925349) (lf 7010528436916257636364) (lf 1925349) (lf 1925349))) (node (node (lf 26939175854093) (lf 3391821) (lf 26939175854093) (lf 26939175854093)) (node (lf 34637904994343) (lf 819742001921966110) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939109294114947140) (lf 950362884998135822) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 9003074035555431710734) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671546503) (lf 107212987432990) (lf 10671546503) (lf 10671546503)) (node (lf 33538930286613) (lf 1080980466318344238) (lf 33538930286613) (lf 33538930286613)) (node (lf 53331750363153) (lf 950367285326413872) (lf 53331750363153) (lf 53331750363153)) (node (lf 16174948529) (lf 1098968479770247204) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 7158066364012550996100) (lf 8523817057) (lf 8707718976887310499876) (lf 7158066364012550996100)) (node (lf 10805829777) (lf 1144046259834699888) (lf 10805829777) (lf 10805829777)) (node (lf 9224227823600260169882) (lf 1117002666804314176) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007709) (lf 7231979435594699227144) (lf 1007709) (lf 1007709))) (node (node (lf 13624254603) (lf 3309863) (lf 9002866888664269963312) (lf 13624254603)) (node (lf 8633913990596238000266) (lf 83571205586968) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 125908377247941) (lf 1080977168588996686) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 8707691942095406694412) (lf 7315693637) (lf 7315693637))) (node (node (lf 97317584773263) (lf 3391835) (lf 97317584773263) (lf 97317584773263)) (node (lf 91277957943850287122169870) (lf 927828391100006430) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121509793800333) (lf 122606956314666) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873101) (lf 7674584206371291693076) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 88520954912905) (lf 100066497314868) (lf 88520954912905) (lf 88520954912905)) (node (lf 93694038668630720082395158) (lf 1080966172666970164) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8855378520966094717072) (lf 1098994319904112696) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 68727329169461) (lf 828759099197292592) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 7674692302657953431590) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 900799095143563280) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1564735) (lf 116554675683392) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 6493920523659648335884) (lf 1728667) (lf 1728667))) (node (node (lf 112709673787531) (lf 3391797) (lf 8707800049377184710706) (lf 112709673787531)) (node (lf 33538393350157) (lf 1080947480969347096) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535120453641) (lf 1144046255204073568) (lf 44535120453641) (lf 44535120453641)) (node (lf 1958119) (lf 765699907113009166) (lf 1958119) (lf 1958119))) (node (node (lf 7674638256168252850312) (lf 3342701) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11216124835161333678096) (lf 94566322012204) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 131405666967755) (lf 1004400584444756004) (lf 131405666967755) (lf 131405666967755)) (node (lf 110620845065368920025317422) (lf 8707655917696434176020) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1269907) (lf 107214866972730) (lf 1269907) (lf 1269907)) (node (lf 9076626847213796245654) (lf 136347495694388) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771093) (lf 5460875831733246869512) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114800375) (lf 1071957877122252856) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 11208417415) (lf 3244301) (lf 9002812842170206535722) (lf 11208417415)) (node (lf 11208532105) (lf 7527172381168909221904) (lf 11208532105) (lf 11208532105)) (node (lf 34638307647519) (lf 918844281589432392) (lf 34638307647519) (lf 34638307647519)) (node (lf 778319) (lf 1098966279404814348) (lf 778319) (lf 778319))) (node (node (lf 81605370723237347941498886) (lf 3277117) (lf 8707746011679214305340) (lf 81605370723237347941498886)) (node (lf 103915728511117) (lf 1116976278794076184) (lf 103915728511117) (lf 103915728511117)) (node (lf 7969930299079227113608) (lf 1004392886252634124) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1974501) (lf 7674638246268285353998) (lf 1974501) (lf 1974501))) (node (node (lf 14295408787) (lf 3359103) (lf 14295408787) (lf 14295408787)) (node (lf 837769598262853778) (lf 102262903357486) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53331750412365) (lf 1004399485335765034) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946225) (lf 9002857866071852417044) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14832378005) (lf 13087244352) (lf 14832378005) (lf 14832378005)) (node (lf 11511308769138242404376) (lf 1080963973644025910) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1827033) (lf 792721504474628104) (lf 1827033) (lf 1827033)) (node (lf 2056315) (lf 6567806592340562624548) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1204357) (lf 140204578824383) (lf 9002812838871671652388) (lf 1204357)) (node (lf 88521357615247) (lf 1144030866671910996) (lf 88521357615247) (lf 88521357615247)) (node (lf 105015911276715) (lf 1080966172667281466) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288921) (lf 7674638242969750470664) (lf 6510288921) (lf 6510288921))) (node (node (lf 10268844169) (lf 3473695) (lf 7010591507102250238000) (lf 10268844169)) (node (lf 90067113590792198824411146) (lf 1080943083728535568) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 11806208975238779568176) (lf 954875279510765644) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925351) (lf 6567833600744187363340) (lf 1925351) (lf 1925351))) (node (node (lf 44533509398543) (lf 3457359) (lf 44533509398543) (lf 44533509398543)) (node (lf 61027123601455) (lf 900806791725056030) (lf 61027123601455) (lf 61027123601455)) (node (lf 130306155323595) (lf 116009215361044) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846250155) (lf 801728704534691860) (lf 16846250155) (lf 16846250155))) (node (node (lf 1253401) (lf 89620801880094) (lf 1253401) (lf 1253401)) (node (lf 64325255864341) (lf 8322285614) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912858317001) (lf 1098994319367241776) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577896691) (lf 846768000148668454) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2483101701) (lf 8523620417) (lf 9002947946860493013028) (lf 2483101701)) (node (lf 303139) (lf 711647909451644944) (lf 303139) (lf 303139)) (node (lf 68723839311931) (lf 954875276826345536) (lf 68723839311931) (lf 68723839311931)) (node (lf 1007691) (lf 8781587002582412951560) (lf 1007691) (lf 1007691))) (node (node (lf 11476885643) (lf 3244331) (lf 9003074054247129382960) (lf 11476885643)) (node (lf 33538393350187) (lf 954846689523826712) (lf 33538393350187) (lf 33538393350187)) (node (lf 8412634141899923931268) (lf 1144027563506499662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941733) (lf 7674692288364302270476) (lf 1941733) (lf 1941733))) (node (node (lf 97316510998665) (lf 3440993) (lf 97316510998665) (lf 97316510998665)) (node (lf 26941189365777) (lf 954849990743326750) (lf 26941189365777) (lf 26941189365777)) (node (lf 8117504253868195217548) (lf 101165807853624) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823917) (lf 8707610881700160389140) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 101715631349897) (lf 13087244340) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015777091763) (lf 116553870213172) (lf 105015777091763) (lf 105015777091763)) (node (lf 696403) (lf 1062965523153518652) (lf 696403) (lf 696403)) (node (lf 136905641205973) (lf 936845490254381104) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 13221666949) (lf 3293443) (lf 8707800042780114944038) (lf 13221666949)) (node (lf 1368103) (lf 79173159125008) (lf 1368103) (lf 1368103)) (node (lf 69823350956091) (lf 1144030862041055296) (lf 69823350956091) (lf 69823350956091)) (node (lf 9224371956932425629850) (lf 7010429357724455305228) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 95117487743109) (lf 3359031) (lf 7674692312553558081592) (lf 95117487743109)) (node (lf 59927477723173) (lf 900803494800850968) (lf 59927477723173) (lf 59927477723173)) (node (lf 12101460473106039095304) (lf 1117024657305698416) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16040911047) (lf 846764700405825550) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 3342703) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833297) (lf 1116987273641721900) (lf 132503030833297) (lf 132503030833297)) (node (lf 131405666967695) (lf 1004406082002976804) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192058063) (lf 7010564470111323176980) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671579275) (lf 113262784528448) (lf 10671579275) (lf 10671579275)) (node (lf 35737953558581) (lf 136347764326452) (lf 35737953558581) (lf 35737953558581)) (node (lf 8117540287063797563540) (lf 6493893499862860808200) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880247) (lf 1062952876890751036) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13745036271623) (lf 3375377) (lf 9002839863767970807850) (lf 13745036271623)) (node (lf 1515687) (lf 7600977371862391160848) (lf 1515687) (lf 1515687)) (node (lf 140200551866551) (lf 927851480844189768) (lf 140200551866551) (lf 140200551866551)) (node (lf 2089183) (lf 6789140486433576091660) (lf 2089183) (lf 2089183))) (node (node (lf 113809185431687) (lf 3440961) (lf 8781587031169715273788) (lf 113809185431687)) (node (lf 130304812884133) (lf 86865713938462) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893214411) (lf 1004399483322499084) (lf 13893214411) (lf 13893214411)) (node (lf 16712081609) (lf 6936804512115580141582) (lf 16712081609) (lf 16712081609))) (node (node (lf 14295408773) (lf 107212047908880) (lf 14295408773) (lf 14295408773)) (node (lf 8929061901273685835922) (lf 6442975278) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843434569) (lf 1004406082405629994) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584194609) (lf 9002947938064399990804) (lf 7584194609) (lf 7584194609))) (node (node (lf 12684796045) (lf 954873085252239432) (lf 12684796045) (lf 12684796045)) (node (lf 16711622809) (lf 1080963974449463350) (lf 16711622809) (lf 16711622809)) (node (lf 1728711) (lf 882793497022201864) (lf 1728711) (lf 1728711)) (node (lf 17114816755) (lf 7674611236765148987428) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1204359) (lf 1148555359906676926) (lf 8781478931584518651940) (lf 1204359)) (node (lf 105014032031887) (lf 131954482479200) (lf 105014032031887) (lf 105014032031887)) (node (lf 138001528610987) (lf 1080966173472718906) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368585) (lf 6936804508817045258248) (lf 14564368585) (lf 14564368585))) (node (node (lf 7379382255801213173892) (lf 3195173) (lf 9002839867066505691184) (lf 7379382255801213173892)) (node (lf 90068884532267569981440010) (lf 1143993478646038544) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663171) (lf 1144026463994642508) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 8707655913298387664908) (lf 1990891) (lf 1990891))) (node (node (lf 44533509398537) (lf 3391829) (lf 44533509398537) (lf 44533509398537)) (node (lf 61026049810471) (lf 1080950779504230430) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871693) (lf 950352989795991572) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930637) (lf 1098966279941685268) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10330573028832560988180) (lf 13086752814) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 64324987297813) (lf 136347764326446) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858284177) (lf 1004417078058942514) (lf 114912858284177) (lf 114912858284177)) (node (lf 16846315699) (lf 828755800662409258) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 4630618117) (lf 8389533793) (lf 7674638259462424887334) (lf 4630618117)) (node (lf 1351843) (lf 711647914283483152) (lf 1351843) (lf 1351843)) (node (lf 35738221977645) (lf 112158508154944) (lf 35738221977645) (lf 35738221977645)) (node (lf 1810643) (lf 6051171644292049518604) (lf 1810643) (lf 1810643))) (node (node (lf 42334217707533) (lf 3457327) (lf 8707691962986127622194) (lf 42334217707533)) (node (lf 24741897609229) (lf 83571205636120) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302198343) (lf 1144030862041153620) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 8707718963693170966540) (lf 16443613413) (lf 16443613413))) (node (node (lf 114910844559501) (lf 3539297) (lf 114910844559501) (lf 114910844559501)) (node (lf 62125695688721) (lf 1080950780309930014) (lf 62125695688721) (lf 62125695688721)) (node (lf 8707854109071898083468) (lf 116012436684880) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080994218402152620) (lf 6936741465019331723284) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7969822190145161576596) (lf 107214598537270) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015777091751) (lf 8322023476) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728659) (lf 1099000917242314812) (lf 1728659) (lf 1728659)) (node (lf 134706416615636) (lf 828760198708920370) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 6936768498711723900970) (lf 2617319431)) (node (lf 10847144907794593103878) (lf 900799095143661584) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 35738356146207) (lf 139646433230912) (lf 35738356146207) (lf 35738356146207)) (node (lf 8389402717) (lf 738678309214519308) (lf 8389402717) (lf 8389402717))) (node (node (lf 11610988677) (lf 3178809) (lf 7674701319752812838968) (lf 11610988677)) (node (lf 97318390292621) (lf 954846690329395224) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399367) (lf 950352988990685192) (lf 14027399367) (lf 14027399367)) (node (lf 16712081639) (lf 1098966279539032078) (lf 16712081639) (lf 16712081639))) (node (node (lf 7748434236364146507923) (lf 3309941) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439284441139) (lf 4295393326) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532684431) (lf 1062972118612672548) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144046262788374758) (lf 6936804515414115024916) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10805797013) (lf 13087014976) (lf 10805797013) (lf 10805797013)) (node (lf 66524816023607) (lf 927841584031465526) (lf 66524816023607) (lf 66524816023607)) (node (lf 974937) (lf 7674485120582419595272) (lf 974937) (lf 974937)) (node (lf 2039929) (lf 936856485370658884) (lf 2039929) (lf 2039929)))) (node (node (node (lf 9740205138888510980100) (lf 3178773) (lf 8707709972986590625834) (lf 9740205138888510980100)) (node (lf 12416491657) (lf 927820694518611984) (lf 12416491657) (lf 12416491657)) (node (lf 139650796044470) (lf 1080973869248675912) (lf 139650796044470) (lf 139650796044470)) (node (lf 843877) (lf 7674584201973245181964) (lf 843877) (lf 843877))) (node (node (lf 711647915559436422) (lf 3195205) (lf 9003083068043453907004) (lf 711647915559436422)) (node (lf 8707655931444491223180) (lf 1144001175226794014) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893197963) (lf 1004406080392364044) (lf 13893197963) (lf 13893197963)) (node (lf 1117024664420122824) (lf 7010609502809062080526) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 3691192343) (lf 89620398735384) (lf 3691192343) (lf 3691192343)) (node (lf 64325255864371) (lf 139646432968750) (lf 64325255864371) (lf 64325255864371)) (node (lf 62127843434513) (lf 1062965521945559082) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192107217) (lf 792723705108496420) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 846764701211852940) (lf 1144024269602144328) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 94902964506261946789871642) (lf 927843783054721082) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1826967) (lf 6567779555349635563528) (lf 1826967) (lf 1826967)) (node (lf 16846250171) (lf 6789194542823244169252) (lf 16846250171) (lf 16846250171)))))) (node (node (node (node (node (lf 548869) (lf 8389369917) (lf 9002803831672416895012) (lf 548869)) (node (lf 990895282853150860) (lf 113262784675918) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 105016045559979) (lf 102262903406650) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777753) (lf 6494019600652427411464) (lf 1777753) (lf 1777753))) (node (node (lf 9731907719) (lf 3424537) (lf 9003074050948594499626) (lf 9731907719)) (node (lf 1450121) (lf 9150539902853831098384) (lf 1450121) (lf 1450121)) (node (lf 35738356228145) (lf 1117002667073142856) (lf 35738356228145) (lf 35738356228145)) (node (lf 942187) (lf 6567806579146423091212) (lf 942187) (lf 942187))) (node (node (lf 927828394254614662) (lf 3424585) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34637904994347) (lf 86869740519454) (lf 34637904994347) (lf 34637904994347)) (node (lf 44535388872717) (lf 122606285078542) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 9002857862773317533710) (lf 16040960235) (lf 16040960235))) (node (node (lf 12282175639) (lf 107212585271320) (lf 12282175639) (lf 12282175639)) (node (lf 64324987412517) (lf 113256140750894) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395921) (lf 1004403883784994864) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175177937) (lf 882795697656070180) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 1597579) (lf 8523849825) (lf 8707709969688055742500) (lf 1597579)) (node (lf 8191210140627843072142) (lf 139651063988320) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9224227824150620029082) (lf 954873077803057216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711884953) (lf 8707709954294892953608) (lf 16711884953) (lf 16711884953))) (node (node (lf 9597722763) (lf 3162407) (lf 8781496952580097933360) (lf 9597722763)) (node (lf 837764100167843978) (lf 774702702281457688) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 117111747322053) (lf 1080977167783559246) (lf 117111747322053) (lf 117111747322053)) (node (lf 1597603) (lf 9002812825677532119052) (lf 1597603) (lf 1597603))) (node (node (lf 97316511015053) (lf 3473751) (lf 97316511015053) (lf 97316511015053)) (node (lf 61027123585063) (lf 918821191845249054) (lf 61027123585063) (lf 61027123585063)) (node (lf 121510062301325) (lf 116009483894820) (lf 121510062301325) (lf 121510062301325)) (node (lf 110016382146554406048989228) (lf 6936714443421567451156) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 84122774184073) (lf 10939760686) (lf 84122774184073) (lf 84122774184073)) (node (lf 1499191) (lf 1116992771199516724) (lf 1499191) (lf 1499191)) (node (lf 132505178546321) (lf 1004406083345154104) (lf 132505178546321) (lf 132505178546321)) (node (lf 68727597867061) (lf 1071950180540858410) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 10000343173) (lf 8120967233) (lf 9002839861568947552294) (lf 10000343173)) (node (lf 10773132750418740527108) (lf 1116971880478523408) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 95509714830349899919687724) (lf 1117005965339246656) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1826971) (lf 6051198665889813790732) (lf 1826971) (lf 1826971))) (node (node (lf 9887797121270329483268) (lf 3326257) (lf 8781496953679609561138) (lf 9887797121270329483268)) (node (lf 33538393350181) (lf 900803493190172696) (lf 33538393350181) (lf 33538393350181)) (node (lf 15503777927) (lf 1144030862041382996) (lf 15503777927) (lf 15503777927)) (node (lf 15369543845) (lf 8707529813608332689422) (lf 15369543845) (lf 15369543845))) (node (node (lf 7674566190327676371080) (lf 3244397) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11215908654132681342992) (lf 94564442964012) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 100949364644900102929465358) (lf 950356289404665892) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856700463) (lf 6789194534027151147028) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3959676955) (lf 102265520914490) (lf 3959676955) (lf 3959676955)) (node (lf 105015642742935) (lf 1080980466318344244) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632852) (lf 6493884492663606050824) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800631) (lf 855785095008075832) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 10134610055) (lf 3326217) (lf 6789203553321033809962) (lf 10134610055)) (node (lf 1035927981061849222) (lf 1116971880478670864) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 34638576082975) (lf 1144050653250650176) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810645) (lf 846764700271607820) (lf 1810645) (lf 1810645))) (node (node (lf 43432789811215) (lf 3506491) (lf 8707718990081450033212) (lf 43432789811215)) (node (lf 103915460059277) (lf 83571205996568) (lf 103915460059277) (lf 103915460059277)) (node (lf 13490495625) (lf 1004384090159480844) (lf 13490495625) (lf 13490495625)) (node (lf 1892553) (lf 6567833601843698991118) (lf 1892553) (lf 1892553))) (node (node (lf 10182981059645083369476) (lf 3391869) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 133603213631667) (lf 100059853537326) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092016033906830) (lf 1004406082137194534) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 7674692292762348781588) (lf 1974385) (lf 1974385))) (node (node (lf 12684845197) (lf 8322023459) (lf 12684845197) (lf 12684845197)) (node (lf 66524816023577) (lf 1144014369366474806) (lf 66524816023577) (lf 66524816023577)) (node (lf 974871) (lf 9002677715489687502856) (lf 974871) (lf 974871)) (node (lf 136905641107641) (lf 6936723459416915230756) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8523735103) (lf 7674647265562168016932) (lf 77978150488493595035746308)) (node (lf 10551960982613777399822) (lf 1080980471888609364) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 138001394393267) (lf 927843786141843514) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973385241) (lf 6789194527430081380360) (lf 5973385241) (lf 5973385241))) (node (node (lf 84122371432581) (lf 3359007) (lf 8707664940288851722288) (lf 84122371432581)) (node (lf 32438747504683) (lf 79173159485456) (lf 32438747504683) (lf 32438747504683)) (node (lf 4362575929) (lf 8855365009061525962828) (lf 4362575929) (lf 4362575929)) (node (lf 1990885) (lf 7674611223571009454092) (lf 1990885) (lf 1990885))) (node (node (lf 44531361898509) (lf 3440973) (lf 44531361898509) (lf 44531361898509)) (node (lf 26941189316623) (lf 837756396404949022) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344237589254090412032012) (lf 1004406080526581774) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846282987) (lf 738678309751390228) (lf 16846282987) (lf 16846282987))) (node (node (lf 12282224791) (lf 900827138461597726) (lf 12282224791) (lf 12282224791)) (node (lf 64325524332597) (lf 116556554731566) (lf 64325524332597) (lf 64325524332597)) (node (lf 62127843385361) (lf 950373882396278832) (lf 62127843385361) (lf 62127843385361)) (node (lf 1085498367919390896) (lf 765703206855852070) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1089541) (lf 8523817025) (lf 9002866882067200196644) (lf 1089541)) (node (lf 88521357598865) (lf 136350381604984) (lf 88521357598865) (lf 88521357598865)) (node (lf 1548349) (lf 109959484866624) (lf 1548349) (lf 1548349)) (node (lf 761883) (lf 7674701293364533772296) (lf 761883) (lf 761883))) (node (node (lf 10403045515) (lf 3326247) (lf 7674728336952530599984) (lf 10403045515)) (node (lf 1053944578863022218) (lf 819738698689445912) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 117111747289221) (lf 9372026966613175435342) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693605) (lf 9002839847275296391180) (lf 7315693605) (lf 7315693605))) (node (node (lf 114909770817679) (lf 3318163) (lf 114909770817679) (lf 114909770817679)) (node (lf 91277957943850287122137102) (lf 9150512888952648220702) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886822541) (lf 122607358967856) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873069) (lf 8707601874500905631764) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 101715631349909) (lf 13086752820) (lf 101715631349909) (lf 101715631349909)) (node (lf 93696104730989123407855654) (lf 109955995140148) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1080978823360118928) (lf 1099000916973879352) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 112434676557187077582389300) (lf 846773497706807344) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 8707709970787567370278) (lf 11074117765)) (node (lf 11611185285) (lf 918813493921480720) (lf 11611185285) (lf 11611185285)) (node (lf 35738356244535) (lf 1080980466318344256) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056395) (lf 6567707499954620760076) (lf 2056395) (lf 2056395))) (node (node (lf 11610988683) (lf 3424565) (lf 9002947954557074407474) (lf 11610988683)) (node (lf 59927477755949) (lf 1116976278525181976) (lf 59927477755949) (lf 59927477755949)) (node (lf 44535120437257) (lf 136347764326496) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023655) (lf 792721504877281294) (lf 2023655) (lf 2023655))) (node (node (lf 7674638256168252833928) (lf 3162479) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11216124835161333661712) (lf 918828888426643500) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 114912858300559) (lf 950360687451242532) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735787) (lf 9002803822876323872788) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1269899) (lf 109962102112320) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651826838) (lf 8322285620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206549) (lf 720654014831771656) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130791) (lf 1098979474886524984) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 13356032135) (lf 3293453) (lf 6936804527508742930474) (lf 13356032135)) (node (lf 1368229) (lf 7600959357463881646096) (lf 1368229) (lf 1368229)) (node (lf 69823216672799) (lf 8855355999663247949896) (lf 69823216672799) (lf 69823216672799)) (node (lf 1040479) (lf 6272631652368769122316) (lf 1040479) (lf 1040479))) (node (node (lf 87420906365067) (lf 3350935) (lf 8781532987974186729532) (lf 87420906365067)) (node (lf 130304812916909) (lf 1143997876692549656) (lf 130304812916909) (lf 130304812916909)) (node (lf 1663051) (lf 950352989259120652) (lf 1663051) (lf 1663051)) (node (lf 16711983305) (lf 9002803819577788989454) (lf 16711983305) (lf 16711983305))) (node (node (lf 10268876933) (lf 3383707) (lf 10268876933) (lf 10268876933)) (node (lf 1089973376620322978) (lf 1144016568389681198) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 62127843434573) (lf 950357389318963242) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211025) (lf 8707718968091217477652) (lf 7584211025) (lf 7584211025))) (node (node (lf 12684894349) (lf 139651063988288) (lf 12684894349) (lf 12684894349)) (node (lf 12416639129) (lf 1116992771199860790) (lf 12416639129) (lf 12416639129)) (node (lf 1777863) (lf 801728703729385480) (lf 1777863) (lf 1777863)) (node (lf 8523849851) (lf 6789167521225479897124) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1335429) (lf 140204310388927) (lf 6936804524210208047140) (lf 1335429)) (node (lf 105014166282395) (lf 131948912312355) (lf 105014166282395) (lf 105014166282395)) (node (lf 105015911276699) (lf 1116994970223116346) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901705) (lf 6936777487219280986120) (lf 8120901705) (lf 8120901705))) (node (node (lf 110511187435657) (lf 3490079) (lf 7674674293757002055728) (lf 110511187435657)) (node (lf 90068884532267570048622626) (lf 9372026932528314974224) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 565315) (lf 1080976068271931468) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 6789194529629104635916) (lf 1990887) (lf 1990887))) (node (node (lf 26939175837705) (lf 3539279) (lf 26939175837705) (lf 26939175837705)) (node (lf 61026184060943) (lf 918821190502973470) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724082829) (lf 122606285127700) (lf 114912724082829) (lf 114912724082829)) (node (lf 15772246187) (lf 828750302298963988) (lf 15772246187) (lf 15772246187))) (node (node (lf 31337759285257) (lf 107212987924510) (lf 31337759285257) (lf 31337759285257)) (node (lf 33538661720085) (lf 139646433230894) (lf 33538661720085) (lf 33538661720085)) (node (lf 132505178595533) (lf 950360688390766642) (lf 132505178595533) (lf 132505178595533)) (node (lf 16846332147) (lf 1062940782262845478) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 4630585349) (lf 8389599345) (lf 9003074047650059616292) (lf 4630585349)) (node (lf 319523) (lf 711647910256951312) (lf 319523) (lf 319523)) (node (lf 33539064504365) (lf 112156629106752) (lf 33539064504365) (lf 33539064504365)) (node (lf 614427) (lf 9002947931467330224136) (lf 614427) (lf 614427))) (node (node (lf 13624500363) (lf 3309867) (lf 6936804531906789441586) (lf 13624500363)) (node (lf 26941055131661) (lf 83569326587928) (lf 26941055131661) (lf 26941055131661)) (node (lf 8412670170696942895236) (lf 1080980466318442580) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2007269) (lf 8707709956493916209164) (lf 2007269) (lf 2007269))) (node (node (lf 114908697043081) (lf 3473761) (lf 114908697043081) (lf 114908697043081)) (node (lf 62125695688749) (lf 1080950779504492574) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707800064226900869260) (lf 122607895838776) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057627309) (lf 6494019607249497178132) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 119309428072601) (lf 139651063988276) (lf 119309428072601) (lf 119309428072601)) (node (lf 101717107957927) (lf 6442975284) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745107) (lf 1062972120223285308) (lf 1745107) (lf 1745107)) (node (lf 136355885498596) (lf 1062946279820984368) (lf 136355885498596) (lf 136355885498596)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 8781713119864653971494) (lf 13221798021)) (node (lf 30239724199943) (lf 837748699823554576) (lf 30239724199943) (lf 30239724199943)) (node (lf 35738356211759) (lf 131948912312384) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810525) (lf 7231790286609372577804) (lf 1810525) (lf 1810525))) (node (node (lf 11611021453) (lf 3408183) (lf 8707709980683172020280) (lf 11611021453)) (node (lf 59926403915789) (lf 900803496679899160) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101460473106039078920) (lf 9372063014101892137072) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16040911015) (lf 936836692953399310) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 3457393) (lf 12013707411) (lf 12013707411)) (node (lf 16174686353) (lf 94566322274348) (lf 16174686353) (lf 16174686353)) (node (lf 131405532717255) (lf 950373881590972452) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203907735759) (lf 7674647256766074994708) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12550660251) (lf 116559171977280) (lf 12550660251) (lf 12550660251)) (node (lf 31339772813337) (lf 837769590544482358) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002018649834406036) (lf 6567680476157833232392) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783975) (lf 1071960076145508412) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13745036271621) (lf 3440913) (lf 7010609518202224869418) (lf 13745036271621)) (node (lf 1368201) (lf 918813495263854608) (lf 1368201) (lf 1368201)) (node (lf 140200551866527) (lf 8855365006862502707272) (lf 140200551866527) (lf 140200551866527)) (node (lf 1826975) (lf 6936714439023520940044) (lf 1826975) (lf 1826975))) (node (node (lf 113810124972175) (lf 3506497) (lf 9002947960054632546364) (lf 113810124972175)) (node (lf 130303739076749) (lf 86867861422110) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 950357387305697292) (lf 15772262603) (lf 15772262603)) (node (lf 2040049) (lf 7674674275065304383502) (lf 2040049) (lf 2040049))) (node (node (lf 954846693886673028) (lf 107212048171024) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 33538930286643) (lf 131948912050222) (lf 33538930286643) (lf 33538930286643)) (node (lf 44535523123217) (lf 950363986388828202) (lf 44535523123217) (lf 44535523123217)) (node (lf 7583965233) (lf 9003074038853966594068) (lf 7583965233) (lf 7583965233))) (node (node (lf 14832279693) (lf 109964249792584) (lf 14832279693) (lf 14832279693)) (node (lf 136351858475160) (lf 1116992771468492854) (lf 136351858475160) (lf 136351858475160)) (node (lf 2023635) (lf 936836692550746120) (lf 2023635) (lf 2023635)) (node (lf 17114816747) (lf 8707628904894762926116) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1335431) (lf 1148553160883421374) (lf 9002839860469435924516) (lf 1335431)) (node (lf 105014031999119) (lf 136350381572192) (lf 105014031999119) (lf 105014031999119)) (node (lf 102816351084699) (lf 1116994970491748410) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885013) (lf 7674674271766769500168) (lf 16711885013) (lf 16711885013))) (node (node (lf 1138699) (lf 3227941) (lf 7010609521500759752752) (lf 1138699)) (node (lf 102815948431499) (lf 711652307498156056) (lf 102815948431499) (lf 102815948431499)) (node (lf 1613893) (lf 1080976069077368908) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 9002803818478277361676) (lf 1925315) (lf 1925315))) (node (node (lf 10035389090457605750796) (lf 3490133) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 34637770743823) (lf 1116979577060065310) (lf 34637770743823) (lf 34637770743823)) (node (lf 121510062301381) (lf 950356288330924052) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727060930605) (lf 6272631656766815633428) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 84628054252196339615170568) (lf 109964249595950) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 93089501971846011145191444) (lf 1144050653250650158) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132505178595473) (lf 1062972119552196658) (lf 132505178595473) (lf 132505178595473)) (node (lf 9224480056519836713138) (lf 846770199171924010) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2483200005) (lf 8389533761) (lf 6789203551122010554406) (lf 2483200005)) (node (lf 1368227) (lf 79168327237648) (lf 1368227) (lf 1368227)) (node (lf 68723839311925) (lf 1144026463994478656) (lf 68723839311925) (lf 68723839311925)) (node (lf 1810635) (lf 6493893502061884063756) (lf 1810635) (lf 1810635))) (node (node (lf 9887652990688889487364) (lf 3506479) (lf 8781478939281100046386) (lf 9887652990688889487364)) (node (lf 59926403964965) (lf 819738699360550936) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893181639) (lf 9150666041026793046100) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 8707800028486463782924) (lf 15906676933) (lf 15906676933))) (node (node (lf 97317584773257) (lf 3195235) (lf 97317584773257) (lf 97317584773257)) (node (lf 35737416605713) (lf 1116979577328959518) (lf 35737416605713) (lf 35737416605713)) (node (lf 1695823) (lf 129756533358700) (lf 1695823) (lf 1695823)) (node (lf 1080994218401956012) (lf 7674611227969055965204) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7969822186296669536392) (lf 102265520652346) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015777091735) (lf 139646432968756) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 950373883738456132) (lf 1744981) (lf 1744981)) (node (lf 136355885383892) (lf 846774597218435122) (lf 136355885383892) (lf 136355885383892)))) (node (node (node (lf 2617368583) (lf 3178761) (lf 7231916403891613597738) (lf 2617368583)) (node (lf 10847144912192639614982) (lf 927820693310537744) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 69823350956079) (lf 1117024657037197376) (lf 69823350956079) (lf 69823350956079)) (node (lf 6241820749) (lf 765699906978791436) (lf 6241820749) (lf 6241820749))) (node (node (lf 13758734477) (lf 3277113) (lf 8707800052675719594040) (lf 13758734477)) (node (lf 130304007577771) (lf 9150539907251877609496) (lf 130304007577771) (lf 130304007577771)) (node (lf 13490512009) (lf 950362884595482632) (lf 13490512009) (lf 13490512009)) (node (lf 16175128777) (lf 6936714440123032567822) (lf 16175128777) (lf 16175128777))) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (node (lf 32439284424723) (lf 131948911951918) (lf 32439284424723) (lf 32439284424723)) (node (lf 8781650092566125297862) (lf 1098994318561935396) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080995317913796814) (lf 7674674278363839266836) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10805797005) (lf 131952334995520) (lf 10805797005) (lf 10805797005)) (node (lf 66524279136281) (lf 100062001102902) (lf 66524279136281) (lf 66524279136281)) (node (lf 729111) (lf 6051198663690790535176) (lf 729111) (lf 729111)) (node (lf 8121131065) (lf 1062957274937262148) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 9740205143286557491204) (lf 3277077) (lf 8781496949281563050026) (lf 9740205143286557491204)) (node (lf 1515685) (lf 8855364976076177129488) (lf 1515685) (lf 1515685)) (node (lf 139650796044446) (lf 1117002666804510792) (lf 139650796044446) (lf 139650796044446)) (node (lf 876645) (lf 8707601870102859120652) (lf 876645) (lf 876645))) (node (node (lf 7600770206283894702214) (lf 3227973) (lf 7674728344649111994430) (lf 7600770206283894702214)) (node (lf 8707709976289488486540) (lf 86865713987614) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772246155) (lf 1062965519932293132) (lf 15772246155) (lf 15772246155)) (node (lf 1925227) (lf 7231970431693979353102) (lf 1925227) (lf 1925227))) (node (node (lf 3691241495) (lf 107212584779800) (lf 3691241495) (lf 3691241495)) (node (lf 33538661834789) (lf 918844280247222318) (lf 33538661834789) (lf 33538661834789)) (node (lf 53331750395977) (lf 1062972119015325738) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107185) (lf 801730904363253796) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 990879889287708812) (lf 927853686511222860) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 94905178124558541550665770) (lf 954865381221597242) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2023623) (lf 6936714436824497684488) (lf 2023623) (lf 2023623)) (node (lf 1144052310303654074) (lf 6936768495413189017636) (lf 1144052310303654074) (lf 1144052310303654074)))))) (node (node (node (node (node (lf 90119) (lf 68727329366077) (lf 6789203550022498926628) (lf 90119)) (node (lf 1302559) (lf 113260637421646) (lf 1302559) (lf 1302559)) (node (lf 138001528627387) (lf 1144016568389730362) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510288981) (lf 6936741458422261956616) (lf 6510288981) (lf 6510288981))) (node (node (lf 110510650499207) (lf 3473689) (lf 6789203556619568693296) (lf 110510650499207)) (node (lf 1515657) (lf 954842294161932304) (lf 1515657) (lf 1515657)) (node (lf 4362592313) (lf 9372062992111659581512) (lf 4362592313) (lf 4362592313)) (node (lf 106994141370981130044981282) (lf 6789167508031340363788) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1187857) (lf 3457353) (lf 1187857) (lf 1187857)) (node (lf 26941189349391) (lf 6863008537417445982238) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928820162573) (lf 1004392886386851854) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846266603) (lf 7674728318260832927758) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671546515) (lf 1144021517937393688) (lf 10671546515) (lf 10671546515)) (node (lf 64324987412501) (lf 1117005965339246638) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843418129) (lf 950362887279837232) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175177905) (lf 936838893184614436) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 1335443) (lf 8523849793) (lf 8781496945983028166692) (lf 1335443)) (node (lf 8191210140077751713934) (lf 131952335093872) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227824150619963546) (lf 109957605818432) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1117012018828214424) (lf 8781496930589865377800) (lf 1117012018828214424) (lf 1117012018828214424))) (node (node (lf 10403029131) (lf 3211559) (lf 9002857881465015205936) (lf 10403029131)) (node (lf 1053944578930204834) (lf 83567179055128) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 125907840344261) (lf 1117005965339394126) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 6936804511016068513804) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114908697059469) (lf 3490135) (lf 114908697059469) (lf 114908697059469)) (node (lf 61026049777679) (lf 8855355976573503766558) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323533) (lf 122606553661476) (lf 130306155323533) (lf 130306155323533)) (node (lf 110016824881924623630434348) (lf 7010501419716539875348) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 101715094462613) (lf 13087244334) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339772796967) (lf 100063880069172) (lf 31339772796967) (lf 31339772796967)) (node (lf 1080978823360118984) (lf 1004417078461595704) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 66528305913909) (lf 1098971778305130538) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 11074084997) (lf 7584096321) (lf 7010609516003201613862) (lf 11074084997)) (node (lf 10773348927599370608674) (lf 79173159075856) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12685107373) (lf 113258019799104) (lf 12685107373) (lf 12685107373)) (node (lf 1728715) (lf 6124985642184786214924) (lf 1728715) (lf 1728715))) (node (node (lf 9731940491) (lf 3162419) (lf 9002857882564526833714) (lf 9731940491)) (node (lf 26941055082509) (lf 927825091357048856) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486430125394151096454) (lf 1117024657037197408) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 738678309348737038) (lf 1892455) (lf 1892455))) (node (node (lf 7674638247921714299016) (lf 3260781) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11216124835161333678124) (lf 1080958476085624876) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 100949364644900102929432590) (lf 1004399484933111844) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110621361578709332567834702) (lf 6936768486617095995412) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 3959644179) (lf 107214866743354) (lf 3959644179) (lf 3959644179)) (node (lf 135802505322663) (lf 1117009263874179124) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771141) (lf 6936606350433440595976) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986798647) (lf 936849888300892216) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 11208351879) (lf 3178765) (lf 7674647268860702900266) (lf 11208351879)) (node (lf 11879637157) (lf 79173159223312) (lf 11879637157) (lf 11879637157)) (node (lf 69823216705583) (lf 139646433460288) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810637) (lf 936836692819181580) (lf 1810637) (lf 1810637))) (node (node (lf 43433863553039) (lf 3522875) (lf 8781505966376422457404) (lf 43433863553039)) (node (lf 130304812884139) (lf 1143997876692320280) (lf 130304812884139) (lf 130304812884139)) (node (lf 14564335817) (lf 122606285062156) (lf 14564335817) (lf 14564335817)) (node (lf 16712081637) (lf 6789194530728616263694) (lf 16712081637) (lf 16712081637))) (node (node (lf 10182981059645284720644) (lf 3416479) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 133602945163411) (lf 100063880069166) (lf 133602945163411) (lf 133602945163411)) (node (lf 1712209) (lf 1098994318696153126) (lf 1712209) (lf 1712209)) (node (lf 7584211053) (lf 8707709960891962720276) (lf 7584211053) (lf 7584211053))) (node (node (lf 10805747853) (lf 10939760704) (lf 10805747853) (lf 10805747853)) (node (lf 11511056563710617616408) (lf 900819989354315830) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 103367511432038938879508502) (lf 738678308946083848) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16711884985) (lf 7674593222366639472676) (lf 16711884985) (lf 16711884985))))) (node (node (node (node (lf 1106053) (lf 115457101795695841518534718) (lf 8707664933691781955620) (lf 1106053)) (node (lf 10551960982613777367054) (lf 116559172304980) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 103916399583387) (lf 954865383906115642) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510288969) (lf 6936768480020026228744) (lf 6510288969) (lf 6510288969))) (node (node (lf 9731907717) (lf 3408159) (lf 9002812845468741419056) (lf 9731907717)) (node (lf 32438747488267) (lf 1143993478645809168) (lf 32438747488267) (lf 32438747488267)) (node (lf 4362575921) (lf 9150512914241415659596) (lf 4362575921) (lf 4362575921)) (node (lf 1876163) (lf 8707628891700623392780) (lf 1876163) (lf 1876163))) (node (node (lf 26939175854089) (lf 3359055) (lf 26939175854089) (lf 26939175854089)) (node (lf 61026184060967) (lf 837756400431480862) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947084) (lf 1062972117136277518) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 765699907515662356) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282159239) (lf 918841536971112478) (lf 12282159239) (lf 12282159239)) (node (lf 31339638464533) (lf 131948912312366) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192721) (lf 1062965522348212272) (lf 62128917192721) (lf 62128917192721)) (node (lf 1990771) (lf 792724804620124198) (lf 1990771) (lf 1990771)))) (node (node (node (lf 872488965) (lf 8523751521) (lf 8707745998485074772004) (lf 872488965)) (node (lf 10805780625) (lf 136352529088632) (lf 10805780625) (lf 10805780625)) (node (lf 35738222026805) (lf 1144024264971190336) (lf 35738222026805) (lf 35738222026805)) (node (lf 680011) (lf 7674728314962298044424) (lf 680011) (lf 680011))) (node (node (lf 11476787339) (lf 3162411) (lf 8707746005082144538672) (lf 11476787339)) (node (lf 1417261) (lf 83567179104280) (lf 1417261) (lf 1417261)) (node (lf 8412670172896167502018) (lf 1117005965608026190) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 7010609501709550452748) (lf 7852564517) (lf 7852564517))) (node (node (lf 114910844559503) (lf 3375457) (lf 114910844559503) (lf 114910844559503)) (node (lf 1450033) (lf 927828392979054622) (lf 1450033) (lf 1450033)) (node (lf 130306960629901) (lf 116010423418930) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307900154029) (lf 9002749779680795328532) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 119307817394325) (lf 109964249595956) (lf 119307817394325) (lf 119307817394325)) (node (lf 93696104730989123407855638) (lf 112155286831156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1080978823360086160) (lf 950367286131720252) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 112434676543674628493180980) (lf 855780696961564720) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 8781496947082539794470) (lf 13221601413)) (node (lf 15369347237) (lf 79171280076816) (lf 15369347237) (lf 15369347237)) (node (lf 35738356244527) (lf 1117009263874179136) (lf 35738356244527) (lf 35738356244527)) (node (lf 1663131) (lf 6789068428839538032652) (lf 1663131) (lf 1663131))) (node (node (lf 13758472331) (lf 3506485) (lf 9003074055346641010738) (lf 13758472331)) (node (lf 59926672416781) (lf 83571205734424) (lf 59926672416781) (lf 59926672416781)) (node (lf 12101460473106039095364) (lf 1144050653250650208) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1892551) (lf 801728704132038670) (lf 1892551) (lf 1892551))) (node (node (lf 1204243) (lf 3244399) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 8855392013067104190508) (lf 11879686289) (lf 11879686289)) (node (lf 131405666967751) (lf 1004403882979688484) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192090831) (lf 6789203541226405904404) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1532059) (lf 109964249595968) (lf 1532059) (lf 1532059)) (node (lf 9076653868811560468630) (lf 1117024657037197364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470204565) (lf 6051171642093026263048) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130743) (lf 882808891795603516) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 7305658333200028598407) (lf 3326221) (lf 7674674290458467172394) (lf 7305658333200028598407)) (node (lf 12416589991) (lf 900799096754339856) (lf 12416589991) (lf 12416589991)) (node (lf 69823216607263) (lf 9150503904843137646664) (lf 69823216607263) (lf 69823216607263)) (node (lf 778271) (lf 6493992581253686394892) (lf 778271) (lf 778271))) (node (node (lf 113809185431691) (lf 3375425) (lf 9002893916859104002108) (lf 113809185431691)) (node (lf 130304007577741) (lf 819741997224280094) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302231115) (lf 1004396184787566604) (lf 5302231115) (lf 5302231115)) (node (lf 2040037) (lf 6789203537927871021070) (lf 2040037) (lf 2040037))) (node (node (lf 14295441557) (lf 3506559) (lf 14295441557) (lf 14295441557)) (node (lf 1089971177395601554) (lf 113254932676654) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 44535523155985) (lf 950360687853895722) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584210993) (lf 9002866873271107174420) (lf 7584210993) (lf 7584210993))) (node (node (lf 14832377997) (lf 918844288233209928) (lf 14832377997) (lf 14832377997)) (node (lf 16711622839) (lf 100063880413238) (lf 16711622839) (lf 16711622839)) (node (lf 2023641) (lf 828750301493657608) (lf 2023641) (lf 2023641)) (node (lf 8389615675) (lf 6936741473815424745508) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1597573) (lf 1148555360443678942) (lf 7674674287159932289060) (lf 1597573)) (node (lf 105014166282391) (lf 131952334995552) (lf 105014166282391) (lf 105014166282391)) (node (lf 138001528610995) (lf 102262903668794) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973286937) (lf 7674647250169005228040) (lf 5973286937) (lf 5973286937))) (node (node (lf 13490069641) (lf 3522847) (lf 8707691961886615994416) (lf 13490069641)) (node (lf 90068884478223274941366282) (lf 1116971880747565072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1614019) (lf 1117004865827766348) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 6936768482219049484300) (lf 1892547) (lf 1892547))) (node (node (lf 44531361882121) (lf 3244369) (lf 44531361882121) (lf 44531361882121)) (node (lf 34637770743847) (lf 927828389891932190) (lf 34637770743847) (lf 34637770743847)) (node (lf 130305886871749) (lf 950349691261059092) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 846764700808478740) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10330428896601853558792) (lf 1144021518340046878) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 64325524299813) (lf 1117024657037197358) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912858316945) (lf 1004403883919212594) (lf 114912858316945) (lf 114912858316945)) (node (lf 16443662515) (lf 1071947981517602854) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1409392645) (lf 8389599329) (lf 6936741474914936373286) (lf 1409392645)) (node (lf 352291) (lf 711647912404434960) (lf 352291) (lf 352291)) (node (lf 68723570860085) (lf 1080976068271767616) (lf 68723570860085) (lf 68723570860085)) (node (lf 1007643) (lf 5460875833932270125068) (lf 1007643) (lf 1007643))) (node (node (lf 7453250302387237781643) (lf 3326251) (lf 7010591508201761865778) (lf 7453250302387237781643)) (node (lf 59926672416811) (lf 1080947480969248792) (lf 59926672416811) (lf 59926672416811)) (node (lf 8412670172895966150788) (lf 1117009263874277460) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876165) (lf 8781496932788888633356) (lf 1876165) (lf 1876165))) (node (node (lf 97317584773261) (lf 3490145) (lf 97317584773261) (lf 97317584773261)) (node (lf 35737416622097) (lf 1116979577060327454) (lf 35737416622097) (lf 35737416622097)) (node (lf 8707854109071898132620) (lf 116011094507580) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 6567806583544469602324) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 6789122479188201341064) (lf 107214598045750) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107957911) (lf 131948912050228) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728707) (lf 1071972722408276028) (lf 1728707) (lf 1728707)) (node (lf 136355885498580) (lf 1071953479075741744) (lf 136355885498580) (lf 136355885498580)))) (node (node (node (lf 1105927) (lf 3326211) (lf 6567833617236861780010) (lf 1105927)) (node (lf 10846928735012479320070) (lf 8855274904083629555728) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 35738356211743) (lf 136347495694400) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321749) (lf 8707529812508821061644) (lf 6510321749) (lf 6510321749))) (node (node (lf 13758505101) (lf 3424567) (lf 8781496956978144444472) (lf 13758505101)) (node (lf 59927477723149) (lf 918817895189413912) (lf 59927477723149) (lf 59927477723149)) (node (lf 13490512069) (lf 1144046255204171888) (lf 13490512069) (lf 13490512069)) (node (lf 16577781927) (lf 1062937482520002574) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 3482023) (lf 12013723795) (lf 12013723795)) (node (lf 131953275011216) (lf 1080958476891324460) (lf 131953275011216) (lf 131953275011216)) (node (lf 113813078204559) (lf 1004417077119418404) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773485263) (lf 8707664924895688933396) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12550627475) (lf 116561319460928) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136309) (lf 9371783759039157452854) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003002017000365523092) (lf 6936615357632695353352) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783927) (lf 1098981673909780540) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 40133852274697) (lf 3457297) (lf 7231970447087142141994) (lf 40133852274697)) (node (lf 12416589989) (lf 8855355968876922372112) (lf 12416589989) (lf 12416589989)) (node (lf 140200551833759) (lf 927851482723237960) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510288977) (lf 7010501415318493364236) (lf 6510288977) (lf 6510288977))) (node (node (lf 113810124955787) (lf 3522881) (lf 8781713131959281877052) (lf 113810124955787)) (node (lf 6936768500368374268044) (lf 1116979577059917854) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980235) (lf 1004400582834143244) (lf 13758980235) (lf 13758980235)) (node (lf 1974473) (lf 8707691943194918322190) (lf 1974473) (lf 1974473))) (node (node (lf 1237015) (lf 1080971122617221136) (lf 1237015) (lf 1237015)) (node (lf 31339638579237) (lf 136347495432238) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192783) (lf 950367284923760682) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510795824) (lf 747687708834709540) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14832607381) (lf 1080973874818842696) (lf 14832607381) (lf 14832607381)) (node (lf 1531963) (lf 1144014369366966326) (lf 1531963) (lf 1531963)) (node (lf 1728663) (lf 1062937482117349384) (lf 1728663) (lf 1728663)) (node (lf 17114816699) (lf 9002776810074652622884) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 1597575) (lf 9408965512754617893054) (lf 7010609514903689986084) (lf 1597575)) (node (lf 8191075032088930599054) (lf 136352529055840) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 138001260109995) (lf 9372062984415078187066) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368537) (lf 7010609499510527197192) (lf 14564368537) (lf 14564368537))) (node (node (lf 1006739467) (lf 3260709) (lf 7231970450385677025328) (lf 1006739467)) (node (lf 129205167038635) (lf 711652310450946072) (lf 129205167038635) (lf 129205167038635)) (node (lf 46734412161093) (lf 1117004866096398412) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 6789203536828359393292) (lf 1925283) (lf 1925283))) (node (node (lf 10035389090457605750792) (lf 3539285) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 61027123585067) (lf 86869740617758) (lf 61027123585067) (lf 61027123585067)) (node (lf 130306155323589) (lf 1004399483859370004) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722466349) (lf 6493992585651732906004) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10330573028832560988168) (lf 112163272884270) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 93091568025198314593337380) (lf 139646433460270) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132505178579145) (lf 1098994319501459506) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007157) (lf 882798996190953514) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630683653) (lf 8389402689) (lf 6936804525309719674918) (lf 4630683653)) (node (lf 1400995) (lf 79169132544016) (lf 1400995) (lf 1400995)) (node (lf 68723839311917) (lf 954876376337989696) (lf 68723839311917) (lf 68723839311917)) (node (lf 2056413) (lf 6567680478356856487948) (lf 2056413) (lf 2056413))) (node (node (lf 81000834017446539126980612) (lf 3178801) (lf 9002839868166017318962) (lf 81000834017446539126980612)) (node (lf 33538124898317) (lf 9150404799263056248856) (lf 33538124898317) (lf 33538124898317)) (node (lf 13490512007) (lf 1080980467123880020) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 9003074034455920082956) (lf 15906676901) (lf 15906676901))) (node (node (lf 114909770817673) (lf 3342691) (lf 114909770817673) (lf 114909770817673)) (node (lf 62126769446957) (lf 94561490026540) (lf 62126769446957) (lf 62126769446957)) (node (lf 61028331806735) (lf 129757338665068) (lf 61028331806735) (lf 61028331806735)) (node (lf 1067481769849749676) (lf 8707628896098669903892) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7969822190145161576584) (lf 107214866481210) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015642841255) (lf 1117004865827602484) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 1099008066416705644) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 936846589766008882) (lf 2023543) (lf 2023543)))) (node (node (node (lf 9597689991) (lf 3211529) (lf 7674638261661448142890) (lf 9597689991)) (node (lf 12282290311) (lf 954842291477413904) (lf 12282290311) (lf 12282290311)) (node (lf 69823350956063) (lf 131949717749824) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369941) (lf 792721504743063564) (lf 8389369941) (lf 8389369941))) (node (node (lf 7527046280383705464964) (lf 3359035) (lf 9002947957855609290808) (lf 7527046280383705464964)) (node (lf 103915460059301) (lf 954846692208443416) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027399365) (lf 950373879711924232) (lf 14027399365) (lf 14027399365)) (node (lf 1974503) (lf 6936723447322287325198) (lf 1974503) (lf 1974503))) (node (node (lf 46732801155093) (lf 3449251) (lf 46732801155093) (lf 46732801155093)) (node (lf 92484965266054652776169490) (lf 136347495333934) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8191291231262545068174) (lf 1099000915631702052) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144046262788374734) (lf 8707691946493453205524) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 12684894363) (lf 131954482479168) (lf 12684894363) (lf 12684894363)) (node (lf 35737953542169) (lf 1080963973643763766) (lf 35737953542169) (lf 35737953542169)) (node (lf 680007) (lf 6567707497755597504520) (lf 680007) (lf 680007)) (node (lf 16712130805) (lf 1062963872007028816) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 9740205143287027277830) (lf 3293461) (lf 9002857878166480322602) (lf 9740205143287027277830)) (node (lf 1351817) (lf 9150512881256066826256) (lf 1351817) (lf 1351817)) (node (lf 139650796011678) (lf 109959485063240) (lf 139650796011678) (lf 139650796011678)) (node (lf 942181) (lf 9002749775282748817420) (lf 942181) (lf 942181))) (node (node (lf 927820697673220230) (lf 3293509) (lf 8707800059272789360708) (lf 927820697673220230)) (node (lf 8707709974640019669132) (lf 900806791724957726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8634004080183119200394) (lf 1062972117002059788) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 7674692289463813898254) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268893331) (lf 900827138058944536) (lf 10268893331) (lf 10268893331)) (node (lf 33538661834773) (lf 1117002666804314158) (lf 33538661834773) (lf 33538661834773)) (node (lf 62127843418185) (lf 1071972721200316458) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194321) (lf 828752502127525924) (lf 16175194321) (lf 16175194321))) (node (node (lf 990895282853200020) (lf 112163273048140) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 94905178124558541550665754) (lf 102261024358458) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1630359) (lf 9002749773083725561864) (lf 1630359) (lf 1630359)) (node (lf 8389566573) (lf 7010555471708161441828) (lf 8389566573) (lf 8389566573)))))))
set_option maxRecDepth 524288 in
private def p32924 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x252a242c48502aa46346f1448584c600b41fb823b22d6464a149c9611149098e13c8e13047608d411b82391c06382c70b82691c3a0a4c12782df1c460e2c1c6848b1bc638d40aa916b0f2e0a7414f8413083e10741314293846a380c1348e1d0472385c11b8e0b047638246f1805102aa094434686c306e238d4204838d1c4500b613c8e13005a385c433827d1c3a0dd41bc837b090a0fac7118de31c6a382c157824d05e20bcc1498dc91c6222bc45887011096213445f8941114e173445483470e4a0f4c33d8259231122a613c87731c251e3e3c787b8909f213c454493f8d0e216449f48db855e09e4709823b002202a41288dc90d7e0b3c71843eb84760de41bd8de307d638d2433c02d1c2e09e429d826d229517362808509227a38ba29dd18f090b08ec1ba837906f6388c6f18e3505be0fae02886c304a10ee624c80690ab61b4c263402d847600b46f180510a76463c8ca802d1bc608ec1dc91070f2e38d41c684471c450ee68ca83b91c16093c157802d1bc6055402882791c26337c67083a506ca0c1414988af1096219c45f88db090a0bcc17a8e231b920e3424580a11c6a0d1c3b287b50fb60fac0c981750b9e17340e78e2f0076030c28091998e72465e38387090ca512161dc8e0b04f20c1414988af109622fc8ca82af1c2638c48cc8e23080638b42429196a33338c415782791c26122c8cbc773068d0a4e15782790526384a182ce0b060a384a8cac3b91c160abc0168de302aa09e4709823b22d60dac71a827d1c3a0e3471182f105e6372471880a10e020a64458884d114e201c182d14b060a0efc716480782aa08ec1b8879b0d420dac028826d074a337c6708e0304ae015c02e802b1bb602c4056848183ee194a1dcc02d1bc6055413c8e1304760b7c1718e231c620ee48b5836b1c6a0e344038e1d076638b42408c0487730b8c16f8e23049e104c20f841d053a0a7c1dc8797232738d41c6918ea3230d1c2e5c8a512c222fa1dcc2791c26388c71684811c62098c71a838d100e38741348e0306162de2131c23b220e38b40aa805119be33841dc82630936194c2e687ba84c71a9c01582630d4e00ac3ec818f07990ee611d910702aa014413c8e1319be338413483b707720fb470181750616172c4cd86030d4e1314015402d805a382c70482df1c4646361c5918ea2cb008414e83709c1308ec704868b0d1a1b0c71a83991c4610241b880210555382611d82510022004c70483710d360aaa704c23b04a201348b28e1d02ba102420e8e23073238d48c883ef1c121994101402d805a0e948c691911c6a0e4c8c7519184761b0c3cb825100260dba016c02d231b46348c7c27d1c390a4e14982951b921c0417a8e30a31b0abc14582790716388c17882f31b9238c405087010532462e457884b117e09b48b0ce1322961dcc2488346805b09f470e838b0726388c0168e348527028415a8292805b09e4709823b0d861e5c1288013002e00b4026805522d63724717840301420ad47168305052622bc458884b109a229c8b0918984da380a8b0c2590d8e1b248b086a71c6614243828e30a30f229c8c2c9631161460e0a8835ea30308ec128517f825603ea8becdc9009a09428bdc49700aa1b1425951798d361cea43fc49700aa1b1425a485590aa21fa8bbc961115d45d611d853b8d72094229ac53b0c7a14d28b9c4f70a6d45c689b820290db24b4436516f8c3645b633285d491fb257447e516b8f2e0dc28b4c945113b257444e51678e2a02d4155516587160de41c98e231c2e38d420491638d861e5c1b8801304a1458643380c2a2bf0c341878ddb1c6602bc3a0c71105511cf639e868b0e81457611b805d0632096a8adc0e5188945663498738a2af21cc8a9c96d1119040e5428c5e8203040400c81029c131e5c3dc4a6d94da454c704857f0ad229f2536d1571c1229c42b68a6ca2af455c636856f18e9455e2c3857b18d14556711848d1c392a1641a882110723182528ca51150a1eac54b51538b1a16042ba8c8c9c1329cc53b857314d5381637d82790d660bfa6ecc1cd1ba302d432943119c0a0c4470483071bb10c4618883051ba138167088dd3063a38128a8c0b10ca5453e057870b055945361a980d50291241e4ab8906a297380c70983031c1537fe00f800f0d8212d26f2c0f1225137766ee8de5070637fa6eec387070a3772894c1c9043d138e338912889af138c26b8602a2931c443ae5147902a1d7a8a2c7130551450e21491418ff61fe4353513f83a600aa89ec4970b9e1b0425b513b8e1e1c3432951398c4606f289bc1cb039a00aa89ac623037d44ce498913192ce246a897c1d3016d1436277850ca25b13ec2b248118ce6180c4088652a25719c425e84f30b26157a894c4bd0ac5449e3fb881aa24b1fdc3cd83708ec31c44156475f8ec21a4c3af51238cde18640bc83e5041e44860cf911f911a25b4440511d8fae11f288dc3f10c4a06fa88cc2a50552073c38981c18e2a194a0dbc1c10be206da211c40f01660aaa210c4230ca2108288bc18703a2089a88ac6b50df5444e0ea8220a2230f4c226910f86b60eba886c35b085e0e825d2c09303712afe0e4822095732ae45d28be107aa2ee255ccacd157e0f4c55c4ba587be0f645d2510b9c6638c43b58e12814f029c0558652a2130144128510782aa0dba882c2330491) (ReplayFast.packedGroup 6 0x4856470888e83a719d40e9447188e206341e452138b7e364a4b4c90f12d12d1e41d8b46a423240c26740f181da03c4015520f969620dc5a251ad8cde05e4105490592be241244ac895235a124a906c181045a02540dc520b8ce61d5440b881b0fae11e271ac67508ee38d2904c6750eaa03d440b85fd23bd170e2d985c2a40f1e9c8ce52058f9e0fc43f452038f961fa2429c00d125a214a8eac179033544263399108923b12f48ea490f9272247243cc8f910f121d6442887490cf25b448741a1847e219a0cbc1a10bba065a900d1cf231d47fe44288f28ba316d42e8514b8b6a452a4aac95712a947f62f886010fd147ee33987cb103147e62cc84e29177255c45d51f789e6194a8fac179233947ce0b781850c3e06ea8f8c63f0c8210928f7c5b30f4617128d4c675235147b62a98100a3d70234041802a91ab071446a516f8b6a45ba46ac3af07fe2354470c96711c147a62d9849f0b81234e4b688d2a35719948d5492192da24842f351e78fa21f54353516d8b6a45b247bc8f911ed244e4ab8912a3cb01dc0cf510f8f820f5c88751138cea11d488951e38b72194a8f0c0a70055477e2ce85628333178c0cc51dd80ee06628edc60f0b1619e244bc8f9112d47667e18fd707223e0246bc95f11ad475e499888592be22123e6c7cd0f921a9a8eac7550ab946ce0bd846323a546c633481c50cf224bc4b6817908ca46c2446d1b31119474e3098669038a470410551d18fea1fcc35351cf8b721fcc3ce51cd864242922eac5b50cc617528e5c5b50ba9174625285d0a393035c333859709e614ca8e3cfb71f320c6c7c751c582fa468a8dec18d2379470e2da85d0926f24e449b436b82aa0daa8e0d11f033546fe0bc91a2a37b08ac55f51bb897e180a8c7c6e7231d46e63a687510d4d46de31281baa36b0f541d751b392da24ba8d8c88d04154636312918c9bcb062c6f241d383a603b410f491b87be246a8cec60d0b6646728d7c937235b24e447a491b8b6618340bc815f03362204441896d12ce223448d820b0c5a17124b5c96d12d546ae0b781fea35311c40c69112a21311cc88451a7838a1fbc337817d06b6118c1ff88e112ce223c10551a582da05a4015496592ce25928d1c66f08a2071410551a186b60e82481c91b12ce240a8cfc35b07fd46762e2819b2337246c4b38882a32b06040dd51938d96205a8c7c7cb0ce61b6c35387f50e9a205a8c6c1850375462e2da87b322761a9a8c4c939112945f6446896d11dd458e30e87e8a2c3184c33c4249808209228afc61b0cca174a8a5c663094a174a89ec3e50c32067a3a0c0a90e811b6636c86d70c05442e388875aa2131fdc71ac7d7103138ce34d869f02b20dc2444c939111121a636088689c630abc39d42e785ce1122717c70b01520ba4155425184a2226a428c6d110a138b635d873e9c3b1acc39d4e178166194a463c241118d384e38582a69c1702a4152448584821212704c70505fd22c6120836a914b017418c8233114a096c33d8681048e33846ed48a584662294453896112c6226445882470cfa376a701c0650c05378e10c823091d725444754ddb81460c6414b4445900611126e4c0af055133868bb889899bf09043cb836e91ff24b447f4b3f8d661ce251ec2931131256e346869b0e7d14be28d852f0ca5256605080bc9297146432949478d9a1a9a474c4bf0055236e12086930d36099400d8372918f006401082650d2a0dca454c6ad2209222e30d8602848b08cc12248698b9e1ef242ac053227900b6136802c83af07640eb802a90a3019c132402d84fa00b233fc96310d100b670e867f04f2452c0168e1309222d6a424c8490019212e03382a90d260992342c313068d19fe33f888b231119fe33f80af1152462233fd18904f2384c13e8e1d05be388c24582e31c622154016823b11b61d841fb894b061638b42098e1710061dcc22288e911d6212c42888c7128e0d8433f86850e45252e13e8e1d05be388c13c8e13091600b45ad4361846a0e9c1b048db84f2384c0168e3322160c3c3c68b5c915f1afc39d48a991160b846e4802d04f2384c6ed814702160c3451e488b90aa00b413c8e130476457c59f48678e160aa242dc21d01f5215613c8e1304760abc42a868b0d7e38c416782b71b92382c05482a890ab0abc13c8e130476215471182cb22f9215615782791c2608ec42a8e31059e45f242cc7130ca5215642a8dc903da37d225bc4970a5a12da42ac2af04f2384c11d82b51c161c2c46d82a88a5308ec88445178a52145c329484d92c2231a403c85b111514ee326853687f321544ad43eb892e12da036c06d0c050c163ee87ac84c725444ac425192c62302016c263005a0fdc11d830504fa38741f58e1707f238d41c9825087f308ec8b142519bc601440aa82510d1a0dc2182d18f07f2385c131802d07ee08ec1828e3105e6388c1c5838d1bc638d4242c15522d50c161fc8e170a76382c1578263005a0fdc13c823b0e02121471182f11b92028442c8e350726378c0aa836b060a0a5c458884d114e201a42cc53b1c160abc1fc8e17090a388c1788dc901421c04131802d07ee09e411d879706da0c148c5829687f3098c157853b005a382c1fc8e2305e2372405082f31c6209f470e827904da382c380914b052e22bc42588bf22c114ee16f8e23090a14ec70b45cd90b2)) (q (ReplayFast.packedGroup 6 0x4c162d18146a607004404d484b815e212a039c33b023d003649f807300194c0637c85b0a5ff1c4415448af8e1622ba97ed2570a8d4bee1ea919ca5f3057c97bc3d503354bd605482a8a5e716542b052f18936194a977c6570cf14bb63aa855ca5d7127c87452e9a2a649c2973c6cb23a14b963008226a5c711ac071820ea5c3474440b52df838a4b76232820ca5b71afc96cc04d23014b5e37286f10d4d4b5635d87050d4d4b4e3fb8424a4db03949368544a5a3039410452cf8cce194a966c90111454b2e3ac87570d4d4b2635e84b2a58f131c30152c58fde18e293ad27504114b0e8a9820ca583408c87a839121a54afe35a9115257b1a543da44af8d8212ba95dc4f70a714ae63ca87b4a56f12f42ae52b581124ace0c181b8a56302240c19286a55f168c06b8536a55b1f243ce52ab902e4aa62f7860103714a9e3278536a54b013c36084b4a547039410652a18976384a94fc0f300554a7633380d7239213cc94dc4b50d7a14da94cc06704c94a5e4468678a52b0fcc04981b6a52706040e98de523494a463e58816a51f0d943ce528d8bda17fc0de528b8dde1a9a944c4f30ac94a1e31283f303794a1636283eaa507161433c52818e86207293fc601037d49f64898934a4f706040df5277a4ee171293cc5c324ef44c44988678a4eb178c2a152738ad6384a938c463038a48ea937c183245d49b631a8208844311dc110526b8b6a194c2e981fd009e14644835269809e12ca269c0f92251066626a84d30b7e0662933c65f02be1eac2e25265831a1f5c23b83c8a4c7193429c52618df21bbc259525f80be026a92ec47524b71fdc40c5227839e1fdc91352599032205c2258743041e151492bc913112546ee03291baa337057c8ce4197a336065a92ac4f50d4d241e05380de8bcf179c48384d2a4a713e43a7855ca4a30754113524f808a026a481c9030b81490e0679242a49b2244488895ea497479c40b5249a276156427f5247897a157a922c17b07aa067a921c4f70a65490625d8542a47f1aec39d4189831e062291ed153041d489e40b854b0ca5484632e849f2422170a911c0d10409485e0c3802aa417087c0ea847aa4131b0425951df89e615723dec7450a8d1ede3de868d0f6d0d3688282510699476e25d91b189de150a8c5c6350a85460e0c3815aa2cb44ec3ae51198fae2062886c6b709652d2602a86c52301258e4b18b489c2713bc2a04e0b8c3a470c8e586ef00a612ca6edd19b0b852d1635b84ae92c71bd44b18b449697011402485d2968f063c4b6c0630c05259e25591c292c72d1c5a54189831200aa4b0c7b12315257e335922292bb08ac9134957a412482a4a9c23f2231254630991b0923719bc48d494d87a644324a1c399242d24762cc891c927b19c48ef49398cd2476a124c6b10491212e11f884a925b0b6c705492b847e384a47cc2351bb50d8e0119164847308e48c1420d8cde083212bc23504ad0d7e11c8362852f08e41af425b846a096a12cc23504b108de11b8296853308dc14c4295846e0a5214dc2370535128624a84a08947125425142478466091a2a1c66b0a8517162d985c48b8316cc2e042118cde0842104c66f0411083e337820e901f19b440745498cd615222a3c66b0a8d150633585408a8b19ac2a2424b8466092a473c8f911cd234647c88d090af24e442b486192ba2182343c9630d0d23ee4b188fa9137258c44d492992c6250a43bc95710ed248e4af8922919b257c466492592ce2492485c9671215232e4b388ca8c7325b431c48df92da237a45cc96d117123b64768952920323b44804863925a218a46ec95111b921f64a8887c90932584424492792c22532438c96110e11a1e49e86868c7324a431c4925925618e22f3c9250bcd248e49185e690af249c2f3400d90ae003212ec23504b948ee0be820b8cde082a91cc6130cf319a433c523788260a9c34d82a5246b00841b845d18c36198c2e85233839208a40c08220a32719cc8c9520d8c4648328c6c3f123190dae120836aa2bf16d48af4851847a21426e4c23f1b911d0611f87409bcb19d46f251298cea44a28a7c23f229d45ae120916aa28b08fc8a251278ce6449a896c6712259449612091248ec308fc3b044af892e12ba25ac49709691e762dc879c884708fc211415b8b76056a132c23d04c90a9611f82a48baf16d42eb45d38b6a174a27fc49b09fd12c624b84b08967125c259455f8ce2157a263c499098d0ab611f82ac854f08fc15342ab847e0aaa154c23f0551158633885608abb19c42ae45638ce2158a2b2c6710ac9207e339881e902f19cc40b481b8ce6206a1b8c24106e10dce120837286df09041b7436d84820db2883c241220d446e0c2911a844b19d41124abf8cea2afa10fc675043d088633a8220844719d411148198ce6206240ec6731039473e3e891ce9c5f08fc7175167847e459a88bc675222d48c611780d1018e48be01591a502fe06e2916c15d03f948ae06b8200844f19d4113522983e2077c32952278cea379406381210056061c89452258cce035c0fe5223841218d42a15221803605d28b0c6130cd2067c8eb9160a41f13cc29b51d382f2474a8dec67308ee46f28c9c7d52325481e0af92069693483c5a4521f8cca03440b981fca43b19940ff820102e605ac90dc0c70055486633884bd0c05485e1c9839b2029) (ReplayFast.packedGroup 6 0x218c03c54059aa60b5c6ad540399ae20cc66454018a7e29f26d2cdbf0ce63164633882f18bd36166c28da4a7ff27b49fec9eb27f720944ed53f9904e333a682c0e51a094fde2348bd4a7eb1c0411b53f38cea2bec9f9846f08ce2c329f9c6730cea2c842328c06a7b719cc9f993db19b220cc66653f38ce6319c62c882b18c54f7e4158b9a95f74f7c57d53cd88de301a534ca69104a29826dfc67327e636fc9e6883f199536fe339883d1b7d4fce411882727994fc65b780e5147d4fbe37f872495f719cc33a8afb16da117c5784afb8ce619d4228845315f54fb641f882717294fae5b9882516f536fe41d8c5a9b7736fc6dd87ff1b6936fe40188011b7d4fa6084805900f14f9e51e93d28f5b1abc3c887ac9b0b12342478d849b4b36942488d88a7cb19cc33a8b6915e611a45bd53e380b64f2a9f0c847106220f466853df8ce619d422e845b089e2c429eec05b04b94f6e339882d27b3211441c8cd0a7af017c08253d58b0a15bc2c08c72a7a7017419393caa7a31b2412e53cf86364f2a9e6c67318c2317c4128c54a7971b2412d53c98e5e1a9a9e3c0af0ec14f1649792ef8c0e4bba9e1c039048917963388675015e019c08243ad87160e3c81443ab875a17941d553c1806644129dfc70b05ba37229ded1690e494eee38286d50ef6154c3ae53b9807244129dbc70306120d2471c8236a76b0c341a485cb04b54ece06a81faa76312ec2b88542a75f180440b88190daa0f1413253a9a7523d7480b838321714eb634a87b122294e869d08c6d0ae232329d5c38f06f23fe29d4d3a91eaa0e3c80653a986ee0de479553a7a74e0e3c1bc900ea74f40641c190baa74b055c1e0836e98d3160c63453a38ada15cc6354c698aee162463453a18ad615f463a539f8e0a1ce23a9c753098215729cec66309e6165439884ab0a6144be07b912e89cb139435b804909694e6e2ec85e30cf2223410553998cce037410153978c3e02340b881b8a72b05bc332861f0ba6472c360921f03fa489406384b3012a49bc0dc53939d2e3ff416a90a2a7230a9c15680a906014e3e02486b709ca12ca9c6c16f0ba514362be850ca7174e2c81182bb1d654e2e15f82b91cf54e2683c8e8d05a23fca9c0d38927023a2415e8e74a7030b0c9c053899d6a409415d907aa70f4e1c15f82d11fe94e1e74782b91cf94e1616190f08427084c05680faa153007400f91e69fff3ffc854902b059a407a854c2c5059243927ffcfff21520b4c84e4e55807a010401c8e54a4ef181c93b538390f224ea986c60726194e0616a8fee91a30ac415b82b5200e42ec1028e9e8747247c46883a2a6ff3fdc81a82b720094df673f9035059e40129bdc711054d3fae7f5937b057a0aec751537ba01e0b0c7384feba0d23fac16a8e84a6f3432c83382bd20193d3e7a7937920260e4c790537987220e3c7ac4f4fa17e3d3c1cd9006a6ef4ddc73882b11d254dde15d82b51ff14dd67429057058e3faa94cc6d525314dce2a293718c5219e29b7c15d22954db640d881d0faa474207cc0f901ee00aa9b5c05100aa174a9b4c68b0eb94d9e33291c2a6cb03a4107536388961d0c893534b8b2a4d2a9b0c65b0cb22f02317c8931226224433780e50976248c3178542a6bf073c100535d8f2e4d6e35d87b4a6b30db43cd879910314d5e3da86c10ba54d5606c82f6a297186c8a55353861a3e5a9a8c8351799488e025804f0ba548763328173244503c60c380f0a27f44dc90e40f181e208960c382250446062c89f534fa3ce207298ec665157e061c0e485f10316088c0fe85d3014a013c015408f839a072c047808500550816026931c83f707ec3208204a69b029407f534b8eaa13cc2ae86df0dd617f497051618b1645824aec149029603444ae53498392199c0ff450d893e12ec32b850ca68f130c079855ea68b1a6c3dc5343911a48e28d3c437234d485690a83fea437034490d52cda59a12829a0c5a50299460e0e89182830f061c55f533f858e0b547a5533d8aa616b2887c4ef0a89236688788d924e146760af919ca42f062c90b490d8e86205a286c50d121a241426745e78cd612ec2f3510f82fa443a97dc15f25f54cee0e584ff0ca54ce60e588b091b3462446c52fda5fa0842887c463221d467632f919ca66f3a7415d9062a66b227443551a185ee453c180490f921e46825e1c7a50f462f0a997d32f266e4cd482d82d11d054cde15882c7058a3a2299ac2b905763a5a997d32f1ffa39bc15f8fe8a65f4cbc73682cb1fdd4cce15882c9058a41ea998c2b9057a428a997c2b5056639d2996c2b1058e3a42910c00f24414cae02893298d864602993c011004205d28fac65723e92b6e3088adaa64b037418051c182f247048d6532380a60faa8b0c07722c12b6e305861915b54c8632e85c4a63f139c26d86028d9b1b3c3668602a62b195c2e24ad38c0e18343048ad295bb2b743098cb6a6271b0c3dc4fbda62a3ef41c09312a63b1afc17a9180a63705ec0cd53159fae4c547e05319893e170a529c7a714a54c5e3cb9106a5f7197c97d531586fa3e2a989c3971ef93ef67de83851f014c4617481a0a61f0ec4193880e921f243c46751a1886e468271cd1851181373671c8dcd022a3b328afc1cf25a512a6254817322bd4c3644692eea61715ac984c4ef01d2496297dc17b0f564bea983c6d104c9))) (q (q (ReplayFast.packedGroup 6 0x1edc7e64bc5a9ca2f145e848e9893223a2a82c3e307ba2e82a81c67f10bd54060668188a9ff455c08e54fd8fae205aa7dc335147d37466e88952a9f31acc37d4b41a9f20ce419f8b40a9f32e3c1988b50a9d718fca7554f78c9e080aa7ac0d50e8153ce06a893d040603cc89e547d8ada03a4a3e54f18ec25324709c1cd0ca518e627788670c72177c70954ef8d221a8c3da54ed829a154c0a154eb8ca2080aa74c68b0e660ab417d52bd8d124af225fc189097d539e86c8395203953965e287a7197d456634491588d331a4434c86faa9c71a3c34b86faa9c3126c27d91a4a9bf214414454dda8ea4692a23c69709321a7424d9446a9b70294a6cc05f01f54d0604a9340a50b015494254d78ef6205aa6ac875023d534e02894aaa9a3029407d54cf809e080aa66c15506e1532e8848c1683c3078432954c9816a0ab225fc4bf1115531e8b38652a98b08ec11f82f6a98713e432954c189be44328f7c60b23dd52fe0288174a97b17bc2f883c8a9771a2c34d87b49bef3f2478c81951bed52e616d94a8a96f05e496854b5a74e3d7c79694b386ee3d5a1e1c3c30782180aa58c7d7103952be3cb9492a95b1a3434d8738a58b19bc96254ab8d7e4602a54c0a901bd4a7e077929ea47b48f444054a78cca522e8b7948aa94b454c971524b8eaa492aa51c6650ca5528633884bd1115527e3329357a6ae45b2a4ec6c525b1492e48e864d09f21ba4925549b88ca5022a4cc57d0b0a292aa4bc72d0d4d52563268816a41b4a4c90642238ad6310a0a9c1c9157e088c0528152a9271b0c3da54918ac2159425e85b0a91f19cc3fb8dd1084d2f163d187a5178952362d8855ca91745ec2eb5489811648c2538c57d14e1519630f9464a90f12fc53d5485851a1002a41c16f26fe2d2c0dc5481839e0354223820097af115c2288bd6a8ff13ec8dd80faa8fb1d14887547b801e004407d490d8f7e243292bd2570a85481e32e9206a27b05ac0b9802aa23f11440bc9409223e44f2a3cc6df0dd64742a3bd003266241825d9d4770f4a1e8c5d9547797761e9c6285475839a0334100533b893216dc30140d3804216ec99d40c98192034c015537fa71a187c9049464a4df17c49374ba58bde18045d25321a6fe4c8416482b121094c8685982bd20c50e8e1d19320a8e705fc0ad54718c7e19440fe546f839a13ec05b546d9cae39141648e4aa8d7090411e83caa8d317d42dc8371079529ee27586b707d5240e31180990371133e2c385830ada29ea040c6150cc2127c3d18903099d01fe03f800101014b160e292c4a72f4e34a3293972411519e0c2809307da06fa4c9c993132a00aa045c183011606e2a32c16f22d94d163459344a48f166c92353198fae1f441b7418b8cba4c620a9c18b02a600aa9cac22f272946763d5919ca8b302bc152529384564a4a924c63d24914fce3049210a7cb4fcc9f253a198d24e829d1c577274549de32b9276875b0e4c1d6533185624cc256ecadb15b94b8e0be92e2a55f199c95753af8ce651621fec6c107f901ae03593aea25f13ec89752438cce490a110c18d0441499e3069266923b19cc48e424984660922496c23f1259518e0af86130cae171448c9153235949e6303865724f137961158de4a8c3072411481fea8bf1f543e891d12372206a445c5b5111515062b884bb0a8151762da866528b7194c924c0b124914656114919480c7018c26c84c680e701dc0394a2f89de4ec24f1ca2f107e20dc4f14a2f93d6211451754598b6e126431287cb0c05515e4eb883f14212666227844d1331515686a8ea70a124342a29d08321620acc878522b8cce48aaa28d45128a60e341cb9018a8a7435487c8391204951468709035071243e2a27c4970936199c06b85a30a65513630e9366a897199ca25538d8cca4e32a25c4970936035c29c54499e9e3d841bb8f2ea88f1d6c2b2538b8b4a50f29c4d38b27115116121938105a64e1a20cc4190ca5510e9c882f8a883057c7b0542b8ce616dc24c92a38fae50aa4fec469254527c64fe856b0afa27c24fec9fd0ae227ba9c6c61f271950fe0e48652a87b125c24c80950c4613aaa1dc59d286d50e674a8eab056e3a1aa1bc49b09324bb2a13d427286b211c41d89eb0d4d50ce30e94318cca174aa17c61d0ba550b631285b709321f3ca15c1850c054c36986820aa84f509c3535429831a0f32a13c9db107a288aa12cf13070a3c3280dc40306e14046808942520360df486b542586ee0dd48135011a02242f41c490c4a847274424f89d6a843280c4fd849f1425507e9cf87390e0e205a1fec5cf09690fee1fe863707f54a2e371928aa82b02bc97f4d73a83e50546b982c51a8550561599414a83f36246a382b91ad536d66da941f058a0b4c6c8541f9a8e0b346ad44b7809e1af425b541d801e004408249a5934a269c353541b81ca2e12a02c0e7165d33eea028cfb19d60b4c67f531181524c4269ccd391a7e0b4c6935419848208fc21454178f3a1a9a9dac05d276950561588d529b6b36d46c482c91aa534ae6958d26a82702a41524d2b9a5a0ac469554119a4e34fc1648d2c9afb35f467782bd19fd35f615d82d51af9503e6758d430586356aa06c12b0201502ea058cf319f60b14675540ba816351c1658d52a8170b1c1688d88a81307148d6450d8c2a1432a02d40505aa0b446da54079142) (ReplayFast.packedGroup 6 0x163c62f54858da61d729cec5390a6a13cc2d75373a1f241fc15b90a6886b10d460253718b161624531536f839e07b406e8741084d4d8e0e79522a5e713cc2ca85368ea713cc97946298b6a19c427985950ea618a28fbc67123ed12b625685d2950303a4540451b8a4e146c2ae534b8cce193c0ee8538a4db49b42f18546a617199c06e873706021b1429c4425838a1092976c4f30b264ada96ec4f30eb20ec2941c077023d49d64499153122624bc9b88542a40f19c43a983b0a3c752944974545902e20643a1844b10f6083431686350cf249f42a249e98af2196433c892f22a6219c4f44165908a210441b816518bd46ce32c928282cb20ac422883702ca319a314d39d2a1d0ec6353914123c50d76316867882cb0d748848165108a20dc30887db040e299c11889e317c60ec461d86590b0a19e4497915325c62de21d8c7f70ce6073c33383b1188e13cca9f84d08763199c8848be302fa279c3fb8673039e15e407291b3125e0ec433c8c510c5216d49c692590ca612acac451b381ca454c433820f26c649b24f4c4ef01ca49d24f2c867123b24bc91c487b9126454c489892f26e513c6253853089a313cc2ca92ec86bb059442288370c22081c5338231180a07141ae8c3b0b0a196433c892f22a62de4212c0e325b90d760e288371056211463387db27b618441ae8be3030a1f5c5bc80e308ca08344489153120a24bc1d88c510b6a187c9c6816f2296180c24e8c2d0972162c26880712a410ec632b92ef127215e46168c4709e624721aec837108a23645dd41659056211442088370fb608bca4289e3159e4f6c4f38c5f18ce2f8c56083dd084a30ec33380d70b4605940e787f706ba16d432984ed09e613d462383b123ce1cc42558534876320dc415884518ce1fdc308925b08962de4074820f24b222442b88885185a4dbc8ea435d906e21146288bbb176647d20b2c845106e210462f85a301ae2f8c3e08acf07ba2b044158c6713ca27a44f387db13c6184460288d924e2118c8d988911126057444288d71226067c1d783b100e200c41ae805b240e31440b2914b10f630b442483552696051c62380e109e24ec2903c611106e21145678be307ba2b046029271112222140cf87c108c607144208c5f0cde16cc986892309961bdc6164425a90a20dc1178ac1108a2f8c4158c671082317c4f387db27b62b3c4f18501240e561c98585ef0fa2527c0f381e90fa217f42da87f70cca073c3298203220e10a42128715016a205427f94f312a5561e32c8c0524e2454c49795872471481ea428845106e2f8c1178acf07ba2b04628920717754c2e3fb88170eaa2de49858c46ab1313d48f35485845e211442088370c225624ac587d722122b3c62f8c0518762de42329409111e2244449915311c22214489892f2b1e52140ae91d507c62eeaa42cc0508ca035c33381c5229630b4ac887eb0c9a194495782030e6a10b4a428962ab23205c4ab8743188e03a42b89372ab1f20dc8848845180a2de423281c518a22eec5d99462a9ef53dc299558d838a518aac5c82b108a20dc63351f582be47d2ac4c82b108a20dc6338659045e2114420883722122b3c62f8c0516f22544ac3c57d0ad630b462389570c9a2472abec5892af956162bb8c22a3c317dc0c191e0ab07130430142238b06088aac0d1cf237149fe2f7927eaa77025c1a7953aa8bf517c40c557fa89e277aabec571188555ee0e79418aaf30af47ce557780661ab412540c98192050a1fec05307f955d616a8fb4aae71e9c48d4b6388ae2d8aab8c2890dd64602ab7c8ed115955b62e992092395018e0318602a53b165c94e488d911a5022ab5c17d08ae083a5ebc45f17ad55a61dd8818aa771684a9d55678e6a0d4c18055658d7a1aec8e155578ae612ec0749556aac711e440c52898e864a22ab0c46516f5443e2b580e9221d557e349873aaab7024caad555da3ce180aaadc355029955663278200aaaf11943a292fc919b233447155558e3250e416182cf20b11ef625d87bcaaa7237c440512182f244841044e0380d2380aaa8c05f0055553e2d1814c958305e40be8ac0a5374a6c2994a47948e0cdc19c8a92948f291c1a18b98867b0cc419e8a46aa9b2e240728a46a9ff53fc106554b866e047a5b1c45b16c555262d18148aa8f13cc2cb853693fb07144fe5545814e13faaa1c0970299550603380faa54315a495051ef8cbe47baa99c4a527194ace2239532839b4e5430f816f271a07340e584ad005647ac959553f8be6194a043c4a50c3623a404384eaaa7b213c9e5553b81b20532a9cc4e50a6954de331816f271a14640fe44bf895212fc89e55358cce54ce06e8200aa63116c22b8b66aa5f1124a96c73501ba14da961d2c311dd54ae329913b09fd4fde2a78602955b0ee430143db87b60f841f28aaca36315ac8d8446d88da4fda305c49f0c1619742e05529a8e600aa5c2cb8f0eaa2e12a67d38d26fe19940b794ce978754545e18bccaa4f0b84a545525969606f2a91c447040554860c283ed0379545e311822f02de12a4045938d092e545aa8fc49f21dd54761f68fccaa370d4c9a053b3888e4ecaa8cc18501320fb489c5517a26e4e52a8acbc30f4e32e2435c84f10d5544e25d93f2aa231c5427f550fa282194aa86d0e90a123acaa85c5f5102d542684882db20d9541e344875ca9cb)) (q (ReplayFast.packedGroup 6 0x330ca998c8686d3313ca998c2a804f009c11784ab12be0da453384f1908e2a4a1b4c95f1306059425583690cce073c33987f725e22f645b884f323ee16d42dc8b5b108e2a9c8848bf3144e2e6432b92cb25c61acc8a9892f12724bbc641856709e12dc64af898302ca12ac1b487cb0fee2d6c3a18b7113492f664af802702ca08bc4c184ab06d21fdc0e78667294a2f6462391f70b6a3144977892f22a62de49718bdba2122f8a5ecc7cb0fee2d6c3a18b7096b71fdc948495f907e257c013822f095620ec531495f907e196c4c1816509560da43e58667039e19cc3fb92f1107644249488bdf16ea27743a192e316e2454c621892f09e61d5c3ac8939076230a4359859309e10da61b4883f175912ae4c18027045e05944af86f50cce073c3fb8b5b0ce632bc54b8c6301ca15e45ec897b125e4bbc66091090b6a51949c684ab17ea194c3da817d09da1f4492c4bd988b62e6a4afc667039e260c3fb8b5b0ce64bc4013822f02ca196c41f91090dea257a5b8c819089603942bc85450bba176492c863525f9257e5328c4517c22ddc2bc817d08d6462c4af892f25de313a5adc7552a09257e0e786670b7a54cc775895f1855260e4c18c61240d2b0666095331909281e25d92749307567c0b28bd892f715e48c546778e6a167c29b449d839e111c9cc4027839e199c0b282070cee32243fb91091582009c575898304622b3c3e5929101ae211c5748aab16e2168c3a8874d15b2562407484ed24b215c43798ad4804f009c3098179191244243fb867716b6199c0b2820704622b1406b83690f964a4492d844b140e2a9c32b815f23aa470444188850c6a44c449985c3247212742b391c90a66269427a897b0dc21d72553ccbf108e3142503cc8902ca19dc01383690fee4a4433981cf0cce16d4329913b09e6464c3ae49a59956211c623497b92f6211c9b2497b97322f6c6414369975a211c6694027991244243fb867716b605941038231158a009c4bd87cb25221bcc92d844b0e9a1d543a885a301ae184c0bc8667039e1fdc33992f106d2100c553865702be47d48ea879f1102220c3ce91532262083c2e1849d0a6a1cc48dc89a501d2281a553cb8d19462a9c63cc0e90a890da63aa85a301ae184c33381cf0fee19cc97882072832080c0ae9327244247548e08105110622143169131126648e455391f50b861e7c24e85350e621df48dc8147239e01141b48174954f31e42b88ca292f72b14309817918c628b46608b9b2a622dc40af8aa7195d009e5ad86771912442456282070462184c0bc8667039e1fdc33981650b6a009c329953109da13cc37a861302f22e6c65780e9041e224444988851226066c9d8815d12f5322633b8c89240f5664419884719ad3366a138a2a9913059433b8bd98dea2af25b8d44f0b46073c3339206958f30b44198c88958b0f7c1ea8be2957b318c4198cd8954f03a491e819a92f7452c6424677907620fc33b8acb0cee318488487f7107e073c3338165040e08c455e897b159a2a9c06b85a302fa1f2c94887510eaa1d34ac48ac709da03a492c85710dee2b1233bcc61221219dc41f883b16b62dc462692fb17bd2dc60bc8c6122121fdc33b883f16b6073c3338165040e08c406b85a32b5e1f2c94887510eaa1d3437991090fee2dc4276929b002a56225b8c17917b20f548ce8c3f16e230945edc0e92b612f665ed958517b256c62b89258ab5f313c55c919cab3f20fc0b295ae8cef20fc41d959f2b622b2c3398667039e16d43fb865309e613b48848165040e08c455e8acd158e2a9c0be87cb01d2009c33b9258ab63567c412883f15a1257e2bc80e50c1e24e425d892f24ea219c4af559f8b6a20fc0e7866702ca05e43098c610ce61fdc32984f509e6563c0138bad03234a44043c6cb0eb9009e3398667039e16d43fb865309ee4bc488485bd02ca168c01381e902e605aca0c802b010e1bd4ad840278ce616d43fb865309e64bc42de8207229656c43e592910c3a1d44acf801d004e064496355b19dd62f845bb8c2b08d603a42b884bb24ea083a630c825107e20ec0b28c612b5f1bd4ac955ad8d861eeaad5c2cf1ce952fe0aa94beab531ae429455a788060f32ad2c6bb0f75568e24d84970a713bae4f08c4f0c523112721ce43022a3baaa90c5bb0b720dba5adcb5b2a42211cad0c83f17a1567e4b085d4ab1319cc3fb92f10a6e14cc35e83b0aa432d6c0b2883f0dea2f4a957c0e92a41481e8e484f32b12481c35e92ae96b72d6c5db883b17755676567883b15954d96ac58b78975b318c41d8c5c96b72ef40b287f717722abc5ad929102f2184c9b287430eaa2ec4074887b0ae21bcc5d6559b98ca20bc62e5599ab32319c41d8c60ab3320bc4128c5e977b2ef44128bbaab2f20945675595a4fa150aac9cc652b232094631558f840e08c28f1d1e325dd562e2bb80e90e8a21ec10753658f961fdc948925b0eaa112c9b28bb0ab0b2d940748bdaaafb5614abe8c28ab0b1624ac245d58c3a1752ac4c7fb0e9e5412ac3c01f004a126407d855ea317219c8a980e5041e08342f1918aaa7f05e410755058ce213cc2ca953f23bd1ba6a828aaf07ae2af236ec6e90db9548e0269526aa43116c107550f81aa4d8a5eac46517a953ce3cf946517651b7636e86a6a5e316dc9785371a26e194a52dd37114b6163c61454a594ce) (q (ReplayFast.packedGroup 6 0x3e0c18e8f788b2314fc2c8482987060e1c7c5410390624a0408188411052316a905c701053144064f190c793b6288c41c8a1ea027404c8638b9110722dca863c83f106e2dda809cb9b172621145bc4fb7a7ce092a7c7d20b08fd3b667c78fb726a63b627c7d013062a0c9c7c750139d9a0c3c7644f598ede1dd43b9910082c71ffc0b1408189760202790cf21218e3d441cb837d1eb13c86790901320520e1c804501386fe0e648094f219e423c941c08f2e9ea3431c7a883851ed5431e1cd83950706431a9c0d381270e0b5c1608e6ca7631dac9f753978ed24fba01fc03f007a01047b1403f9e4a00fc81053938d5e0e6c01e824aa44f0e9c91348b7915a22dc9c1c25b000e08da113c651044d4c6e1ec931aa6e303a49b2c17d041d4b863aa91e725c1479630b91e4a62b19642c29238a4af017c9a647af8392089a0cbc19703151e46074845b041a4e6c92b43f98c3e545c11781cd272d058e0a885bf0f22058c1fc87aea5fb0ecc45852dd82a2058294dc023002a037a947c6c124d14a0e31085b0a4db1ad43ef87b499ab006c01080fe906349b466a8831108e333a66accc710663352081c103250320b44218845199549b6acd8c56a4d702bc1565249a706047291ec47503aa496c8938601282a089a913c293109a4f74341835ea4431e5c1b6519d97a620fc5dc518b81ae5522656c66709e61654a9641cd845e07320a9c1e702a5128e358889b11f6128c1254c87995a321a8add45b25c942fe38982aa9ec33d8480990c7071242fa7b0cf6120520ddc86c4f6186ea0df480e4f5b836e06fc0b685f70bf6060c9b84c758af231d2794c67503924bc2791c3df233939e62ae8561098603ea72ac6250fd133163dd942f0f69027e04f80be806f395401b8e45007e39e201bc03700763ca2658cf23070e4072656ccad19620b141638eb4996332b474d82d1272532b616982d505923a5a643cc87195a39bc16b9392995b0b34ad54c87a00639f416590248db31b6496343db87b62ae2630c713054d31262da8c4898a74864a508c498b721eea039c58d00e530fe2c59282985f161494b92e2984b1f5c40f4c1fa2121f5c1568713102d30462ff821e981b18c4108487b8af225ec43d8c0b925e0d72603c7f7102d128e0af84a297f7004c008840905be0aac34d837096df104c3b04b6b85c652aa507c8b106da006c34a826493fb041c52d8c270b1a31524eacf5b1ec20e5c79149cd8e2a0aa2417c781102d17760b28abd0dea5662255cb7910762dd21e4cbdf10762f8a1b4c1850f9e0f22104cc0110763012031c36900c615e42c5858f041220fc4d286f318ed11b61e984928413308c3798c4280c70da40318209107e1bd44d243c987e251aa104c20900c631841e4892f25de11b21e4d153084a2dba104c02700c630340138063107e2fea031c36907921f2c63080e500c608240e28451041a462c503887b125e1d0c977883f108e205c255953328ae283c37644ab8dea320a104c06301ca318401384ab231624bc977835d107e281c10444ab80c6009c22d883f16d508266049533181d018e072836907921f2c630882f038a018c8c5820d125e281c43d92ef0e86205c10489d713aa1bb461242098cce4e34a998967092e30b44e6883b23a21b6c6144063905e0714072836907921f2c63080270896118c25592ef103a1d0c43d82090bba19e432d8c5100c62f8a417cc61004e12ac9778bfd2a6630146438bf889570da41e487cb095624ba376c6ed0dc24742236cc3f2a66311c6438c2287930f241b4846d1066211c37a8cac88db312441786f518850f260728c6106d2009c1e492ef08da27f41ae8a07158e54cc5ebcbd7106620fc6624bd798a220946294ac7958e209441f8c2e93fb11a4228846318a6018c5f2446d87924bbc0728c6106d2009c2368bd706ba281c4fe86f32a6656644198c1097af018c608845f17f911b697780e5004e11b41ae8a0713fa54cc6088bfd104e303a4fecc0b104a2b1a1aec20f041a17741ae43c9925e454c8c583c9084a27f42288b7a879324bc8c5844b06d23184312802708da06143e783f10792018c57dc7e915831ad45c3406387e21f3c2258185079a18942da938d02de06f41308afb00c511b65eb846d180d21ee449887b122617642a344ab81ca454c433918b089620743a1926c86d305941b4857909550da60b283690957311441f8cae86d3307c0e28c6102ca0394255918b041a24bc50392ef06d220fc56044ab983e12ac630816508a2318c32d8cb125de24e41b44cb188a2118c5f087d708960394497915310ce456c2f192810a8d307e0138165180620fc60e44ab98c2009c0b28c1f196215e42554cb182ca31144198cb0895705949139221125e4bbc50384ab10660da260fcc1f1066300a55ed593107e2af2910c0e5038a27f4910820ca44f454c4fe918b24431144632515b838a08248d1915a92cf1ecc30e8966a423193c92452078c0e4c528fac7d3251d062e304818a8117188c0454afb95f64f9246dc7152991231e1df8413118e236c15641998c2e066289fc66524d53bae2b99210998719c4913462f8aea18ba655d21d227d31d62c7858b18e9322641d8b9a990f196c49c4a078c1e162c0728a0698c3041cac74bd989ea1c5a5c3c7970f752dc633992dc930703940718b8692bf15e44bd93c48957) (ReplayFast.packedGroup 6 0x211c37a8b569297258c41e883f0dea2d42432c6590cf120c64f292a0881b1acc3bc873a85371c143be923e82cf2dd45c7883f173100c6157871902ce37a415b82c310ca252caed8d251a4e3f747bd8e5b1f363e140fc81e503e63c342248031080e100c4838f7d0266035c1bc8de7036e06545588721157500c638c81672bb63f74157844907ee37a41618e5b12960adc7bd8f9b10ca3e140f98f0d03ca07e46938d250e022ef42068907020e04cc0928de71d8e20c402c81950062028c14d88b310c201e25dec1672bb63e0c38c8fdd055e11246f482c31cb6252c7cd81f31e1a07947be842b06f24f9c2438bbd17693dde29094c0956f0654018807c929721946f482c3056e059c1578ab71eed241e027894b120d2ade13b8fb1293a397a432cde905860adc0b382af10ca3ddc13b8ab71cbd3dde1418f7a90cb489c6f482b702ce576c7bd8f9b1f4e21941388f7690cb3c340ca82c31cb60adc7bd80350d56016caf98f87099a21949a955f38f1604ecaeec2af06ad3e9e0b395db1bd20b0c72d81f31f4d576e6f482c30e3257ccabbc2af156d489e6f482b7244e09fc13c8deaa44f059c6f482b71ef60a146f351758c3e470a7d3cde9056e0b040b387191fba09e47d64f9f855e2d22787c151244d37a60b38f7904f20abc0b38f790e325774aed8ab7809a45d20b3c2bd05923e640b382851bd113862708ab5aba6026a0b3c2bd05aa397438c9579156a059c7874ab585920af41418f9882cf090c7cd838f2aee2284431889f10fa057403881b7032a00f455b95f7057a0b5472e871905923e6401e838f032a55dc44f887d11423e9c0b38f9f10c61324afa85211f4209c47c6805b156a162c03c55f5857a0b5472e910d809e44320b3c5bf02cd2ade7cd8195071e057403881b72aee228443188ff007a0af416a8e5d05923e64356871904e23e3402d807d00f257e4afa93531f421e2c55b871d157557e6264928f0a423e842c58ab4abef01f40048160abeb3e7c7c24f9b9efe0af47cd48659202219403e55f384f2576a7eecf791f120b047c04fa79f4e0af47f14f9f9fba0af47cf5579abe60b4cabc55f39f460ae47e94f0f83e63c3aaf8c69b0d7611243dd8665039e465aaf7d5ef1ef20b447ce55ef857e0aec7c055ed8d361eeaaf5c6c3055e18748c0866526d557a60e795e7855e1122af2d4bb0e7d56a615795a8abc7578c72e82b11cb5578e16382b51ef1578615a8f9cabbf39941598e5c8b8f14a499487bb198a171c9b555ddabba0b3c1618f98abbb3e8c15a8fb4abb7397c73482b71cb957660499348abaf379490d55d5a3fe124aadec451038a56f2ae9d37f0961574633281fc801b01d4006524fa49e026c02181fcab9f485c30155cd82de187c0de53498c4a4d22ae4d19d2b922ed2ae5c4bb0aea151aae4d19d179a20e441e8bcb0dea2f229a4c3f3037d46768ce9349107e20ec37a8bb6a4031f2c9005349a33a2eec42386f517a146de0e48667269207f406e8448a33b467441b8bbb108a2f4a486c22903020fcc8db46698cd249cc4868922ab8f1f2c92d55c58f96497294bc4250b0a4a5aae1c49322fa46faae0c07723ca124408f55bf82ba474aadec3df17e7057c8e04bdf97be2fca5f5c70f09fd2f7e5ef883f17d548663109218aa534694a9440c78c4a031c068926f010647ac8d295bb82fe46da937d26f037d56e606b866703924a4c0fe55b7839a545c9bf52b38cce4acaadac6672ab214e29c1c1d50fee11d421340078016001c1d3835f0d0609728aec6c90e060c6c9c148f9852645dc8ae868111f156ce1149128ab6315f49774afb8f9e0fc43128afaa66b0bdc4b14bad975a20dc4208c5e96634ebc4f644d38306134a061d33501852c165988b0496032bfc24f8b00ab5f06e414081baab5716e41b8559f83920882acdc181043d566619d8b78a567073c959559381aa0beaaafcb3116052c16aaf8b04ab1f1edc7dc4b31ab1e2cf43d58b30ab1f1e943d38b3296c7397c0848dea960f1a6c1b94aef96c6563c583844f15dd563e226845515e156161d38c0caabf1e8c58052a38ce64a8a4b6c18312d92d8e2288b62aa6755143294a5394a63deaa98c2c31fd132f6344955e94a73e6415d8e5e94a32944529891097672ecc6318c4f0f562ee25e2cbc519a62f3c3d58cbc96cb2da4579846316c95216301913b290954b60c2818108f147860bf91e094a71e8c52955058eaa4a42a73c1cf08363742a64d10918c24dec40b4915a542183c32c8914a6635324999933120b553267fe9025056e3fbaa06c821172527563658705284d250e4ea894329cd401e1cb9006a7730e047b050b5a16a0dec1c89008a16b40541c290b4a1b30eb44a190d8a4fb0864a064c0d80664f7451e9104969f073c2088dd0950f1ab416a93b895070c3c3a545e78c32179a52fc7210e362d3a0a9c04b02a524464888a5e922b49f433c4911950620fc54348978cde244448a8923112e3032a52c455092645f49b854198b724b2a972c17b07ba066a40fd2e5103d48ee1e988952475505639886a6a7df2d2cab653e78fee11229f2c3471186213c9e953c58f96207278bd3c51e2e3f5c1c98fc2a78b4f1478a838d1e354f161c583991f99208eacc8c5518b6208c62c53878d6e12d29a9c503099a1282940c00b02c138c63598e308b231da42c848319d8e))))) (q (q (q (ReplayFast.packedGroup 6 0x27ca4cec7430de64a84887899c938320cc4fd49959386270430792a110ce27da47bc63901fa274c68289cb11ee284c598874313a63e543e5925b089621ec4ca4f958d3a1a5c3b14a1396622d6c1d049899312277c41f8a28939718e41d095c5142603f44e54a1381fa284c41f89be9a0b34144b94f4fa71a08c2794c83f12e5341641f897891ef039447b4a1f943e31e2658c9f9104a27ea63cc0fd166326fc41f89ca9457198ca174a1f936a0e824d3c99b107e269a4cac995107e262a509d5c507430e844f5882513d928367d18f9506320c0c76b81251f6926d63fb8673093616dc0e792ce93131a7435086a50d2e1a3ca1a48f781ce26222a1c6232545066e2b484ef097624bc49d886711ee4a842a18315092503f607e863901fa066c42290c68c73278c50f431181d24b7a113c1c52aad066e4ed80fd13c5047e23b8e35031a089a07ec3f713a6005c34e8025003e066c07e8639020e26d4506857912fa27ac32d9239127621e44cd82ad01fe039c4a8898b1426047c1978a2b0df211dc04d8310945725f450989b712fa48e449988850c2649144d64a1380ee1be44e74a0d8336276a4cfcc79133d28164c2807713f126d64e9819b01fa18e44da93fb033627aa4dac987144a26d4518857907ee1a74350865b0ffa48e4497893122a644c49338a130cca3ca44cb81c5296d27ce50686f313e5253625d857124e919ae80e8f4f06f60e146584639940a066c34e86a10d4a1a5c347897313da25340cd89db13a219644e98a2b139e15c407e897d0cd627ac3f78b311316071491c892f22a618e48d6874308964f12598ca2b237a1bd40cd89b707ee00a4350837313d627444e989db139e15c434e868f13be1ce42d3871b21960d6c4d64a2b83361a7435086a50d2e1a3c3798924940b066c9fe49f7925e2192330c661144527a641289849213252ca2293808bbb3d842e09007216917067b0838d216912060f1848081fb03f42e0819b13a6276c4b985dd131624244f545dd93b615e424b81c502fa118c986938d13ad03f62e086250336274c2db8499004a007c4ed8973136e4a8ca16933b131603f42ee8d048b83066c2e089d293330e3c7dd45c193d61a7435086a50d2e1a3c2e089d1129b509cabf4925a84e277a484c181104a2cc22e0c4ef13b615ac24b869d0d421a9434b868f271a275c41294271662277c0c0938b1316273c33085b3093e182496289091232142c3ff85c08337066c92486f514351ebe4138a248bbf4f64512419b8bbe20fc4ca819b107e11440e28833108e24943d7930d02ee4ebc37a8a2a924b274c2b385710af224944fb943d12ed1ebe24b938d1421066e41f819b1309177e41f819b07422614219c181275d0e8641f88331461066e2198833107e28c4219883f0c261a84352868f0d3a1a5c2ef9427145224943d789bb02f60f641d0945725de24cc442819b02be26ca1d0c9bb07b2125c30e89b3289a2814217835b0f3e05741d085d3a07a4c6a219c9d30bbe125c4f48a2314161fbc219861d289a199499d879f0ba626c44cc89b902ba0f7c1ad894d134205ec46488d311be219c1d783ab07fe0fec2f083190c6a0c6c2a449e99446177c4138a250f5e26e497d89b0924b274c2b886f313f1177e4f4883f132227a441e883f13a6286c2ef86f313ea15d42b48975289e27fa2efc9e9107a20fc4e98a1b237e224c43b89131122221444781c50fde064c012801f0bbe27fca2780fd12ea08c407290b71daa167c4fa45df8cd613bc33089250bbe150c07489a093d326548df9153125e0714228869d0d421a9434b868f284e064c4e98025003e288c514861310ca2804a2780fd12f203944f448658ad621924f4ca23020e15e44f4897b046228044fc859f1da9512641993d9904e288a85bc17901ca5702298c497093614c23d7c477004a007c0c691bd01fe1eba504c35b089a42da502c4972861274e4e98a05107e282280ecf4f28920de41c1901c9fbb55e47ee533b8f9e19d40c6933aa4931a84352868f0d3a1a5ca1351698dfe1ab4391916927813a1e3858dc8999f39cc74382bd1d55319e924867898b7316c55e8cce98b74f64633883718b5525e3999496a81b465c70e53df8d862e1a9b8c21929b14c1e39e87050e761a2435e91c90eb94bde33382009b8705ec97b4b9d8216370a5cace951ce60ac4743493f927e2e54a068b90927f24fc41293de927f2e7441b8b9e846b08d4364893ea5cf4e9c7af52d1a60e0a22961c22b245546d60bd835b23694ade30e916c92470604ad9462f8c5e248c31892d0a44f0f7c0af91d4a3bb185c8ee421188ee52c2039c17901c601cc10851c1a6d64ca28d7c3d32949455e7748c0b8432040236cc06d0db107060e0842a940f029473c432d8796094c196497b81ca281c4bd8c0aa24305e48b0503d9196220a7d8c0771c3501ce8ab80729f4f45a41244c2f8cb230ba7cdc30f20793e163a68716921f1eac0af926707aa243a7c1d5d523c937a623593708a63199c29845a18b4214da5dec7cb278a4b9c40c4b59a0723ba418c905a96af07148e0419782be065a314c6630c5116662cc92b696ab4b0c2494b53838a4482558c60d2b7923561ad88d48bcf15d403b85e693cb01dca6a91e49297258c4a58ab113c92aee24991af25dd2ac641f883916a527965aa884516b1252e4b1894b16aa) (ReplayFast.packedGroup 6 0x2fa543d0f320fa389c75b80a11502217c47e84c9099a4b248764a81913646149e0867d0531245e45388ab1136218c124855121e6389c75b90ed11fa13249644551a30a15447008e070e060a522a8c89b0492461401993c1048a19f4357855105320a540508e808aa341fc83b885520da0e3c79d429586360a520b1c8fd022e15fc03c83df14c500de056812b04f20a0c1428357055e09c493e821905ba0b6c01b81630aa2236c2ac8413122e413471290d521ee430c01986c906ee0e9c1228a3d27b9245e3568b7d150e2a0444c85070526245a5bece811b8e3adc7538ea10d925612540c6ad00722a1c44c88a111460a4c426886d0b9a245c9cb8e27209e435c8629011022e001c05f4917a1e6412c8698e2321821b241d393dc8aa302bc29b8e790d964f1c5b7910b0aa211cc6cc8db11b66368c67c8d6306ee0e9c2838ba282c700dc10c812b015e03ec032805706ae0b6c54082dd015a0a0c14282af24fa15340b18593122e14e20b1d4c102c608c2528d11d08f1058e0c985b10992058c019807d10be226c33fc249115243aa0b1ce211c4a371c28489c2806f086409580af01f60194141828524fa18f401b8e790462199c0f591390b6100de31d8219025602bc07d806500d2015c1ab82db15020b740568279050a0abc93e867123da1b2c5b7910b102a180c118866703d6064c31286232ba61bec88a80370d523d44882889f114221f443181630cfe378496e8e148cff01f403c858b0b02163464a4163a1ea43c47b290c102c643a22a8c6710ab210649e340ad843204ac93e867106ae09e41388fe5050a37f42a889ef015a03ec032800f2046016c6a882830462064c528867f1cea0b6c17780dd03ce07747f790252272574c5ca90211716140c266902706362df25cac6711cf21b2c329913b10261d6a33fc2af022e00bc03c885f0cfe02f406280a10a0e3fbc16e902494a308c4ae690231bfa18f40f781eb1cf239d495891390d96045c88a8a51205102b66a882af0046027405280af015a02c47f782ff0d6608dc81387050d961d6c8e886530cce4e7a2a8cdfd04e23f9410c91ed0f16409c1ab82af0aa203ec04e80af1fde08de381831b046d15463c5828324fa15342a882191aa201945ca86f909ce08c489c81eb03b620440814b9580ca003c3c5828306ae08648f690271bfa09c47f2891717293e363e787cb08fd2e5615785b10cce03749ce8e75277e3fbc381831b014208de9f19187046d245e9c395cd0461106620d841891fb00bc08b807a8b23341426688fd122e1642540c011001e45fa529ceb7204e0b5487b49478fa6251a520ca41066e0d0c5c74a4194820ce454449a7972a269c7fd82b51fd9269e16382bb20b1268eaf18a5293430bb41ab48a59dfe41e482588a52045266e0ea92d292ef55340718a808f47269c4d0460b8f46182a4b8c97113be266c19d897292e325c44d1833712ed25c619c834312e12d965778b64894700f42514a138cca284a4fdc4bb13f5270e02089c29f0b00bc9f44f098c324b92775c0af26e13b863fa8f8492f715d44bd4ed98fae5322682c6ab26a51eb61c287ac90f7039443d49f38b7627ca051c2b7014522be17188ae8cc31964330440d8e0a1032269c22909a5336609094da990f1e4c93649ef893627ba63cd44701f92e2e323921096e302d4a8849cd816a27324b3c66312cd2cc6a1b80fc955350ec07e4963866e0ccc4b14a2f8eae2dc250fc71129e12576115895c9427187ca4149fb8c123baa4fbc1d9291d27ce2fb946893e30364ab349efab0e03f249ac64f2a6d21de06a822b03f521ce439887722a624d41ae49e38ff247d2180cc870601274e79a82bb1c950c06180894a8d0b122434249cb832a01f24e1c6b1259a0922051c30701464fd20acc40b02b245aa4d7cb9916ba2e2c55492fb17bd26a616482cf1cb512b633184ac933f1a2caf6499d9e3e391479682cf129526662b58a7c932b3f7c2848fda931f393c72c837b1c99263635693c09313262482a83151dc12626187830d1e1125fe1c1899892430e0c1cd838f210e488484d45cb8d92172a48ac8c1068d172e1a385cb04b123de47b8f9706123e3247bc30f06063e9231ccf931f5a0c3c7ea420d81d2116c10640fd8c7203f43ed90c68f5f180492e47638f8205ec490463981fa1f6c4f140fd8f5e1d8c31c80fd13a6271c47b8a25122a11cc4d08991137205f407489db0fee1f2c4da89ff09de4abc449891328fa286c92c85690de627d248ac76301fa271c31c88f72b8e289247bc76313b61d8c9ec483180623ed23d7c8310ec603f44e38639144657143d7483193b61d8e31c89d30d3a1a5c50f88f7106225fc4c48c79131a57143b18915045646a248ac697003e099411595c50cb215ac37989fb0c1e26a434e8025122a19e44978867145e038419083271db23e341a982a8931b31e4ae2869d0d421a9434b868f19b1262640583a092ff03f44e1899d2b8a280a418c98901fa18e450f8a130de627c407e89d30e862654418898f122a2632418c6f3106227bc30789f113a625fc4cec83313a125fe50187cb0fee267a418c6f313e2274c3a186f3133a125c32c938d0cca50bc0ae897f139e20c44be497f8cb2272c497893310ce2214950927312fe26bc2ec83df23a9272e91c883f130926763b2899d10ce24bc43292ef0c1e)) (q (ReplayFast.packedGroup 6 0x1d6c8858e08842704ac10c91ed13de49f42ac803703b607ac0f3827905060d5c338847908fa29449e3829910260bfca3586530d66506201bc12b05060a1410c80370bd217dc0de8230813b16d45808a3315fe16046de4037813a00dc081409d82560a0c142821904624a3413c835724fa1bbc37c92b1042603ec9cc80a5015e02c42d882ff273e157201bc219025608c413c8283050a0d5c01b86f122721804a968065093a03ec05280af283e0bfa01bc12b05060a1410c8231251a09e41ab927d065e112c0708037039e12743fb85b1013a10a414580af05b603ec10180650c7a195495f81bd0aba3c843028743017a08de5d78bc110722efa05ec0ad293219e449788b906562d845af883516b902b65e493511795027601b87f702560d5c24e81cf24fa19c4209809d0d96516c0f78e04813b04ac1ab849d0b620864a3d82310fee1a64a718283050a4a3493e86710aba18f49b191e1037a17bc603403782560a0c142821904624a3493e809d006e18f4333948c806f027410c812b28f6294493e8037015a02f20b1d39d0b6102f61ab93990b62525473c409d82560d5c93e86710d964f1c4098e0501ba07740f7945a80af250c1d68389071a3cba01bc0190046009405291708017015c0b1927d0256086404e800b140e0a52005c03700ae086400583f708fa058c93e86710d96204c05e8652806f08dc02b8037025609e41ab81ef0cce0bfc9cf8294817b04ac141821900160fdc23c847d0532015c01b8279050a0d5c10981dd03b601a417f80bd29f244e41184299830a08c204ec05700160fdc095835724fa19c410c91ed052a029406e80fb00ca027211bc0570432002c1fb847902c600dc095827906ae49f4338868f0d221acc17f80a501b603740ee81ef172a062404e40578432002c1fb8479050609c44f9400b806e04ac1428357055e09c400580571ac635c411b8cdc80af002c3a18057052b00dc095827906ae0bfc359816305060a1493e8671043202b414a82990aba0c140f59198860b1acc11885b1167e52b48ac8623037a1a7c34e952d274a450a14cc671233207ac9468230852b058c01b812b04f20d5c17f80ad0d6649f433882190cce1cbc9cc91f701861264260806901f6008c1d891d108f9030e97683570ce208c40d781a30c061b347c68e04815b086432881cf0aa1015e005874302c600dc056812b04f20a0c1428357055e09c493e86710432029407d8e79001e007400f805700ca03740ee81ef0ca63ddc0f3803f013a105c3fb87f90ff611fc94592d7257e0e941e58f51128e09143548899113e0a4c8bb887d01864f4470040c3818640dc381891681871b24606409d88f211f43eb931f0b61002e0b1812b06ae49f410c80c308fa027405280dd03ba07bc07d806900ca002c5ca881109ce16c2005c12b06ae027417782851b66002c66e409d8186086423c83a508fa00dc056812b04f20a0c1428357055e09c493e82ff0d660a542ad86cb013a337405e86fb0a8608c205ec2310c4a4a8a04ed1ed013a3a2483c811714ae295441e8a58813b00cc8f683a5013a19f434093c1181a22848258e8110da045c4ac409d806647b43eb83a5060a19ec35886af013a2a0414c88a7116a4f74436904b1d02045c05e409da3da27bc3658671013a028407d8cf91d623ae400e806509ae37fc88a87b125950c168f689ef0fae0e949e08899113e45dc1318299013a028407d8e811d4e00740328c0d25960f2c34187971d720e441828bab107a2ea214ad07d1c4e413c75b80a11502229c9ee867b0d024f04670829881870a140618cdd1c4e04ac10c91ed13de058c01b827906ae49f433881cf052a0bfc05281ef17290a560e786cb0d661c143ad87f72af6194c35386672959030e0b18037015a04ac13c828306ae0abc93e867100660a5417f86b3039e1b9438086670e5e030c3ad89b50fee55ec517470182560d5c01b829504f20bfc10c927d055e02b40b180330462064c138870109921ce483e904f1d6e028402d8a8110be01f239cc6b3273d1c061ab82af050609e417f82310d660a142d8939f039e19c4061855d03d64a32372c6b30ce21b2c36786e50186157429185b0818741f46db8eb70142194c8cb841720221ce4122850101850a560b1812b06ae49f410c80a505de07bc0058db321ee47b40ee8b948017079c056803302560d5c15788a9113e21f444c9177043202940f78163006e0a0c93e81dd052a002c9058d7120fa47b45ca429580661c048f68b951b460a5469047018066435c7b48295871e06540b04163806e02b4095827905060a141ab82af04e249f410c864d09e6153427d855901f6003c02b81630e321ab417f81e70aa20fdc14a907d1c4e435c7b4870100664f041c781951132227c8bb887d25020a6214ac6ff150e38047038295063654f44594a878dfe1ab401993c11132227c45088a3052645dc43e88630b9a245c8ae906d20f23cec9cb81951396160403c4917806640dc81f8f3105320e3c0ca928082c709e4141828506ae058c1fb855188f253f423e4163855e058c177907b209a389487b82378e060c6c14a918727c5058e15782ff122e2a1c2a8885f02c638049e78e0682c7058c7408e8906364f8a0b1c16320f223f426484cd259241da0b1c0330e06028414c8237116622d4825903f113a21b408b93c302c6) (ReplayFast.packedGroup 6 0x43c6bc8d690f060d5c15782ef088a35ea11cc82b0d51027e2db85bb243500260038ced075201246bb80411142218c44c884d05260a5c12983d10486027c6b8800919b6016c9ee82570d9235fc12c8d09061a35a4175878106ae041c09d823884b3336c6bb825906be35a4175878106ad0d7e197828884b3041c093823980f613346bc4009850a35a411c825904ae1a0c004805d06be34246b68241116508e61868d0919b20864694409f9a52001c67683a9113e237444c8293091a0f9c0f38d1b10e6065466d88b31a12017412b830d050a35a2003c29707522264149884d114201246bb8041013e08cc003842d0172192c2da85bb0c76080c1008045035605d20a8c0450b6e16d42dd863b135605d45a181ab01125372003cd711a5212540f48d1b0962094c1e885f50bee0f2c6b683a7000e054411c885307ee0174684821908f112c62dc85bb2035027e1d480491aee0104450886310da0a5c12983d119b6016c48b882b00f6346c69481e919b613346bc89170082090c2da8d7105a20a240a0800b1222342424f809e80932284431886d052e16d445a8ced0072012445c8d7105a2256466d805b122e01ec26484b10a0203124acc5b509c922e645a8ced0b6a22e414b805b122e20ac4a3cd1b128707a469449178212245a024c2970092014c66d8d1b00b606544158f85122f04546848d29001635a245ac8a110c616d402784e5270e336c264803300b6272c354c8b51a35147e0278f768753245c35486af1892360214bc25307a216d42fa85f7079a35d41d48361052e229c44d89430d621ab46bb8d7b096e33b49e182af058e35a43c38bdf0e7a103428f8d7f0eda35e24a1c297114e226c2fa83d10bee094c1e68361122f092c01e80391a3633b445ac1e71a510a5e2fa83d10bee094c1e683611aea0ea42da8297109a226445a825d0cf6092c02080331aee22e62728cda916b16d4000805b0496336c35884e51aed0d861bb95211ad90a5e14b8d75075217d41e885f704a60f3434188b51ada0d7c1b0800904ae113c5d048b58bea0f442fb8253079a548214bcd75075217d41e885f704a60f342dc85bb04b20974004829706de35b214bcd75075217d41e885f704a60f34324829708ce113c40c8be49167010c2db85bb014a5542222c48d088921ce1e885f50bee090411e946b1ada35841d389aa905700cc1c78195280e092a2c8c1110a06164240ac6c927a655bc3a547d585663ad2294c2af056e14a472447398e721f5474182c11d2d1f5616b82c320b51ce674d9061057e428a380d55528720ad483846e5aaaa425a34cc699058e0b3c15a8ff48d331a4473e82b11d1d1a4615b82c91cd91a0616382cf1ab119e635d8c488bbb162c2c78c6c8b3316d4a514543803e009407d42138fb6316c109882b0a85156630491e88aaf2cdc41f8b3c89af084c26b45439042316226bcc652b22315a20dcc271856059458943b1990a20fc63e43ad875a161c2c18a6e875b29ac2c78c6a860b17f440a855c823b02ec08e42ed8faa1f44a4b42998ce217cc2ab86528427316c419882d104e3332011ca97104e2a62005c21900161e04095927d0f0e1e2c1098022852b05944228837163d04762c28873023908de64b8c99107230d2109c4f31cf202940d1c6670a6d008e0d1802280af250c02b83ad1e4a0e447b541af985a127c62841a3a8f619c42da823126fe51943118599190e51fa061c295216a3d8201bcc39186a20dc61d402393de1bd436f86eb0f6e00dc23c847d29fa1934a3c80231cf100de4f780c301f639e400e84f9006d030e01180af0162450438b8037a5c21a9c4f1847e801704ac1ab800b088e00da05ec5870afe292a056c0ad179e2f4c41e8bb8813b006c01080fa806f04ac1ab800b05d60bb4141828504e20864a3d927d006e0272056c0ad177620d45db40ad908620e45e8409d88fa11e4338823103be07a40f8928d2a5a5464ae689f3270e194c29c8813291900de10c847d08f249f4326855929f9002e095827905060d5c138927d043200dc0f3809d001611e423e80ad05fe02f432694fc817b1acc528847d08f219c411881db03d606bc0d189f3285651ac32986cd23a102b60578c1e801700dc0ed81eb001604ac141835704e2086493e8671017a11fc061823f015e106c209829f01f64bc403283cb0bea251c329854d0159030e10c80bd08fe027401b81db03d6079c095827905060d5c138927d0ce20bfc35982130462068c11b86532332105c06185fd079508de2fa85f328d6157411b85b10df2040a11bc5b90b6e1cbc94581028427086423f81db025649f433886470c9a155c21483c3035e08c205ec09d006e079c095827906ae49f410982ff017a13cc27c8b3e817b1fdc0ed81eb0ce202f2109c219025602bc07d806500d20d5c14f84130fee55ec93e8671006e07ac0ed92f1013a002c10986470a9a08c40d7955d015b13cc13c82830dde1adc35a86f11e9e0a5411b80ad29320a6486f848d17590a665e2884717650a569dc85dc842719c43fb80bd8ca617d4603409d806e076c0f581e7001604ac13c828306ae49f4338832f0432112c070874323da156436589ef04260a5440987570ca655ecac483b10dde1acc35b86b50de20bfc14580af16de02742e085dd06fa353204ec5b5046e02b404e936102ca02f43038bc6852b))) (q (q (ReplayFast.packedGroup 6 0xadc0878307014638e41a4484d95ba2b6c303860d15c520ae7e987ff1fad1ee602b94cd01851eb671487ff1c491b1e3f987f523724d3a357c73501b214da354d1a717bd1a0e38d8c548cf720dc62745e986b62f72245c61d0915135e24c80fd1552150c3aa8564896f20ec5ff44b18d6a47f2245c6b70d6a470a222cca30eaa32fa221c6110c0e3302213c5fd10390f9e1a9894a86d319cc1b4942d05bd0ea68f581b8870320f459a43758c3e4d5a1b9c83917d90d8618c8321209d0bde17b835fa65e252a1a2c60f19090bee17c933112950bce4238bde85bf1fcc3fa928a852f16ecad542638c4a481212bc315069109163ff872284730b7c4a5405d8b7216dc96a40398c92542a004c2f31295001e0038d4104fe001c6a0800904710056480886f0189002666d80071a8200541e8805d1a3600e4676826d001101762da85bb0bee17a4028817503d206fa004cd6100b600bc0048d69022a0f4400a819500f2217402e8d6d06f23c3a02ec5b90b7617d42fb83712b4e0dba01cc0071a821ae400a804d05e2460200acd71001235a40038d410c9619242dc85b50b7617dc2f48015084e10a41b783a5077e0ecc6b08d6f09160914676825702ba098c028817519b606fc1178115052e24441c6803914c235dc93b84cd00b9098e32585b50b7618ec02381750356080212bcd710b7616e4324864b002a10a41b7842707660bec122c0071a8209fc0038d41009a00246b48d6f091616d42dd8cdb048a05d468d819507162aba122c5f70bd206f40f381be802b16e42dd8371002a001c6a085f50bee09140a8c26d079500562dc85bb06e235b46b880071a8216d400a8ced009a05441ba837f070235bc68d82571b0105462dc85bb06e235b400a8ced000e350411c8d71000e35041028d7b04da35841d38803174d00562dc85bb06e235b46b880071a82005466d826b04f635846b783a706ea002405c8d691ae20b2c325863b02a2080a00ac5b90b760dc46b68d71000e350400a8d6104c609a414b42fb8c76080a14bc0091ad2045403880b91ae2001c6a0864b0c7635bc24582030b6a16ec2fb85e900a205d40df822f1491098e0038d4106ea09a46b740159ae216e42dd83711ada00541d382451add095e0ba83f326250916003827d1a8100560038d41002a08e613e8d6e80bb00246b48115005e016c0038d41047601ec42e885f052623ec12e82130d8e19ec6bf84a104ae08e201cc009000e350411d85b90b6e16d4942887f16924b5c39782fc802b00246b4848b06ea2e82004c00704f23502003c009000e0a1c6b74009801201746b4400999b600cc0038d6f007222641498009048a35fa004ccdb04c635e408d80330072228443185b50d96002412b823d002a358402d807b099213349c38d768013336c1318d79006600e445088ff065e002412185b50be617a46bd82fb1a0a35dc35b804f096a037453d426399b600cc01c889b1182227c131837309920a5c3bf83a91a12043c1a2835f1ac10d1600482af061a0d141a483610d96001c6b794f904ae1f6c3f18241107a36043d68d6c87530dcc14b877f0992154c1d485ae86e7336c01980391142218c197800904860964684837319da0bec08a807b00b635849dd829686e7336c01980391142218c12c8d09024e0dcc14b877f26790a5e66d82971afd0dce00482af06e50ea60968d2886e7140429089c31aed0d863b98d7a86bf001c1398d6e852f00cc01c88990526001c6b78245842609cc6b04213861e4f8a01cc009055e001c6b791050d5e00e46c0409f8d96095a02ec007050635ba024c21309ad00260038d6f0506002201cc5b90b6a1ad43f187b8801335a44a582c719da01746b882c51295001e12180071ac208f400480491ae20a5c6b4848b058a1b4401c889f11362374460809f068a091468483151afe0d8412bc5b90b6e0d7a122cd711ad2122c42883a504ea0f9c66d81951a3634a40f39334813f34a46b4809f1a12019c6b8848b0489027e087809e848b1b441328275074a336c1f38115032a095c6764039852e35a40248d71058a0024122824700721ab46bd436185f2252a01cc5b5008200e46bb84b719d90d7e38286b30d4d0bbe3be87050eb90a5e00382711ac1096602c810f00f5095e0f38d1a847314246bd4049800e3584024809f84ea336a03fc2fb129501264a18d1b0012001c6b0823d07a216e42db85b50bee17a40388195037a2acc0248d81272616fc4508d7710c61b4413886b71ad2027c353823919da0454163807f154a13243978b44847335a41218d7b05920bec552409f8b6a013c9c38f77099235e408d807e80930124676805d83da34a2024c6791af6001c6b0824301720b544a5827105f500261c4838f128e35c2003c3d104a60a5c003838906ee0d844f98d71080635b2003c2970b6a0ea44508863000e1ac435686af1aee35ec6c084b709ca33b466d803900b6245c03d8079099206541fe8d1a800f0a5c0038009001634a2004c3a900120e9c6b682970b720e942dd8373080635c41fb889f11d60122003c3a9052e00241d38d6d0b720e942dd8373080635c41fb889f11d6001c024cd6909160b142214007850a0ea40248d77008234247db8d7f00ba0a5c00483a71ada16e41d285bb06e6100c6b883f70482001c676889f11d6094c2f985f719b601bc04f82390222) (ReplayFast.packedGroup 6 0xf442e048239cde208a0eac7f703a926561158994894314242504dcd82523baa682c0351a092e2e3218b8a91ab1d443a6875501fa1a9a097c12f23d9118e23188d497e718345f940c7845e031a5a7c447169d275635989d48ec70c349f246198c321d8a2e3c6c30b8d2e7635d95e4960b1f6c5824b63845256e254ecdcd16c6043c5ce43e587c20f9454e4f9781ca53fa1bac79706e93e5629f832710293d064898f40912f225c7a04b2d8fa2558a57bc98315ee039c5964b5581c62d527c6d18307513e162d19172929b183c4a6474f8e9e0a7c66d47d98ce21f64ac14f77907e327a7b5c4f925c10bb63aa859d180e0bb43c64f4189de3d021d4c181045a074c1d44ee591a6237c1d583fb06320a347728f61869e252a619c499093630ca7a8c4a50a6903261a780c89d07115c91d418f831e097c1e54a9b907e20cc54d4a8f9d062a3a7a7c0fd0b3a1572357c5a30d5d3d062b49240997712f42754a5f94be252a5ebcbd719753cee66a911689e320fc2784bd7904e2f5c65c4cbb97ae32ea798cf31108e20fc64e4f31992a20f464c4f2f954e32d441e8cb88abf157c07e4bcd907a2f326b0cd6118253c3e8cb873a96071cd44a54aa196060f7c5504eb9866220c274dc2d51cc93a3e1a8894a9d07209c5464ca1907e2a6a64dc58119312fde5fb8827106632625fbcc9b107e32825f8c82717e12bb6576882710662fba5f8c83315c92bb65fb883f17e12b9e576883f15cd116622c846c9ceb060c04181be894f14d429b84a724a939c62c58c829cdf4f84a01883f104e332a736c7ab19991e46277856b0f2138e63aa91f89c2b211c6664e098e6e4f22702c15d150137fe25d856927e536f641f8a8a8f7b15cc3de4da38fae11dca144d99907a33326c0cee9239a416a6bfc475224d10ae92e84750c0249420eac47503aa10aa6bdc01b02fe4b1a6bbcd771f852eae17c8baa9af31a6403f4d7789223eb26bac83f130115162b88544929b03a44a6820c89af126c26b4d71907e2a8a6b7d39105f5348634a8d2086d30da49484d6da3a24a426b4c83d1519358641e8c169a930eac18183fa9a83464c32486cc9a431a6c3ae43819a420e02574c847107e2ba2694c83d15c93486423883f16750e061c08b389a37211c41f8c1a9a132f7c676c847107a2fba670c67b18951d163a280e72b95336e27c8716999f060c0df4ca38e3e252a52fca5f0e3e32fa649c7cb0d66507a648d4910b591b1e363945e991331849484c6d822a3eaa632c4770d8e38d23dec0e90f79316e39594149867159407e467b986620fc33d4c33998221146284aa7954e20fc41d8c4c98230714232921529351b6636c8c328f5f1ebc88949018fee075433a847524ba240489346d9992220fc64943c796e210621e2c3c5078e1b622b0c56117a92b465689597159130365eb8c4a97f73d1484d8387210d15863aa822b0ac124464889071199e0aec80c4bd58dea01225e9c6f507e9158607a859d0ac224f43278c1097a319042144bcf8736423a5e3ce711ff20b3c80740d181a2025431192312a2e521a5e2d37726e92c4e3808b12978304e47c04bbfa0fa0c5477147d589361f525d7cf811f3a0ac47d6455d8932126c2ae80fc9757252c5d3d331174e2eac15982cd1fe92eae80182c11fd12e9e998933305a651da39cc73912952e8e5d18ba71d2a0b347554ba785ae0b2c84b4ba3a1223a9c16790d48ab319742ac4b7d8d961e323eac49916fa03f239cc73917462e9c15a87d4974f2e8c83d82cb1d1d2e8e16682cf056e3a2256ecadd1e3d2e861869036972b0e4c7c54b7d8b3a157a5bbc27507952d960188fc8935300c45b089a91f692d860188fa293530ac47c44947928e26a47c482c71cd1251e7bd95751cbd1a6634c894696bf0a94a2c80b3043d2d7615a8f431e9a0dec7a24b43859e415a59bcb371e7241cc1c39064966f2cdc7a0837920d52cde1c9837b1e6d2c4e79f8f35059e3922584d0631d220b3c8424b01856e3afa380c701056a0b0c7a547019c960adc72b42ab85562fec8c046e58e021b9257fd1c12385251e4a38aff05aa54c257fce6f057a3a0a577ce7f056a3fda56eca57056e3cb256dd4b325cd2ace6ad82cf1a8d2abe85f8652954b2a945578f450706421a557c38f06ee3d0a552cffb27563c7a54cc37b1a910aae345868d246a0aaa543c6c325b12a0624f857d24f129ee15e8f4a94af3cfc79a82c91e392956197811b021e390a525c28b065528ce07b912c941347645048397071a3dfa504cfcd07123e2a503cf871f8e0ddc7df49f3811a06da4f1c64d102615924e5c6630c3a470a473c8e7123d26ae33192ba93370db491087991ca926560e4921e92b31fdc21549478d32400c83082bb1d35250e1e98a0883b30aa44e682a703b2194a211c4050846531a48bcaef16ca245c230846b1619245e5ea8b089223333c16182d51fd924062fa915a91fb11d44cd44a18d5600ec25040bf817e540c47e475f8ce619c43af48fb824a4d32437c4ab10de2dca475c23f16de505a420c84116e62e3c4218b90917300c47348fa305763e2245ac66323ed21ce30e860290b7019442d484190822dd44228b9690832104644486f971e20f45c9485f90be210c41a8b7890bf2ddc41e8b9a89d71884275485d932a399a255c4ab107e211c5cc4853a1063af415d90308147)) (q (ReplayFast.packedGroup 6 0x252c6da80231ffa427c85190a50ece1bfc1858ee927a60c9c40a88a7115614f443180fd16e21ac48ba8033295216ac02584c91e8e128c03e46b181521b7c37580791b0e094c7d6430b85f6049ca54830b282651ec244cd7f10450c2e09394a90dea504ca3d8d7f0091094e0f781dd0ca501e611f9141217d008e3b7894b00e2094c144851f10c2008c37a86f90fc601e478090f7204a43ac87c80330d623edc1cd915a80f30b24185853d178216aa011c94b00b6094c0118f01131243dc81290eb021e4f4c01986b111560a4c7db8863117e01e41a5819309120fd47ff8fd30766079c86183831ecd008e4a582c9204e3b7437f86c904260c3c08788ad052623b445f87490696202c4168f810272008a430c2fb0152049c430853d0b521bdc2d6486192960bec18590f704ae1bf4154430b8592409c128c6ff04ad00ee02d851f05f60abc01d8ffd1b12361c85280330cfe226414993d327963ba4192909d207a3eb201dc2af10c21dcc1578861061600ec7819027061a445c01982510cfd00ee10988a70526226c45f898d00763b72430d0f7204a084c0198a3d0cfd0c2e157830b2042409c35586ff0d92084c18788a7115a0a4c49488ed117e1dae39183298e92209c1a3430b855e0bec019867f1132226c14988c1042636e46db830b21ce40f47ea430b89120c2c1a3424b8ed6252c4638db50652147c17d8273109645cc01ac76f049640848138edd202a00d4430424b9296092c8ac484b8152212a463d1391fc9212e896884a8ed70abc1948d53118e40e4826904f0ed64472463c51f05f609cc4638ffd204a409c3b58f24918f147c406909f1dd2428c85287671a1a016428f909f221613242d8480d8ede00cc33f889f10fa20345bd8ef32226231c77883771da635940f38ec29acb065496e4d5386520bec6b28d531aa23ff481290271fca1dac139901509222dd4189901f207a3e026b2c2af0652147c17d80330cfe226c4609179207241346b18d65209e1dac865517985f645de0548851225b307c411476f8ee61dbc87b4329865245dc7f2851f204200d48138ffd0eca0bec89682731dba4054430c059021e0c542488861069545de194894b2272252c6da87650a3e0bec139912d22b2092c8b9517582723eb28b9cd87015245767d681ef12a5092e019894b021e0b2486a90f721d6124418a86b10696230c44e824b071e456e7b381e71fa5456677482c91e0144e681c82c9209944b637a80a9218e212a88ed0391fca41348278edf131a094401d5117821e0d22889cefd1dd23c0c77d824904a21a12122d0a3214a429c37f8244a217092445088630066096488b807ca1971a148238f93207b049c605854d03de077420c82f886530abc3b2807105f61b7c37b86f50dd60ca481c8fe5209a413c144898d22d2226c3ff88c120a200ec3428edf208e3e4c093823f043251ec0f79105046240f49a243298dd61bd437b86df055e1d9428f827321960ca4792cffd2042409c80a8edd021e00d401d805910c3230c4308079032a3c940f38f8086530abc3b2880d0652343608381391da6444c7d64b7b821e444a406c03321d6434484f8efd0d5a1244406432996f60bec389829f0d3a0abc124889b1182228443186b100661d9411f8d0d00b20ca42a8910b00f2444c88bd091032a3eb40f38f46a227092444d88c10d6200cc01d834d221f124486b510b8cea0bec14f810f1b0e3eb410a81ef05f10ca601987650d8e0ca2686c2fb0e261c5414f82af1a1a3ba47818f010d0a45a43ff8efb1e0a3b4c2a89345042a16625bdc48705f52036087834c890f08fc8824329865200ec08790e709120d32194d091214a42744068329090e2dea882c5a90092440497050cb8dea0bec0548851218f307c02450c58e222a0e16d92f494e30b243569397061e25044a28293113a4f2c00088a894d7137c8bd49c38a06270a4ccca6b0bbb16142ee44a1933229da12bc2132ade2a0a01dc10f04ad005601d82cf0a1200542504a6b94d6160c5384a6b94ee16245354aa18f6e23aa1f2c3e5154142de3069226a0af154c8a44ca3986a312c24f8c2698e71c4c9354b51a74631cc2bf8c8a969b15fc53a4a35946a4fc407180e914b928d651a8b1701ce2bca2f4c5e917fd03462d280d126812c5658a871b163d0be617c944310b3236c42c4add95ba33246518c988d071a0c61a4adda0ae2d4438d8b4c94f71a348bc47fd8e261ff252bcadd14ae0ac453d50b580623c6283bc0311fa541ae1638f809d373f4c74d8f80a0c33a9c80a82d521a9415e38e872119293c3eab28f0ea0ab187c5a491c122e940f630f81ad0dee55b2814ce7d070a3a8a80ed01d0e3a1c7c61d501d98be1c8461b47d39852127c61b43758c3e0dd48e5447186a60364aa443658fa60d94238432d86b20cb280dcbb70f563132808cfd506363e72803c83929960122801ce0f2142133484f4ff58bfa24f27f7c24f12952e1607180e517092d5619b8b549fdb20e459c4fe981fa03d43ea8c789fb7383c0848ee88e071c0c02d86c90636096e12d956f0e913f5e15782b1056a3e0496d8e649f87210c41c8cc89f4b44240244fa386a60364aa742eb85d6252a106c20d01d23d067a088929f0b0cc4a524eef81ce3bba775c659252d2a0e3648a82960b2c14aaf40cb81963e122c8c0350b211a4616786908b83) (q (ReplayFast.packedGroup 6 0x413478086c902264ed201ac153271e1bfc01a803d20923e5477e41538d5a054c82586c907d209249c790e880970c043c6876f0242012c87b90f301d6053e9c790ec81d7140c4e18a770b163252025c30105f604843c6876f04ea4e3c025404180822e0a025c04b21d6092444d88c10d0a43946e68fd2809700d401e904921d20c3c020403d8d5a0924281824b209500165318c370b0a3152000c0330ede008c7118e251c4e00146eb8315022614fc1a488c3117e227443888a90002000c075400580461dbc0198e231c4a389c0028e01060200f417d4041948616145c7403d8f1a45da002c6ad0dfe08cc364830f14e20fa428188a9048e38840008005007a4f2c6f088a710aa24a43438e290f421c8a019c30100660bec0548041055e36d40258d5100f5012e6da82af06020bec05482c91b6601ea020c30104b200ca01ac03512822514149889d049222a48248001061e4f2a019c76f00460c0401990270096389c0208f030a3e09d4876904f04920c3444d88c1068e124414390d680830c0401180331c4e04d407f80230066389c02f8301026a0bec05480430096409c11f851f09d243b492f86df0dea1bac14380410492064c9bf889f10fa121c34e802b234a053c7b4934521b20582019c023060200cc09c81351be100ce01182fb060200cc02cc94b2952010c01fcdfd05923892019c76f00460abc01f8dfd00663b7413a8fe50ec612441439014806700fc6a8876f05f6016401983291fc90166011803f1bfa409437f82af0ede0bec02784e91fca0a1c364830f202a16a4248853d068e1d2c47688c4807f0abc3b780230602016401f4153861e0c5476f403f8a3e054c139803f1e0243ac17cd3d3147a092201fc30f0d92147c35683e9049222a401f81e71f9d09ce70090491dbe092418a889b11820d1c2488287207d054e28f82751c42375c1248315113623041a3849104e6386a02cc76f00460164712815304ea0ca4826415380463894157876f06020bec027851f209a43ac143830f0492435444d849112290166011805905f61dbc11f8301069a00cc157815303ea0be42d84329861e059a17cc6ad0a3e13a401f8e010cfe092e364830f07d1054e17d876f047e0c041a6803301521ab437f80db055e147c19482491132228c44d89270b9a2304391824b1c0203fe27485b080670c0405485e52a82019c07f854d0066054c31f8823183e205c36b826482a7072411f82f903fe10644b88152869b22cc66e40598ede008c18082fb009e0d3402c43e98dfe2264451889b124e1734460876a869b147c35686ff055e19940fa803f0cfe2264451889b124e173446087230ffe092c828834b8dea1eda02cc3010a3e036c17d80a9047e0164194ce2120925364274805f061e497c3d191a528c1016635686ff055e092444c88a31136249c2e688c10e461a1402c824b8d920c3c19440598602036c17d80a9047e380482394d909d2017c6e681c924be07fc37a91012349013e18080a910a21bd486340238046013c12585011ffa428c85290a10ed21bfc02c82af1b0e362417d807d80fa0c0212cc0dd1295092e12c8d5105f60c0401180dd0496252a12cc301004603744a582c91b660bec125cdb500fb02a403dc66712a5013e18080230a4a013c2808ffd2146429437f876700b20abc6c38d8900f5016635693bd1319013e011804f00b20c042928d5100fa252a02cc3010a4a016203ecdb500f70bec18080a912a501664a58db505f60c0405482c91b66254a027d325004500d635693b08067094c2448c7280470bec18080a9004600d4027894b1b6a00cc6c3915c80670c040118035009e252c02d878d0ede012c10988ab10c601648789025023600cc03d84c9099a4434875405984260a4c45f88ad11da0c3c364894b05921bfc81187490236202c737834a809f016c3c6830105f60a2c157804f21423ff485190a50ed200cc4c686ff0d5a45a436488991142228c3ff892711fe218c2e690a71a0a4e5c84f910d10aa13247a3807b156e16142b795090e8e1f8c4108cc6809f016c3b7804f21ee43cc813811b0066263445088ff10c6341403d90ed09924432027c213061e229c149889b117e0d2408d9023131a43c201ac30100461e3403882fb006a42847fe8d892146429481c86d100b20abc4258ee9009e164484f40798a06427a02cc033214a42843b480a9131a45a444f88a10ffe237447f8863214e341484f910d10aa13247a380791dd20164088807a80f3214413983a5183e42447378a85071e0fa201ac30100461e3417d807d1296231c42586d1129636d4038830105f6013c1398034809f157405486b7009e44341f580792952138c2da814b16e2094a03ec76f0602008c157807d223a096487b902704e6092a12cc2af0602035413982588617046c0878efe84b31dbc18080230f1a0bec12c880d049644348788f0109c6046ca0042599dba408c08883151485092e3b7830105f600cc40686ad131a443445084c910c609647798eff0922046c1a6407d855e1dbc180802300fa43dc8799027209e1ab408d8033069a09cc887407d8602008c3c682fb055e1dbc2ae823f01aa45dc7f2904d209600cc356916902361ffc1a68a7720a2209c41c85030d6a2a5454887df209249a43768816809743dc164902680771b1c02440238496016c28f82fb0076) (ReplayFast.packedGroup 6 0x972149c25710460b7c94842738fe64a2a12ec081002a428c852876701fd096e85190a50ece208c94882570fe61fd411d928a84af277c124ca29107e286a11ac88d247103fe07f803b198e20fc669415383120f2a075c5090a0e427c53590a081031bd404040c597ee054a040c78d002a428c85286ff0ece000404085950b4603f433386b9214a361c11d827f04da383c81c804900b6202c363947901821c0c40b832720b617bc30085fd23ce3ba438a810103922042040c001002a09f43c690a304fe383c136903900b61bdc35c90a50dfe1d9c11d80492202202c3639479102e53f43e880810b5203041938ee9025a3eb2060c6c904b50206852826d207209fc707870320b61b2402d90910a7a1d1c4a7884f04ba0e9c844841306d90056000827d0029000e0608003018901866268acb18be4bec5db403b908a3f0a00ac015000200ec11a808110461ae433395a304760182040c001002a00ec11a85010ede03fc2488ba321ae03fc2488ea704fe09b40758e1b207e041c040403b849209143c680150b2a03f400086b90cce08ec37a803b009219cca3c881729fa17d48f384f50ca610640e484788493005400082358d72037496c421382fa118a075c0eb01fe0cdc4204015800209fc00a4195958e309a0a9cc3b187a209461a403d807a065412b403d9ece39442848f62802b005437c86f7000209f41368153020e00f43b7823509be084c24880fe802b00f40a98107000209b413e917b0426124435c876f0476005437a86e313be35b44114015807a054c083800104da09f48bd821309221dbc00a80fe8427084c70d40158f1a159c0a9859d1e9e00048bd826d0d7208ec00a815d09220124a3c88170bde1f443da936704921f746278c39188a544c6154249a1f641441879012802b1e342b381530b3a00048bd827d007a0052109cea71746435ca2a903f010300bc109886b0189005608381fb29d608bc1158049102e53f42f794310102106c24880148103213402482730526020462b8249192d0a4e62c82491931020641c8c351896020462042738cf64bbc2d9892f1266219c14a8273092220fca2a8c9e84e72b3461c8c4517c205ec25d8668846702bc42d40159d4e435400a90d082a700f4000826d04fa054c37a86f922f608ca12bcdc71c4a142471042519b8e046401642338ede091c12582330236045429e85ab1d65092e53b8a6304931244a2a42479b8e389470d8e210922142461b4233822a3adc75a82511d01043e0878dc70216375a0a9c001007a1dbc0a982330469091617e8738846b09f407f84911e623a9c86a850721a508ce000803d02a609f43b785b101fe137c0c9c49128aa3cc20a9c27d04da1ae437b86df0dea054a087c10f022a39020a9c153049a252c5d184910325054e11d8152832701044b1901282a71e34ab8815305f905865d98a351e09054e8829101009216a4389829f0e2a1b1c40b8551202617f42b282190c7100f601e827f000100f601e80010d72053e06a92d8826b435c86a903f1de6434c37f8f9481ff2eb462a405998b2318c6288c2d188e143461d403d807a0004026952700b2008c3b7827d006612445ba804d2a4e016401186f5202503ae5498a89106e2a42051c11b1fa101f60518c5e80b309f4052805880c31b8c6b64059809a549c06f82af00b21dbc2488e1b21ae435481f906d0e061bfc18786c9042622dc41382570526173439188bf0e4e1aac1a4856f21a253048694059809a1ae4a93876f047601845318a490f1a1bdc36f86f514ca299c02c87a510421eb482890fb0e0641fa030c04d01be0abca93807d0ede2edc35c804d18be018437c92611852028c0758acb00ee381c7138e1b1c020c0c1ea85ca81d74dfc3dd88230f2a4a42051d44d189a406c3e990ee80c31dbc62f86b918ba01845428c872572205a03ec04d01be1ae4157878d0dee1b7c37a851f009a08ec02c806118c62eec616807d159e0f8c7d8407d985a30ec9bf94f32a3e3142030c76f0f5a20ac0f381ef29162ecc82890fb04260c3c8c84059a9764412027c04b152e2114546404b907236f2020ca6714ca20dc530403fa7d62de201ec26d000100d60e791428067386c77990d5014641b2011cbbf06120c1c781400185f60c040548023000236246c38e0f00660abc03d830100860beca5481311f5900ce00080231c1e0c044a580330f1a428406e90a3214a1d9c37f8ffd060200d47748f9504ea40e201ac767024203ac9c7909e80670c0401180011c1e428c85287670dfe3ff401a80331dd2147c13a909f05f240e201ac6ad0a0214843928fa7213d00ce01180011c1e017c18081350086428c85287671ffa1ab4270909f0492228c2e6824501fe00040118e0f0602010c09a805f05f6138484f84951ffa428c35690a50dfe013c27486b52072497c37a823526fe1e3a000c2fb000200cc01e8d51006900f601982fb00020b246d980359b6a0abc03e403386020964000c02305f60c0400082af00b200fc0988f8105923f4a000c0330f1a1dbc011830105f6252c00090251bfa035402190270dfe408c01a8edd022614fc7ca8a7714fa3f9428184e300c22ad48104035a0460104189901f1b9a3e02000c0330f1a1dbc1808001009600d487b90f31e0600f40988fd4807b044c53b8503029d00d6019800100961dbc13a803521e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10e25990f7008641ec13886f5209a0c6c80944b3808612cc3c5855d06a2252c94d834d0dea1bac37b86df009201041a4881710363dac18241619b6204d61298fd0808752e402184b305b608fc3c5855d0eca2a0ca0989cd0d16073c13882830dea0124339803929fa4db440b8d7f04a616642f78601060a04040df9345026a0f6c0b0436186c2413c81b83211dbd12ce2598351253512ce3c5855d28f22f521b0c4b306c20c6c78144b3a0fa0c9c771434da0f20af48114349a7aa0d342c585751915049e7f282bd206d03ae0ee913b006501e652f86d8809f27f463a81930aea329200ac75725960016a1382568003013c000801500f2049c41187cb21460014075433f9e6230da075c2451d2e428c6c4833f0d961ae48a4814f01d60bee7988c3702cf30ec41d8c34829f199cad1828c800b1f2c12e804d0d7209b40a790390df2416c6c38d89000a0374067894b02ce0c5c5ac909d0772216c30186251bc63eb20b3c16709561c745c94251958e31fa093c6f5009d01e618082fb214601e43a080dd01aa036c002c6f924c216c484f90a10ee200142818f3080f30c0417d874101ba09443888d871b120d2418082fb0e82037406d90a3018a1b9c3bf86f3214212cc03c404f802a000402790a301fe1dc485086cb09921ae413f826d0df6383c26d84e7207244046c3833f1082133482d824516b20c5c026812723da154c052909d228e0be2266c25d20ae452474b8ee90b36042402044c9a14603fc365877121420bec82b8ee906020bec08180ff04a221043a0842b01aa037402080e307022c52231cfdb1d2d0f1e8489039074e4222093c25d024e2d621a4c7550fee00cc7d6434182223ba2027c0150002012488087550e9a428c19f86eb0efe1bdc8f386c721420d041a4827f1c1e0f1c23180d7009e0912231c0410222455c7d643c7a2f6427c28184cd069b31ac637883718e10d2680990a305f60c04128874124ba036c06a80dd020248240208ee9213e038c073850316450d063bf90a10dee1bac3aa90a3067e429cac087ff068209f484887dd195e32142b88ccc86830bec2098250867f08ec11f82fa854f1f84301425185f61c446b742478f62458a036c29d242d00f608a8250802b000400a803d048e035c41182450e220c04036867301ae199c4e682a7055214e42d087f7039e00443628599096901b6036824701ae208c3e58673060208ec122944b049e0a3419ac6cb2291096e1c08b1a848f096c122830100da1d7c388823b0cce568c41182470f96093c043828d8cce13cc3ac92cb23a216e4264425b81ba091e4a5824706820cfca7d42478496258c0b3406d869a035c231403d802a00041a4803d078d01ae06a894a807b01ac01e824501aa252c036833f066a091a036c1670662407483d8303060e0a348268f011802442494c403d80d601b401e87730eea43c4365827d04da415c86a904d1e021244186824789562dca01ec06b00da09fc035806d04fa00f20c9cc83107e31ea01ec06b00da09741238143028e08bc12b825d0e2208ec33986cb0dde4a2c5359149177a47442dc854b062a07ac0c98c37007a2b2a123c25d0ce64f1c88487f7039e2f7ca2e92850d964524a76822f03260182036c2fb29ea0c02035c06b00da091c122824b04ae096a26fd0790606412a12dc23b0df21bbc13f85b1177a020412d80a5043203ec0f392b11bc5091e0359523048d092e54484f114c5091e03686f904fa09fc8bd85b104960454123406b80d601b63b98775260243c2035c30105f602a438887411ade036cae295c722121fdc0e7841317be095c388823f0f961b2c37c86ef251623ac2dc93ad0fc61f84035806d011254a2036c2311aee0182035c67305124b44035806c89930c5440c44a3a2124f1a1e3c001002a0f1c231c4630601125615782a68913211c5d64487a182408c1c18f64878f0f1c231c27d01fe1dcc86a8491175a315c1f4c83518b10f1e17d94f5069b03fc020833b10bd0d2600a8822868f06b4118432998b22f745da92fb189500f601e9454862b106450f4313832a127c60640a381462a6c54740158dea0052185c58125d50bf66d98db10a0636ba17cc6752b9d0b8690b912885bf0e845128a23104e4ffa12ec2e10e81028e5348a66802b000400a804901460c04122877f009f08ec33385350a6e1ae4326864f09ee080c434804e814703744a580d700820ccc809403383de028a00ac001009200cc00a404f8eaa03f43a8874d23ce23ac363403380660b7c122827f0eaa03f43a8874d04761dfc35c9479028e479c363804f015e097447542df8066404c06a874105be09b414f42df81aa1d044a5812320ed013e3aa80fd0ea219cc16f4041809e010216fc8d523a21b1c2dc83c7143d028eaa2825280671d5407e874d0ce608ec3b2877f0d7209fc13e94790dee09b446a91e722f616e4019824500b2020402084910096515453c4059820249749e34033aa4601640408033053e124451f405981722e2c0808253039235dc2cc804100b21edc05187ac853f0a7c77183031dbd0a7e1838ba0822b046c08a8eb2852b16643db425d8cca1eda12dc0a31be1005600a800081030c2c71181131bad005602482fb0e220c043a0944301521d545f591010fee19cc0e785990ea202a4388823f0dd61b1c8f38aa08003020400a800104b6) (ReplayFast.packedGroup 6 0x1d9413f8785007a0c7c03e40df8d7e08ec02682f5014a440406f872b062d0e9e1e483ac861f0e9c27382b5061d12ce0008205009d0f262599012809f136c17b804f0ab61bd429d83c888370bdc06c841a861f40dc187907c8ab7013c26d82f7075a14ee09182f701aa106a28fcc270ad2310220dcbaf12950eb60b39012809f14141d692910fe60004383804f09b60bdc01a8c930a4e157494543ad809e02b218fd05b214a1c0c707404f8dea136c00090130082059c18f8287074e106c3c2811b009d0c5e8f38316863f136c1d3831f05ee0a241d68cd88a0b2f5441144db89b612cc43744e1a78a02b226dc7870001128e2938c92891335446c382b1000d118e80f907505763aba1f4d5ef1cc90f260b3886e875b086447b43a7a072416c18d90a48693080c0e482308683202c411433f94c220ec53342fd8f26524a011c0231b01020604082fd1c1d0c9e2519298851b0a346f84237846e1732149c2bd05250c96393867d0e51043e0878462862f51e440b40c180b60302185c81717b2479a17ec34121410b6e83c93851d650a7e14f83171d12045c83c429fa1c6045c757429391f222644c6428d9cca04247694237846e3acc0848efe846f045c0888e4082cf0a7c5ac41539be2399408b8fd0827718fc29d41038c7e498a07fc641254d01f67408e01022e412a021c899115100d603e832480030004138800104f2040c01a804300020bfc11f88230ce6059c388813b069e252c4e6937b05523b6426d81cf2b8e1fdc20980250b3208dc0a783a7047e010c01a81031046059c07f800105061be40b08b4528aa054a0a7cd0907922f7209dc03505fe08fc02181031046059c38887cb0ce603fc00086cb05061bbc8a49427029e1a8409d815282cf040c07f92910dc61bbc3fa87f3284d04d69af813482a73cc40b341278cce551a081c043015903fe081859100020a0c021803505fe049c00080ff02a6208c1a7894b26f63b6426d95c708262f7c11b83a720c108de8618ea105aa40220a9c0ff008600d417f81271046095c0a981618f961d7c388823f0d961bbc146875c82a70004021803505fe049c07f88230f96095c388833f050604ee01a82ff047e00d4021928b0df2091c2d88b45069104d6a3a8760824f00d417f80ff047e010c14940ff808603fa01ac03501ba035c0218357000100d62c88034824b50cc3dd4035806a040e1388000806b010c00080350276033e2d880bd8df202b607f8489015a366462b40ad90860fa2027d04b20f20c6c8794035800202b437186ef006a04dc06a894b019e3e048629578806b013c01a807d80fa20f44238a2080fb276441d89e6806b02b400080430dc61bbc0678823050a0a0c1ab82af019a036c16d807d0eae013c3e586730df2509c2dc86a10fe62ef401a920323fa1e742f680bd00163f443b883511332514452740bd80de00ac0aa8057114a0d4405e8a4c80fb19cc37c86e30eba2fac5368160809f02b400080430dc61bbc06788230f9619cc1ab82db01b6033437c910d0506095c192833f04962ef48e882fd009e0054123803500fa3cbc1858192806b1f843cb8153006a11e40e4921705f2156c2aa8253043d013e12588230ce62fac0278134819f010c411855d019e0c9a056c043000203fc42080cf218a02b409280d51296049c1a6851f0ee20c6483d40ad808603fc0678001218a040c880828306ae010406680db046e0eb427080ad28a21dc496044e1a9de1b2c37892b90eae4b5c8f387971032054c01a8479242e52843db43ad8082033c365911506a243c486990f50fba1ffc70a8c6286a316341d64237819e1b2c08186730eba08dc5f581618fea0582193cd6d064b289c50b883f13b9033e06790f30ece43c211bc587046d033e3b6877121ed010e000832504ce000406782ff0bca010a192c00104f2000402180cf05fe199c282878306a2252c26d8325007e1494809432594a60c9419384e128b2002c9af450585fe199c28245e58cce1e2c282c53706a22732067c0010f02033a128ce07062e387a0cac2510329106e70385051c4d0ec620d83618762211441c8c7e819f010c06e894b019e199c000827904e21bd480980490ce600e44a9831f06c2002c7ee45cd9c46371c0868dd68b57019c47d4237846e15e46188845191d0c7618e85aa8087010c3c080008b97001c68583191ac50c7618e8edf062e3b8a18ec323063a40da2d5cefb208e0c6483a434d869a43c22d4d075203e0af487244e79d6e3a0418d8e8889670d8418f800b09cd0d2625990f106923ad22d0cbd71819010e021859184f200022c5cb5b18e64a42270d01f21ca133616a8eae864f133427082d521ee0c9c780453f902e301c630453da24e318440d452596b6322226dc4db2099049e093904c8a4325dc57c451f8a3e3c02021c043000109465638251104e320228fcedd057a3b8a01fc03f27da2e4c4198b9e8a0f46ec9a6450586363802274c5b510e5139e8088f92863f139c18f904f062e41f2273d07521ce0c6c823431f864a0c7c81b43138626127c5eb404386aa010a1a4c50521d5010e021834905fd138681383271db9136e74082d51fc9133675b83271c810bfe17f89088693010c3c5855d047e0d444a589cd0dea1bac37b86df009201049b691d1102e0c141a484c9a1e2408c16a8eb28967543428385031d61)) (q (ReplayFast.packedGroup 6 0x118477243538e2223aa176c35305d9129ead184a68a4b19643c845238b7635ea0e0c7fb0381147e29486908a2719e4af844e7a65a2bba270c6e32579137e2c9920e89b71804a968818894705e498644538e6a03642d180fe82cf114c0b344899e9642bc2df90b288d307b434c4467954e312a226d37b0a490f2627983c8884f199c8fb91648837162461643e988ee48ca1f1c6590176319a1ecd37b16be180429f43c98eaa0f1c1828c06878f1d5421384d0869f0fd411b8910867f0fd41ed8910864f373c6e583831ba90b7616e92e2863b1144ae14317a6f614f2189c1c5233d0c3e223894a85d3185c17442f5901225a493342e98cba057c24f8ddb244d06ae0d593ee85c71f3c0c283f107950b768be846c854f12ec30a866f02fa1f04317924c853f05ec8cd428d838a2fca144c3d902f611347c142738e3a1c84593411599e20aec6a2405f830a0fb40dd401d8392007400f924e803b07249278115001e007402f82e084d309ec3724251988a0f8c5d8424b97762b1456742378dd22ae2119cb1d07c62bf20b3c46908ce2bca0a9c8291f820e6c7be414b9bde31b4731412b8b6a3c3a087cbb329c9037e2f991de8147044c08c8dc08047045c71e400588b6448a000c00504e2037c002802300ce0004051810f029604ac17b94d1269a01243aa821110a1052e08780a301be008c0028001025614ec17b412b9d0e1ccc0248327061d048e3eb9568821f02b406fc6f501bd03be07780c481bf001413a80050046019c00080df07e60fbc94c82650d121a4c36b810f1046507c39d929109c219446f19534821f0014011806701be0fbc13286d70d2e1a4c344929904d20004411941f0e760bd49aa40df800a008c03380010d66037c05194df104644248a782f7269a53441088e350fe60a7a06fc0010d66008c05194df0f9e208c884914f05ee048c20d941e814709b4002408180924404363402f8dea208a011c02304ea0012011c00504e200040519311005e008c8098001005e30cc002823d029600040519311005e008c01f402f800200bc06f80ad0ef6020402040df80021de406f40a3805e043c020812b1866001411e80010146052e948870704e5028e017810f014504ae087802f00021de402d40ef8626065206fc02f0002208c02d80810946043a050c4a1151100f629385b0805f00bc1388004805f001413a80a101de00bc01e87d5000a08f4000826d0d661bd43c2814b02a6037c09541538dea1acc3958317009104ae4a58d730002122435980050da208f4024873f23a21c2412941298a3e15f42b58c228143001413a8001014200f2077c00504ea00f4000872d0e6600bc3ea8005047a028417483170dea008c49f40a18f0a051a017c02f007b00f46198823000a08f400080ad0da201f63598d6c807b001400086d50e0a1acc9cf873b01b21d742cb8275028d00563e98c4c800b001400a802f8ef2000200ac001002a00143828b3f01ba103200ac001000a005401793bf10de054c01e805b050a01f201ec001277e1c141a7812b12961cec35f83e8805f00540008005005e00f402d8285046d00f6382834f1c3900be00a80ad079219cc0008005005e324c291851306ae21bc16e831d0b96204c329805b00020a14365828d05de153c01e405b84960cfc2788d68807b1f2c10a82310c4a4a8c6618478805f1c141a780a0802b000400283c900b602b43e580350ce61c1435986cb013e1be43ae83b9002a1a843f98bbd01de00bc17b8233015e0a9c475402f81de0014000840d055e1c1459f8501015a1be44378167006a22bc13f827d007a00bc12540ef8792000435980ad006a0014365870500b61d7400a86a1177a1fcc59f84f3013e10340b387cb0ce603bc12882f7278e0c544758b6f2212198c3f1814f05120f1c04981291aee3f443ba806084a31be413e824d048e4a720b3c05b000200140a9c7050aa6021a02dc001000a1c1470e800110de059c1718153074e0f2405680050e0a016c59f415382a6094214fc0350eb20052128c001079202b464985130a4600d433980050d661b2c04f86f90b5e005443786a10fe6059c18a8bbc82a7000400287050d962cfc2cb875c80fb01f40a9825082c3048492b40bfa74231ec64a85691949028639e873b0b2e541a02dc0dd02c20bda017c3c90f96001400089d5053e091c81c905b1c1e3a5c850887f014200bc02d9003017d0a7e3ba84de844b19cc409831480db08fc1128f8f00da11ea0abc1571161054e005815284a30a7c12844b398d22d421e4c82300021de400243ad8cce53da1d3c4990936157a1a4c01116d500162828001000a0d241d3914f0fee4a4405643a78a0a0d2400080050e1608fc61980ad04e64a421a4c505000a00041a480af061e1ccc0d0434980020014282870b047e30cc18fc6b3062d0c3e17a858b22010bd6385823f23ce301c8a7411580324c0a06fc70b0e7d013e6a88d87058e33e201ec03d009e428408a8e22809f045c08c8e0e807b3a5c08a8dc6800b000402780df0d7e00f441192910e0e208c3f9823b0dc6001494540df8dea00f2060c34903f500f605683c90002013c024803d1e9e12cc40587650d7e08ec13f831701be1bf4396894b061e0bd415a903720fa030470342f59d6e3a0474487031b8d037e18f9038807b0e9c024880b0792000402780df0082) (ReplayFast.packedGroup 6 0x1f3c23d41d3802e37940e9913c833b005c0648071033a220446988df1a92149a16fc03506be0b7c37a89e08867564c4a542df86be0b7c41b89e6874f16fc4a543a1830205bc49a890314250d7e16f883f108a00d437a8a2c85bf27645108839143a1bd401a42658fae08f41208477031a0f3a12bc7f72af509263c482fe83530f7c217831c81fb08fc11d94c506bd006600b82650032019c17040dda2ce318439382a4807b00f45e4407b8d124da201ed5a1176d00969d9894a802f005c880401f8896446448b4017802e1a7435086a50d2e1a3c49280172492092200bc07b007a009400f80170f461f540708aa91fd21a4c4ed898b13a211bc330857d268654fa03dc01f002e2aa44f6403d803e005c55489ed003e276c012801f01fa005c3d18aa91fd2167433884970d2627a4a16938d08fe26dc4e894230afa43f4235898a804b005c55486f3196227d200fc01715521bcc00f89c113e9007e07e80170f462aa47f486f30ce2125c00f8025130e265ca168693045e4e3422d847f28423f62012c01f0f461174419866d01fa005c7a7874315523fa42ce8671092e26044c8942d271a1a4c01289b901ba11fc50589ff02fa203c2d9849f0c1225bc87e88570996024c715401fa892007a012c7ed1445007e00b87a30faa03845548fe9144a265c349845b2a7e280c8a986610afa247200bc0fd002e126400f8025007a06a4379809b04ae0b7c4fa89db00ee0e9c268859500f614c4512855d0f461df41d043a785be06a412b89db007a1bcc4fa861700ee009400b801f013603f433884970d421a9424c868f13fe10cc1d38a250f96541446a87f718664f144e380e11bc637cc24f8a0b136213a41ef821d16a62642219c25714450e9e12b882713b50e8619b845d1bd6378c70842df92ea095e1d082570cb6009400f803d0de606a435086a50d2e1a3c59888d50ace30cc9e280e10b16112c6f18f29247224bc49d915310f254fc41f898b139e567c61f87a304ca23da12bc979007a095c16f81a90c261bcc01286a10d4a1a3c51889eb140a28043a388d5236630cc49d80e110f2552c3d142df81fa12642688a3084af20cc4f541a9804a26140128d7512f900f6924825680531ba483b4025874e03f4338942d004a26e44db883f1375009616f80170052009400f803d1316264441f8992807b00bc24b938d007a25cc4ed89d713d6181c8d389bf136a274461787a2807b00bc24b938d035200f407e84990866288c508884714521bcc268950513f228047029470886700bc34786a1092e4e3401e81a90f7610cca2b8a0a88670f4c9d780fd0d3a1a8435286970d1e1eac7e69427107e069c50d94712a090b7e21982de835306a49ff81a90742177a0d4c68f0d42125c9c687bb03510e9e4d889b3107e26b20d4d3af035247f21abc48f000103ee7fc9005070e3c7a06ec9b90f8a289203dc0fd18f216541d3403d89ae03f433880170d3a16dc24c80250d2e1a3c01e835701f6126c3ad851b01ba01ec486894b230207cc5d3449b89ae03f42ca853101fa135c2ca855d0e6a103207dc4d701f603f42ca855d0efa14c21abc0fd0a8616544f7403d807a135c07e849909a203ee06e8356807b135c21989ef01fa007c01280fb22561264268803d0936159424c80fd09a219c400b85b7004a1a5c34780dd00f6252c8c08ba703ca4f9c21344d7805e10cc26b930113dd1d1e511858514011ce60188fd31f3a3f5c7d6445f8e722bc45b6845f16d11ce639c845b27991ce6588845d16191cce11795d881e308ac078462382ba4ada04ac22f0c460254a444729845e4874adb47278b324c9a392c7f7039e19cc8af94e708511c8e94781fa8e43073c013922a8e3b19944b0916c8e1305ec97c40f1932a03c2254c4a911d2222a1a7cde519550cfe19f834e879316541e445918b222e643aa85208b231c2451d8b3b01ce1642384c0e30e0725dc3aa8a928dff05bca3046fd85ca4bd237dcd7d281d1bc637882d305a239a2378ce5b05ae3e221d4c3a91e291ba641882b316c11b5e1c28f7e8dab1b5416282d31f691b567bd82cd1f111b4672f8e65058a396a0b8c61f02e11b261c790048d632d2457f417182e25492356c15f038a474c1c694628d5718f4aac4693892e472407e435186a226645378b4d15111a46071941a8bbb22ec5254581a3124b8a1a8c5dd06a231ec2c08c948ba3036ca8044bf81ba12962da87d70ce6199c2e884a5229612fc0ed84f71356194c3f9935a8bcb17948d5468781ba1a1c9cc468b82ca2c2a343c73501fd1a1664f8b3d152e30747758b9a8cff2f0c5e58e6d196d19f642c82ac8cd3030c1b580568c730224667462f8b3e3d42196c8e111760cb41ff451f8cba466a127c68b049e147a2f2c16f0952022c89b42138fe21f1410945cd938a271c36342a781ca0a9a2e5d1e724b516fe01392b28a87150c63c459b9efa0de47bf40d981b2164e2d1955a8b231d545974569ab6244cc2ac43a987223c3207ac22d01ea0ea20e8c8f7238d03d60c0867503a2460c10f836d01ea1a543cc85228abf17bc3e893568ab716d445a454f906e2b3a29fc59b197514ee4128be48a3f1ccca2143e38b0a0f8a1ecd23d07b106ae30f81aa89670b3c28f43db874e257211bc3db046d02fe25980be86a3041c1a845298ff61d3a093c0d7024d091e3e482468a4f))) (q (q (ReplayFast.packedGroup 6 0x1fbc50a8a1907be2e3c520844f092623bc47888f311a6237c4658965110a0cb45ef817b06b644441fd83ab07fe176c3e387c305220a3c12a862d038e067c00680750f5221241cf804310110cb61a08ccb18aa1b4cacf4267820e332406f894b18aa00f421e8001088e304c3f780ad234e2f7c1338ae1148206a2133c1c518aa1144083834119961f2c0c283f106d22e3c5208743170a1094447832d1125051662a8455171d04ce21d846c81bf0abc62a8b8f16821124664843f007a213c06f8ca502662cd47379109235e2f7a099c857109d037e01e8c55199210fc2248001108239bc05695c7166a112c06f866503ee07c465a87ab12364a5457040df98aa332421f8001089239bc05695c7080a0abc06f8add0e7a2e3c0a281f303da099c099929515c237dc134c26f1419099e62a84491cde02b41578cc9087e0004ae3840501be1cf45a08830828b315401e84491cde44245ef83d3015a0abc664843f00024f9c94895c7080a1f2c33880df15ba1cf40e78b410b2e330ca2d8145028e09a434c414598aa00f42248e6f22122f7c1e98cc9087e000405695c7080a210415780df15ba1cf45c7814520e23bdc488831904ce410a0a2c28107e605143ec8ae08b2f363c67e80071b520aec13b8d5881bf112426c803d109e3154664843f0892073c1578b41171e2f7c41187f710ae2cd441a8667024e165c8fb930701bd215e411844910a308ac3d7484f9512208c01e8c55199210fc22482af16822e3c8848bdf05ba210459a42dd88aa0b72224cc55182610c415784490001212e2288895234517762ee88929083208cae280ac8fb3073c5c786d317be05ec50b8b350fb232d46648823015a10f46df87f72522187400081e9088e1c745a08759106b46bc65247d99e463322369c6d31826442473746d3942e10bc00081df03e21b4c520822b04b6332441180ad156236fc3eb83ef196a1b8c8b1848b0eb62042369c42f000207c45c7844f07be285c0d48493166a23c433a818d007644c46638cc910461f2c93382111c6a32d438687f309d2122c36985fa89b3442441141718c4a0fc40c281bd231a1f2c33985b50cca51940b884d912da1ecc03186930fb220ae3a4855a90531eb407a46d59cbe0b3473445df875245ac2cd456596ca00c47c4838f216907d62b283790b1507860fa81e089af43c481182c92141134636a8fd31f020b247d644cf8706177c16a84ce81e3135c2684017802e03c204ac01701291ca600b87288e3b005c38e4825802e575a1a7c017069d179600b85e48ba3005c2e844bf802e12fa252c0170949208600b8f8c81f3005c07c45cb802e172a07ac01701e9034600b80d0863f005c18f407d802e01f2036c01700d90c2e00b830a902b005c9b642f9802e0be2170c01705c1204600b8d6c8193005c06442ed802e0bb2407c0171c11203600b95809017005c62d47fb802e31923e6c0170f990d4e00b83528d8f005c36347f1802e2ef23f6c01724dd1f8600b929e8fbb005c5b147d5802e485a063c017018d1f4e00b92008f5b005c90647a5802e3d6a3d1c01725c11b7600b86dc87f3005c1fc46ed802e1bb23d0c017145d1e4e00b921a8c53005c31441cd802e0732047c017011d1e4600b924a8f1f005ca3c4785802e44f20c4c01703111dd600b928a8ee3005c9ca476f802e4c723b6c01725251dae00b92ca8ed3005c9174763802e46923adc01712c11d3e00b918e8e97005c8f34749802e4742353c01722e11a4e00b91368bf7005c353402b802e00aa264c4c90d260b4c16b8e7a8997132c9be41d785a60b5c7394065802e17ec2fb806503ae4544015416782ce55845904747aafa309c620857318a90ea61d48747071e2e523a3cfcd07363dfa2cdc74712fe166a3a3cf131e2a0ddc78643a987523c6a39dc67310451cd652d89fd14c11c9e3938d4d1b560e146ca47278e4e2a646ae472786ee0e446cf46f18de233aa24fcb37093e1a9238fcd8b24263472378c2b51a8d1ba65e28aa5134e0ddc1bc869c893f0e4c1c3849e8d4b2d744c74187830e100c8c146a1802e1a6c16f95a5227a049234fccef1a860b1c6b5469d9e3a0ad47224697802e32f439d869f0e0a35b2349d03105a23af2273c6f11d3509ce13984e68d1f0e1c7e644b38d1e1a4c1bc84b31e691a4e5a18e848d1f1c0415b82c306f23a4a340c6e50d020de433041258d360494a5d465b8cb61a3c85d838721c11a3e32d839306f2433a340d08d1d460ad4834466d8bea1202330c7011e7d196e7ba8f5706f63d7a304d5151cd9177e5e3908d058e3a8a2dfc3512751136630e94332ada136427445b7a67e51b2265c4cb05aa42cc16384ca8b6712045598cea8b17162c78e456f8ade3fda2c5cf2d058639122b7d035058639fa2b2c56507060e3c9d382bd20c9159656d82bd1e720ddc79b455d9aaa355c329454383e607a44a345319a9e352c1bc8d188a4f194c35a8c488a3735143408ce889cf2cec38f8b2889af0b1c16a90b3070a4232268c4cb20520e14267c2c91d25132e75f82c91d391286806903306f6405a24fc8d1210d126e8b380a903ca07e455740a1893e126c050856f0af23252050c0a1093f133c24f85770af629d224fc4cf14e6163c645449b994a12842c28c8c8933144c716449789ce4cdc802446f9e7a0af4795445d802e0b7c945435f8f96) (ReplayFast.packedGroup 6 0xcc416e8133294a012c4778ca722a61d54ab58c0701c23fd201dc4592b92115c1d282df085a3344af38b93039e19cc418833105ba2a3401d80f323f604ac40c86c70b6a19943b8855f0bde55945a781f30d620cfa095c67f0f6e0d5485540f3807611646688831001a210c8fd8ccc807712e422c8b93066210b4ae482dd151a334433995e7039e0f4c202803b01e60c1465c86650c3a1ac40958b651d7222e40188268860b03cc01d845909722e4c198842d2b920b745468cd1106219cc1e98457060a2b9485b91ff02650c165c995e705be576494a83f30bee060c0bf816d03ee1204a70876300ca32a427b80e9028a21f477b40f388b2334401d8b93066210b4ae4883107a65414079403b897211645c98331085a572416e8a8d2bce33441e98457007603cea528ca88077333401d95c905be1d542ce8c07060a17f431e84fb0ac603cc30c8cb92ae62b94a708ba48c330b7c3c2855e897311645c98331085a572416e8a8d19a220c422b866f03d208bc8d781331d062b9465488ef11e618c48a988852a7e42dc0708cb90f8a333401d86190eaa12e449e47c585be18748b687b30f621dac948463782ae250a22ccb930f8a57241e9817d08ae10b419884591d0623bc31b915311a625ac987956a9057446c0dec1e903791d3e3e595630fe61d3a412c7db200d1dbe1fb95e68bff46745e68bb48b4b01ac1f3814c89531694aa144699f3e14e210ec0272315074e3a4956282e711a44d440b782e616d43c282e100d20be200bc4a903e61f2c33285b5039219d416f8de5002e074c3c285ff043a1dbc41280b70c9a205c3659164904b12a416f80171bca1e1423a95e7039219d446d819f0b321fcc22e476f8cca16d433a8a3328de13ec4f1831489531f2c0e482df2ba21dbc23a95e700d612a225ec61d23961ecc3e585b505f212f4260882b2ad912a633281c90c3a19d4a1795d12396096406d80cd24120b843ea94a119aa12a23eec60106be2afa256c17309591a663cf94651609158652a8e4302123a62274c6b904f220d412243db86522b220e0c1c103b1061e58490b305863a72076c7cd09d101b6115806d03e60b7c41281872bce01aa036c2df002e07243328045045637942b0867503fa074c3c285f10c02063410e83db0d3203b416f8017045619940e481fd03a608746f287850ac201144ca85f10c0206341ed8699016e19d42cc878f00d91a6616f87850c9a2dc427e86992bce0f9c0a187dd04fe10ca3eed4d708f51a66332830f0fba1ac41aa869887b70b7c00b822b0cca07240fe81d3043a0d541ed47ddaaca037a076c599016e101c3e34045839208ac6f282df0cea168c33380d7244a01143c280ed09ee02dc2cc84112a5d011611580d70b460d540a69539039208ac91282df0fba168c06b8355029a01149938b0308aa06844d1480990124e0a24dc00d15d22b2a157c2af09350aae15782aa80f30abc03c40dd855e0372446c2af12b51a5e15786968e4b0abc3924499855e12622e8c5d1129512fe25f894a8d630abc35846778cee252a127c24f12951a1e343894a911746844a546af8d5e252a06cc0d912951136157844c88a7114c4a54317855e0c5a1ecc2af07b104ae157812a8a7b0abc29e406d80da252a09ac135129521f61578adc90f30abc53d4877855e4152294c529129511c6238894a90e73e8c4a540c98192252a176c2ed1295203e407894a83430abc0d04871aa6a252a435c2af150d076615781d888470abc2114863855e504a430c2af1339217e43b894a90b30abca064857855e4c1a2e3c2af0b8d1036157840c8a270abc289484f855e2e7214dc2af053521261578906906b0abc96c4831855e4f9a414d2b312952026157923c8fb30abc85f47c7855e31823e1ccad12951ea615794588e830abc4e6473f93e2252a39ec2af26511cde157923e893b12744a5472faa1e252a396d36312951b4e985894a8c2f54ec4a545dbaa36252a2cbd4e91295124e1578dd088ab0abca55444f855e534a224c2af1255111ea40894a878b0abc9bd4363a732252a1a0c2af25fd0cb6157932a85e30abc89f42e5855e48da16cc2af1b910aa61578740854b45344a542a186c6252a14ec2af22890a46397894a849b09344a5426785e2252a12ac2e51295036e06d894a838f0b644a5419f8542252a066c0cd1295067615782a482d71cb44a54145855e1cf206fc2af0e7d035615782a880eb1cdc4a54043855e254a01ec29d129500366648c55007a10f41a08ccb0ce6037c4a58a17000202b42238c130fde0034544804315c20f7c03a91bd166a11440e281a9237e2ac44478cb511c216d4332861d091610045c786d306060c241f786f91f96091c7e28f910ed60f1203acc55007a010c57083df01be252c0068a8901aa332421e8001088e304c50b8bdf02f60514487835b196a469c59a81c91bca08ac00b95d1171e05740e9816b06d608740ce80c90c2e025c63d4043801a2a24056822f00861894a334043815a18940068a891992037c4a58c55007a10f4000844718260d046658a1717be010c23c935907e6250a021c76d1051003606f894b1992315401e843d0002111c6098341199602b40838267166a00345709233030208a4520847717be0f4c1ad83f32692266c1429086801b099c59a81071992037c4a58c55007a10f400084471826)) (q (ReplayFast.packedGroup 6 0x1ac11783f907ce4d0406c867b190a327c4a68a81195e0574a3889568267074c0d4813317aa335a099c83302a100ee0a8803b05e6081c09583f708f2074c0a881c5007606545b38133278a1d545f4894d0de62f9a147cd271a5a0b1c67342698bbe57220e9c83f02a106a64238151825657240a8800d03a606a441e826883a7054400681d31a51054637a815083a70a3c103812b07ee11e401d828f03a6054409583f705be342416e93590fa5074e0e983050019074e0a886b50fbe0a3c09583f7040e0b7c36d81d305b90c16147803b19d90b760ca828f82a20a3c10681850f9e0fc45bb428f82560fdc0a883f10f9e0b7416f828f02560fdc103847d0ce6054410687cf0c4a0a5c5a383c301221a4c0c2809902d20d9c8c681f10ce61bbc36687750e92530c26342dda2d63952147c18502a20fc43e783cd04ea08361f881850c4a20aa0a8c1511f86054441c8b932b9204ac2288151107200ec1828bef085a07141f08b55151a0f9c1fb82df105a334414782dd15ca05e48df8ab1223e223c4498cb900e20ce44708913195203a418384010612083464c831d10e508361068342863b199416f84bf0d5e0d8427684bb0a910c1e3eb867300d60f9c16f86330fd653f492c87430ace15242d281470976077ca2e84bf06c10b76035822f030a0b742ed83ed0b26284ca72428fab9204ac0a8883907c20b7c216831d10962b940bb822f05ba0fe4ac74151825610b40a8833d15c60c74147833117210a3eae4812b067a2b8c5588cb70cca46fc4498913111e23840a8842d063a0cbc14781c508a20fdc16f8ccd009202b43f7840117220c1c1848337008201ac254833918fa329c25d92a10a92325c27686ae867b0b7c01d8bed030a0cf41fc828f02a20b743db951c867b054409581c508a210b45458b5517210a3e0a8812b038a11442168b91051e08bc5aa8a8a851f2e44024867302560c1466687ef03be07c40a881c508a20fdc10395c905be10b45718231237e0c745588107015a20f44478893196e238448985b508020a3c9db83070672329c19e865309da152425d83438dee0d8219ec2df02560fdc0248207046257245718305015a2e4419c8ca7156232dc0f481f1038a19343f986af26ae325c30d820d18f90ce63c78956860b1dbc0954151809200ec5f695c907be2b8c0c283d10256071422883f7085a1f5c5c884912bce0b7466680ad0fde3a3c1828339045e2a2c212888f11c20ffc1ac815115490ce68f9958e860b07a40b7958e85bb1e7ca32867e843b1bd426c419580762bb2099c84517e904ae0958195107e211409582131a3504ae01d8133108a20fc0959109029e1bd45fa4133807604ac8848bef029e1bd41b9412b97aa39ba077d1970d7a037a01dc13301de04ac422803b061e20fc109c6f5183904ce077812b00760c3c68d40ef81de00ec18795c902fa115c1d28207085a0d6c0e291c5111e224447088d707fe44443f587bf2ac504ae09982132b9204ac10e800d05ba469c57242dd842657241e9842d234e0c74134c339172504ce10995c9234e04ca10ec03b01de0c3c1d2820705be1d3a109c03b061e305c41c8c1501de0e9410380f3061e1b9c23c85cc825700ec187812b032b305c41c883d182a1bd4006412bab92469cae4813300760c3cae483d302fa081c216812b0dea2a340068343109504ce46c8ccc82570e94ae4873307e611e431b40ef80760c3cae483d3085a03bc1098833104e305a077c03b061e57240778c19234e3342077c03b061e57241e9817d08ae10b441f8c2106b6212c938888f1122238446b83fb07560c0c5cf403b81de579c099812b007657241e9845705be10b40e78771032a087455d83310dea12aa10ec21d026600ec423883f02560b7437c826885bb20c494885710afa1bd442b89a5024e3272134c03b108e20fc10e8831026657241e9842d03262e04a828f8518ed087607795c907a604cc0958457040e08bc1d2847f07e63f12077c42d2b920f4c01d88332bce04cc0958457074a0b743098269107e211c2de865717e642dc0af86351102220c442915310ce44c4479956b0b8611b4070832f06620c1466b86f3043a03ba182c83125221d0c4d795050de62e242a08b8085bb04cc01d95c907a610b416e8831107e211c948849b0eaa2aac7c28ad885bb00ec4198ae684d3579c099803b2b920f4c16f842d106620fc423819504d2335c41887cb23f64a4420184ab0cca3e1424589a50ed61ec43ce42698dea04ca0cac03b108e20fc09995c907a610b42d0883125222e347c28444826704cc01d8845157904ce216803b108a57241e9883f0266404c19894a5195d04ce0568831025610b422b95c905be1d542ce88170bfa24f492980e12ad6454c477846d065e0c7c3c6412b885a00ec42295c908ae04ac0998e8311de23d43169153126e55ac0ca8269108e0b7449c8305172e03844c18e3916fd0c16103803b2b9204ac22b813311de454cab581951062211c948883f0b2109a61348195807620cc650803b08ae5724095813311ea24dc2168e830c5a24e473786f7032909a6418803b08ae5724095813311de454cab58269107e01043b28703252109a6278803a825700ec41f833c809718743ad916c8077012c01d86f501e720f4006404b807620e49fc803b2bce572441c83d308ae10b441e800d1722) (q (ReplayFast.packedGroup 6 0x3dea2e3c6b30f9913be27782c1057240aa277cff105a642021a4c3490341115e35d852d08ad116e3e891070abd0d760e492c282e305bc0b8420f89de15ac22d80e909f6083c1ae85e32b2912362468000897f1fd425f42af855e09522bac5bd0c11093e747824e8abf1f2c2af42a78aea0a9a2e1c845104917069c88baa8933126400445298c1a1c221a7c22b069d099613287fa8a27144c004410d8f3604320b5c16b0a510aae1558238845b199437f41b98e6e0022046c84f0011020e117808d01061a4c0ff820102d21e4a090c2410f2e17ea07ac7ad0eda46540c0822d157e20841d99129037204840fd840301e9109e3af842681d707bc07540d1845e03422c8c0e91e8254fa2bfcaf714fe28e40748a448a4318fc5e844b385be0724acd932705c1108e003842305660b046c744239b0e0adc6d9411b820e046c2904367887e11045dc411b92ee501208cc06f0055043620f87fc8147028c6a28d59059a3542051c0a3058a0b4c6c740a39b660b246c3402d9cd63f8408c8fb88047008c01680a3021a374a088c11b2161008e0888022865b1ee433483670185046e169900081bf037c36882cb20d5037e3688fad05a23dea007c32d0236108c9ef95ad0d36037c1e8873d002221acae4800f0e6e0354340400f8dea003a211d5eb001d028e0518a5500590d965ef83d50935003e06f8f9f0f6e12cc7cf832d0f6e50c42f58665271a1b0c95c94bb292652bc624811b01be0f4439e80470022003c43595c9047652f421186810afe213caf381cf06ca18a42e195d08237049408d44b3a71a08da08dc71901be21acae4832d0d8612cc19687971f3e046a092c73d00223e7c19686c3024a035208dd5ad2866524a06fc27d10d6037c3728f9f065a1b0c11d85052bce101409285ca81bf3e7c196857f023616447cf873d0022003c36180de823757a42e081f10b8e22343ca86791f3e17348fb86c3065a115c2bf873d008e0044007886b0342579c08d85c28b9b0cb47cf86f50afd170e11881052609028e52a80a28b833e7c39e8011001e1b0c06f85c08aff15fc0a288791456569206fc6670d42037a2e0c86b2bd20cb40fe459190ee0d2a2bfd4bb0e6d15de6018bff02ca2c320c6c1e903c6063410f88db18e612022b1c54b17d5158636d85fa8a8310443ec43258a8217041e8866b03d23df2001c325000625222a0c3d10a8115262a4839106ee36822a4cd5f06f6352a29dc0c30cd607a42a0853b0a82030c33581e91f151506061866b03d20e441bb8fc08a770dec7be45259b5a0e146a744fba2a624bc449891310ca17648d844f199be4c5cadd44ed90762c7a26ecd271a6a0ddc69844bf8ce644ec94844b98ec2307a22fc021003604141158cd487ef1d2c6034313953a0102001c86d000507565f1853b17b9046e0ea8048822757242168312821b044c0868dc4822304442b040239c86046c01143f18ce6012216ec2dd1d8d0c7e3bc831e87cf11e448b83e680130fdc00440fb81f60fc47a183851e990fc61c18bce87cf0fc41f3416782ce117a0a9c153284a3c6a0a1c5a70fc2050a255c57f184d1166ae482310751101e14b872680fb3f3436b8fba8013101c359800905be208c05687cb061e507c14886670dc601f43a485fb0eba16e48fb81e308b112a632b8acf185a16242524407904602b43e582df0d661f8c3f887e7283e0a4425584a9080e100c8c992ad0bf512a60568823095211e2255c67307660ef48e78d41101d12a633982df0392117434a85b90fe6109c40842f5ab9210b43d5865f05e9129691c91d70e1112463718748829319c49fb410b8292042c02d446d9fc23f1c1c88f8688b3072c0ef82688817102c99c44578f2e3312228c675287d10962128f2b20660e4c80b4425884a3dcc1c88f5c884b0e3c1cd90de8803366c1bb8da687f3400484583831e910fde0b5877905be1bd418f804887e30fc4816838720150fc61cd838321910f9e7a98f27070a3dba1e6d1fb10450e061c09033201a0e1c7954381870243341c18f7287873e1c7df83851fc10ee685c9017070a437a085cfb31cce042c76a4345868a31621c0c38507363d521a2d5c917fe2b245ee890f18950d0e1a18a610b0e00321a1c5850b06298a19ec33d188215ec530433d8b1e15dc52e4223801a088c61b431d8d52317a184c747060f00ec1c04305965600ec62042f3964a00ec61a42dd9d820e0c7674273852e349468983831a5d074e51b803b14c106a61ba87b6832b349c68a83831a61054695483f4826737746fd4031850609e4018412b9082579a018c2eb2b9200c42cd84091259036680e82730077054442281330076074c09581c508a20fdcae482df085a579c06c8195173602b457583df15622d54660804100d60ce4657894d0a4a321464f84a50c2d065637a80d902a2211c09981d30256071422895c905be126c25583df1562474c65f815d0cca18748b686f90dc6122c3d88c8310221dac4a689a481b30544423803b02661f5c33981d3040e0b7c06c86f5041a189413183690d6a1b2c62480930e924a8c4b68a470b22137414283b9098e3b342aa922881b300ec0c2812b07ee579c0a888450266074c0e28451040e0b7c5cd80ad01b2010419b80e31d1e0654657810112f6257c2928ecd190a330464f81ed094906563e186f7068a1a1206cc84505be) (ReplayFast.packedGroup 6 0x1e8c40b83b9143e01fc0f2849f84b254aa243c22f02da27ca236d5c904ce07cc0f6859a82a757240a981f30a750c96236866a853757240b1939d05360d441928377094111beae4846d83d201f214dd39d05350aee0f68152832315bc38482bb05aa42120c3cb09030e064458043f987220fe2234c69900762eca22acacd0a9e2b22203c42d18b22c643f78c1116e50a6637b86df0c4e0a6430141bb959200ec54f4185837606140ab43f98726162a1f2c03b07c90f6e2fa81c0826704cc6ee8e190736377a1e0cffb12423d121dcc0a71bb201fa1c0c35108d9086e10d829980d20a6215bc4072b910ad61e0815681b3196c06c82cf056a2fea06cc0d9131d0ac62a482b085330a6426342b18a4a365a14dd5c90b620d441dc41cd8cce18b2046c557108a3fb203cc665143d012e025808d039a01e2046d3a90fc60e02025c3810096121c0468b5b2b8e0a6c2029379017611bc1c1862920610236025848707020b7c03c82b1011a0a6c395873107ed0ac61588383028a11ba158d031028a18a405d41cda75244241c0804b090e0fd41fc81cd028a295c1c19031056e3fca0e6c2df011a1edc80981cd066601020a2c2df080a496c36385ef0cbe1eda03cd00d0096121c1c093a905be0a0c35a83f90d8e0ac420290668097012c7aa83952019012e1bf837d1e55001e025800700f2579c0a281728587579c2048172856b0ad41c98379211d0ad67a6837b1e85036606c8ea506f23ab206cc393070e3a7a03cc04b001e001cae495e7039e07b40f481f1056a102420880790bee208c339849280f3579c025800703da07a40f882b50822073c16182cf001e3e7c2eb846901b201e433a871f09250b0eaf3804b000e07b40f4800f056a1024ae4827d0cb50ad600795c907b6061c22a82b50cc20e4c13e9096856b003c1ed81872b920b0c15a8f3488ab003c1ed81872b920ad472543db801e57240c883db0e020adc15a8ebe87b7003c0c895c91612392415ac39304fa1b920c8d5c9056a0b3c39140078096572400381ed03d222bc22a800f00260644179c27d093d0646af3887909b20dba003c04b2bce073c0f681f10e7606440038858857b0e6c4e94277858e0ac41cd8e488323579c0a2c823080a571c056412b8a2606e2025c04b104620c4056929110ae2682025c12b04f2012c0f881ed2bce208c41891092bba050411795470a6e13d43a08191067d02ee42985b305aa19ba025c2fb015a5774083804b04ee02ea025c14501b207c40f695e7039e07a416f8141045e0c1c26c8823029e3694418929123f60184202804b0c3a1ac43ac88530df204a213bc583028a03640f695e7028208bc41d830709b2208c125883123f64374202827710a502ee0e9822f104600340f895e703d220c488491fb080a02ec7cf942f060e0f6a05dc14505e603640f881ed03d257242b6823103a602ec73e8e57057a0e0c1c78feb12220fcc0d4456d828a07b437d82f301b207c4af381cf03d20b7c0a0822f10a615b4182830709b202b438183db10624a443ac804a8e4742143918f3f03d22d82391c39304fa41c215ec7090736395c15e8e488e133a4415e8ebe8b6739ec75e82bd1d1904b60968de2822b0fcc08a451b83e6146c2d941158f6e21a49c64007800e045415882b519d11c160f8815283831014204840f038118a60f986288e071d9441146ff82f64772262c2df0f621ecc07684c50bf5135e3bf878f29f9118e2258c25122d0ae615c8462821b0434329411189ae0444162c2cd058a40c2378c4fb1bd11796a32816f271a179439146d783f607fc91186928da3572421683df02be0e72357c165163d120e24180008d5315dc21c86a1963e318c0b28c588d171a2c5fa463d8c7a18fc35046a58e921a86770874b102d10fe218843f13911a7eae4843b0869138e4198c20899b138c26682d705a639da266c4cd203d1a463fb8048837b18040de927e8d0b1024af3468183da3e240f980308ce320c440d466f9fe60b0c73d465f8d1a527a146cc51180a0a3458f46579a421eea21ac441086918de40e8c0708f10b4621e82d08be317c4616843717f117c621e842f18110b462178ac2809f17c402782cb05a23512319c5c10c631c443828baa8c5b096429c40b78c3a1f7405b462983da00c230dca4714ce566462f43dd97c60f745674609819a00aa2fbcce31a020e1c67a40bd8dee02f215cc6091fe20b4415c45f18be2013a24fc49f166e1a942fb82b5211e0de484d45f7893e17dc756461983d2268a30bc69f0de20aec1588cf28c13118c15f82b88bef127c4c783791d490ae62318e8b057239da2f8ccf1058a33a2061c0c32b9114ee7358e5b070a398203ec53b00f914be79095c8876f1f9c30183b702ad105e02b95c8882b105c20a852e8b9b173439c45eb9a7a34941698d368b771a4457a80e7165516a63b186250c71138e8158ebb05a2439208dc11b12ee28ea234c741069211a2050c5670142138c1a841198bee17cc2dd811880df17b42f8806e89df13bc2d4434d869a17ac16082d31fe517ae84182b9206111be2378f7086833af415f908283af075c83043178a7a0c5c40c83410bea27da2f1c741083217622efc4412b91092612482f683af075c75582d1203117663a087c71c2e06722e6c0290b9a0b2c16282b31ef2081472e45cd9f320afc15c8e5f040a))))) (q (q (q (ReplayFast.packedGroup 6 0x55dc06c415188120544ae481b7041a0aaa0dbc1f7036e08e4208840504e505460db8239082210140a881f704e7012433983db24b505460db827b041a1014024910902a2496a106c1b70472104420280490ce6496c2fa81f1038106de7d281b700fa0c3a0eac7110b95020616f8081015906de20281b7000e571c5e98822836f101416f80ad00921bac363401788f208ac00b41ab95da07520cfc44905710616220843b18bd050e35c827d0f9a1fa205ac2db06820b5c1608e8c813309ccae440918a4a2b3a02fc3850785001e31283f3000e480c0174007816a1b8c1f982df00be4a1c0db84b10dea001c187802f0e92136a02fc285012209fc04980b507e61894ae486f5000e017c2788aa510de0ccc02d409184fe0a1404c8091021719cc0174099850a0c3c00483f30c4a02d48ca95c90f2e1bd455294b504ea0c1c3b982e318020c7458d4091801202d495882df01221a4c04c94730056033403f819f0ee902661878009016a4ac416f80910d26026437183f30c4a06141b6837103da07c43e78afb00fe06ac29187750e26156a05ac3f30c4a0b7c0f481f303ee05a40b6816f0b52083405a9349096247f437a86f9096a0b7c4cf87bb03721e5495d87a5028616c41a880b1021502d610682df07e607a42d4816f02d2078c0fb81f30c4a5724049809905361bd43f484e504fe1bbc6248b87133e1eec0dc87951af24aec0b180b506a2194c200855c85371f243e7836f0f9217e42fa809901260fcc16f83090536194c05a84fd0b8e35e2184d5ad0a8d0a6e3e482df0dea13943ef87750e0e0a6a106c28505be0fcc0f485a902d218941069349096247f437a86f904f2337c0b6816f096a07a493d863903ee07cc16f95c9133e1eec0dc879525761e94a7083090b4e281a2a3c3f30c4a395413f81bc8a77141c4114525807635c40dd4507a3f61fcc9e2870d08b90c1636087ba844f0c1c1828bff1632089c61342f5860e06ec62c8c4b0d060bd226ec42f096d131e25b842f2b9112de68d8d60895710dc25b44a19802127e62f8499886e5722237c7310d8d115e21a8ba908722eea1d4c9bd0872279a166c6b30d2d0b2e82f82c121410ace1599373059642ca159d373059a0acc84242cb8582418a15fc3a908ae0b2c15f8f9888af57847d643a9abbe397a152c2a51fa63ed41658e68854b0a9416b86d4854b3eb41678e6480cf019ca684187801e572406c82a5001e5724372818716250e461d4839307223c7a1d4c6c91e990e3e3d892b685871abc62c414385be050c0a642ab85560b0c78d83791f810b0e1bd83931e250af61818ec88563579cae482b10b360ea40fc82bc82b357242cd83a902b25742158d5c90b3610244d1410d852e043203ed5c908120ac403e42bd88120b0c6958457093109de13b82bc8143159c29a80a080fb572420884090e8219ac393848080630d5411895e7039e5724018846f082210243a0859b00fa13742cc899f264e0352018d5c903e600c43408fc9071e3c62238d5c904962b1401d8aa288df08c445c421fab9207cc0f68031043d0e1629d81171bda379c1c28df888d3188490c850681df145c0774321866e416484c83211dcd11962f495c8867b310419e8546819711c4439866301964f5a205c79f28ca11a2099c133022e3a9472c83831cfd0ffe1f691f287f32c7441b8b1885e305bc30f877105e10e8611481c9074216621f8ce330559061e1c981868783160c255439b87f20642155cfbb0d1e3c52152c4090555087e10f82a5219e0e0c7ba42a587360e147ab421fa06a3cb41c3900e83eb1554a42415583ea3faa009c01300120c3c0f981e303ee0124339821f00fe055435a92b911b6149a0aac15508de004a10fc04902aa004c0f495c9094201f20aac01303ee078c0f9830f06d6533414b879b00120124056867329fa194c46d878100fd01e60aa840326322062009c0132b920fc405680490ce619ac004830f00360adc10f82a529fa1e043aa815700fe01e433d867e854b012426c80ac843f57241f88049015a19ac00d830f056e0b7c10f4013ab920fc405680490cd60b7c00987a7061e0adc00d821f8f1e02b41878673001253f43c0877f0e9a1d540ab807f143e49ac0f882a5005b00b4020415783ca07e4066849e80370c3c00482df06da22c40ab840b0d1a1a5434d879b0f32006c01087a30a4a205c156878100fe10cc0f6934d043d004e2de95c907e202b4024866b06b2002416f842d061e0f046318bb318061fbc2638b1d038a152431f864d0fe61fd489286dd002630ac9c390130c5a119401b83ff11ce15622a4cc03163a071463187ef2b9202b43358359085a1494a7e9013003e1d541ff8c4511ca03a48c492de8a4b0db43cc9562898f0c3c1e08c0318c657241f880ad009219ac00482df09b2464c71a836d11622f84346869b0f32008448787a3055a205c56687810452248c03f816182c206da1e0c30f2b920fc405680490cd600ec04684d91c6a131c809836d1162283c3d5883f0d361e640108bed055a205c1e990730f02411418183c089b30b7c3c744c7ab920fc401d808d061e02b4024866b001238d4809836d11622fd434d879900420f4c15688170f020f04219833700810fc602483f109431ad495c8c87105e02b21f8c6b500120b7c18780ad18924ae43db92bd2976321c1f880490cca) (ReplayFast.packedGroup 6 0x86c1db412b8036002403e807f03e607b40f280cd01b610cc18780b90a0e0264095847882a312fc33982df09fe194c0a2c7f30ee904ae00985070f9619cc16f95c9077a0ecc0ad815300561f94301806909860b7406cca35023620fc2dd81d2814316d400d82df0b6216bc256912f09820be203ec283002500c633982df06da22c434686950d361e6c3d180d2802701f4018800900360b7cae480130dde1bd437c86e3061e0adc41192030e922044050812b084e4a0c1a880d903d21092095c01b006200240508013000e01f40e481e308b1036600d80310012004c37a80a100fa208c90186f92b924a0c1c040a19ec210ca03ec031002600c403e8e8f006201f47b080310a7601f4095800b03e20364411830f05d6001c00482df2b9208c427084772442051437688130e921b04050816327510516018830f0a76208c003812b046211dc910821701b213840f881df0f9619ccae492910a4e191c21391650a9648642df412b806201f406c82eb2b92166c0ac8ac081b300c4187848503d2078c0fb88230ce601f416f95c901b21a3434a85b90f2a091c40886570a4e109c7b0854b05f6016c503810b8b0e161400640d98256078c0fb882305be16d425f877480fb042c00d8031001201fc0f281f900fa191c324852680fb006c018800900fe036403e412b8d6a1eea06cc1e503e607e412c82df2866091c3d9928f0dc217ec25f86f3104501f6018801b001201fc560846c806301f401881f303da0ac203ec031003657246bc89a70c2e04ac374807d01b104ae00d80310c31036624b839104ee0e4c34e4031825600c40f681f3028900c6af3812b0036572448880d902a21f6c0aa818d2b8a00c4238814f06ca0c1c41d83d502190636ae482ab07aa06aa0aac12b01b2054410e95e682a3579c00d804922120cfa06cc01b02562444ae4815103d207c41cd80d902a9054600d88b8828b006c2b295c882571e1c05682cd1045043662b8007159101f628986bb00fa04aa06cc007035101f69ae80d9170d006e03e830f00360434091c53b015904360868123000e0544225801b051657240a78145001a126c553815f031a317c4878c00831b184cae4842d096e0d6c6e1955307f5051600d844b02a2048c003810d029e0a2cae4842d031a3cbc25b883d108e0d6c0a28ae4831b006c22581510246001c086814f051657242168345154e20ec5678c0506b605161fd88e3110a14a2048c14f2b920c1c1a2814510760244125828c828b0c1c030410d8246001c0a8801b1046043499384b8821b048c1f7807d0036208c23b83070246001c0a8844b047200240e395c9021a19aca5a8aa50f3e1dcc006825b09363134ac68c00821b01f400d88230ce6048c11c8297028a043431f81f125221d840108268816f0b7c0f480b682a3236c33285b505be048c1af848b02a20894248881682a3054446d85b508f611f40e4818d0b320e3c3fe41518cea19cc23e4123815a006e5ea807d0012006c2da81c70ce6199411c86f502a2065426c83b880371bd403e82392b921edc00d832502461bd40dbc4d90091048e37a807d00920654057801b20261edc46d81c7036e047c09180d50372364c688830d1acd06e63db807d009219cc11c8009038e57242408705077106de0ca80af0ce6236c03e82392b920fd449195630cda0f9a0cac67311b601f411c8255038e0b7c3b08597055a307c40a80390e260fd423c8481102e0a1c11492a880371bd403e80490ce608e414b8145021a18fc0a8819500421d8460f801a832b4c6497e881882a301f437a82390025051605983f0821b236c086867d0ca61fcc15041259c7638dc1c18e3e81ab2ecc01d8b0480fb051406a870b2bce01f43c381b881ab579c03e81250e82579c208840f080a05440db8007032a16644cf82d90dfa035499395e708221d042078599080a10240a295c9007e0abc0e08f6d296a3b14191826f1e65070601f8411080a10240a2820d1a2e07040f88f0c841b572416a8e531c6e393419183771c8e09bc7274195836e579c202840f08221d04204814502a2572410681f303da0652106d5c9041a356c6ce83831a4607a469f420d904619d4003820d1a4e0d54118420d904619d416a83550462339a0dbd5e7080a103c20887410092054633991fb05290516af381b7041a19e40a281e903ee003c0a8828f169d08360db800f0a860516af381b7041a1014ae38145015908360db820d0e16012437a81b8841b083434281b7001e0544ae4827310c2579c13d87b7055f572400385a102be0aae568829b97e22b9a13dc411081e1d042cc4273899e16da106c1b7001e0544ae4820d19ca33ac6798383059233dc67f840905cd0836ae4820d05aa0b1c6c88d1f05ce0e0c2048d82841b06dc00795c91a8e0b3c6ad82e7009210243f1853082a305440dbc07d2bcd05460f9815103da38bc007941102a207b40078099055d05460db8151080a02a42a083cd0f6d06de1a5815183e616d400780a92b92579c0fc81ed0812065402140f18a2a158a06cc2df048e158203ec151061e102420892ad05be01f4078870b0d661584718407d81b20c3c141807c81e3036420495c901e207cc15d40f181b210140a8830f0812104495695c705be57240788bc70996208c1c386e70db621842fd87150a35036618784092b920d2413c827d2b52)) (q (ReplayFast.packedGroup 6 0xee0078208805f003cace402b911224dc007805b0cca122c30e81c9000e004c13382df2b92184c98a8dc3248a0bec0ae807103fa0e3c8a5807d014217ea00dc019001e0074283886f08ee053c0e4830f0896001c3ed801304ce006c16f95c9085a0034015861d0cca005c9b5805b067600bc0868bff08ca0f5401888c911a6237c43391b507560fec2f0831b06320cf489780b7097900c600982432b9210b41cf839d0f3e188a017c00f001a001c21684b7107a2b94144802d8df231fa015c00f001a053c00982432b920d1425b8f2f107a0d6c57286d10047057c30688cf1112370a00ec00f015900660188009801e004c00486bf005d003e5ea801300320024015800f0d7e113c102801b05be572436395e708060bca00cc0130062099c015801b05be012c37a804900460724acf9013003a00ec022802d0f1a1ae426c91930ace29ac040863d00f2205c22581fd07ea08dc2f7874b00a24d9c02f80190dee01b4045402d8062012c01d801304ce00ac016877f029901b6216867f176619ec1b0883f108a32bc64f819b25dd00b601886f500921d540258023003a00ec022959f061e004c133802b05be010454e8cd5116200b2022c1c9009219cc009826700561b0c95c82fd0f6e166440b806d17160c4a01dc27f00250076009827f00621bd40248013061e012c011959f236e0dac00e87b7012a014402287c3096633540ba818104ce44d401d887f0205025613e80128077004c16f927f102e00b67f7880c803b00c437a8023008a0104025830f236e199c024959f0026099c015862f02de0fd411b801d0295008e01886f50096004c133802b003600b4332802325e602540209013020200ea04ac02d0cca004c018826700464bcc02580ca8077036454e826b0111008e01886f50092012c009826704fe136401d85ef102e1dfc2d28023008100ee01680130dee45ec01886f50092099c02584d923261ae401d803705be4d9c17e94bb102e1e8c3bf812910b900b601880131fde00c437a803b19c203543db80490096004c133824300360b7cae4842d04fe00b43bf863d09b20c2c03c919329fa00dc42686a5046e193c91683a2805b004c133802b0b4a00b2025c6f5002600c41338049009608bc1148041004606dc03cc01304fe205c13e80788047004c13f802b0efe1d54080802280f317bc0de404ba02600c4024867300261ae4040827f03e2077c0f4830f04ce00ac16f80790abe012c95c94af257a52ec2cc88170f461dfc03e80410456051c23c80b104da50740c4827d0795012e018804903e207a403c855f0ce6004c35c808104fe077c18782670eca00ac16f94a722de45b413e850125e618143c7826d0b32205c025880d06b201f4020822b260a0ec407080950116026401d809d08a900ee01d808c813b15dc2038571162e059462240999d5243743ff8002812b01241f2857708aa101c119854504a1022e015801b00ff411484d830320e501f600982670056041c6f1802280f300c400986b90102012413f81e904ce00ac00d95c90f6e01e408382311bc6047c0118bd3046e1dfc1908ce11766510422a407980621edc024867300261ae404081f103be0c3c01582df008208ac23c8a5100f204b45be878d0e92235440685b9056a0a6203cc01304fe00c4133802b05be135c0a3404b8bae1444a534031802609f40158013006255dc0c34031ab52004a017c697015900ae13c8013802600bc024801380fa012c0098e8f0159004e0258009003635e40f9801b009600246bc807d002601e418781f903da079406d8259019a02b403f80310fae567c809802b07660ed440c881d224a1d5404e8a3501133b3415e8eca8057012c03e801300120c3c00d8d7903f207b40f280db04b20334018901305be17443eb80ad0ce6056c015825f01320f3c0e888130eaa055a018c0ad05be0fd401894730056060c044808b2552284c3db878f0dd6203440b407f809601e403e8041015a006c0048d79019a096406d81e503da07e4187801305be572401d808d04421f541fa80311206404c9bf83370f6e03ea03cc01b00960024219405f8eae336a025c83100be01f4339801300360b7cae495e7015a073c88483f500964af43db94bb0b6a199430f83a106ea157ca18865f05e21dc44ac881701de21243d181b31816010406c8d79024a0c9c3c181170175012e03e95e7015a404c009910907ea20c402f801b05be572403f840308ea473c2058079102e1d543a880d3092e4c8407d880b0ef60ccc198804b008200dc04a812881a7006c3be821f032101e6009807d2bce44241fa807f08ea102c20180ad00be57242f7860100f2034c14095af06aa1e240f680410266012a069c01300fa579c88483f500fe11d420584032026017c00d95c9092e03ec0f68333174a010203fc01300fa579c88483f5015a073c418805f0ce6006c16f8671010220644ac92330eaa1d443a6868d0bde18041b7840b00f211bc17780d303f2125a03cc01b264206440f695ae80bf07a40f9807d0026006cae488312bce02b488487af00f20fd420581150362125c0c883550f12017c020407d803601f4095817300fd04ae03f8831081a4a4203fc0130a0e006c004807d00fe07940f6812b0442036c06682df0faa0b840f981f904b210cc18787cb0ce60264234815101f2460c1b686950f36) (ReplayFast.packedGroup 6 0x2b401a910917be1d6462f880310021f2c33981cf045e01842da86651986324c3ad910283e3310c111930883db15a41cc8a8083d302b43f1800083cf184c58f81792b1507962de81230896006c14f814f08e6567c26e84a109560a320e9c49b107602ce5748ace813f0fcc0564001815a0fcc0568123006a57240008c93016609f414186ef0dc6074c4084001ab92079409183d1013e00040f380b384fa0a0c05984130131079e091844b03ce006a04fd5c903ca048c22580ad003600d41e886b30d2e0a4404f81e789ba012c12c8c59159e301458f95bf0101027e3e586730fee301c04f845d050609f49568413082a02da0f2c0ad003620044018fe30d661a5c64995c904fa0fbc7c580b3072a3c6c414836a836312ac25040b188ce02c441d92fb159102c62548c5880f302c403c87f70361001e00383ac83c7001c124419f800e067a0efc0070595075e003848283a7001c319404f800e013a051c007014502d600380b4838f001c29741c1800e18c20dec0070bc906ee00386d68373001c24641b7800e17aa0d9c00703ad06c600383168357001c19641a9800e0d320cec00706b9020e00380828337001c2904195800e13ba0c8c00706c5063e00384e88223001c088418d800e217a0c4c0070e7d061e00383568307001c12b4173800e13220b3c0070e49030600380c082c7001c3944159800e1c8207ec00701f9055e003834e82ab001c3554153800e08b20a8c0070cd1052e003824e8273001c3434135800e222a099c007026904c60038a088257001c1224129800e23f2092c00725ed046e0039382822f001cada4115800e3c5a02bc00700ad044e0038300821b001ca7540fb800e1b4a077c007299d037e003940a81bb001c91540d9800e518206ac0071a71034e0038d848197001c6da40c3800e4e2205dc0070b8102de00382f68167001c7de40b1800e47c2054c00722a9028600386a6813b001c17f4099800e2eaa04ac0070401024600382028117001c0ff4081800e07ea03ec007085101e6003842080e7163c738407189ee384a036c0070b99017e2bd8f9680a70a4c77a404b800e07244384043800e07ec9a5836280771fcc59640398d6a0482018c0070062577415f4031800e00c445795dd01bd00c600395dd054900be3be88168053001c4044017800e120c0b34001800e000441180170fee00ba00bc0ad002e048c41187cb0052205a017c02f08ad005e0038017048a55dc5d54017815a208c3e58817002e5772017c007000210c425b40298e22113420992ad015a00d43ba4017800e005c122827905fd005e0038017026e09e47ee4017800e035c17d8823024602b4409867300022eac21182b31002005c09c813103ce094c07594a70aaa4a1427580291e5e123c24482c10596140c82e4029800e407462f83c128a5005e0038028801f001c007802f175602a40518db5002d00be003800f005e431437a80391b76012400380a9053a1d0401888628073001c017800f01520a743a08863218a1bd402493db006300e429e81e1082614ba017c00f000e3f740f3802e804702a4021400f800e0bfc37a8023099a003c1e2819d0f521f1c0598049103e118a007c007004600c417f874119f61bd401d841f083a012440c85f5001e194a022ca35023620e42bf403b800e457c0244023800e00c417f86f500760674209804b004500ee003803119f60bfc01d804500a60b94011405381660fb406e404580761bd47d2403b800e008417f803b008a001c17f8495004600c437a804b809223f41a3800709cd011600382ff00621c4c38882a308f611e400382ff016633ec01c83d903d6124a01dc413160e1252018c007060200be14184168057326c63f4023800e030a00ec6410c96073c2ec400f800e003a00dc007000100660038fdc802f010c0f784d0801f07ac273400980a64e1a003c00f1046003c00c801d000e141c225830f002e0c1c00d8b1918b22ffc3f7802b001202440a784650226233401840138d9a1d22004c019001e0074283886f002e0c1c187801b17fe31643f78b19038a001c0dd8179001a112c004801305be3fbc1f786f90dc6309c113881100e6008a015c00f0032005c183830f00362ffc62c87ef1632071400e8007037605e400685070896002400982df07a23fbc37c86e3184e20444378073044e008e02d81270ed6091c17a401b801e006400b8307061e0074283844b0f96001c339801305be10b4017803b0036008ca04814f111e454c898892f10de00ac7f7824d0df21b8c4088045182218ac3f792390836317a022c3d10dc6003c16f95c906b20dec1bc818f240e1a4c55386650eb6458a015c01d0a0e112c00c801700360c3c00783070076001c0179409111e232c011814f038a1f2c00982df2b922fcc8e98aa702ba16d430e866500620e3c9b5835907de063c3ba8693097d008e003800f060e00bc00d803b2b920e941ea835b012200c497488c88037003c18384ed04b5005e00c830f003a141c0038013001e090cae4842d08ee053c00d8017154e00ac017803b02be0f541ad8023073900ae303800f0026090cae484b715d20d6c0af85d30da1005e00d800f003200742838477029e072418787cb000e57242da8665002e12fc02284b715d20f4c1ad802b119e00c2022c30f000e5724017802b119e00ec1ea835b0061))) (q (q (ReplayFast.packedGroup 6 0x244ca3e8ca9014a3cbc85b95c8805b208c884814f10de0bec04980ad0072017c006883d167202c46f48ca92b92029479782e90059029641180ad0f9616d43328cc3002101860a0811280bf208c05687cb0ce6048c22580350cb220fc42381d304b648e40bc892f22a6082ca0481c3096e44244378c07029e083c05289a48073048c22582fb0072017c62c8acf0cb2029c6028061046a2c7a030d5c900be0bec62c865900722b3c41180ad012619cc091803508ee07240a780af0d960182057d5c900be029c6028823024611dc0a7835b0072092c00a80ad19264a4432687f306da02bc0f48011025a08ac64840afa1761d9c85e40a9959e316458f81c50945029e17d805f18b2196401c8acf002a024c41180ad0f9619cc091844b006a442423a886f180e073c0a781e7188e02963ac95c900c348e449988850c2612946e18aa702ba1c7202fc039002a208c0568c930f9619cc091801b100620ec56480610fee442423a886f180e073c58c95c900be11040088f6100d604ac01e85630b320ca2030c01500c2006a029c4c7003501360e784c68023208c056803500224a443fa814480230044136801104e2029c0e080ba802302b43778823015a324c00d801120a6032481d82791fce0a0c82083892b9100464118123102602b40498c930f9619cc01a804d002206a404e80991ec20a1402980a9015e029442d8d3b08d22ab2057cfdf1f0e37d47d082931da902a6118800b01b603340f781dd042e046417c81f50ca5014e056882319260264142812300720fcc0dc901721ba02a47e3906f0016014a008c0a71046048c056809319260bec01a871101760a1486281731ec2016c008803907e61b8c37c81b9240643740548ea90bf63f1c3d885090212002c2578f068023208c0538711017602b464990c502e60bec008808102661994991885c8023208c0918813014e1c4405d80ad192643140b98f610ce6006c1188475042a1d8446d80110b320fac37c84c7104602b464982fb002a119c0578ad3018e43fa05dc823015a324c0918113022203e405d847500d608c47d940a7904602b4649801b065e061c1628113002a21bc035833b00b501364118123102602b40498c930f9619cc01a827901f203d4095804d025e029c0b4886e814f04ac0f790b11b1a077c12980eb014e01ac2aa82f9046104be41180ad192604ba0b4c823015a324c18180c9210504be7ef80c91f6503e6056803907e6061c0dc909481eb208c056825d006a0cd43b580f504fa091a07ac823015a324c13c82fb250a03d487f90b1030e005437c80ae81eb0bec06490ad0a123a62064c1870ee60052063c12308961c6c62c8c05159e30b4977892f1266454c482940909aa2c7c03b822b00b502be651883b035d024e41182fb015e44240a795c9015a187431086250c0a006c0498f2f087a02c40af8dc3110644c40c58c7f108e064a058cae915c902beae480ad0c3a188400d84dd094212ac2f8846703da3162049c0ad0c3a1884312860501620052045c63f0ca2025202fc05b0462038c19d8fdf1f6a04bc76b4039802a006c01c805f00c312ac2ff405f8072208c091805f00c2119c0568625002a0bec01a8c59180a160c0458b1f08ee03d48ce8229124606040a7861b013e0d6c99e81bf240613c4142908a811730140e28c590e861974056862510461f2c091844b25de4c349cd892f02ee05f4433814f24e6098c623879f0d6a15a46298c2c80bf02b441192910ca218fc03084670072324c00a812308960bec04980af01b2022c086822f0172016c2d68f59018e20ec5ff8b191882071402f40c78246112c62c89a512be2c7a057c0ad104600d400d815d2b9212ac62c89a513f61bb46164093815a208c1b48039024600d4049816902da11e407c892281274a4431f836901b211e2030c039002a048c0568823006a006cae484ab02a6058c62c8b1f00b605c423c4039815a189441187cb1b4a00d43fb8c07039e00e42da85990cca05bc38780910e3a1d64a99403985f601841a1805b104644240a7886f024611d4233803918b2478c58f403990de005417d806100b60cec1a181cf104602b43e58c070e8644240a7812308ea1fdc649844b00362004401883b1632038c36580930eae02bc063832b051600e403e40c78b0222f2057d1030aa63c2a049cd2100f616b43dd910280c3208c05687cb180e44243fb862519260bec01a801b045e06f40e786cb2b92027c90180c7090e39d4278899f0d6a024c1f5876900fa1d74a76853f007a09e422081b3203a06bc1c4902e802b208c05687cb05f6048c00a8061102602bc600910908ea21bc5ef8b1b02fa07c2057c49f0035018600d8823015a1f2c0304015904602b43e5801b002a018660384a0802b208c0918813001a0bec0568061002a15f40f940618942006a00ac0ad25222dd400d8c5f10060bec00686590246112c339910908ea01845ef8b1b03ee016c057849b247224bc49881cf22a6242c8d693650c6a0384285850f017205549238599002902be17d80ad25222dd48848bdf024611d458d81f700b6018401a801b0c4a0fccaec8093252a480c73a817f262e57240c281cf0ec60324057807c83ef00340568c2f0c1e07ce37c8c2880c344245ef8b750eb22c6c00680ad006a19cc030805b0462478c0e78625189a05bc38e40618036) (ReplayFast.packedGroup 6 0x1a7c00d403197fa10dc628402d8dea0002006c13701a900161038107000a2e4c07188430fb6326460b8ae5001a127441481ad0f8605bc08087b717863be2002c0771726038c002402b8fb600ac21e842f182e073c016402b8a0210f401883e1006a31fc0158ae5091e05e44f280e3172500d621e8845006333345758c850cb20f7c890402d8a0203bc65c8ccd18fe15d40eb85c30ab22e4c5f7891901c6454c9b240258a02081c0b28231190a03bc0f68cc08023041c654848f01ca0404776400982ba0dfc1ca8009087a10ec0408399045e004424e802515be2b9456b8569017a2b52012c15d093a0634040810d02be32e459986d902ca33040008cb90eca16849488b8d041e1112008c43d085e303c0af82d08013002421d86650e5a10f421780910392043416f8a590022307460b80c109c62c3c3e581712ac5004621d86650e5a10f4217809103922c3c0408165182d002621d86650e5a10f4217809103922c3c0e580811ec2305c0b28c1d285e4adc8b580090df210ec8bd8453000100262478ff8800302b400088230f96004400d95c9087610d42208841180e316458f8053004e577401882a900d9000600083d12b92004401280090baa048c225801b093a064426e804d03920a341f98ace800357240008011004a00242ea88230f96048c01a87e91caa015c310887f049a09b413f866704b2001c050812d00dd000600480251046000408a95c8801300944118039000200b4310861d0012189401a801104b2049408b8651052201d48c985fb255a5724a5f813080730574012801100b606b437c803d00ba272c2338ad30071017600880351046016c37c81db04b2199c00485b5097e017434a845c807b00f402d81db0022096433380251046048c01a85f30d9e017402f80750d724e74030853480bf1b3c2f986670f9619cc13e874910220a0c0388353016d017633986b704fa1d241418517022500f602d81ad03b6004412c866702ba009441187cb006a006c01e80090b6a259c25f95c909ba117460387a11a4100f600889cb1e5e2b4c01e405b82ba009441187cb00221fa48b18e550bda1814310800904b200e4797803d807a20fc079403d830e00443338823024602c401e819d08ee086402d939d10de053c38c931b1102221c442886712aa24cc02e807325dd0176008800d18fe16343a28777251232a201ec0b10372004411891c9007a003463f8b39195215cc0bc91d50976221492680e910dd00f60dc81230896211c029825b16ae306a01cc12308960044233803918be31645678c2d0b1249dc9778933120a22140cc807700b6067402980a9180900e6008801b100a20042e28919123e219c4038039046247243a39277001a309c58c8c410f7a21ba01cc823024600440ce847700b61cd40a79277184e1bfc56440258022009403a80390079013600d81b12b9100f641180350dc6204201cc0251046048c00d8743102600e401e805f030e20f40268ca9098e048c22588230022210443781cf2212127459c80e9029e4c5c9b285dd00f90136411812310260044333803500361d6402e804d23ed017e01e80391046048c4098011004a199c01a801b18b2017c3ac805d23ee57240e784aa80bf00440128291010d00f601c88230246204c008802500ea199c3cf87cb0ce620ec423803d163e012c0ce81c9042e016c0c8858f02ba312493b91f7154e1874a42403d8072211c41d88230246204c0088025052201d412c86670f96112c01a801b040e0e9c602803d134a13cc3ac876b00ba048423c87b12b92119c35680b30c4a136c171814918a609d42998009250d00f6423883b040e208c09188130e86112c43d805b007a2b3c0f3886e807b004433380350c4a08bc041809f02aa1e9201cc01b0072317c263800d002221041d3825a8073003441f801b002200f401c825a807b006c42084a080730e9c25040258022096433388230ce6048c01a8025252200f401c85cf039a193c8c9875a80a700440ac825b108e13b201ec2590cce0644325864f062a027413c812a8073096401292910cce00e40e684f300f6195a01cc3fd0d821eec26f8d20804b1fcc081810d0b9e0c1200acd7f08ea075408d4011904602b417d8093192600442b3810b00b600e401280150df20f02012d5c9104602b43e58035003606e426e843d08761fdc8848c07039e01ac3ab875900a61e7c02f8447004a055432a8665262e4d1c797807d03ca00f43b180b080bf1e7c411801b09ba44240a781cf015a1f2c603843d037219cc01a822f016205ec02f81eb0eb6147c797405f9046006c26e9109029e05ec0e780ad0f96301c21d81b90ce600d438e872f1e5e19548cd4053904602b43e580350fd20a0c0a181128073004405686f9017d00b641180ad0f9600043f44011805a00e441180ad0126324c3e582fb006a006cae484dd08764424603805300be0294008806b004a111c42a931702da18ec0cd885d029200f40d381a50fd90046056930100210296008802d045e033a02fc823015a1f2c01683f31ca9014e00d80392b9213740e78823015a1f2c60387f7005a19cc01a8d2100f6014c72a8001002208bc2d640538f7631240de866502de03ac048402d8072208c091801b005a11d4263402d805a014c01c402d85f6024c01c805f001a20f459c80b110de00b44488893110a)) (q (ReplayFast.packedGroup 6 0x7c8e9404d805a0112020c0030082012601683f9163d0106001803500120064016850500360004ae48045008e010463187d707fe022ca799013102e0d2c071875502023b6a023c02d2b92000c0228c63163e2f8c46c8c04808b000cae4801b086e2ffc01fc837180500d6282801b000200d423c82df0d3e00f201ac001006a0334747803e808700b400d95c90006010201fc505097200b4809800900360004ae48003007e01062bb84370d4100fe16f8025077600f60a586c6804b07443aa8101008a0222006c02d08a90026001802d0002141401280070046006c1aa800d22120ce480991bd001200ac2b586592b9200f441b8437180500f66028b1f12a20fb456740098a0a009400d91090011009600d80250006002400180010a0a006c1aa800d004a0ce4016803d00d657241fa822f0b26058c2ed8081004600c402d815d1bfe00aa01ec01b004a1a7a01dcc030872318a01cc839194d00960018024800f168c003402580021414016801b06aa0034428802720260094015803717c22c746f4815901d213ec0114037805a1414428800100360d5400680270056404c0e788370c220b0c5f18b1f01ba1f040be846b01d2008c019805b01a22b3c27d953e806712ec44b402b988e20dc62240258002141400d8355001a214401380251881009e1aa87550b3a18dc3c685fd24a60c7a012cbdd005a404c58c846b01d24d94016901301d2006c62c88931226177c0008355050e00b403583f5045e00f42c993410ace008c8ed805a804700dc0118c991072325a011c8451eed00460f787f71afe240423a936e801b060c029806b01f9002662c849917fd001e1aa80d7000e002405b81130312490c0d04009801a0622003c0070b460002003c0d70012001c0088534801300947b080d7001204ac01181470cce14dc07f8095045e13dc27a86430122049c09d80550d8a01c411d819d11b6117c082817500ca01a42e480ed1c0642a40244009801200960068000804708ec04780470476199c06b8095012204fc0118b6b0a6a14dc27b8097010a1e1443f40238cce035c04a813d02560244008c44f00132c0c0004005815603c2001c01b0002572421d8e8f0066061c0eb81b90022424c011801b0002572421e843b0076000c0248aed08fe00fc10c8217045608a477380190536039c0bd8005106632cc3e180c50de619648b0805a800b0a6c00c801b08760124069843d0372061c0008ca90f8605ac379805b00ee00e4706861d0cca2d2c04d84c51c15000e01d8033030e075c0dc80112126008c00d80012b9210f421d82df0dea11d4809808d004a33345f780030f2232a40748de91dce2244605888500d608bc0048f0915c9000e00d80012b9210f437a82df004600ec809818703ae06e4008909308ea02340128ccd085e10ec3b2805b004e3264002825916063a540019096804f016c21e843b0056006411782ed15ca16446544025839e10f421d8845004e327c1078caf0f220bb4012403b80360004ae4842f087a305c42282128067141400d80012b9210bc21e86f50065004600d80012b9210bc21e85050dea0044019d1090b863072008c0010a0a1bd433980230036572421d82df07ea06d40d6822f0452006400885b528ca527c332865f257a52ec3ca803b0e5a1e8c24e80328023000437a80230036572421d82df0f6e004409c859f16060964021887f02250046046801b087a0004008884508861a2c64f8c2f1735004621e8ccd193232e42ba802b0f220042017cbd30001008e011801b0002572421d81d70372061c7478fab1f5e0ecc7d4837d04fa3dea011c01b0002572421d81b9030e008c747827d1f55005e00082df002e0d2a011c01b0002572421d81871d1e3dec1cb839506fa3ee478893171f51007600687c2803300b402040178cca05bc30f92b50375003e602831116f100367cf801d0032003c00686510c9e1914325864108a2008c0e7847d002e065200ec019001a191407f85671f3e00740304019801e00342968f9f0392073c00b847d033d003e007800d0036073c029400f801e003432880190d7a1cac3a5802e8033003c00686510c8a192c320801901fe1e0c40d85e3013a1b141854019809a00340ee8f9f0031013600686450c961904011400f801a194432786450c961904007872b0e9a1c5c2ec800f0e561d3400686510c9e1c5c322864b0c82107420c8078801f0034007804d0a5a063c04c404d9f3e02da007c6510c8a192c32081d8801b3e7c027800f001a1e1c026400f809e00347cf800e80a710fc1d4400f8f0e003a027cf9f001a02743a081a3001a044c036859f0a3a0ff4048404d81be044c0278516801f02dc00d80530d221a7a006c0d71f3e14b400786c1001a01bc2e7804c80df14b4007800d0d821e543dd400d8a5a00342da807100de003c37b92a480df003403780718b6a02f443f406f8a5a028c09b81b6801b14b428c852b23ee194c7cf80cb001a3e7cae486750202006c21d8a351a1e0b4c683404d809a1bd43da406d86aa003a030c1e3018501767e390db00163bd202dc05d00b600b461588371859017e49184d301b203dc3b1405d80b6211441f80010dea321202dc02d06c2309a02bc0db0c11014e089801b00a61fe434f4053847e1b6c405404d8f361e540e3403d80d608bc0a64039855603140cb85a0806b) (q (ReplayFast.packedGroup 6 0x2c0248001000a0d5400c802d000e002462285792026039c282910917c211ac97191e310f613ec33d8743004616d43328c07074e116c0b3400b80020014282800b00523a3a005c02d008a000a004c0010a0a1d5400a8003107e001c016800520260d5400c832f00363a3c01d8d7f224e0f24024844b0046038c08e4003800e00b40018c62800f00040028355003200540048505106e2114003800b188e15e400687d71b46084408f80590b561df43c180b51d1d00360098015108a00b40048001000a001c0058355003220dc62385790a0a005c006901301ce0b7c1978be307ba05ec00780230cce007402d859f00ba112c23086c708de3014344868d0022129a00ed1e510ea30fa007c015108a00b4000800500160d5400c8837188e404c0738611001d004e00a8845005a00240008005000e002c1aa8019106e311c2bc8505002e003480980e72b3e2f8c1ee87c102f634cc7e385e700b6004c2cf8022802f21141148153124619ec00b815d29e649da00bc1610101002e00a8837108a141400380010eaa08445f18611000a00b400b8229001a0f7400e80230ea6002c1e3401d82f60004002835500320cbc00a85050cb2458402d8e8f1c7203841f14017800e141400087551afe084400a8845106e00b400283550032006c00b80230cb2004c07089231c7244a400683dd00b605dc8b040178d3e012a009c0150c22000400283550032003e19783e31d1d001e00a8611108a20dc0168001000a404c1aa80190a0a1a8402480e3000e1d5400b80231dd630bc5ed8c04800f0d5400c8101188e15e43c58ed4800b000c0169013002a1414000801d00260124002816513c2001c00c80e3001e44241d38be1004630bc971860f09f6016c3c88c44801f00140098042800f01240169013002a14140038000800b000c0098049005a404c00a85050002001407e801f000f001c013802b004600bc07484fb25be00fc007401f800a022c07e80030026012400e802d002a14140008019003e44241d38020803f052c00f86c70aa21d0c3aa887b005500160018013009200740169013002a1414339800104b201ac06680db0046006407185850062442425c814b004a08f412f826100ce1b1c2e8869300ae1d246818ed5077e056ca7e800503c100c60018013003a01ac12c8021802a00b401180190b0a012480980e300121414339801b05be572402387f7039e008411b838b071a06f493b867a80433b447e3810f020215342cc4013800600b480985050002004c018802100661a3434a86a30d361fcc3e891cf0f46205c004850524ca0724016867300025724022834b180a318c5f18c4702ae51741ad83d71dde0062019c0090a0a0084932800100621bac001802d20260024282800105be572402287b511aa30146318be302a20d6c1eb90bd210e09b47cd40218a0a0004004801d006200cc23b8013000600b480995c9008a283c458836b24420db46318be3004206aca53869b07ae0ab45d9807e8067090401e40319afe10ac094925d10a21d5466a9318802700742828001033a1f0c0098475025200c492e4013803a09640008b03022607240c88051025603f4333804b0a0a19cc46d80fb0a7219dc36384b500e2172410b80130b310076282801b003a00a434f401d803614140198003005a404c00a8001003a001c011802700561a7c017c04901d200540168505221200dc3788be0804f0ce48848026803b006c2828033003a00ba019c18300a500be0018049002a006401690130666038c282801b02023b340b286a900c63114884802309f64b8c5f0401d8006012400a8019005a404c19980e30a0a00043aa879100b6183c1f18023002f00742798595248639e200ac02d002a000c0228c58802b000c00b85050002276402486eb0029005e01685050002404c8848207002e00e4235817d006a000c4ec8c57004e1f04019802e806b000c01685052212005c01c80010032315c0208035005d01060168c5713b21414884801700720004809801925c6223c89883c900460104625850500021d543fb8673039e166427c86eb07ed0106305804e806700b4000901301d21bdc02d86150066001c011403986e62f72017c039188100260178009002f000c62c4009800600bc01685050002005c8099109001200640208c6317c618446178023079200d4623402f805a006c017883706ce002400c802f107e010400d8805005a141400080172026442441b8be125c6454c497893900b6038c4f083a70f22008c27d8c44805f00bc00180418a0a000400b8009009235fc094847524ba1d54018cf3b263100be2828017006220e40048019005e44245ee80010792310401ac2a7009d00be2828017221200c441c8bdd02fa0f440168001202611ac3e0800900324b8c44888d7075e073c4479131003600bcae4837f23de312c37b80ee805f141400b9109005d00c6016800318ad005e0018035005a141400d80010d3e005c1fa814b04c9005e00d869f000214140168035009a3a3cae48c5918c6279c004828707d208a449181530096005c0a580310046010402a827d0269015611489e7019a0154269805f0ec618fc95540558172311c286804f8dee016a020c755101a33544584035805a000c01a8bff007e301201ac003006a00241e88041046200340248505011602040ae804d18b2) (ReplayFast.packedGroup 0 0x2d0006011400a8003107e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32924 : (runProg 6 (evenMask 217) (s32924,get4 s32924 0) p32924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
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
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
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
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h64 h78 h84 h87 h90 h96 h112 h116 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32924 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3171 64),Z7428,(R u1 Z3 1)⟩,⟨(R u78 Z721 78),(R Z4644 u126 126),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1490,(R Z5713 u96 96),Z1490,Z1490⟩,⟨(R u107 Z2240 107),Z6797,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R Z167 u20 20),Z3432,Z7608,(R Z167 u20 20)⟩,⟨(R u84 Z1032 84),(R Z4887 u126 126),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1627,(R Z5810 u112 112),Z1627,Z1627⟩,⟨(R u49 Z2495 49),Z6950,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3641,Z7837,(R Z350 u87 87)⟩,⟨Z1147,(R Z5241 u90 90),Z1147,Z1147⟩,⟨Z1943,Z6094,Z1943,Z1943⟩,⟨(R u49 Z2688 49),Z7141,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4104 u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1314,(R (R Z5557 u87 87) u126 126),Z1314,Z1314⟩,⟨Z2062,Z6442,Z2062,Z2062⟩,⟨(R u116 Z2873 116),(R Z7298 u16 16),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u64 Z3265 64),Z7454,(R u65 Z28 65)⟩,⟨Z773,(R (R Z4702 u112 112) u126 126),Z773,Z773⟩,⟨Z1513,(R Z5752 u126 126),Z1513,Z1513⟩,⟨(R u107 Z2276 107),Z6849,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3495,Z7654,(R u1 Z200 1)⟩,⟨Z1078,Z4934,Z1078,Z1078⟩,⟨Z1754,(R Z5837 u126 126),Z1754,Z1754⟩,⟨(R u113 Z2518 113),Z6983,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z380,Z3716,Z380,Z380⟩,⟨Z1164,(R Z5276 u96 96),Z1164,Z1164⟩,⟨Z1982,Z6198,Z1982,Z1982⟩,⟨Z2754,Z7191,Z2754,Z2754⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4404 u87 87) u112 112),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1330,(R (R Z5588 u90 90) u96 96),Z1330,Z1330⟩,⟨Z2088,Z6528,Z2088,Z2088⟩,⟨Z2953,(R Z7326 u16 16),Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 Z3281 64),Z7525,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4821 u87 87) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1537,(R (R Z5769 u96 96) u112 112),Z1537,Z1537⟩,⟨(R u109 Z2317 109),Z6892,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z271 u14 14),Z3546,Z7699,(R Z271 u14 14)⟩,⟨Z1104,(R Z5000 u126 126),Z1104,Z1104⟩,⟨(R u107 Z1827 107),(R Z5860 u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2556 113),(R Z7037 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z399,Z3810,Z399,Z399⟩,⟨Z1217,(R (R Z5426 u87 87) u112 112),Z1217,Z1217⟩,⟨Z2017,Z6298,Z2017,Z2017⟩,⟨(R Z2786 u126 126),Z7225,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z617,Z4520,Z617,Z617⟩,⟨Z1398,(R (R Z5630 u90 90) u126 126),Z1398,Z1398⟩,⟨Z2176,Z6713,Z2176,Z2176⟩,⟨(R u43 Z3009 43),(R Z7351 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3353,Z7574,(R u65 Z117 65)⟩,⟨(R u84 Z971 84),(R (R Z4863 u96 96) u112 112),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1583,(R Z5785 u96 96),Z1583,Z1583⟩,⟨(R u45 Z2337 45),(R Z6921 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z300,Z3591,Z7764,Z300⟩,⟨Z1127,(R Z5047 u112 112),Z1127,Z1127⟩,⟨Z1876,Z6008,Z1876,Z1876⟩,⟨(R u116 Z2662 116),Z7091,(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨(R Z480 u14 14),Z3866,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1276,(R (R (R Z5519 u87 87) u90 90) u126 126),Z1276,Z1276⟩,⟨Z2046,Z6350,Z2046,Z2046⟩,⟨(R Z2838 u87 87),Z7255,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4578 u96 96),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1426,(R Z5669 u96 96),Z1426,Z1426⟩,⟨(R u43 Z2222 43),Z6755,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u116 Z3092 116),(R Z7386 u16 16),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3183,Z7435,(R u1 Z9 1)⟩,⟨(R Z746 u16 16),(R Z4668 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1497,(R Z5723 u126 126),Z1497,Z1497⟩,⟨(R u43 Z2244 43),Z6810,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u84 Z175 84),Z3437,Z7634,(R u84 Z175 84)⟩,⟨(R u84 Z1036 84),(R Z4894 u112 112),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u64 Z1634 64),(R Z5816 u126 126),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2506 113),Z6962,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z354,Z3671,Z354,Z354⟩,⟨Z1152,(R Z5248 u96 96),Z1152,Z1152⟩,⟨Z1962,Z6118,Z1962,Z1962⟩,⟨(R u113 Z2713 113),Z7167,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4200 u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1318,(R (R Z5570 u87 87) u126 126),Z1318,Z1318⟩,⟨Z2066,Z6460,Z2066,Z2066⟩,⟨Z2882,(R Z7303 u16 16),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3269 64),Z7459,(R u65 Z32 65)⟩,⟨(R u78 Z804 78),(R Z4716 u126 126),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1517,(R Z5757 u96 96),Z1517,Z1517⟩,⟨(R u45 Z2299 45),Z6854,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3501,Z7663,(R u65 Z226 65)⟩,⟨(R Z1091 u87 87),(R Z4975 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1772,(R (R Z5845 u112 112) u126 126),Z1772,Z1772⟩,⟨Z2522,Z6995,Z2522,Z2522⟩⟩,⟨⟨Z384,Z3733,Z384,Z384⟩,⟨Z1168,(R Z5290 u126 126),Z1168,Z1168⟩,⟨Z1986,(R Z6242 u16 16),Z1986,Z1986⟩,⟨Z2760,Z7195,Z2760,Z2760⟩⟩,⟨⟨Z597,(R Z4420 u87 87),Z597,Z597⟩,⟨Z1365,(R (R Z5598 u90 90) u96 96),Z1365,Z1365⟩,⟨(R Z2097 u112 112),Z6554,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2964,(R Z7332 u16 16),Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3317,Z7532,(R u65 Z65 65)⟩,⟨(R Z906 u20 20),(R (R Z4828 u90 90) u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R Z5773 u96 96),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u109 Z2323 109),Z6904,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z276,Z3563,Z7710,Z276⟩,⟨Z1108,(R (R Z5016 u96 96) u112 112),Z1108,Z1108⟩,⟨Z1837,(R (R Z5864 u112 112) u126 126),Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R Z7054 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z403,Z3816,Z403,Z403⟩,⟨(R Z1224 u20 20),(R Z5470 u96 96),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2022,Z6306,Z2022,Z2022⟩,⟨Z2809,Z7232,Z2809,Z2809⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4546 u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1409,(R (R Z5643 u90 90) u112 112),Z1409,Z1409⟩,⟨Z2196,Z6725,Z2196,Z2196⟩,⟨(R u107 Z3028 107),(R Z7358 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3373,Z7584,(R u65 Z127 65)⟩,⟨(R u84 Z1017 84),(R Z4867 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1588,Z5789,Z1588,Z1588⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6928 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z320,Z3598,Z7776,Z320⟩,⟨Z1131,(R Z5052 u126 126),Z1131,Z1131⟩,⟨(R u116 Z1882 116),Z6042,(R u116 Z1882 116),(R u116 Z1882 116)⟩,⟨(R u116 Z2666 116),Z7109,(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨(R u78 Z486 78),Z3878,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1299,(R (R Z5532 u87 87) u96 96),Z1299,Z1299⟩,⟨Z2050,Z6402,Z2050,Z2050⟩,⟨Z2843,Z7262,Z2843,Z2843⟩⟩,⟨⟨(R u78 Z709 78),(R (R Z4583 u96 96) u126 126),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R Z1435 u20 20),(R Z5691 u126 126),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u107 Z2226 107),(R Z6766 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3101 u128 128),Z7411,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3250,Z7441,(R u65 Z20 65)⟩,⟨Z750,(R Z4688 u126 126),Z750,Z750⟩,⟨Z1501,Z5742,Z1501,Z1501⟩,⟨(R u43 Z2248 43),Z6821,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨(R u84 Z181 84),Z3463,Z7643,(R u84 Z181 84)⟩,⟨Z1057,Z4898,Z1057,Z1057⟩,⟨(R u64 Z1643 64),(R Z5823 u112 112),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2510 113),Z6969,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z360,Z3683,Z360,Z360⟩,⟨Z1156,Z5267,Z1156,Z1156⟩,⟨Z1970,Z6162,Z1970,Z1970⟩,⟨(R u113 Z2720 113),(R Z7176 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z559,(R Z4236 u112 112),Z559,Z559⟩,⟨Z1322,(R (R Z5578 u87 87) u112 112),Z1322,Z1322⟩,⟨Z2072,Z6480,Z2072,Z2072⟩,⟨(R u49 Z2902 49),(R Z7310 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 Z3273 64),Z7475,(R u1 Z37 1)⟩,⟨(R (R Z828 u96 96) u112 112),(R Z4732 u126 126),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1521,(R Z5761 u96 96),Z1521,Z1521⟩,⟨(R u45 Z2308 45),Z6870,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3519,Z7674,(R u65 Z233 65)⟩,⟨Z1096,(R Z4983 u90 90),Z1096,Z1096⟩,⟨Z1779,Z5851,Z1779,Z1779⟩,⟨(R u49 Z2532 49),Z7002,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z390,Z3759,Z390,Z390⟩,⟨Z1203,Z5300,Z1203,Z1203⟩,⟨Z1990,(R Z6252 u16 16),Z1990,Z1990⟩,⟨Z2772,Z7206,Z2772,Z2772⟩⟩,⟨⟨Z605,(R (R Z4452 u90 90) u112 112),Z605,Z605⟩,⟨Z1385,(R (R Z5610 u90 90) u96 96),Z1385,Z1385⟩,⟨(R Z2101 u112 112),Z6578,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2975,(R Z7336 u16 16),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3324,Z7537,(R u65 Z69 65)⟩,⟨(R Z934 u90 90),(R Z4835 u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1575,(R (R Z5777 u96 96) u126 126),Z1575,Z1575⟩,⟨(R u109 Z2327 109),Z6908,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u78 Z284 78),Z3570,Z7734,(R u78 Z284 78)⟩,⟨Z1112,(R Z5020 u96 96),Z1112,Z1112⟩,⟨Z1859,(R (R Z5868 u112 112) u126 126),Z1859,Z1859⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z7058 u16 16),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨(R u1 Z414 1),Z3823,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 Z1240 84),(R Z5499 u112 112),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2029,Z6314,Z2029,Z2029⟩,⟨Z2818,Z7239,Z2818,Z2818⟩⟩,⟨⟨(R u109 Z657 109),(R Z4560 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1413,(R (R Z5648 u90 90) u126 126),Z1413,Z1413⟩,⟨Z2202,Z6735,Z2202,Z2202⟩,⟨(R u107 Z3037 107),(R Z7364 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z141,Z3382,Z7593,Z141⟩,⟨(R u116 (R u84 Z1022 84) 116),Z4872,(R u116 (R u84 Z1022 84) 116),(R u116 (R u84 Z1022 84) 116)⟩,⟨Z1610,(R Z5794 u126 126),Z1610,Z1610⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6935,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z331,Z3615,Z7783,Z331⟩,⟨Z1138,(R Z5224 u87 87),Z1138,Z1138⟩,⟨(R u45 Z1905 45),Z6054,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u116 (R u84 Z2670 84) 116),Z7119,(R u116 (R u84 Z2670 84) 116),(R u116 (R u84 Z2670 84) 116)⟩⟩,⟨⟨Z500,(R Z3996 u87 87),Z500,Z500⟩,⟨(R Z1305 u90 90),(R (R Z5545 u87 87) u96 96),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2054,Z6414,Z2054,Z2054⟩,⟨(R u64 Z2854 64),Z7279,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u78 Z713 78),Z4596,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1449,(R Z5701 u112 112),Z1449,Z1449⟩,⟨(R u107 Z2230 107),(R Z6770 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3121 45),Z7415,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3260 u128 128),Z7449,(R u65 Z24 65)⟩,⟨Z758,(R Z4695 u112 112),Z758,Z758⟩,⟨Z1506,(R Z5746 u112 112),Z1506,Z1506⟩,⟨(R u43 Z2252 43),Z6837,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨(R u84 Z187 84),Z3488,Z7649,(R u84 Z187 84)⟩,⟨Z1067,Z4902,Z1067,Z1067⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5830 u112 112) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2514 113),Z6976,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z369,Z3707,Z369,Z369⟩,⟨Z1160,(R (R Z5272 u96 96) u112 112),Z1160,Z1160⟩,⟨Z1976,Z6176,Z1976,Z1976⟩,⟨Z2734,(R Z7184 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z587 u16 16),(R Z4376 u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1326,(R (R Z5582 u87 87) u126 126),Z1326,Z1326⟩,⟨Z2081,Z6498,Z2081,Z2081⟩,⟨(R u113 Z2934 113),(R Z7320 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 Z3277 64),Z7503,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4781,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1528,(R Z5765 u96 96),Z1528,Z1528⟩,⟨(R u45 Z2312 45),(R Z6885 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z247,Z3536,Z7691,Z247⟩,⟨Z1100,(R Z4988 u90 90),Z1100,Z1100⟩,⟨Z1784,(R (R Z5855 u112 112) u126 126),Z1784,Z1784⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7007,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z394,Z3763,Z394,Z394⟩,⟨Z1210,(R (R Z5305 u112 112) u126 126),Z1210,Z1210⟩,⟨Z1994,(R Z6260 u16 16),Z1994,Z1994⟩,⟨(R Z2781 u126 126),Z7217,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z613,(R Z4496 u112 112),Z613,Z613⟩,⟨Z1390,(R (R Z5614 u90 90) u96 96),Z1390,Z1390⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6592,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2996 u90 90),(R Z7341 u16 16),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3328,Z7568,(R u1 Z89 1)⟩,⟨(R Z958 u20 20),(R Z4857 u126 126),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1579,(R (R (R Z5781 u96 96) u112 112) u126 126),Z1579,Z1579⟩,⟨(R u45 Z2331 45),Z6915,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z289,Z3578,Z7739,Z289⟩,⟨Z1123,(R Z5040 u126 126),Z1123,Z1123⟩,⟨Z1867,(R Z5872 u126 126),Z1867,Z1867⟩,⟨(R u113 Z2617 113),(R Z7065 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3847,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1254,(R Z5506 u126 126),Z1254,Z1254⟩,⟨Z2038,Z6334,Z2038,Z2038⟩,⟨Z2830,Z7246,Z2830,Z2830⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4570 u96 96) u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1419,(R Z5663 u96 96),Z1419,Z1419⟩,⟨(R u43 Z2212 43),Z6740,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3045 107),(R Z7370 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3399,Z7599,(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1028 84) 116),(R Z4881 u126 126),(R u116 (R u84 Z1028 84) 116),(R u116 (R u84 Z1028 84) 116)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z5805 u126 126),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R Z2457 u16 16),Z6939,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z344,Z3620,Z7792,Z344⟩,⟨Z1143,(R (R Z5233 u87 87) u126 126),Z1143,Z1143⟩,⟨(R u109 Z1930 109),Z6066,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u116 (R u84 Z2674 84) 116),Z7135,(R u116 (R u84 Z2674 84) 116),(R u116 (R u84 Z2674 84) 116)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4044 u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1310,(R (R (R Z5549 u87 87) u96 96) u126 126),Z1310,Z1310⟩,⟨Z2058,Z6426,Z2058,Z2058⟩,⟨(R u116 Z2867 116),(R Z7294 u16 16),(R u116 Z2867 116),(R u116 Z2867 116)⟩⟩,⟨⟨(R u78 Z717 78),(R Z4616 u126 126),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1471,(R Z5708 u96 96),Z1471,Z1471⟩,⟨(R u107 Z2236 107),(R Z6777 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3150 109),Z7423,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3173 64),Z7430,(R u1 Z4 1)⟩,⟨(R u78 Z722 78),Z4648,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1493,(R Z5714 u96 96),Z1493,Z1493⟩,⟨(R u107 Z2241 107),Z6800,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z172,Z3433,Z7619,Z172⟩,⟨(R u116 (R u84 Z1033 84) 116),(R Z4889 u112 112),(R u116 (R u84 Z1033 84) 116),(R u116 (R u84 Z1033 84) 116)⟩,⟨(R u64 Z1629 64),(R Z5812 u126 126),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2496 49),Z6959,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3653,Z7838,(R Z351 u87 87)⟩,⟨Z1149,(R Z5244 u90 90),Z1149,Z1149⟩,⟨Z1955,(R Z6106 u16 16),Z1955,Z1955⟩,⟨(R u49 Z2694 49),Z7142,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4114 u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1315,(R Z5562 u87 87),Z1315,Z1315⟩,⟨Z2063,Z6452,Z2063,Z2063⟩,⟨Z2876,(R Z7299 u16 16),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 Z3266 64),Z7455,(R u65 Z29 65)⟩,⟨Z774,(R (R Z4704 u112 112) u126 126),Z774,Z774⟩,⟨Z1514,(R Z5754 u96 96),Z1514,Z1514⟩,⟨(R u107 Z2277 107),Z6850,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3496,Z7656,(R u1 Z206 1)⟩,⟨Z1088,(R Z4935 u126 126),Z1088,Z1088⟩,⟨Z1755,(R Z5841 u126 126),Z1755,Z1755⟩,⟨(R u113 Z2519 113),Z6988,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z381,Z3719,Z381,Z381⟩,⟨Z1165,Z5285,Z1165,Z1165⟩,⟨Z1983,Z6220,Z1983,Z1983⟩,⟨Z2756,Z7192,Z2756,Z2756⟩⟩,⟨⟨Z592,(R Z4408 u87 87),Z592,Z592⟩,⟨Z1333,(R Z5590 u90 90),Z1333,Z1333⟩,⟨Z2091,Z6534,Z2091,Z2091⟩,⟨Z2958,(R Z7328 u16 16),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 Z3282 64),Z7527,(R u65 Z62 65)⟩,⟨Z883,(R Z4822 u87 87),Z883,Z883⟩,⟨(R Z1540 u14 14),(R Z5770 u96 96),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u109 Z2319 109),Z6895,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z272 u14 14),Z3547,Z7701,(R Z272 u14 14)⟩,⟨Z1105,(R Z5010 u126 126),Z1105,Z1105⟩,⟨(R u107 Z1828 107),Z5861,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2557 113),Z7044,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z400,Z3811,Z400,Z400⟩,⟨Z1221,(R Z5431 u90 90),Z1221,Z1221⟩,⟨Z2018,Z6300,Z2018,Z2018⟩,⟨Z2787,Z7227,Z2787,Z2787⟩⟩,⟨⟨Z618,Z4524,Z618,Z618⟩,⟨Z1399,(R (R Z5638 u90 90) u112 112),Z1399,Z1399⟩,⟨Z2177,(R Z6715 u16 16),Z2177,Z2177⟩,⟨(R u43 Z3015 43),(R Z7353 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3357,Z7576,(R u65 Z118 65)⟩,⟨Z982,(R Z4864 u96 96),Z982,Z982⟩,⟨Z1584,(R (R Z5786 u96 96) u126 126),Z1584,Z1584⟩,⟨(R u109 Z2360 109),(R Z6922 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z308,Z3593,Z7770,Z308⟩,⟨Z1128,(R Z5048 u112 112),Z1128,Z1128⟩,⟨(R u116 Z1877 116),Z6034,(R u116 Z1877 116),(R u116 Z1877 116)⟩,⟨(R u116 (R u84 Z2663 84) 116),Z7098,(R u116 (R u84 Z2663 84) 116),(R u116 (R u84 Z2663 84) 116)⟩⟩,⟨⟨Z483,Z3868,Z483,Z483⟩,⟨Z1278,(R Z5521 u87 87),Z1278,Z1278⟩,⟨Z2047,Z6366,Z2047,Z2047⟩,⟨(R Z2839 u87 87),Z7258,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4580 u96 96),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1429,(R (R Z5670 u96 96) u126 126),Z1429,Z1429⟩,⟨(R u43 Z2223 43),Z6758,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u116 Z3093 116),(R Z7393 u16 16),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3211,Z7436,(R u1 Z12 1)⟩,⟨(R Z747 u16 16),(R Z4676 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1498,Z5724,Z1498,Z1498⟩,⟨(R u43 Z2245 43),Z6812,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z176,Z3439,Z7637,Z176⟩,⟨Z1042,(R Z4895 u112 112),Z1042,Z1042⟩,⟨Z1636,(R Z5818 u112 112),Z1636,Z1636⟩,⟨(R u113 Z2507 113),Z6963,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z356,Z3672,Z356,Z356⟩,⟨Z1153,(R Z5256 u126 126),Z1153,Z1153⟩,⟨Z1964,Z6134,Z1964,Z1964⟩,⟨(R u113 Z2714 113),Z7168,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4216 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1319,(R Z5573 u87 87),Z1319,Z1319⟩,⟨Z2067,Z6466,Z2067,Z2067⟩,⟨(R u116 Z2885 116),(R Z7305 u16 16),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3270 64),Z7464,(R u65 Z34 65)⟩,⟨(R u78 Z805 78),Z4720,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1518,(R Z5758 u96 96),Z1518,Z1518⟩,⟨(R u45 Z2300 45),Z6856,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3505,Z7665,(R u65 Z227 65)⟩,⟨Z1093,(R (R Z4977 u87 87) u126 126),Z1093,Z1093⟩,⟨Z1774,(R Z5848 u126 126),Z1774,Z1774⟩,⟨(R u49 Z2528 49),Z6997,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z387,Z3735,Z387,Z387⟩,⟨Z1172,(R Z5293 u112 112),Z1172,Z1172⟩,⟨Z1987,(R Z6244 u16 16),Z1987,Z1987⟩,⟨Z2763,Z7196,Z2763,Z2763⟩⟩,⟨⟨Z602,(R Z4422 u90 90),Z602,Z602⟩,⟨Z1381,(R Z5604 u90 90),Z1381,Z1381⟩,⟨Z2098,Z6562,Z2098,Z2098⟩,⟨Z2965,(R Z7333 u16 16),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3318,Z7533,(R u65 Z66 65)⟩,⟨(R Z907 u20 20),(R Z4829 u90 90),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1572,(R (R Z5774 u96 96) u112 112),Z1572,Z1572⟩,⟨(R u109 Z2324 109),Z6905,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z277,Z3564,Z7719,Z277⟩,⟨Z1109,(R Z5017 u96 96),Z1109,Z1109⟩,⟨Z1844,(R Z5865 u112 112),Z1844,Z1844⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z7055 u16 16),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨Z404,Z3817,Z404,Z404⟩,⟨(R Z1226 u20 20),(R (R Z5471 u96 96) u126 126),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2025,Z6308,Z2025,Z2025⟩,⟨Z2810,Z7234,Z2810,Z2810⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4548 u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1410,(R (R Z5644 u90 90) u112 112),Z1410,Z1410⟩,⟨Z2197,Z6731,Z2197,Z2197⟩,⟨(R u107 Z3031 107),(R Z7359 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3375,Z7586,(R u65 Z128 65)⟩,⟨(R u84 Z1018 84),Z4868,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1589,(R Z5791 u112 112),Z1589,Z1589⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6930 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z323,Z3602,Z7778,Z323⟩,⟨Z1135,(R Z5054 u126 126),Z1135,Z1135⟩,⟨Z1885,Z6044,Z1885,Z1885⟩,⟨(R u116 (R u84 Z2667 84) 116),Z7112,(R u116 (R u84 Z2667 84) 116),(R u116 (R u84 Z2667 84) 116)⟩⟩,⟨⟨(R u78 Z492 78),Z3880,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1301 u90 90),(R (R Z5540 u87 87) u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2051,Z6404,Z2051,Z2051⟩,⟨Z2844,Z7263,Z2844,Z2844⟩⟩,⟨⟨(R u78 Z710 78),(R (R Z4584 u96 96) u126 126),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R Z1438 u20 20),(R Z5698 u112 112),(R Z1438 u20 20),(R Z1438 u20 20)⟩,⟨(R u107 Z2227 107),(R Z6767 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3105,Z7412,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3252,Z7442,(R u65 Z21 65)⟩,⟨Z752,Z4692,Z752,Z752⟩,⟨Z1503,(R Z5743 u112 112),Z1503,Z1503⟩,⟨(R u43 Z2249 43),Z6823,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u84 Z184 84),Z3464,Z7644,(R u84 Z184 84)⟩,⟨Z1063,(R Z4899 u126 126),Z1063,Z1063⟩,⟨(R Z1646 u16 16),(R Z5826 u126 126),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2511 113),Z6971,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z363,Z3684,Z363,Z363⟩,⟨Z1157,(R Z5268 u96 96),Z1157,Z1157⟩,⟨Z1972,(R Z6170 u16 16),Z1972,Z1972⟩,⟨(R u113 Z2725 113),(R Z7177 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z565,(R Z4246 u126 126),Z565,Z565⟩,⟨Z1323,(R (R (R Z5579 u87 87) u112 112) u126 126),Z1323,Z1323⟩,⟨Z2076,Z6486,Z2076,Z2076⟩,⟨(R u113 Z2921 113),(R Z7311 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3274 64),Z7477,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4771 u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1523,(R Z5762 u96 96),Z1523,Z1523⟩,⟨(R u45 Z2309 45),Z6871,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3521,Z7683,(R u65 Z237 65)⟩,⟨Z1097,(R Z4985 u90 90),Z1097,Z1097⟩,⟨Z1780,(R Z5852 u126 126),Z1780,Z1780⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7003,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨Z391,Z3760,Z391,Z391⟩,⟨Z1204,(R Z5301 u126 126),Z1204,Z1204⟩,⟨Z1991,(R Z6253 u16 16),Z1991,Z1991⟩,⟨Z2773,Z7211,Z2773,Z2773⟩⟩,⟨⟨Z608,(R (R Z4464 u90 90) u126 126),Z608,Z608⟩,⟨Z1387,(R (R Z5611 u90 90) u96 96),Z1387,Z1387⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6586,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2986,(R Z7337 u16 16),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3325,Z7553,(R u65 Z70 65)⟩,⟨Z936,(R (R Z4836 u90 90) u126 126),Z936,Z936⟩,⟨Z1576,(R Z5778 u96 96),Z1576,Z1576⟩,⟨(R u109 Z2328 109),Z6909,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z285,Z3572,Z7735,Z285⟩,⟨Z1113,(R Z5024 u112 112),Z1113,Z1113⟩,⟨(R Z1862 u52 52),(R Z5869 u126 126),(R Z1862 u52 52),(R Z1862 u52 52)⟩,⟨(R u113 Z2613 113),(R Z7059 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3825,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1243,(R Z5500 u112 112),Z1243,Z1243⟩,⟨Z2032,Z6316,Z2032,Z2032⟩,⟨Z2819,Z7240,Z2819,Z2819⟩⟩,⟨⟨(R u109 Z659 109),(R Z4564 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1414,(R (R Z5650 u90 90) u126 126),Z1414,Z1414⟩,⟨Z2203,Z6736,Z2203,Z2203⟩,⟨(R u107 Z3041 107),(R Z7366 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z146,Z3392,Z7595,Z146⟩,⟨(R u116 (R u84 Z1024 84) 116),Z4876,(R u116 (R u84 Z1024 84) 116),(R u116 (R u84 Z1024 84) 116)⟩,⟨Z1611,(R Z5797 u112 112),Z1611,Z1611⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6936,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z333,Z3616,Z7784,Z333⟩,⟨Z1139,(R (R Z5225 u87 87) u96 96),Z1139,Z1139⟩,⟨(R u109 Z1918 109),Z6056,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u116 Z2671 116),Z7128,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4012 u96 96),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1306,(R (R (R Z5546 u87 87) u96 96) u112 112),Z1306,Z1306⟩,⟨Z2055,Z6416,Z2055,Z2055⟩,⟨(R u64 Z2855 64),Z7281,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u78 Z714 78),Z4600,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u84 Z1459 84),(R Z5703 u126 126),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u107 Z2232 107),(R Z6772 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3143 109),Z7417,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3261 u128 128),Z7450,(R u65 Z25 65)⟩,⟨Z764,(R Z4696 u112 112),Z764,Z764⟩,⟨Z1507,(R Z5748 u126 126),Z1507,Z1507⟩,⟨(R u107 Z2270 107),Z6839,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z189,Z3489,Z7650,Z189⟩,⟨Z1068,(R Z4903 u126 126),Z1068,Z1068⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5831 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),Z6978,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z372,Z3708,Z372,Z372⟩,⟨Z1161,(R Z5273 u96 96),Z1161,Z1161⟩,⟨Z1979,Z6182,Z1979,Z1979⟩,⟨Z2748,(R Z7186 u16 16),Z2748,Z2748⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4384 u87 87) u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1327,(R (R Z5584 u87 87) u126 126),Z1327,Z1327⟩,⟨Z2082,Z6512,Z2082,Z2082⟩,⟨(R u113 Z2937 113),(R Z7322 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 Z3278 64),Z7506,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4782 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1530,(R (R Z5766 u96 96) u126 126),Z1530,Z1530⟩,⟨(R u109 Z2314 109),Z6886,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z263,Z3540,Z7693,Z263⟩,⟨Z1101,(R (R Z4989 u90 90) u126 126),Z1101,Z1101⟩,⟨(R u43 Z1789 43),(R Z5856 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),Z7012,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z395,Z3764,Z395,Z395⟩,⟨Z1211,(R Z5308 u126 126),Z1211,Z1211⟩,⟨Z1995,(R Z6270 u16 16),Z1995,Z1995⟩,⟨(R Z2782 u126 126),Z7218,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z614,(R Z4508 u126 126),Z614,Z614⟩,⟨Z1391,(R (R (R Z5615 u90 90) u96 96) u126 126),Z1391,Z1391⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6596,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7343 u16 16),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3339,Z7569,(R u1 Z91 1)⟩,⟨(R Z959 u20 20),(R Z4859 u96 96),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1580,(R (R Z5782 u96 96) u112 112),Z1580,Z1580⟩,⟨(R u45 Z2332 45),(R Z6917 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u78 Z290 78),Z3581,Z7742,(R u78 Z290 78)⟩,⟨Z1124,(R Z5042 u112 112),Z1124,Z1124⟩,⟨(R u116 Z1869 116),Z5978,(R u116 Z1869 116),(R u116 Z1869 116)⟩,⟨(R u116 Z2659 116),(R Z7066 u16 16),(R u116 Z2659 116),(R u116 Z2659 116)⟩⟩,⟨⟨Z455,Z3848,Z455,Z455⟩,⟨Z1255,(R (R (R Z5511 u87 87) u90 90) u96 96),Z1255,Z1255⟩,⟨Z2041,Z6336,Z2041,Z2041⟩,⟨(R Z2835 u87 87),Z7248,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4572 u96 96) u112 112),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1420,(R Z5665 u96 96),Z1420,Z1420⟩,⟨(R u43 Z2213 43),Z6742,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3052,(R Z7377 u16 16),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3412,Z7601,(R Z164 u20 20)⟩,⟨(R u84 Z1029 84),(R Z4884 u112 112),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R (R Z1620 u87 87) u96 96),(R Z5807 u112 112),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u49 Z2490 49),Z6940,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3633,Z7794,(R Z347 u87 87)⟩,⟨Z1144,(R Z5234 u87 87),Z1144,Z1144⟩,⟨(R u109 Z1931 109),Z6068,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u116 Z2675 116),Z7137,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4082 u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1311,(R (R Z5550 u87 87) u96 96),Z1311,Z1311⟩,⟨Z2059,Z6434,Z2059,Z2059⟩,⟨Z2869,(R Z7295 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u78 Z718 78),Z4620,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1487,(R Z5710 u96 96),Z1487,Z1487⟩,⟨(R u107 Z2237 107),Z6782,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3151 109),Z7424,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u64 Z3174 64),Z7432,(R u1 Z7 1)⟩,⟨(R u78 Z723 78),(R Z4656 u112 112),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1494,(R (R Z5715 u96 96) u126 126),Z1494,Z1494⟩,⟨Z2242,Z6806,Z2242,Z2242⟩⟩,⟨⟨(R u84 Z173 84),Z3434,Z7628,(R u84 Z173 84)⟩,⟨(R u116 (R u84 Z1034 84) 116),Z4891,(R u116 (R u84 Z1034 84) 116),(R u116 (R u84 Z1034 84) 116)⟩,⟨Z1630,(R Z5814 u126 126),Z1630,Z1630⟩,⟨(R u49 Z2499 49),Z6960,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3654,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1150,(R (R Z5245 u90 90) u126 126),Z1150,Z1150⟩,⟨Z1956,(R Z6108 u16 16),Z1956,Z1956⟩,⟨(R u113 Z2708 113),Z7143,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4116 u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1316,(R (R Z5567 u87 87) u112 112),Z1316,Z1316⟩,⟨Z2064,Z6456,Z2064,Z2064⟩,⟨(R u116 Z2878 116),(R Z7300 u16 16),(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z3267 64),Z7457,(R u65 Z30 65)⟩,⟨Z775,(R Z4708 u112 112),Z775,Z775⟩,⟨Z1515,(R Z5755 u96 96),Z1515,Z1515⟩,⟨(R u107 Z2278 107),Z6852,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3498,Z7657,(R u65 Z221 65)⟩,⟨(R Z1089 u87 87),(R Z4953 u90 90),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1768,(R Z5843 u112 112),Z1768,Z1768⟩,⟨(R u113 Z2520 113),Z6990,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z382,Z3721,Z382,Z382⟩,⟨Z1166,(R Z5287 u112 112),Z1166,Z1166⟩,⟨Z1984,(R Z6234 u16 16),Z1984,Z1984⟩,⟨Z2757,Z7193,Z2757,Z2757⟩⟩,⟨⟨Z593,(R (R Z4414 u87 87) u126 126),Z593,Z593⟩,⟨Z1360,(R Z5595 u90 90),Z1360,Z1360⟩,⟨Z2094,Z6536,Z2094,Z2094⟩,⟨Z2959,(R Z7329 u16 16),Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 Z3283 64),Z7529,(R u65 Z63 65)⟩,⟨(R Z904 u20 20),(R Z4823 u87 87),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1541,(R Z5771 u96 96),Z1541,Z1541⟩,⟨(R u109 Z2321 109),Z6902,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z273 u14 14),Z3551,Z7702,(R Z273 u14 14)⟩,⟨Z1106,(R Z5012 u96 96),Z1106,Z1106⟩,⟨(R u107 Z1830 107),(R Z5862 u126 126),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2558 113),Z7049,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z401,Z3813,Z401,Z401⟩,⟨(R Z1222 u20 20),(R (R Z5468 u96 96) u112 112),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2020,Z6302,Z2020,Z2020⟩,⟨Z2797,Z7228,Z2797,Z2797⟩⟩,⟨⟨(R u45 Z634 45),(R Z4534 u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1403,(R Z5639 u90 90),Z1403,Z1403⟩,⟨Z2178,Z6719,Z2178,Z2178⟩,⟨(R u43 Z3018 43),(R Z7354 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3359,Z7578,(R u65 Z125 65)⟩,⟨(R Z988 u87 87),(R Z4865 u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1586,(R Z5787 u96 96),Z1586,Z1586⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6923 u16 16),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z309,Z3595,Z7772,Z309⟩,⟨Z1129,(R (R Z5049 u112 112) u126 126),Z1129,Z1129⟩,⟨(R u116 Z1879 116),Z6036,(R u116 Z1879 116),(R u116 Z1879 116)⟩,⟨(R u116 (R u84 Z2664 84) 116),Z7107,(R u116 (R u84 Z2664 84) 116),(R u116 (R u84 Z2664 84) 116)⟩⟩,⟨⟨(R Z484 u14 14),Z3874,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1293,(R (R Z5522 u87 87) u96 96),Z1293,Z1293⟩,⟨Z2048,Z6368,Z2048,Z2048⟩,⟨Z2840,Z7259,Z2840,Z2840⟩⟩,⟨⟨(R u78 Z705 78),(R (R Z4581 u96 96) u126 126),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1432,(R Z5671 u96 96),Z1432,Z1432⟩,⟨(R u43 Z2224 43),Z6762,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3094,Z7402,Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3220 64),Z7438,(R u1 Z18 1)⟩,⟨(R Z748 u16 16),Z4680,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1499,(R Z5736 u126 126),Z1499,Z1499⟩,⟨(R u43 Z2246 43),Z6819,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z178,Z3460,Z7639,Z178⟩,⟨Z1044,(R (R Z4896 u112 112) u126 126),Z1044,Z1044⟩,⟨(R u64 Z1638 64),Z5819,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2508 113),Z6965,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z357,Z3674,Z357,Z357⟩,⟨Z1154,(R Z5258 u96 96),Z1154,Z1154⟩,⟨Z1965,Z6136,Z1965,Z1965⟩,⟨(R u113 Z2718 113),(R Z7173 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4220,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1320,(R (R Z5575 u87 87) u126 126),Z1320,Z1320⟩,⟨Z2068,Z6470,Z2068,Z2068⟩,⟨(R Z2890 u128 128),(R Z7307 u16 16),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z3271 64),Z7466,Z35⟩,⟨Z808,(R Z4722 u126 126),Z808,Z808⟩,⟨Z1519,(R (R Z5759 u96 96) u126 126),Z1519,Z1519⟩,⟨(R u45 Z2301 45),Z6857,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3506,Z7667,(R u65 Z231 65)⟩,⟨(R Z1094 u87 87),(R Z4979 u90 90),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1775,Z5849,Z1775,Z1775⟩,⟨(R u49 Z2529 49),Z6999,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z388,Z3756,Z388,Z388⟩,⟨Z1173,Z5295,Z1173,Z1173⟩,⟨Z1988,(R Z6248 u16 16),Z1988,Z1988⟩,⟨Z2764,Z7198,Z2764,Z2764⟩⟩,⟨⟨Z603,(R (R Z4432 u90 90) u96 96),Z603,Z603⟩,⟨Z1382,(R (R Z5608 u90 90) u96 96),Z1382,Z1382⟩,⟨(R Z2099 u112 112),Z6564,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2968,(R Z7334 u16 16),Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3320,Z7535,(R u65 Z67 65)⟩,⟨(R u84 Z921 84),(R Z4830 u90 90),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1573,(R Z5775 u96 96),Z1573,Z1573⟩,⟨(R u109 Z2325 109),Z6906,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u78 Z281 78),Z3566,Z7721,(R u78 Z281 78)⟩,⟨Z1110,(R Z5018 u96 96),Z1110,Z1110⟩,⟨Z1850,(R (R Z5866 u112 112) u126 126),Z1850,Z1850⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z7056 u16 16),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨Z405,Z3818,Z405,Z405⟩,⟨(R Z1227 u20 20),(R Z5483 u112 112),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2026,Z6310,Z2026,Z2026⟩,⟨Z2815,Z7236,Z2815,Z2815⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4554 u96 96),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1411,(R (R (R Z5645 u90 90) u112 112) u126 126),Z1411,Z1411⟩,⟨Z2200,(R Z6732 u16 16),Z2200,Z2200⟩,⟨(R u107 Z3033 107),(R Z7360 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3378,Z7588,(R u65 Z130 65)⟩,⟨(R u116 (R u84 Z1019 84) 116),Z4869,(R u116 (R u84 Z1019 84) 116),(R u116 (R u84 Z1019 84) 116)⟩,⟨Z1591,Z5792,Z1591,Z1591⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6933,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z328,Z3613,Z7779,Z328⟩,⟨Z1136,(R Z5056 u126 126),Z1136,Z1136⟩,⟨Z1890,Z6050,Z1890,Z1890⟩,⟨(R u116 Z2668 116),Z7116,(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨(R u78 Z496 78),Z3881,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1302 u90 90),(R Z5541 u87 87),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2052,Z6406,Z2052,Z2052⟩,⟨(R u64 Z2848 64),Z7268,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u78 Z711 78),(R Z4588 u96 96),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u84 Z1447 84),(R Z5699 u112 112),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u107 Z2228 107),(R Z6768 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u45 Z3108 45),Z7413,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3255,Z7444,(R u65 Z22 65)⟩,⟨Z753,(R Z4693 u112 112),Z753,Z753⟩,⟨Z1504,(R Z5744 u112 112),Z1504,Z1504⟩,⟨(R u43 Z2250 43),Z6830,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z185,Z3465,Z7646,Z185⟩,⟨Z1064,Z4900,Z1064,Z1064⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5828 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2512 113),Z6972,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z365,Z3688,Z365,Z365⟩,⟨Z1158,(R Z5269 u96 96),Z1158,Z1158⟩,⟨Z1973,(R Z6172 u16 16),Z1973,Z1973⟩,⟨(R u113 Z2726 113),(R Z7178 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z579,(R Z4248 u126 126),Z579,Z579⟩,⟨Z1324,(R (R Z5580 u87 87) u112 112),Z1324,Z1324⟩,⟨Z2078,Z6494,Z2078,Z2078⟩,⟨(R u113 Z2924 113),(R Z7316 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 Z3275 64),Z7484,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4774 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1524,(R (R Z5763 u96 96) u112 112),Z1524,Z1524⟩,⟨(R u45 Z2310 45),Z6872,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3524,Z7688,(R u65 Z239 65)⟩,⟨Z1098,(R (R Z4986 u90 90) u112 112),Z1098,Z1098⟩,⟨Z1781,(R Z5853 u112 112),Z1781,Z1781⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7005,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z392,Z3761,Z392,Z392⟩,⟨Z1205,(R Z5303 u112 112),Z1205,Z1205⟩,⟨Z1992,(R Z6256 u16 16),Z1992,Z1992⟩,⟨Z2776,Z7215,Z2776,Z2776⟩⟩,⟨⟨Z610,(R Z4468 u90 90),Z610,Z610⟩,⟨Z1388,(R (R (R Z5612 u90 90) u96 96) u112 112),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6588,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2994 u90 90) u126 126),(R Z7339 u16 16),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3326,Z7561,(R u65 Z71 65)⟩,⟨Z953,(R Z4849 u96 96),Z953,Z953⟩,⟨Z1577,(R (R Z5779 u96 96) u112 112),Z1577,Z1577⟩,⟨Z2329,Z6910,Z2329,Z2329⟩⟩,⟨⟨(R u78 Z287 78),Z3574,Z7737,(R u78 Z287 78)⟩,⟨Z1114,(R Z5027 u126 126),Z1114,Z1114⟩,⟨(R Z1863 u52 52),Z5870,(R Z1863 u52 52),(R Z1863 u52 52)⟩,⟨(R u113 Z2614 113),(R Z7062 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3829,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1246 84),(R (R Z5501 u112 112) u126 126),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2034,Z6326,Z2034,Z2034⟩,⟨Z2821,Z7242,Z2821,Z2821⟩⟩,⟨⟨(R u109 Z660 109),(R Z4566 u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1416,(R Z5653 u96 96),Z1416,Z1416⟩,⟨Z2204,Z6737,Z2204,Z2204⟩,⟨(R u107 Z3042 107),(R Z7367 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨Z152,Z3394,Z7597,Z152⟩,⟨(R u116 (R u84 Z1025 84) 116),(R Z4878 u112 112),(R u116 (R u84 Z1025 84) 116),(R u116 (R u84 Z1025 84) 116)⟩,⟨Z1614,Z5798,Z1614,Z1614⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6937,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z335,Z3618,Z7785,Z335⟩,⟨Z1140,(R (R Z5230 u87 87) u112 112),Z1140,Z1140⟩,⟨(R u109 Z1924 109),Z6058,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u116 (R u84 Z2672 84) 116),Z7131,(R u116 (R u84 Z2672 84) 116),(R u116 (R u84 Z2672 84) 116)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4032 u112 112),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1308,(R (R Z5547 u87 87) u96 96),Z1308,Z1308⟩,⟨Z2056,Z6418,Z2056,Z2056⟩,⟨(R u64 Z2860 64),Z7288,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4604 u112 112),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R (R Z1462 u90 90) u96 96),(R Z5705 u126 126),(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨(R u107 Z2233 107),(R Z6773 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3145 109),Z7419,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3262 u128 128),Z7451,(R u65 Z26 65)⟩,⟨Z767,(R Z4698 u112 112),Z767,Z767⟩,⟨Z1509,(R Z5750 u126 126),Z1509,Z1509⟩,⟨(R u107 Z2271 107),Z6842,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z194,Z3491,Z7652,Z194⟩,⟨Z1076,(R Z4924 u90 90),Z1076,Z1076⟩,⟨Z1731,(R Z5833 u126 126),Z1731,Z1731⟩,⟨(R u113 Z2516 113),Z6980,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3713,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1162,(R Z5274 u96 96),Z1162,Z1162⟩,⟨Z1980,Z6186,Z1980,Z1980⟩,⟨Z2749,Z7189,Z2749,Z2749⟩⟩,⟨⟨Z589,(R Z4388 u87 87),Z589,Z589⟩,⟨Z1328,(R Z5585 u87 87),Z1328,Z1328⟩,⟨Z2085,Z6520,Z2085,Z2085⟩,⟨Z2942,(R Z7323 u16 16),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 Z3279 64),Z7512,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4813 u87 87) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1532,(R Z5767 u96 96),Z1532,Z1532⟩,⟨(R u109 Z2315 109),Z6889,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z268 u14 14),Z3542,Z7694,(R Z268 u14 14)⟩,⟨Z1102,(R Z4992 u96 96),Z1102,Z1102⟩,⟨(R u107 Z1815 107),Z5857,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),Z7023,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z396,Z3767,Z396,Z396⟩,⟨Z1215,(R Z5310 u126 126),Z1215,Z1215⟩,⟨Z1996,(R Z6278 u16 16),Z1996,Z1996⟩,⟨(R Z2784 u126 126),Z7221,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z615,(R Z4514 u96 96),Z615,Z615⟩,⟨Z1392,(R (R Z5616 u90 90) u96 96),Z1392,Z1392⟩,⟨Z2155,Z6630,Z2155,Z2155⟩,⟨(R (R Z2998 u90 90) u126 126),(R Z7344 u16 16),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3351,Z7571,(R u1 Z100 1)⟩,⟨(R Z960 u20 20),(R Z4861 u96 96),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1581,(R Z5783 u96 96),Z1581,Z1581⟩,⟨(R u45 Z2334 45),(R Z6919 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u78 Z293 78),Z3585,Z7755,(R u78 Z293 78)⟩,⟨Z1125,Z5044,Z1125,Z1125⟩,⟨(R u116 Z1873 116),Z5994,(R u116 Z1873 116),(R u116 Z1873 116)⟩,⟨(R u116 Z2660 116),Z7073,(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,⟨Z1266,(R (R Z5517 u87 87) u90 90),Z1266,Z1266⟩,⟨Z2043,Z6342,Z2043,Z2043⟩,⟨(R Z2836 u87 87),Z7251,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4574 u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1423,(R (R Z5667 u96 96) u112 112),Z1423,Z1423⟩,⟨(R u43 Z2214 43),Z6749,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u64 Z3065 64),(R Z7379 u16 16),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3417,Z7602,(R Z165 u20 20)⟩,⟨(R u116 (R u84 Z1030 84) 116),Z4885,(R u116 (R u84 Z1030 84) 116),(R u116 (R u84 Z1030 84) 116)⟩,⟨(R (R Z1622 u87 87) u96 96),(R Z5808 u112 112),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u49 Z2491 49),Z6942,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z348,Z3635,Z7797,Z348⟩,⟨Z1145,(R (R Z5237 u90 90) u96 96),Z1145,Z1145⟩,⟨(R u109 Z1936 109),Z6086,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2681,Z7138,Z2681,Z2681⟩⟩,⟨⟨(R u43 Z531 43),(R Z4084 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1312,(R Z5551 u87 87),Z1312,Z1312⟩,⟨Z2060,Z6436,Z2060,Z2060⟩,⟨Z2870,(R Z7296 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R u78 Z719 78),Z4624,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1488,(R Z5711 u96 96),Z1488,Z1488⟩,⟨(R u107 Z2238 107),Z6784,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3153 u126 126),Z7425,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3176,Z7434,(R u1 Z8 1)⟩,⟨Z724,(R Z4666 u126 126),Z724,Z724⟩,⟨Z1496,(R Z5716 u96 96),Z1496,Z1496⟩,⟨(R u43 Z2243 43),Z6809,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z174,Z3436,Z7633,Z174⟩,⟨(R u116 (R u84 Z1035 84) 116),(R Z4892 u126 126),(R u116 (R u84 Z1035 84) 116),(R u116 (R u84 Z1035 84) 116)⟩,⟨(R u64 Z1632 64),Z5815,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2505 49),Z6961,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z353,Z3656,Z353,Z353⟩,⟨Z1151,Z5247,Z1151,Z1151⟩,⟨Z1959,Z6112,Z1959,Z1959⟩,⟨(R u113 Z2712 113),Z7152,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4120,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1317,(R Z5569 u87 87),Z1317,Z1317⟩,⟨Z2065,Z6458,Z2065,Z2065⟩,⟨(R u116 Z2879 116),(R Z7301 u16 16),(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3268 64),Z7458,(R u65 Z31 65)⟩,⟨Z776,(R Z4714 u126 126),Z776,Z776⟩,⟨Z1516,(R (R Z5756 u96 96) u112 112),Z1516,Z1516⟩,⟨(R Z2294 u112 112),Z6853,(R Z2294 u112 112),(R Z2294 u112 112)⟩⟩,⟨⟨(R u65 Z225 65),Z3500,Z7658,(R u65 Z225 65)⟩,⟨(R Z1090 u87 87),(R (R Z4969 u87 87) u96 96),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1769,(R Z5844 u112 112),Z1769,Z1769⟩,⟨(R u113 Z2521 113),Z6992,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z383,Z3722,Z383,Z383⟩,⟨Z1167,Z5288,Z1167,Z1167⟩,⟨Z1985,(R Z6236 u16 16),Z1985,Z1985⟩,⟨Z2758,Z7194,Z2758,Z2758⟩⟩,⟨⟨Z594,(R (R Z4416 u87 87) u126 126),Z594,Z594⟩,⟨Z1362,(R (R Z5596 u90 90) u126 126),Z1362,Z1362⟩,⟨(R Z2096 u112 112),Z6548,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2962,(R Z7330 u16 16),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u64 Z3284 64),Z7531,(R u65 Z64 65)⟩,⟨(R Z905 u20 20),(R (R Z4824 u87 87) u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u78 Z1553 78),(R (R Z5772 u96 96) u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2322 109),Z6903,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u78 Z275 78),Z3553,Z7703,(R u78 Z275 78)⟩,⟨Z1107,(R Z5014 u96 96),Z1107,Z1107⟩,⟨Z1833,(R Z5863 u112 112),Z1833,Z1833⟩,⟨Z2575,(R Z7053 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z402,Z3814,Z402,Z402⟩,⟨(R Z1223 u20 20),(R Z5469 u96 96),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2021,Z6304,Z2021,Z2021⟩,⟨Z2808,Z7229,Z2808,Z2808⟩⟩,⟨⟨(R u45 Z637 45),(R Z4536 u112 112),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1404,(R Z5640 u90 90),Z1404,Z1404⟩,⟨Z2195,Z6722,Z2195,Z2195⟩,⟨(R u43 Z3019 43),(R Z7356 u16 16),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3372,Z7582,(R u65 Z126 65)⟩,⟨(R u84 Z1016 84),(R (R Z4866 u96 96) u126 126),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1587,(R (R Z5788 u96 96) u126 126),Z1587,Z1587⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6926 u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z310,Z3596,Z7773,Z310⟩,⟨Z1130,(R Z5050 u112 112),Z1130,Z1130⟩,⟨(R u116 Z1880 116),(R Z6040 u16 16),(R u116 Z1880 116),(R u116 Z1880 116)⟩,⟨(R u116 Z2665 116),Z7108,(R u116 Z2665 116),(R u116 Z2665 116)⟩⟩,⟨⟨(R Z485 u14 14),Z3875,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1296,(R (R Z5530 u87 87) u126 126),Z1296,Z1296⟩,⟨Z2049,Z6394,Z2049,Z2049⟩,⟨(R u64 Z2842 64),Z7261,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u78 Z708 78),(R (R Z4582 u96 96) u126 126),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R Z1434 u20 20),(R Z5678 u126 126),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u43 Z2225 43),(R Z6764 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u116 Z3098 116),Z7405,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3237,Z7440,(R u65 Z19 65)⟩,⟨(R Z749 u16 16),(R Z4686 u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1500,(R Z5741 u126 126),Z1500,Z1500⟩,⟨(R u43 Z2247 43),Z6820,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u84 Z179 84),Z3462,Z7641,(R u84 Z179 84)⟩,⟨Z1056,(R Z4897 u112 112),Z1056,Z1056⟩,⟨(R u64 Z1640 64),Z5820,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2509 113),Z6967,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z359,Z3680,Z359,Z359⟩,⟨Z1155,(R Z5266 u126 126),Z1155,Z1155⟩,⟨Z1967,Z6156,Z1967,Z1967⟩,⟨(R u113 Z2719 113),(R Z7175 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4224,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1321,(R (R Z5577 u87 87) u112 112),Z1321,Z1321⟩,⟨Z2069,Z6478,Z2069,Z2069⟩,⟨Z2893,(R Z7308 u16 16),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 Z3272 64),Z7470,(R u1 Z36 1)⟩,⟨(R u78 Z814 78),(R Z4724 u126 126),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1520,(R Z5760 u96 96),Z1520,Z1520⟩,⟨(R u45 Z2306 45),Z6863,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3517,Z7669,(R u65 Z232 65)⟩,⟨Z1095,(R (R Z4981 u90 90) u96 96),Z1095,Z1095⟩,⟨Z1778,(R Z5850 u126 126),Z1778,Z1778⟩,⟨(R u49 Z2531 49),Z7001,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z389,Z3758,Z389,Z389⟩,⟨Z1201,(R Z5296 u126 126),Z1201,Z1201⟩,⟨Z1989,(R Z6250 u16 16),Z1989,Z1989⟩,⟨Z2770,Z7200,Z2770,Z2770⟩⟩,⟨⟨Z604,(R Z4436 u90 90),Z604,Z604⟩,⟨Z1383,(R (R Z5609 u90 90) u96 96),Z1383,Z1383⟩,⟨(R Z2100 u112 112),Z6574,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2971,(R Z7335 u16 16),Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3322,Z7536,(R u65 Z68 65)⟩,⟨(R u84 Z922 84),(R (R Z4833 u90 90) u112 112),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1574,(R Z5776 u96 96),Z1574,Z1574⟩,⟨(R u109 Z2326 109),Z6907,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u78 Z282 78),Z3569,Z7728,(R u78 Z282 78)⟩,⟨Z1111,(R (R Z5019 u96 96) u126 126),Z1111,Z1111⟩,⟨(R Z1858 u52 52),(R Z5867 u112 112),(R Z1858 u52 52),(R Z1858 u52 52)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z7057 u16 16),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z406,Z3821,Z406,Z406⟩,⟨(R u84 Z1239 84),Z5495,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2028,Z6312,Z2028,Z2028⟩,⟨Z2816,Z7238,Z2816,Z2816⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4556 u96 96),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1412,(R Z5647 u90 90),Z1412,Z1412⟩,⟨Z2201,Z6733,Z2201,Z2201⟩,⟨(R u107 Z3035 107),(R Z7363 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨Z139,Z3380,Z7591,Z139⟩,⟨(R u84 Z1020 84),(R Z4871 u112 112),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1592,Z5793,Z1592,Z1592⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6934,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z330,Z3614,Z7780,Z330⟩,⟨Z1137,(R Z5223 u87 87),Z1137,Z1137⟩,⟨(R u45 Z1892 45),Z6052,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u116 (R u84 Z2669 84) 116),Z7118,(R u116 (R u84 Z2669 84) 116),(R u116 (R u84 Z2669 84) 116)⟩⟩,⟨⟨(R u78 Z498 78),Z3885,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1304 u90 90),(R (R Z5544 u87 87) u96 96),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2053,Z6410,Z2053,Z2053⟩,⟨(R u64 Z2849 64),Z7270,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u78 Z712 78),Z4592,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u84 Z1448 84),(R (R Z5700 u112 112) u126 126),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u107 Z2229 107),(R Z6769 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u45 Z3115 45),Z7414,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3258 u128 128),Z7447,(R u65 Z23 65)⟩,⟨Z756,(R Z4694 u112 112),Z756,Z756⟩,⟨Z1505,(R (R Z5745 u112 112) u126 126),Z1505,Z1505⟩,⟨(R u43 Z2251 43),Z6833,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u84 Z186 84),Z3467,Z7648,(R u84 Z186 84)⟩,⟨Z1065,(R Z4901 u126 126),Z1065,Z1065⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5829 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),Z6973,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z366,Z3691,Z366,Z366⟩,⟨Z1159,(R Z5270 u96 96),Z1159,Z1159⟩,⟨Z1975,Z6174,Z1975,Z1975⟩,⟨Z2731,(R Z7179 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R Z586 u16 16),Z4252,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1325,(R Z5581 u87 87),Z1325,Z1325⟩,⟨Z2079,Z6496,Z2079,Z2079⟩,⟨(R u113 Z2928 113),(R Z7317 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 Z3276 64),Z7492,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4779 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1526,(R Z5764 u96 96),Z1526,Z1526⟩,⟨(R u45 Z2311 45),Z6884,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z244,Z3525,Z7689,Z244⟩,⟨Z1099,(R Z4987 u90 90),Z1099,Z1099⟩,⟨Z1782,(R Z5854 u112 112),Z1782,Z1782⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7006,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z393,Z3762,Z393,Z393⟩,⟨Z1209,(R Z5304 u112 112),Z1209,Z1209⟩,⟨Z1993,(R Z6258 u16 16),Z1993,Z1993⟩,⟨Z2779,Z7216,Z2779,Z2779⟩⟩,⟨⟨Z612,(R Z4476 u96 96),Z612,Z612⟩,⟨Z1389,(R (R Z5613 u90 90) u96 96),Z1389,Z1389⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6590,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2995 u90 90) u126 126),(R Z7340 u16 16),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨Z88,Z3327,Z7567,Z88⟩,⟨(R Z957 u20 20),Z4855,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1578,(R (R Z5780 u96 96) u112 112),Z1578,Z1578⟩,⟨(R u45 Z2330 45),Z6913,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u78 Z288 78),Z3575,Z7738,(R u78 Z288 78)⟩,⟨Z1115,(R Z5034 u126 126),Z1115,Z1115⟩,⟨(R u116 Z1866 116),(R Z5871 u126 126),(R u116 Z1866 116),(R u116 Z1866 116)⟩,⟨(R u113 Z2616 113),(R Z7064 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3830,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1251 u87 87) u96 96),(R Z5504 u126 126),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨Z2035,Z6328,Z2035,Z2035⟩,⟨Z2827,Z7244,Z2827,Z2827⟩⟩,⟨⟨(R u109 Z663 109),(R Z4568 u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1417,Z5662,Z1417,Z1417⟩,⟨Z2206,Z6739,Z2206,Z2206⟩,⟨(R u107 Z3044 107),(R Z7368 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z159,Z3395,Z7598,Z159⟩,⟨(R u84 Z1026 84),Z4879,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1617,(R Z5800 u126 126),Z1617,Z1617⟩,⟨(R u64 Z2452 64),Z6938,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z341,Z3619,Z7791,Z341⟩,⟨Z1142,(R Z5232 u87 87),Z1142,Z1142⟩,⟨(R u109 Z1925 109),Z6060,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u116 (R u84 Z2673 84) 116),Z7133,(R u116 (R u84 Z2673 84) 116),(R u116 (R u84 Z2673 84) 116)⟩⟩,⟨⟨Z512,Z4036,Z512,Z512⟩,⟨Z1309,(R (R Z5548 u87 87) u96 96),Z1309,Z1309⟩,⟨Z2057,Z6422,Z2057,Z2057⟩,⟨(R Z2863 u52 52),(R Z7293 u16 16),(R Z2863 u52 52),(R Z2863 u52 52)⟩⟩,⟨⟨(R u78 Z716 78),Z4608,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1466,(R Z5707 u126 126),Z1466,Z1466⟩,⟨(R u107 Z2234 107),(R Z6775 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3147 109),Z7421,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3263,Z7453,(R u65 Z27 65)⟩,⟨Z772,(R Z4700 u112 112),Z772,Z772⟩,⟨Z1510,Z5751,Z1510,Z1510⟩,⟨(R u107 Z2272 107),Z6848,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3493,Z7653,(R u1 Z195 1)⟩,⟨Z1077,(R Z4932 u112 112),Z1077,Z1077⟩,⟨Z1742,(R Z5835 u126 126),Z1742,Z1742⟩,⟨(R u113 Z2517 113),Z6982,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3715,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1163,(R (R Z5275 u96 96) u126 126),Z1163,Z1163⟩,⟨Z1981,Z6188,Z1981,Z1981⟩,⟨Z2750,Z7190,Z2750,Z2750⟩⟩,⟨⟨(R Z590 u16 16),(R Z4392 u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1329,(R (R Z5586 u87 87) u126 126),Z1329,Z1329⟩,⟨Z2087,Z6526,Z2087,Z2087⟩,⟨Z2946,(R Z7325 u16 16),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 Z3280 64),Z7522,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4816 u87 87) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1534,(R Z5768 u96 96),Z1534,Z1534⟩,⟨(R u109 Z2316 109),Z6890,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z270,Z3545,Z7695,Z270⟩,⟨Z1103,Z4999,Z1103,Z1103⟩,⟨(R u107 Z1819 107),(R Z5858 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2555 113),Z7032,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z397,Z3774,Z397,Z397⟩,⟨Z1216,(R (R Z5418 u87 87) u90 90),Z1216,Z1216⟩,⟨Z2006,(R Z6280 u16 16),Z2006,Z2006⟩,⟨(R Z2785 u126 126),Z7223,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z616,(R Z4516 u96 96),Z616,Z616⟩,⟨Z1397,(R Z5629 u90 90),Z1397,Z1397⟩,⟨Z2175,Z6696,Z2175,Z2175⟩,⟨Z2999,(R Z7347 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3352,Z7572,(R u65 Z115 65)⟩,⟨(R u84 Z970 84),(R Z4862 u96 96),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1582,(R (R Z5784 u96 96) u126 126),Z1582,Z1582⟩,⟨(R u45 Z2335 45),(R Z6920 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z296,Z3589,Z7757,Z296⟩,⟨Z1126,(R Z5045 u126 126),Z1126,Z1126⟩,⟨(R u116 Z1875 116),Z6006,(R u116 Z1875 116),(R u116 Z1875 116)⟩,⟨(R u116 (R u84 Z2661 84) 116),Z7086,(R u116 (R u84 Z2661 84) 116),(R u116 (R u84 Z2661 84) 116)⟩⟩,⟨⟨Z475,Z3861,Z475,Z475⟩,⟨Z1275,(R (R Z5518 u87 87) u90 90),Z1275,Z1275⟩,⟨Z2044,Z6344,Z2044,Z2044⟩,⟨(R Z2837 u87 87),Z7253,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4576 u96 96),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1425,(R Z5668 u96 96),Z1425,Z1425⟩,⟨(R u43 Z2216 43),Z6753,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u116 Z3080 116),(R Z7384 u16 16),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3418,Z7603,(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1031 84) 116),Z4886,(R u116 (R u84 Z1031 84) 116),(R u116 (R u84 Z1031 84) 116)⟩,⟨(R (R Z1623 u87 87) u96 96),(R (R Z5809 u112 112) u126 126),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u49 Z2492 49),Z6944,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3639,Z7819,(R Z349 u87 87)⟩,⟨Z1146,(R Z5238 u90 90),Z1146,Z1146⟩,⟨Z1939,Z6088,Z1939,Z1939⟩,⟨(R u49 Z2682 49),Z7139,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z542 107),Z4088,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1313,(R Z5556 u87 87),Z1313,Z1313⟩,⟨Z2061,Z6438,Z2061,Z2061⟩,⟨(R u116 Z2872 116),(R Z7297 u16 16),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R u78 Z720 78),(R Z4632 u112 112),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1489,(R (R Z5712 u96 96) u112 112),Z1489,Z1489⟩,⟨(R u107 Z2239 107),Z6791,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 Z3169 64),Z7426,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32924 ok32924)
