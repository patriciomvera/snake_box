import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s19904 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10940039198) (lf 155655) (lf 155655)) (node (lf 16040583335) (lf 131954281152576) (lf 16040583335) (lf 16040583335)) (lf 1728707) (lf 2023655)) (node (node (lf 1400971) (lf 16107724912) (lf 1400971) (lf 1400971)) (node (lf 106115288604825) (lf 15839420524) (lf 106115288604825) (lf 106115288604825)) (lf 8389369941) (lf 9445881521099733975230)) (node (node (lf 31337759285257) (lf 837764098355052588) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575601) (lf 1044928579017981972) (lf 12953575601) (lf 12953575601)) (lf 7449927719) (lf 3227955)) (node (node (lf 31339370061861) (lf 9371810767442782191646) (lf 31339370061861) (lf 31339370061861)) (node (lf 59929625468997) (lf 6494001601647080685604) (lf 59929625468997) (lf 59929625468997)) (lf 16175194319) (lf 3457393))) (node (node (node (lf 1409359877) (lf 11274616867) (lf 1409359877) (lf 1409359877)) (node (lf 16174686377) (lf 138552290541646) (lf 16174686377) (lf 16174686377)) (lf 974919) (lf 17248755897)) (node (node (lf 43432789794827) (lf 900827140340645946) (lf 43432789794827) (lf 43432789794827)) (node (lf 1581243) (lf 950363986925699122) (lf 1581243) (lf 1581243)) (lf 1153045214564909264) (lf 9482770506746634698944)) (node (node (lf 10551960982613777399830) (lf 918839886764146752) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115941660810297348) (lf 96768163708966) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16175145189) (lf 3522881)) (node (node (lf 128105521160359) (lf 100067101294636) (lf 128105521160359) (lf 128105521160359)) (node (lf 43435743043599) (lf 8560145024297365651492) (lf 43435743043599) (lf 43435743043599)) (lf 13577312605488510795824) (lf 3416479))) (node (node (node (lf 9597689991) (lf 837764099630121004) (lf 9597689991) (lf 9597689991)) (node (lf 1089971177395601554) (lf 9298086854736732602422) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 2023575) (lf 16980599027)) (node (node (lf 11879456911) (lf 927851487487967304) (lf 11879456911) (lf 11879456911)) (node (lf 34638576148511) (lf 107761266884616) (lf 34638576148511) (lf 34638576148511)) (lf 1990891) (lf 3293455)) (node (node (lf 1466531) (lf 112160387203096) (lf 1466531) (lf 1466531)) (node (lf 8486430125394151096454) (lf 17181261866) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16846282987) (lf 3391829)) (node (node (lf 1400875) (lf 7600959372857044434988) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 8560118005998136262698) (lf 53331750412361) (lf 53331750412361)) (lf 9445818464107209818288) (lf 107213659177000))) (node (node (node (lf 84122371432581) (lf 13087752250) (lf 84122371432581) (lf 84122371432581)) (node (lf 9076653869361651925158) (lf 1826836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14564270233) (lf 16980599029)) (node (node (lf 1237015) (lf 1144030866671910996) (lf 1237015) (lf 1237015)) (node (lf 17114325179) (lf 1153025967338799112) (lf 17114325179) (lf 17114325179)) (lf 7852564517) (lf 3309861)) (node (node (lf 12282290311) (lf 102265185058846) (lf 12282290311) (lf 12282290311)) (node (lf 128107668906121) (lf 17181376568) (lf 128107668906121) (lf 128107668906121)) (lf 9298240007368016167084) (lf 3195235)) (node (node (lf 11879686309) (lf 131953610063926) (lf 11879686309) (lf 11879686309)) (node (lf 132505178579145) (lf 8707718984583891894322) (lf 132505178579145) (lf 132505178579145)) (lf 16980549875) (lf 878296495538143256)))) (node (node (node (node (lf 1204357) (lf 878301993499017246) (lf 1204357) (lf 1204357)) (node (lf 1071961176731369614) (lf 113263120072776) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 64327135043605) (lf 17114783927)) (node (node (lf 1187979) (lf 17047249022) (lf 1187979) (lf 1187979)) (node (lf 864792845495894168) (lf 2097363) (lf 864792845495894168) (lf 864792845495894168)) (lf 1040479) (lf 17249067261)) (node (node (lf 119309428007049) (lf 12483428410) (lf 119309428007049) (lf 119309428007049)) (node (lf 17248559281) (lf 96768029491236) (lf 17248559281) (lf 17248559281)) (lf 15503777959) (lf 3359031)) (node (node (lf 57728185999397) (lf 94569274638376) (lf 57728185999397) (lf 57728185999397)) (node (lf 12249124504285802504266) (lf 6567806592340562624548) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 9372026984762366017742) (lf 3178869))) (node (node (node (lf 4630683653) (lf 878304193193394216) (lf 4630683653) (lf 4630683653)) (node (lf 132504104607913) (lf 138552693194836) (lf 132504104607913) (lf 132504104607913)) (lf 1827033) (lf 1153056760913395896)) (node (node (lf 9731956875) (lf 1080966176089964602) (lf 9731956875) (lf 9731956875)) (node (lf 2072763) (lf 1098994320306765886) (lf 2072763) (lf 2072763)) (lf 843877) (lf 3260675)) (node (node (lf 105014031999119) (lf 6346391613663047041048) (lf 105014031999119) (lf 105014031999119)) (node (lf 125908377215173) (lf 134151559610406) (lf 125908377215173) (lf 125908377215173)) (lf 16175145129) (lf 3227973)) (node (node (lf 128104984289445) (lf 112161729380396) (lf 128104984289445) (lf 128104984289445)) (node (lf 100948774286038799349235726) (lf 8560172045895129923620) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 141303419363565) (lf 3408255))) (node (node (node (lf 11208417415) (lf 927848737165393964) (lf 11208417415) (lf 11208417415)) (node (lf 31339772796967) (lf 9298239979323086733370) (lf 31339772796967) (lf 31339772796967)) (lf 5973385289) (lf 17114816747)) (node (node (lf 14026940553) (lf 1135017070347386952) (lf 14026940553) (lf 14026940553)) (node (lf 12953575611) (lf 17180983304) (lf 12953575611) (lf 12953575611)) (lf 1990819) (lf 3326229)) (node (node (lf 774711505958748292) (lf 131951596797976) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 57729259970569) (lf 114361021104176) (lf 57729259970569) (lf 57729259970569)) (lf 15772246187) (lf 3359067)) (node (node (lf 10994736881380117200906) (lf 7822338316140471222316) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62127843418185) (lf 7674728333653995716650) (lf 62127843418185) (lf 62127843418185)) (lf 111830139851395719213236274) (lf 107214598701110))) (node (node (node (lf 110512261177481) (lf 13087801408) (lf 110512261177481) (lf 110512261177481)) (node (lf 9076653868811560468630) (lf 11006631972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 761883) (lf 1153060609606975724)) (node (node (lf 3691241495) (lf 1135039060579942512) (lf 3691241495) (lf 3691241495)) (node (lf 140200551833759) (lf 93468018163726) (lf 140200551833759) (lf 140200551833759)) (lf 15638241477) (lf 3309863)) (node (node (lf 8486322021408760414342) (lf 113260301500446) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8560262138234951729288) (lf 114362363281476) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1957999) (lf 3211625)) (node (node (lf 15906218149) (lf 109963645616186) (lf 15906218149) (lf 15906218149)) (node (lf 132505178579089) (lf 1153049060707205182) (lf 132505178579089) (lf 132505178579089)) (lf 16980549845) (lf 878304192119652376)))) (node (node (node (node (lf 1335431) (lf 918841536971112478) (lf 1335431) (lf 1335431)) (node (lf 35737416605737) (lf 139651399532616) (lf 35737416605737) (lf 35737416605737)) (lf 118761551708356) (lf 17249001657)) (node (node (lf 13758505093) (lf 918841538581725238) (lf 13758505093) (lf 13758505093)) (node (lf 11585104751532957909018) (lf 950373881590972452) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 2089183) (lf 17249067201)) (node (node (lf 972878684850667656) (lf 13825605710) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1614019) (lf 107763145932836) (lf 1614019) (lf 1614019)) (lf 13282160193960349040680) (lf 3391803)) (node (node (lf 57727649128457) (lf 112161460944936) (lf 57727649128457) (lf 57727649128457)) (node (lf 15906480331) (lf 6789194542823244169252) (lf 15906480331) (lf 15906480331)) (lf 62129856946225) (lf 3309941))) (node (node (node (lf 13221568645) (lf 954870334661230632) (lf 13221568645) (lf 13221568645)) (node (lf 1466419) (lf 139653010145376) (lf 1466419) (lf 1466419)) (lf 1728711) (lf 2056315)) (node (node (lf 113810124972175) (lf 900827140743299136) (lf 113810124972175) (lf 113810124972175)) (node (lf 138551351525548) (lf 1062972121565462608) (lf 138551351525548) (lf 138551351525548)) (lf 1925349) (lf 3350935)) (node (node (lf 999903581552427150) (lf 6715389545532692463640) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8412634141899923931268) (lf 101166478721066) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449976939) (lf 3408201)) (node (node (lf 101716705222793) (lf 131952938975276) (lf 101716705222793) (lf 101716705222793)) (node (lf 8191291231262545068174) (lf 8560118003799113007142) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507057856689) (lf 3539327))) (node (node (node (lf 40134926082057) (lf 1144021519279570988) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015777091763) (lf 9298086864632337252424) (lf 105015777091763) (lf 105015777091763)) (lf 15101272277) (lf 9372081034555501134010)) (node (node (lf 3422724115) (lf 1080976073842098252) (lf 3422724115) (lf 3422724115)) (node (lf 140200686117047) (lf 8560027915313891016712) (lf 140200686117047) (lf 140200686117047)) (lf 7315726437) (lf 3359007)) (node (node (lf 1026915284114751620) (lf 8855355973274968883224) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485877768) (lf 17181311024) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 62129722466349) (lf 3375457)) (node (node (lf 1417261) (lf 8855364991469339918380) (lf 1417261) (lf 1417261)) (node (lf 114912858317001) (lf 7010591507102250238000) (lf 114912858317001) (lf 114912858317001)) (lf 9224480056519836713138) (lf 112163273441356))) (node (node (node (lf 7379454313395251101828) (lf 13826023502) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31339772715033) (lf 14161412144) (lf 31339772715033) (lf 31339772715033)) (lf 1007643) (lf 14093884496544902529118)) (node (node (lf 12282175639) (lf 774702708455473176) (lf 12282175639) (lf 12282175639)) (node (lf 35738356228145) (lf 11140382740) (lf 35738356228145) (lf 35738356228145)) (lf 15906676901) (lf 3244331)) (node (node (lf 22542605918217) (lf 138549069316126) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302231115) (lf 127557308317776) (lf 5302231115) (lf 5302231115)) (lf 13503584177088541573222) (lf 3178861)) (node (node (lf 11879637135) (lf 131953878499386) (lf 11879637135) (lf 11879637135)) (node (lf 132506252353681) (lf 9003074071839315427408) (lf 132506252353681) (lf 132506252353681)) (lf 2023543) (lf 954870333587488792)))) (node (node (node (node (lf 1597579) (lf 1080971123556745246) (lf 1597579) (lf 1597579)) (node (lf 1369155862660481064) (lf 138552156323916) (lf 1369155862660481064) (lf 1369155862660481064)) (lf 974937) (lf 16443580633)) (node (node (lf 1679493) (lf 1080971125167358006) (lf 1679493) (lf 1679493)) (node (lf 16845889723) (lf 950360688256548912) (lf 16845889723) (lf 16845889723)) (lf 12986944728738600517712) (lf 17249050817)) (node (node (lf 2080595979) (lf 16912613500) (lf 2080595979) (lf 2080595979)) (node (lf 46734412161093) (lf 130852890460196) (lf 46734412161093) (lf 46734412161093)) (lf 13282160193960214593576) (lf 3408193)) (node (node (lf 92919941079177) (lf 131952670539816) (lf 92919941079177) (lf 92919941079177)) (node (lf 1062963875027697860) (lf 8707664933691781955620) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 62129722499121) (lf 3187075))) (node (node (node (lf 1105927) (lf 11544059948) (lf 1105927) (lf 1105927)) (node (lf 102816619585683) (lf 9297996782744185028662) (lf 102816619585683) (lf 102816619585683)) (lf 2023647) (lf 8389615675)) (node (node (lf 113810124955783) (lf 1080971125838446656) (lf 113810124955783) (lf 113810124955783)) (node (lf 69823350956091) (lf 90169080578056) (lf 69823350956091) (lf 69823350956091)) (lf 1925351) (lf 3293449)) (node (node (lf 417827) (lf 100065759117336) (lf 417827) (lf 417827)) (node (lf 5302198343) (lf 127554758180906) (lf 5302198343) (lf 5302198343)) (lf 16040960235) (lf 3490125)) (node (node (lf 8560118009301034123428) (lf 7379535393577343860780) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1712209) (lf 6567833617236861780010) (lf 1712209) (lf 1712209)) (lf 141303419117745) (lf 107214597963811))) (node (node (node (lf 79791760605869319544422404) (lf 13087719478) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 135802505339063) (lf 1004392885984198664) (lf 135802505339063) (lf 135802505339063)) (lf 15101272265) (lf 1711436586065756252)) (node (node (lf 46730922074117) (lf 1008922877850550356) (lf 46730922074117) (lf 46730922074117)) (node (lf 12819325111) (lf 8560081958509419560968) (lf 12819325111) (lf 12819325111)) (lf 7852630117) (lf 3522847)) (node (node (lf 10847144904496058220550) (lf 6715389548831227346974) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912455598217) (lf 17181327410) (lf 114912455598217) (lf 114912455598217)) (lf 110016382146554406048989228) (lf 3490145)) (node (node (lf 59926672416805) (lf 112162400469046) (lf 59926672416805) (lf 59926672416805)) (node (lf 123709085573321) (lf 7674701315354766327856) (lf 123709085573321) (lf 123709085573321)) (lf 1675407238955417700) (lf 139651064135806))) (node (node (node (lf 1138699) (lf 15033983072) (lf 1138699) (lf 1138699)) (node (lf 12953526455) (lf 14161526846) (lf 12953526455) (lf 12953526455)) (lf 6510321749) (lf 115457101795695841518534718)) (node (node (lf 12282224791) (lf 11275468840) (lf 12282224791) (lf 12282224791)) (node (lf 175926223028272) (lf 13153894420) (lf 175926223028272) (lf 175926223028272)) (lf 1892455) (lf 3391789)) (node (node (lf 57727649128487) (lf 9371765731446508404766) (lf 57727649128487) (lf 57727649128487)) (node (lf 8634004080183119200394) (lf 130857722298476) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140203907735783) (lf 3244399)) (node (node (lf 16040468623) (lf 112163071557696) (lf 16040468623) (lf 16040468623)) (lf 8855446076609906933904) (lf 8523800631) (lf 1144021517937393688))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 10603749406) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 855780697633505422) (lf 138551351017536) (lf 855780697633505422) (lf 855780697633505422)) (lf 1990867) (lf 2023607)) (node (node (lf 1663115) (lf 16912769148) (lf 1663115) (lf 1663115)) (node (lf 12953526441) (lf 15839518828) (lf 12953526441) (lf 12953526441)) (lf 8389369933) (lf 9445881521099197104318)) (node (node (lf 10330573028832560988180) (lf 900814493138354220) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 17248559295) (lf 1062963868517138452) (lf 17248559295) (lf 17248559295)) (lf 16040927463) (lf 3277107)) (node (node (lf 26940786647049) (lf 9298059819944828796958) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114947140) (lf 6789149506826970382372) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 17114718443) (lf 3482023))) (node (node (node (lf 2483101701) (lf 11275624488) (lf 2483101701) (lf 2483101701)) (node (lf 12953460881) (lf 139651802185806) (lf 12953460881) (lf 12953460881)) (lf 974871) (lf 15638143161)) (node (node (lf 43432789794823) (lf 918841538850160698) (lf 43432789794823) (lf 43432789794823)) (node (lf 16980123835) (lf 1044957721445335096) (lf 16980123835) (lf 16980123835)) (lf 123709958062288) (lf 3162371)) (node (node (lf 10551960982613777399822) (lf 1135020365459718222) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115943859833552900) (lf 97867675353126) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15638241481) (lf 3547567)) (node (node (lf 128104447402121) (lf 102266124582956) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028197556239) (lf 8707718976887310499876) (lf 61028197556239) (lf 61028197556239)) (lf 13577312605488242360368) (lf 3506557))) (node (node (node (lf 10134560903) (lf 878304193461829676) (lf 10134560903) (lf 10134560903)) (node (lf 1089973376418857106) (lf 9298059835337991585850) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 9076798002143725928598) (lf 16980599019)) (node (node (lf 14026940559) (lf 954873085252239432) (lf 14026940559) (lf 14026940559)) (node (lf 69823216705591) (lf 114358336749576) (lf 69823216705591) (lf 69823216705591)) (lf 1925315) (lf 3326223)) (node (node (lf 1351717) (lf 113259898847256) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 97868346441776) (lf 1646665) (lf 1646665)) (lf 16040943819) (lf 3359063)) (node (node (lf 32438613270539) (lf 8265042159511796252716) (lf 32438613270539) (lf 32438613270539)) (node (lf 62127843434569) (lf 8707691958588081111082) (lf 62127843434569) (lf 62127843434569)) (lf 9445818463007429755056) (lf 107213927612460))) (node (node (node (lf 110511187370117) (lf 12885426211) (lf 110511187370117) (lf 110511187370117)) (node (lf 9076653869361651925142) (lf 116011227922452) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1777817) (lf 16980599021)) (node (node (lf 2080579607) (lf 1080987068958376032) (lf 2080579607) (lf 2080579607)) (node (lf 140200551866527) (lf 1153035862943596552) (lf 140200551866527) (lf 140200551866527)) (lf 6778560549) (lf 3326245)) (node (node (lf 15503646887) (lf 105563719991326) (lf 15503646887) (lf 15503646887)) (node (lf 8560262142083443769540) (lf 129755123646526) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 8855504637150434525356) (lf 3309923)) (node (node (lf 1450157) (lf 138550679928886) (lf 1450157) (lf 1450157)) (node (lf 114912724066449) (lf 8707718987882426777656) (lf 114912724066449) (lf 114912724066449)) (lf 16443662549) (lf 10939990040)))) (node (node (node (node (lf 1335429) (lf 878304192522305566) (lf 1335429) (lf 1335429)) (node (lf 1071961176731336846) (lf 116561655005256) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 102762974726248130400632900) (lf 16577781943)) (node (node (lf 1417355) (lf 878304194132918326) (lf 1417355) (lf 1417355)) (node (lf 1531963) (lf 2097375) (lf 1531963) (lf 1531963)) (lf 778271) (lf 141304359002353)) (node (node (lf 101165338640520) (lf 12886081600) (lf 101165338640520) (lf 101165338640520)) (node (lf 1153027620231119024) (lf 97867541135396) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1908841) (lf 3178809)) (node (node (lf 57727112224777) (lf 100066832859176) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124504285802504260) (lf 6789167521225479897124) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 1974385) (lf 3195253))) (node (node (node (lf 4630814725) (lf 878307491728326696) (lf 4630814725) (lf 4630814725)) (node (lf 132503030800529) (lf 139652204838996) (lf 132503030800529) (lf 132503030800529)) (lf 1777863) (lf 1108019664322756792)) (node (node (lf 87420906365063) (lf 1080971125435793466) (lf 87420906365063) (lf 87420906365063)) (node (lf 1581229) (lf 140751649882174) (lf 1581229) (lf 1581229)) (lf 942183) (lf 3285391)) (node (node (lf 122056462221454) (lf 86871619387416) (lf 122056462221454) (lf 122056462221454)) (node (lf 125908377247941) (lf 17181229094) (lf 125908377247941) (lf 125908377247941)) (lf 132506789159081) (lf 3260741)) (node (node (lf 101716168319113) (lf 113261241024556) (lf 101716168319113) (lf 101716168319113)) (node (lf 100949364644900102929465358) (lf 6789194543922755797030) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 141303419363505) (lf 3441023))) (node (node (node (lf 13356032135) (lf 1080971124496269356) (lf 13356032135) (lf 13356032135)) (node (lf 93694038668630720082395158) (lf 7822347334334842257472) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 5973385241) (lf 17114816699)) (node (node (lf 14027202705) (lf 1144024269602144328) (lf 14027202705) (lf 14027202705)) (node (lf 140200686117051) (lf 6125057697579801018376) (lf 140200686117051) (lf 140200686117051)) (lf 1597603) (lf 3375385)) (node (node (lf 1026915284316102818) (lf 138548666662936) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57729796874249) (lf 127555160834096) (lf 57729796874249) (lf 57729796874249)) (lf 1941613) (lf 3391835)) (node (node (lf 12550774955) (lf 8265060173910305767468) (lf 12550774955) (lf 12550774955)) (node (lf 62128917192781) (lf 8560172049193664806954) (lf 62128917192781) (lf 62128917192781)) (lf 16846332147) (lf 107214867136570))) (node (node (node (lf 110512261243017) (lf 13423370312) (lf 110512261243017) (lf 110512261243017)) (node (lf 1515577) (lf 14966620196) (lf 1515577) (lf 1515577)) (lf 679963) (lf 2089087)) (node (node (lf 10268893331) (lf 1144046259834699888) (lf 10268893331) (lf 10268893331)) (node (lf 17114325151) (lf 97866064740366) (lf 17114325151) (lf 17114325151)) (lf 15638241445) (lf 3326247)) (node (node (lf 1384489) (lf 116558836432926) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769480) (lf 127556503011396) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 69826572574799) (lf 3228009)) (node (node (lf 1941677) (lf 113262180548666) (lf 1941677) (lf 1941677)) (node (lf 132506252353737) (lf 1153051259730493502) (lf 132506252353737) (lf 132506252353737)) (lf 16443547861) (lf 878307490654584856)))) (node (node (node (node (lf 1597575) (lf 954870333990141982) (lf 1597575) (lf 1597575)) (node (lf 62125695672361) (lf 116561923440716) (lf 62125695672361) (lf 62125695672361)) (lf 134154915848402) (lf 16577798329)) (node (node (lf 1417361) (lf 954870335600754742) (lf 1417361) (lf 1417361)) (node (lf 11585104751532957843482) (lf 1004417077119418404) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1826975) (lf 141304358904001)) (node (node (lf 972878684850667656) (lf 14228258900) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1630403) (lf 114360215797796) (lf 1630403) (lf 1630403)) (lf 108807456308923179341512744) (lf 3506491)) (node (node (lf 57728185999369) (lf 113260972589096) (lf 57728185999369) (lf 57728185999369)) (node (lf 14027432133) (lf 7010555471708161441828) (lf 14027432133) (lf 14027432133)) (lf 62129856716849) (lf 3342709))) (node (node (node (lf 1351813) (lf 1135014319756378152) (lf 1351813) (lf 1351813)) (node (lf 11289668611578869858322) (lf 138554572243056) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 2023635) (lf 8523849851)) (node (node (lf 13892722831) (lf 918841539252813888) (lf 13892722831) (lf 13892722831)) (node (lf 1564735) (lf 140753326932051) (lf 1564735) (lf 1564735)) (lf 1990885) (lf 3547567)) (node (node (lf 303139) (lf 6862963498122637312024) (lf 303139) (lf 303139)) (node (lf 8412670170696942895236) (lf 104465013653546) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7315742763) (lf 3424585)) (node (node (lf 128105521225897) (lf 138550008840236) (lf 128105521225897) (lf 128105521225897)) (node (lf 8781650092566125297806) (lf 1153022670817132582) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 141303419314385) (lf 107212584542232))) (node (node (node (lf 9740061028098481635332) (lf 12214255651) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101717107957927) (lf 9298086866831360507980) (lf 101717107957927) (lf 101717107957927)) (lf 14564368585) (lf 2072701)) (node (node (lf 12013723795) (lf 1135019269370642508) (lf 12013723795) (lf 12013723795)) (node (lf 12953575583) (lf 1153011673687425032) (lf 12953575583) (lf 12953575583)) (lf 7852597349) (lf 3408159)) (node (node (lf 1368103) (lf 8855364980474223640600) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 127555295051826) (lf 110514274869385) (lf 110514274869385)) (lf 59930162339885) (lf 3408225)) (node (node (lf 26941055131685) (lf 102266795671606) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085573325) (lf 8560118009296671146032) (lf 123709085573325) (lf 123709085573325)) (lf 2007157) (lf 123158389719136))) (node (node (node (lf 7379454317793297612932) (lf 14228414548) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 35737953443865) (lf 14966718512) (lf 35737953443865) (lf 35737953443865)) (lf 104576584825608356753915930) (lf 14093884496544902398014)) (node (node (lf 10671546515) (lf 10201727000) (lf 10671546515) (lf 10671546515)) (node (lf 1441187619047669808) (lf 11408850964) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16443547845) (lf 3260715)) (node (node (lf 57727112241189) (lf 139648580960286) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893214411) (lf 129757942218856) (lf 13893214411) (lf 13893214411)) (lf 13503521126143666995278) (lf 3244397)) (node (node (lf 16040468647) (lf 138550948364346) (lf 16040468647) (lf 16040468647)) (lf 8855446076609906966728) (lf 8523800691) (lf 1008913529116033048)))) (node (node (node (node (lf 1335443) (lf 1134996726899245086) (lf 1335443) (lf 1335443)) (node (lf 11879686289) (lf 139651667968076) (lf 11879686289) (lf 11879686289)) (lf 729111) (lf 16443580601)) (node (node (lf 1679533) (lf 1135014320695902262) (lf 1679533) (lf 1679533)) (node (lf 12550824107) (lf 1004403883784994864) (lf 12550824107) (lf 12550824107)) (lf 1585320401457348696) (lf 17248952545)) (node (node (lf 3959676955) (lf 17046831230) (lf 3959676955) (lf 3959676955)) (node (lf 55530505183301) (lf 134151425392676) (lf 55530505183301) (lf 55530505183301)) (lf 16175145191) (lf 3440961)) (node (node (lf 101716705222823) (lf 138549740404776) (lf 101716705222823) (lf 101716705222823)) (node (lf 1695823) (lf 8560118002699601379364) (lf 1695823) (lf 1695823)) (lf 62129454063665) (lf 3219847))) (node (node (node (lf 1006706695) (lf 11543273516) (lf 1006706695) (lf 1006706695)) (node (lf 133603213631667) (lf 9371783759039157452854) (lf 133603213631667) (lf 133603213631667)) (lf 1826967) (lf 8523833459)) (node (node (lf 13892837519) (lf 1135014321366990912) (lf 13892837519) (lf 13892837519)) (node (lf 35738356211743) (lf 91268592222216) (lf 35738356211743) (lf 35738356211743)) (lf 1990887) (lf 3326217)) (node (node (lf 1351843) (lf 102264782405656) (lf 1351843) (lf 1351843)) (node (lf 6912860231) (lf 129753781469226) (lf 6912860231) (lf 6912860231)) (lf 16846266603) (lf 3359055)) (node (node (lf 8560118005452542083208) (lf 7600896322462261133356) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535523156041) (lf 6789194546121779052586) (lf 44535523156041) (lf 44535523156041)) (lf 9445818464107210014928) (lf 139651063988259))) (node (node (node (lf 84122371432583) (lf 12482723875) (lf 84122371432583) (lf 84122371432583)) (node (lf 101717107859607) (lf 1004399483054063624) (lf 101717107859607) (lf 101717107859607)) (lf 1843417) (lf 1711436586065690716)) (node (node (lf 1243006692703223812) (lf 1080980469741125716) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105015911309471) (lf 1153018270757289992) (lf 105015911309471) (lf 105015911309471)) (lf 7315693637) (lf 3178789)) (node (node (lf 10847144912192639614982) (lf 6862963501421172195358) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128106595131529) (lf 104465953177656) (lf 128106595131529) (lf 128106595131529)) (lf 139104396091597) (lf 3514795)) (node (node (lf 1351139264859291684) (lf 113261912113206) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 123709085573265) (lf 8707718983484380266544) (lf 123709085573265) (lf 123709085573265)) (lf 1675403390463279188) (lf 878288798956634136))) (node (node (node (lf 2885804043) (lf 16107044899) (lf 2885804043) (lf 2885804043)) (node (lf 101717107875993) (lf 14966833214) (lf 101717107875993) (lf 101717107875993)) (lf 6510321741) (lf 141304358887615)) (node (node (lf 12282159239) (lf 1080956279210246184) (lf 12282159239) (lf 12282159239)) (node (lf 1441187619047669808) (lf 15570108436) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7449944167) (lf 3211569)) (node (node (lf 31338833174537) (lf 7084387480700872769566) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679437) (lf 134156257230956) (lf 1679437) (lf 1679437)) (lf 16175194343) (lf 3285391)) (node (node (lf 12819194023) (lf 113262583201856) (lf 12819194023) (lf 12819194023)) (lf 8855446076609772716176) (lf 7986798647) (lf 878294296917508126))))) (node (node (node (node (node (lf 1106053) (lf 13087522846) (lf 1106053) (lf 1106053)) (node (lf 1071961176731369638) (lf 139650862661696) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 1728659) (lf 16577880247)) (node (node (lf 11476787339) (lf 16913031292) (lf 11476787339) (lf 11476787339)) (node (lf 12953526425) (lf 16376291444) (lf 12953526425) (lf 12953526425)) (lf 794719) (lf 9445881518900173848766)) (node (node (lf 10330573028832560988168) (lf 1080958478233501740) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953526449) (lf 91270471270436) (lf 12953526449) (lf 12953526449)) (lf 15638257831) (lf 3309875)) (node (node (lf 57727649128485) (lf 9298077834343338311710) (lf 57727649128485) (lf 57727649128485)) (node (lf 12249052440094493458500) (lf 8560036937906308562980) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 17114718439) (lf 3506545))) (node (node (node (lf 4630585349) (lf 11274838056) (lf 4630585349) (lf 4630585349)) (node (lf 16174817457) (lf 123159530176596) (lf 16174817457) (lf 16174817457)) (lf 103367511432038938879508502) (lf 1153056760913527000)) (node (node (lf 1216014781350232070) (lf 954870335869190202) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1532077) (lf 950367286265937982) (lf 1532077) (lf 1532077)) (lf 140752589668568) (lf 3195139)) (node (node (lf 10551960982613777367054) (lf 1135039057157390448) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111747322053) (lf 101166210285606) (lf 117111747322053) (lf 117111747322053)) (lf 15638241449) (lf 3178821)) (node (node (lf 101716705222821) (lf 105564659515436) (lf 101716705222821) (lf 101716705222821)) (node (lf 61028197523471) (lf 1153025969217847332) (lf 61028197523471) (lf 61028197523471)) (lf 13577312604388730732592) (lf 3359103))) (node (node (node (lf 11208302727) (lf 900827139401121836) (lf 11208302727) (lf 11208302727)) (node (lf 1499191) (lf 9298077849736501100602) (lf 1499191) (lf 1499191)) (lf 1777753) (lf 16980598971)) (node (node (lf 114908697059465) (lf 1008916280780783688) (lf 114908697059465) (lf 114908697059465)) (node (lf 69823216705567) (lf 127552476479496) (lf 69823216705567) (lf 69823216705567)) (lf 1925283) (lf 3277077)) (node (node (lf 10773348921001831055364) (lf 116558433779736) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729796874309) (lf 101166881374256) (lf 57729796874309) (lf 57729796874309)) (lf 16040943787) (lf 3424599)) (node (node (lf 10994736881380184383522) (lf 8855337969871575646252) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 62128917192783) (lf 8707718980185845383210) (lf 62128917192783) (lf 62128917192783)) (lf 1990771) (lf 1335440))) (node (node (node (lf 92919001391241) (lf 12886237248) (lf 92919001391241) (lf 92919001391241)) (node (lf 9076626847213796245654) (lf 11006533668) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 761931) (lf 17249050869)) (node (node (lf 3691192343) (lf 1135030264486920288) (lf 3691192343) (lf 3691192343)) (node (lf 12819292319) (lf 90169483231246) (lf 12819292319) (lf 12819292319)) (lf 15906709733) (lf 3162407)) (node (node (lf 15503515783) (lf 109961766567966) (lf 15503515783) (lf 15503515783)) (node (lf 7969930299079227113608) (lf 130854635290686) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9298240007368015970476) (lf 3342691)) (node (node (lf 15906250925) (lf 139650191573046) (lf 15906250925) (lf 15906250925)) (node (lf 132506252353741) (lf 1153025970560024632) (lf 132506252353741) (lf 132506252353741)) (lf 139104664576213) (lf 13087473688)))) (node (node (node (node (lf 1597573) (lf 878307491057238046) (lf 1597573) (lf 1597573)) (node (lf 1071961176328683662) (lf 123158724870216) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 102762974726248130400632852) (lf 17249001717)) (node (node (lf 1679499) (lf 878307492667850806) (lf 1679499) (lf 1679499)) (node (lf 34638576115755) (lf 1004399484933111844) (lf 34638576115755) (lf 34638576115755)) (lf 1843423) (lf 17249067249)) (node (node (lf 118757524684936) (lf 13422952520) (lf 118757524684936) (lf 118757524684936)) (node (lf 1597507) (lf 101166076067876) (lf 1597507) (lf 1597507)) (lf 62129453998121) (lf 3326265)) (node (node (lf 31339370061833) (lf 102265856147496) (lf 31339370061833) (lf 31339370061833)) (node (lf 14027432139) (lf 7010528450110397169700) (lf 14027432139) (lf 14027432139)) (lf 62129856946281) (lf 3228021))) (node (node (node (lf 1122437) (lf 900827139132686376) (lf 1122437) (lf 1122437)) (node (lf 132504104607889) (lf 131956428636256) (lf 132504104607889) (lf 132504104607889)) (lf 2023641) (lf 1153056760108089528)) (node (node (lf 9731956871) (lf 1135014320964337722) (lf 9731956871) (lf 9731956871)) (node (lf 2072769) (lf 140752455188542) (lf 2072769) (lf 2072769)) (lf 106994141370981130044981282) (lf 3293443)) (node (node (lf 122058542669974) (lf 92369177608216) (lf 122058542669974) (lf 122058542669974)) (node (lf 8412670172896167502018) (lf 96768432144426) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15638012073) (lf 3293509)) (node (node (lf 128105521160357) (lf 116559775957036) (lf 128105521160357) (lf 128105521160357)) (node (lf 100949364644900102929432590) (lf 8560081975002093977638) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507191877809) (lf 3473791))) (node (node (node (lf 1122313) (lf 1135014320024813612) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407855654) (lf 9371900858127027437632) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6510288969) (lf 16846315707)) (node (node (lf 936845489248256136) (lf 927853686511222860) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12953575607) (lf 6493992579054663139336) (lf 12953575607) (lf 12953575607)) (lf 8929278100447367282850) (lf 3424537)) (node (node (lf 8412490009117514285188) (lf 139648178307096) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135754527527676485877828) (lf 129754184122416) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 68727060930637) (lf 3440987)) (node (node (lf 12550758539) (lf 9371864818334892130348) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192777) (lf 9003056036550084984874) (lf 62128917192777) (lf 62128917192777)) (lf 16443662515) (lf 107215269789760))) (node (node (node (lf 6198790635083801870468) (lf 13691543628) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 35737953558569) (lf 14161362986) (lf 35737953558569) (lf 35737953558569)) (lf 1007691) (lf 69827243663423)) (node (node (lf 10671562903) (lf 1144052854756982908) (lf 10671562903) (lf 10671562903)) (node (lf 9371810785588751548574) (lf 129751902421006) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 16443613413) (lf 3162411)) (node (node (lf 26940786663461) (lf 123155906297886) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443753096) (lf 129755526299716) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 69826438324303) (lf 3309929)) (node (node (lf 11879669927) (lf 116560715481146) (lf 11879669927) (lf 11879669927)) (node (lf 123709085524113) (lf 1153052359242137662) (lf 123709085524113) (lf 123709085524113)) (lf 139104664461525) (lf 900827138058944536)))) (node (node (node (node (lf 1204363) (lf 1008913529518686238) (lf 1204363) (lf 1204363)) (node (lf 62126769446957) (lf 123158993305676) (lf 62126769446957) (lf 62126769446957)) (lf 134154714497220) (lf 17248985321)) (node (node (lf 1679505) (lf 1008913531129298998) (lf 1679505) (lf 1679505)) (node (lf 12819325107) (lf 1044957720103157796) (lf 12819325107) (lf 12819325107)) (lf 1843297) (lf 17249050865)) (node (node (lf 118759605084296) (lf 15033565280) (lf 118759605084296) (lf 118759605084296)) (node (lf 1663171) (lf 127554355527716) (lf 1663171) (lf 1663171)) (lf 13282128667113555558440) (lf 3350935)) (node (node (lf 97318121824421) (lf 116559507521576) (lf 97318121824421) (lf 97318121824421)) (node (lf 15906513101) (lf 8560081973902582349860) (lf 15906513101) (lf 15906513101)) (lf 62129722695761) (lf 3252619))) (node (node (node (lf 1613957) (lf 1144021519011135528) (lf 1613957) (lf 1613957)) (node (lf 11289920813158002606098) (lf 139654083887216) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1728663) (lf 8389615731)) (node (node (lf 10671480971) (lf 954870336271843392) (lf 10671480971) (lf 10671480971)) (node (lf 35738356244535) (lf 140753462091886) (lf 35738356244535) (lf 35738356244535)) (lf 1876163) (lf 3178761)) (node (node (lf 319523) (lf 7527046284777389129752) (lf 319523) (lf 319523)) (node (lf 8412670172895966150788) (lf 107763548586026) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449960491) (lf 3375437)) (node (node (lf 128104984289417) (lf 139649520484396) (lf 128104984289417) (lf 128104984289417)) (node (lf 8781650092566125265038) (lf 8707718977986822127654) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 141303419314353) (lf 107212987195422))) (node (node (node (lf 9740205143286557491204) (lf 12215148598) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101717107957911) (lf 9298113889528636407886) (lf 101717107957911) (lf 101717107957911)) (lf 1777877) (lf 14020088513050675347548)) (node (node (lf 115460667523219) (lf 1144026468625399884) (lf 115460667523219) (lf 115460667523219)) (node (lf 17114341567) (lf 6494001586253917896712) (lf 17114341567) (lf 17114341567)) (lf 7047258181) (lf 3473695)) (node (node (lf 10846928731713944436742) (lf 92369580261406) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 114912455614601) (lf 129754318340146) (lf 114912455614601) (lf 114912455614601)) (lf 68726792233005) (lf 3440993)) (node (node (lf 59926672416811) (lf 105565330604086) (lf 59926672416811) (lf 59926672416811)) (node (lf 132505178595533) (lf 8707691961886615994416) (lf 132505178595533) (lf 132505178595533)) (lf 68727329415253) (lf 131954482741360))) (node (node (node (lf 7379454317793767399558) (lf 14228676692) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1405154423445192728) (lf 14161428530) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 2056403) (lf 14093884496544365527102)) (node (node (lf 12282159251) (lf 10604380190) (lf 12282159251) (lf 12282159251)) (node (lf 1441187619047669808) (lf 11811553300) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16443547813) (lf 3309867)) (node (node (lf 31339370061863) (lf 6863008537417445982238) (lf 31339370061863) (lf 31339370061863)) (node (lf 15772262603) (lf 134155988795496) (lf 15772262603) (lf 15772262603)) (lf 140203907735787) (lf 3162479)) (node (node (lf 12819243151) (lf 139650460008506) (lf 12819243151) (lf 12819243151)) (lf 8265082710607389065360) (lf 7986896951) (lf 1080971123154092056)))) (node (node (node (node (lf 1597587) (lf 1135014319085289502) (lf 1597587) (lf 1597587)) (node (lf 16174686381) (lf 123159127523406) (lf 16174686381) (lf 16174686381)) (lf 679959) (lf 16443449529)) (node (node (lf 918828891648376964) (lf 1144021519950659638) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 16845856947) (lf 1044957720908464176) (lf 16845856947) (lf 16845856947)) (lf 1585320401457348688) (lf 17248952513)) (node (node (lf 1302559) (lf 1135007171320184886) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 17181212708) (lf 55531042054213) (lf 55531042054213)) (lf 15638257865) (lf 3473729)) (node (node (lf 97318121824393) (lf 139649252048936) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535523106831) (lf 8707691955289546227748) (lf 44535523106831) (lf 44535523106831)) (lf 13577312605488510992464) (lf 3375485))) (node (node (node (lf 2617319431) (lf 13087637548) (lf 2617319431) (lf 2617319431)) (node (lf 837769598262853778) (lf 9298059833138968330294) (lf 837769598262853778) (lf 837769598262853778)) (lf 2023623) (lf 8523833403)) (node (node (lf 7600770206283894702214) (lf 1144021520621748288) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 69823350956087) (lf 93467615510536) (lf 69823350956087) (lf 69823350956087)) (lf 1892547) (lf 3162383)) (node (node (lf 1368227) (lf 105563317338136) (lf 1368227) (lf 1368227)) (node (lf 13893181639) (lf 130853293113386) (lf 13893181639) (lf 13893181639)) (lf 15906726091) (lf 3457359)) (node (node (lf 8560118009301034123400) (lf 8855274919476792344620) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 53331750412365) (lf 7010555475006696325162) (lf 53331750412365) (lf 53331750412365)) (lf 9445818464107210014896) (lf 107212585435160))) (node (node (node (lf 92919001325703) (lf 12483584058) (lf 92919001325703) (lf 92919001325703)) (node (lf 135802102669479) (lf 1004403881100640264) (lf 135802102669479) (lf 135802102669479)) (lf 15101272217) (lf 1711436585663037532)) (node (node (lf 1243039678052057092) (lf 1080980471888609364) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 140200551866551) (lf 1153022668803866632) (lf 140200551866551) (lf 140200551866551)) (lf 7315693605) (lf 3227941)) (node (node (lf 12282306727) (lf 8855211861385427648542) (lf 12282306727) (lf 12282306727)) (node (lf 119311039013001) (lf 107764488110136) (lf 119311039013001) (lf 119311039013001)) (lf 132507057627309) (lf 3539297)) (node (node (lf 1417387) (lf 116560447045686) (lf 1417387) (lf 1417387)) (node (lf 132505178595473) (lf 1153025970023153712) (lf 132505178595473) (lf 132505178595473)) (lf 13724936101522781798484) (lf 878294296514854936))) (node (node (node (lf 5033517067) (lf 16107462768) (lf 5033517067) (lf 5033517067)) (node (lf 12416639145) (lf 14161576004) (lf 12416639145) (lf 12416639145)) (lf 8389402717) (lf 140204578889919)) (node (node (lf 6715326495144419672198) (lf 11543904300) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 175926222979120) (lf 15838576660) (lf 175926222979120) (lf 175926222979120)) (lf 7047274535) (lf 3162419)) (node (node (lf 57728185999399) (lf 9371783745845017919518) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710789) (lf 17181802604) (lf 59928551710789) (lf 59928551710789)) (lf 140203907735759) (lf 3342703)) (node (node (lf 16040419495) (lf 116561118134336) (lf 16040419495) (lf 16040419495)) (lf 696403) (lf 2023667) (lf 878296495940796446))))) (node (node (node (node (node (lf 1138821) (lf 819744752982736926) (lf 1138821) (lf 1138821)) (node (lf 1071953479747289230) (lf 112163608428616) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 1744981) (lf 17114783975)) (node (node (lf 13624500363) (lf 17046986878) (lf 13624500363) (lf 13624500363)) (node (lf 12416524441) (lf 16376389748) (lf 12416524441) (lf 12416524441)) (lf 778319) (lf 9408965512754617893054)) (node (node (lf 101715094462601) (lf 12214992950) (lf 101715094462601) (lf 101715094462601)) (node (lf 17248559289) (lf 93469494558756) (lf 17248559289) (lf 17248559289)) (lf 16577781927) (lf 3326259)) (node (node (lf 31338833158153) (lf 9298086841542593069086) (lf 31338833158153) (lf 31338833158153)) (node (lf 12249124497688531386436) (lf 1153012775078117412) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 17114718415) (lf 3424627))) (node (node (node (lf 2483200005) (lf 878301994170105896) (lf 2483200005) (lf 2483200005)) (node (lf 16174686353) (lf 131955623329876) (lf 16174686353) (lf 16174686353)) (lf 1777875) (lf 1153056760913526968)) (node (node (lf 87420906365067) (lf 1008913531397734458) (lf 87420906365067) (lf 87420906365067)) (node (lf 16980074669) (lf 1062965523287736382) (lf 16980074669) (lf 16980074669)) (lf 1153045214564909264) (lf 3227907)) (node (node (lf 86441664369572064459407374) (lf 1144052853481914492) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125907840344261) (lf 107763280150566) (lf 125907840344261) (lf 125907840344261)) (lf 16175145161) (lf 3195205)) (node (node (lf 97318121808009) (lf 109962706092076) (lf 97318121808009) (lf 97318121808009)) (node (lf 100949364644900102929465414) (lf 7674728330355460833316) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507192107241) (lf 3383707))) (node (node (node (lf 13355786375) (lf 918841537910636588) (lf 13355786375) (lf 13355786375)) (node (lf 34638441930803) (lf 9298086856935755857978) (lf 34638441930803) (lf 34638441930803)) (lf 6510288981) (lf 17114816755)) (node (node (lf 11879456905) (lf 1080973874818842696) (lf 11879456905) (lf 11879456905)) (node (lf 69823216672799) (lf 134149546344456) (lf 69823216672799) (lf 69823216672799)) (lf 1990851) (lf 3293461)) (node (node (lf 10773348923200854310916) (lf 123155503644696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120437257) (lf 107763951239216) (lf 44535120437257) (lf 44535120437257)) (lf 16846250155) (lf 3490135)) (node (node (lf 10994736873683535806474) (lf 7600977387255553949740) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53331750395977) (lf 1153025969620500522) (lf 53331750395977) (lf 53331750395977)) (lf 7852679219) (lf 1597584))) (node (node (node (lf 110511187435657) (lf 12885450816) (lf 110511187435657) (lf 110511187435657)) (node (lf 9076653869361651826838) (lf 14161313828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1007709) (lf 16980549869)) (node (node (lf 2080563219) (lf 1144037463741677664) (lf 2080563219) (lf 2080563219)) (node (lf 17114325175) (lf 91268994875406) (lf 17114325175) (lf 17114325175)) (lf 16443580645) (lf 3211559)) (node (node (lf 127005875298439) (lf 112160789856286) (lf 127005875298439) (lf 127005875298439)) (node (lf 8560226109437932765320) (lf 17181425726) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 9298240007367613317292) (lf 3178857)) (node (node (lf 1417381) (lf 105565599039546) (lf 1417381) (lf 1417381)) (node (lf 123709085556881) (lf 1153029269497610302) (lf 123709085556881) (lf 123709085556881)) (lf 16980549861) (lf 878301993096364056)))) (node (node (node (node (lf 1138823) (lf 900827138461597726) (lf 1138823) (lf 1138823)) (node (lf 1450033) (lf 138551887888456) (lf 1450033) (lf 1450033)) (lf 1098997070630109380) (lf 16577896633)) (node (node (lf 1187973) (lf 900827140072210486) (lf 1187973) (lf 1187973)) (node (lf 34638576050203) (lf 1004403882979688484) (lf 34638576050203) (lf 34638576050203)) (lf 1827023) (lf 17249067233)) (node (node (lf 118759605084310) (lf 13691387980) (lf 118759605084310) (lf 118759605084310)) (node (lf 565315) (lf 104464611000356) (lf 565315) (lf 565315)) (lf 13282160193960349040712) (lf 3359035)) (node (node (lf 57728186064937) (lf 105564391079976) (lf 57728186064937) (lf 57728186064937)) (node (lf 13758980293) (lf 6567833613938326896676) (lf 13758980293) (lf 13758980293)) (lf 62129856946257) (lf 3277173))) (node (node (node (lf 11074084997) (lf 918841537642201128) (lf 11074084997) (lf 11074084997)) (node (lf 8855301943827363070096) (lf 138553498501216) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1777815) (lf 1153055660596461752)) (node (node (lf 10671497359) (lf 1144021520219095098) (lf 10671497359) (lf 10671497359)) (node (lf 2072749) (lf 1062965524495695952) (lf 2072749) (lf 2072749)) (lf 1892581) (lf 3318163)) (node (node (lf 122058542669966) (lf 94568200896536) (lf 122058542669966) (lf 122058542669966)) (node (lf 7822338331541218279556) (lf 97867943788586) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8855486620552901755048) (lf 3342661)) (node (node (lf 128104447385737) (lf 123156845821996) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125297862) (lf 1153018272770555942) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 141303419347177) (lf 3506559))) (node (node (node (lf 40133852209157) (lf 1144008874291871788) (lf 40133852209157) (lf 40133852209157)) (node (lf 93696104730989123407757334) (lf 9298077857433082495048) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6510288921) (lf 16846250171)) (node (node (lf 1204243) (lf 954875284275494988) (lf 1204243) (lf 1204243)) (node (lf 106115691372703) (lf 7010501413119470108680) (lf 106115691372703) (lf 106115691372703)) (lf 1876069) (lf 3522841)) (node (node (lf 1026913085091496068) (lf 7600977376260437671960) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99135164195684672269221896) (lf 134152230699056) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 68727060930605) (lf 3318163)) (node (node (lf 8633913990596238000266) (lf 8265069181109560524844) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12396716465226540220488) (lf 8707664940288851722288) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 16846315699) (lf 109964250185800))) (node (node (node (lf 7379382255801213173892) (lf 13691805772) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35737953558553) (lf 14966669354) (lf 35737953558553) (lf 35737953558553)) (lf 614427) (lf 69826975227967)) (node (node (lf 10268893319) (lf 1144052856904466556) (lf 10268893319) (lf 10268893319)) (node (lf 1581121) (lf 11006148628) (lf 1581121) (lf 1581121)) (lf 15906676933) (lf 3195179)) (node (node (lf 31338833174565) (lf 131951999451166) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 17181474884) (lf 1663051) (lf 1663051)) (lf 69826438291535) (lf 3342697)) (node (node (lf 12819243175) (lf 123157785346106) (lf 12819243175) (lf 12819243175)) (node (lf 132505178546321) (lf 8707800059272789360708) (lf 132505178546321) (lf 132505178546321)) (lf 1135041812513980628) (lf 918841536568459288)))) (node (node (node (node (lf 1335435) (lf 1080953531370700830) (lf 1335435) (lf 1335435)) (node (lf 62126769446953) (lf 131955086458956) (lf 62126769446953) (lf 62126769446953)) (lf 729159) (lf 17248985273)) (node (node (lf 1417349) (lf 1080963977066709046) (lf 1417349) (lf 1417349)) (node (lf 12819325099) (lf 1071972720797663268) (lf 12819325099) (lf 12819325099)) (lf 12986944728738600517712) (lf 17249050849)) (node (node (lf 2080595987) (lf 16107307120) (lf 2080595987) (lf 2080595987)) (node (lf 1613893) (lf 129753378816036) (lf 1613893) (lf 1613893)) (lf 13282160193960348811304) (lf 3375425)) (node (node (lf 101716168335525) (lf 123156577386536) (lf 101716168335525) (lf 101716168335525)) (node (lf 15906480325) (lf 1153018272636338212) (lf 15906480325) (lf 15906480325)) (lf 62129722695729) (lf 3449251))) (node (node (node (lf 13221798021) (lf 11543085091) (lf 13221798021) (lf 13221798021)) (node (lf 11289920815357025861650) (lf 139654889193596) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1827015) (lf 8389615723)) (node (node (lf 10671480967) (lf 1008913531800387648) (lf 10671480967) (lf 10671480967)) (node (lf 35738356244511) (lf 9126969352) (lf 35738356244511) (lf 35738356244511)) (lf 1876131) (lf 3227913)) (node (node (lf 352291) (lf 7600833261072361553944) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 114360618450986) (lf 1630279) (lf 1630279)) (lf 7181262891) (lf 3391821)) (node (node (lf 6789194545579406164104) (lf 6863008545114027376684) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8781650092016033906830) (lf 1153025969352065062) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132506789224625) (lf 107213658325027))) (node (node (node (lf 9740205152082650513412) (lf 12214362166) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 105015777091751) (lf 9372081028500401651824) (lf 105015777091751) (lf 105015777091751)) (lf 14564368537) (lf 1711436586065756268)) (node (node (lf 46730922074131) (lf 1008919579315667022) (lf 46730922074131) (lf 46730922074131)) (node (lf 140200686117023) (lf 8560036922513145774088) (lf 140200686117023) (lf 140200686117023)) (lf 7047258149) (lf 3490079)) (node (node (lf 10847144912192706764834) (lf 94568603549726) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 128106595147913) (lf 130853829984306) (lf 128106595147913) (lf 128106595147913)) (lf 110016824881924623630630988) (lf 3473761)) (node (node (lf 59926403964965) (lf 109963377180726) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912858316945) (lf 1153022671488221232) (lf 114912858316945) (lf 114912858316945)) (lf 68727329300565) (lf 138551552508028))) (node (node (node (lf 7379454317793767399556) (lf 15033720928) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 106115288719513) (lf 14966734898) (lf 106115288719513) (lf 106115288719513)) (lf 137453853360330) (lf 14093884494345342271550)) (node (node (lf 10671546503) (lf 1134993977180651550) (lf 10671546503) (lf 10671546503)) (node (lf 175926223028280) (lf 11945787412) (lf 175926223028280) (lf 175926223028280)) (lf 15369543845) (lf 3326251)) (node (node (lf 26940786663433) (lf 9297978755151535980574) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980235) (lf 17181769832) (lf 13758980235) (lf 13758980235)) (lf 16175194347) (lf 3211631)) (node (node (lf 16040583345) (lf 109964048269376) (lf 16040583345) (lf 16040583345)) (lf 8855378520966094717072) (lf 8523800679) (lf 1135014318682636312)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144021518340046878) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653521) (lf 131955220676686) (lf 11879653521) (lf 11879653521)) (lf 778263) (lf 17248886969)) (node (node (lf 1171471) (lf 878307492936286266) (lf 1171471) (lf 1171471)) (node (lf 1126004372998078634) (lf 1062965522348212272) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1585320401457315920) (lf 17248821441)) (node (node (lf 10551960965571011592206) (lf 1135009370343440442) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681079912863791333380) (lf 93469628776486) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257833) (lf 3506497)) (node (node (lf 128104984289447) (lf 9371783751342576058408) (lf 128104984289447) (lf 128104984289447)) (node (lf 61028331806735) (lf 1153022670682914852) (lf 61028331806735) (lf 61028331806735)) (lf 13577312605488510992432) (lf 3391869))) (node (node (node (lf 2617368583) (lf 878301994438541356) (lf 2617368583) (lf 2617368583)) (node (lf 1089973376620322978) (lf 9298077847537477845046) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 1630359) (lf 17114833147)) (node (node (lf 9731956873) (lf 918844288233209928) (lf 9731956873) (lf 9731956873)) (node (lf 69823350956063) (lf 96766150443016) (lf 69823350956063) (lf 69823350956063)) (lf 1892515) (lf 3244303)) (node (node (lf 1400995) (lf 109961363914776) (lf 1400995) (lf 1400995)) (node (lf 13490512007) (lf 134151828045866) (lf 13490512007) (lf 13490512007)) (lf 15906726059) (lf 3244369)) (node (node (lf 8560118009301034107016) (lf 7527172396562072010796) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 62127843434573) (lf 8707664936990316838954) (lf 62127843434573) (lf 62127843434573)) (lf 8892402629997261095088) (lf 107212988088350))) (node (node (node (lf 110511187370119) (lf 12482797626) (lf 110511187370119) (lf 110511187370119)) (node (lf 7010591510958326464662) (lf 1728532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1777865) (lf 17249050875)) (node (node (lf 1243039678253408260) (lf 1135023667417153620) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12819325087) (lf 8560145008904202862600) (lf 12819325087) (lf 12819325087)) (lf 7852564549) (lf 3260709)) (node (node (lf 100616656707719) (lf 100066161770526) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107132035209) (lf 127555697705016) (lf 128107132035209) (lf 128107132035209)) (lf 9298240007368016167116) (lf 3162467)) (node (node (lf 15906218155) (lf 123157516910646) (lf 15906218155) (lf 15906218155)) (node (lf 123709085556937) (lf 1153029268558086192) (lf 123709085556937) (lf 123709085556937)) (lf 1675407238955302996) (lf 774708756306296856))) (node (node (node (lf 1171595) (lf 16107044931) (lf 1171595) (lf 1171595)) (node (lf 12416639129) (lf 14966882372) (lf 12416639129) (lf 12416639129)) (lf 6241820749) (lf 9445881521099734106334)) (node (node (lf 1253401) (lf 819749699845537836) (lf 1253401) (lf 1253401)) (node (lf 12953575609) (lf 2097172) (lf 12953575609) (lf 12953575609)) (lf 7449927751) (lf 3195187)) (node (node (lf 57727112241161) (lf 8855301933377975222302) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162629) (lf 17181818990) (lf 59928820162629) (lf 59928820162629)) (lf 17114734831) (lf 3375473)) (node (node (lf 16040419471) (lf 123158187999296) (lf 16040419471) (lf 16040419471)) (lf 1745107) (lf 2089207) (lf 10603487262))))))
set_option maxRecDepth 524288 in
private def p19904 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cce3cb8732920701444814c958d1618fc64a49cb8776272a341c63f05d61a0a3d2c7a709121e943394c9589223252676c6950c7e12442ff8c9499d718f424482c30bf219ca645cc8b19d3106c20c8c0099cf10142214ce586720d42209c4550825338e136821705f533862ff862899bf0c641a646ad80061d3c3564c73891631ca66ec0e30205336e11383ef01992fde24582c717ed30fe2488c3e99b309cc497473b8f4e1cea482c2171209335e2ff86891922321e3128c870a411a0e248868288270ffc209440f87fe103a284c3ff0a111e0e3ae872105f91a0e345857f0d051e063c1878099ab10bc669c4410c5133462ad8668999f124434485ff0d01104e2f484129893122c6244c47856e038c17b8c4718c533361628c0189123002638c48918e1330624980f902610986242847d0c66330212fc25f08820982600cc010241332e0788457021d31de2498c76987f0b7461f4cc9988a0be202dc06100b6007a663c493025603140864c1987fe3062662c461021d1c463d087108e131e9c38447438f4e1d0c212472388e231e2390c7230e41330e3d6873d8f061cf264dc48b058e326a660c6731902126a65fc48d1969125e22683cd092d32f65f9801e996b03e4172812c876b0f741da44a18c6631e21f2c3e50941326e3198cb517ed1d660598c068da31c5c38f87a70eb61b443ac8c9b024131ce63980e30eba048436cc7230db132ee1f384a299731d54366c7970d9932de30085fd099931663d38c58996b045463c4c49989204823cfc7a10f3e196a659c7170e3e1e9c3ad86d10eb20484234849a99630af4637cc6f18f9311662287a4995f124c16f812c995b124416b812c991b32343684cab8c92191c2664c878806191c2e846d78dae321c17c4ca987fe104a207c325081d329e0748c62994b11f424287170ea21e7417c849d0b32196a651c4e50ac132860268104993f0ffc20746b18eb61d622d3c5390b4e1ac2602cc05020532760718c6280ef1244175857f0d0901d603a800500ed314e325863f056114862908c529937106c24d4c998bc617ac64bc5830b0a133264ac57f0cfd324634685ff092217842f3863f1921324e31c8658992319fc2bac5750af21332647c463021d322e2448c8a991b1e9c3a84c5989123162167c493059e31d2645c49b0ea21e9c62cc6d10f4a3162628c46318a131762448c5c95a303dc5684c8997f20bdc3ac8c878eb61c7a642c45f0a4e18b2630c48d08b63182641c63317f231e4640c75118ff1e9c3d24c7d891217e415e867298f71d445fc4c79891217e4163867298ef0b6c63ac0f9025931ce227849a98e319cc637c7a50f4e1c5c17b4c6d857e122c62ec47d188231743cf84190f421d4c24d4c6b8bf20af462e4c6985be0ac2625c48d1895319e606865898cb1e843cf4c6389160adc08d812098c31a7c25247318f421cc262fcc0d17f131762448633188219cc62dc79f0f421ea262cc121084619ca62bc2e10d010b2e32585ff09221a4416586809897116c6254c5581da043a606cc0d0f3d314e2ff84910a36133432485750cfd3146078810e989f17842f384cc989b1d6c36b4c4b8d2e1292624c2f7188f1b44622c7a70e2d310e078860904c531063198658982b123460a4509864a1042283c5090a0e110a61fc64b0c121a02025c13d0a12012a358c4e50ac514fe09f80810d610516099814483bf14fc04081de987b14d403d81c69877180c61cc45f0a5a18aa396c74f0e5930de37286da986b0e4423b4c33871e11da618c30f08120c823c9c2b7056a257a358c1dd039d077e0ef81ce8097012c0b4462f8d621e4a313c627085a18ba3b5c7950ed516a62d485608f2313ac60e478d89d60542351c6a300051a9635280028ee71e343ca87728f171e2c3cd8768866b0c441cb83348dfb0c3c26f840906451b3e3cc86fc8d670414357c6b30d9d17762ee80dd0d5e1e42380c7010f2a1bc20a7c13b09d6053a617c13b029d30b6188833498571cac3c7c77b0f1d1aae2e381e78e561aac3c785da829304ec01981e7029130a627a814b8276052a613c13b0066053a372c7990dc91bde3b88558838b071429986f70ecb12b43588764838b14cc0e2453d8a7614f423b4167899a007c0b384cd003e182c612c0fb04cd1bbe3cd86ee984704ec01981489843034411947038d561c0a0a8c13b02a1307609d8c1c983f04ec27a8c1d80660542363c311006e13dc1984157826a055a357c6af0d8d306e09d84eb02951bb63cc86ec8dff1e6c37f4c1988a6104a394c7950e51305e2e682428dbb04ec0a445498f2a1b720a3c4dd004e051a043c549010e073a60ac4510945159e0f585658aca12c42b346638cc607942b04c13826e00fc0ac4c118f4e1b42607c03d09fa05621f6c48d08b20fb42514ad1815604aa3a0c17902da2b42327c48d08b61a6c252436d8c9e1934266436786da10ac1b34543827613dc0a845418a86150423b451988c2044a28bc7a10e8112a628c84a90a2d30363d0875298170dc41c24c09962206945a3467d8922110c33e8476883f108c20f8672980f123c19e837307a20ec2602c6d10f4e1b2a601c27f08c6044a600c673022b1b5c3ad87ae82170454217810a97ff13ec29a857297fb0254049856297f70aec5fb4bf9890a111c23c849a97ef03a40904bf5889e125a5f9c08308ed) (ReplayFast.packedGroup 6 0x371616b86809b87153431c865a9b8302ec0974dbf86322dba324c37908ed07fe0e781ff0c921a1a6dec5550cb536ee16182c712c136e627a8150980b038c6028cf09b6f119c24d440d88f210326dac737071136ce2fc87a58f4a12620f4c4f103d20542081c0e5020536c635884988df70d245b746ef8dde1bea6d7c2bb01d21d7c17b4dad8dda071a3d2c7a50ea132366468d9a9b57156c1cc4903920626221b1c45f0a4e0d8a6d4cc650da5369e003806e9a4f349c28a4da58e461d426d1c3d50765179602285e49b4315fc3424d9f9b2a26da6cec69d1909366e23c84989b3332345fc4d9785aa333a3d3c2d50b0e1a1211cc15d0f4e097c11c801e82c307340b0801e9b231a043428d910c5a1924323850309ce13326cac11b058a18f46454d9382ba06e26c8c69119c11d2e3a5872d063d353608d8d4c9b1f060c5eb4d8d8a9a26a26c5c72f0dc536262948626984303a46104d878e721eba6c2c6390e8d128607484a10f5717e421287aa9b071ac424d4d8181de01c26bfc64b0d0d35f619e83ae9af711b41c44d798d6212726bbc067021535d601a832e9ae711040874d7186721e6a6b7c4630a520a1c3164d6d816a02dc00f46f7895a1bda6b5c7670a2135a62c083b49acf0a1c6b2c0650215358e344863f1ac317fc33f4d5f80ca044a2e8c23b0ba135762fc8d148a4b14942664d5b88c60a1c0884d5989ee30b26abc73d0ead35561de879a9aa70b0408d8d109a1703bc6854cc781da331a627c5850b06313a698c63f0d1634c26a8c3ff08ee104401a838f1a65353e39e87ad0ced35361628cf09a9700d41984d498e6e0e2a6a3c581075d02e605c812a9a8b01fc04e4d4387d61164251432988a617ac1948c9e9843046c6104d4185d634fe32586809a7b190423b4d3b8c6619c269cc2e5120934de23686709a6b11c43394d3397e60272391cc1118fe1c8c5fb4d318c120b9c3404d2f805a0274007806e9a5b023400f4d2b86720ea2694c5111a4f1d243b44d2580620cba691c4ed0ac134861ba84768ec703ec3b144a788b61a6c2534d1f88b61a5c2534d1d81660eca68dc0b301993466640849a81872b440618089011e3462398c34d0e620e0a68cc12b1a2f03cc00f4d158c6619ca689c2eb199d1e663cc83689a070c645b64cf789e60cc2659c09f06720eb2612c45b0945308631e82c11801303e356874a920b057413347a782be30923d0cc110ea2127a3cdc371074d1e6621e862a85b702bc16d479786e60ec23cac15d04bd1e1e2b583a6865b13a4196477d8c0618aa3bdc33d06c509c61388d028eeb00c4208476f808e110a3b1c0f5003d1cd61df854d07060e9c39d87348ec3194c67b411f890e047a0e2c13703891d7e2428cb28da3121436845218d1a14822a1c0330a851d6e1088904876b123c1da46638a76198a3a0c1770e8104e609c8c20828f05fc60741338266051a091c48b0245055609a8154893f121424f4235827208d211bc139046d08ce09c823282b304d40ac415b826a056a0e3c137038d072609b81c8863f0c3c18f4321861e0c82191c30f06450ea624383a8881b0ff4206440b87fa102a24ec485093919ce2448672824f122c09341258916049233ac4890ce919c624486708cf3122433c43ad890e0eb21d3c487074d0eae24383aa8d531d6c35446a78f2a1a9a35bc7950d6d1d263cd87488d4b1e6c35247278f361c9a2e4c7970b9110963cb84248e8b1e843a247378f421cda37cc7a10df11d1e3d387468e1f1e9c38747158e2a1df23a7c7150edd1cbe38a872e8d831d3c36046b98e9e1ae2362c77b0d8912b63cc84ac8d471e64351474d8f321dd235ec7990d7917263c385c8895b1d7c256474b8ec612b23a4c761095911ce3a684728e8f1d2423947458e9611ca212c74508491aa63a3842480071aa400146a78d4e000a666c63d0236333224bc485092d3446074812189160482687c44f0933121424c440f88a6103a660c0ed025919de244867697f7122c5fd4cbb891a32ea628c27f18a11bf601486fc987b04dc61e4c3b84fa30ea568c49315a1305e0a08c16865b0c44196433386220cca2e8c4030ba1035620280d4829b04ec0a64169827a05a2252c48d0949128e24684a2882b0ffc20a441187fe10421bcc31506f10cbe188832e86630c4419843b1891e0ec2253c48d094d0d061898340839f04fc0e743b3891e0eca1d7c48f075d0ede24783b68d0f1244343467f892219fa121c141048509060a08240847b050411e423f828208fa601c0f1180504ae249812a825b124c096468189221a02342c4910d090f7e22c83de85b70b6c6604ccf8c7e333a0efc13f03bd021e09f80869a1b023c0448d0b803e03ac0864d0981f20b94098c493026132d62498cb49a0f124c5688089017e007c079812a823f047c23783a89a0b15345be4d0381ca2fd62278485020a32e45fa4d01889e2fe4359c6b30eb933fe22f869519fb149c3124cfb815e31d616f812f892604ba2f6c49105d231d22f2c02d00d915d62f685e50ae933e6044801e99ef19ac31986a10cb2149c2e9862a815712442ff80aa99eb03e413143df891a0f7c25147398eb61ce21f2c48d07c91cc6398873699e717fc3468c57892202ae3258c56814f029c055801e8937121424d4cf18916038c0904cef87823392321c71705f1190632186410999)) (q (ReplayFast.packedGroup 6 0x1141014e6798fe19da732c4b109661942716c451195233dc7164e6386b21dd4198438b855a0aac2b24387870e11941c54e61885a10bc1324e5f808201b24cfc6390c66267a72ec6090d09361621484768917122c6c246938d262b62419c3bd1bc913c6278815082c304fc41981609ca730647294e5b8396082268ec3dd0b02347272cc6391b79395e16a8da0913315541c44897912e226400f4e55808a01c2729c6c70829394602f8d0c9c7b174c666c45719510cfe19f8e3c997313bc3394bf19972376251dc42d085e14924bec0e3199925e615d82b7147525d64ba897912f92fbe10b821513112c0e5f88b0308122fba6bdc4671af5393e0e784b102a1393618984010885192600a84050c91392e2a885a09c9307cc0f786869c8f385c22b8e4599ee32a2685c42f1a15035607580d49c87109c21a810e9ae710b46b94d1b844e0f7468d4e41828204f41324e3f857e0ae44b04979856e25e271ec36b06ca13a46164e3388ae38ca71dc0411c7300b40384e3787fa11fc3a24e358ad619dc6618dcc9b0b046c6c2490581e2019413d811290130b9c30480f104f62412403c8071012007a40dc81b103a007a02fc0ef00be0432719ce17195213cc6e7833088b311641ec84a29c630f6c251842f025525e615a82b912f1370e2418dc283ff02140ff4e1b8506386a2e4c2bd0b9138a62488e289c5f18cc63e45e5833a17925c7c02f171d38b622884109bb715ac6ed86749c5718cc15f8c8a9c470a443898711189a1ea4711474787820ce41d3441d9822122c31c8c63023610743a3473586e2120c39a4def86e237ba714c4010626118c2ff84429c4f18f45e74e25889e112c46c4bfd855a0c4470b84c7097a12d42f784631aee35945fe810f0a5e11043154dd390962134469855111d12ff6231869d17f936c66d887a29097374c2a685551095374e468854f108d14261df850899a70c5418983db01660ec2424c84910a215ac4254bfd99a6323a56cc2d506150f8e1f18e1095af194423b47418c7a18cc4564191898612d45fe418383222b643a08b8503062b5a30ec311062611841b445199ba61462307c4010626187430784429c47046c710c2c51c3f19cc70ec4230241386e114852903792f0e70c8bc303b22eea70cc1d303ae2f526d5c31508021916322847687ab0f546d548cd87720d8c6d588c1919a0ef41e388c0919b23341e088be9b570c4418a8daa9c2f115c2084e158c7e1244709c315080211da708c3110626019c230836495b3064456c8b9502e22eb21b1c31106260d8a707c1a91835383622a84109c17118c20083130c0603c42214e09850a323a2a2c5450241381e46a88cb063223826f6c68d1ac119766f6855f0a7619fa292c15d05b2099a28fc51f0a49195e32b84670cb932062a785a08af7320467544ef88ce11c46394335806a13bc19a45778af615dc266414782ba099209ac135028d30de61b81448bcb031c2f24e03827e073c261801e953729ac53981d314dd1e0e3c18bf8951f29ac54181d914e52a3608d8cf0835f13ac0d7802f0299068e0d18e0294bb16c41174a5b86e218cc5e74a5994ba2964546818714b529660c6818114b1297654d8a8f03062972702c701027130f628281688a9330f437885490265380e2828e01808a05a20e3c533038d37fe1cf8bfe80af00ec02b4c218bf230826fec47d1b2937ee27085c70bb125d615f82bd057225d24bdc6331915172616382c312f511ce2e484729bf30afc4cf4df7807e0562280c50102b1366e2238d9a9743056456fc51315471d3c3754a95952a2a8c54d8185151d2b3e22e84a4953b118c3164a95952a2a740c48a8c952b06040c78a94849b09340c4818715bd09365d08193159d092e126842304951bbe22f846300e5086629a82190dde071a6fac0570e5e1aea6f9c2d31b9537c622e8cba9bdf0ce41e083a89bdb14e42af4deb88aa17a464f403186b613a401883328f33117c3cc4de989ca13b43124d4f889a0f0424c4c8d889a127a5e7c3c50ad62e643388419084212646ab83a697331eb43d7873d0d620e9c20b849896a715ac3c385f91a9d2c8e22b8411195213cc047809501120cc40338d0b02192b5601884e906b60cc2565c7810ead064656a818502f206445654ad59646062c0b98ad496472e6456648e396162c8c0b98b5291af030406583b0918f235c47188c7079622fa471c3cd078e234246bc8e3118a0f0c46b4545888e323229fc5450a7d2f1e1468b40977f2f1c5ee81d303aa2e940f48bea9773075c57e4b9982fe2e025c7c1a70db92e265c48b8f179e074c5cc4b8f83aa075c5c74b89977e2ee40ec8b889bcf13c40a54de588f612626f1c47b0796126201bc037082136966d2849a9bc311f423d8a189bbf2d346c6cddf0a9e36326efca190aa226ca6dacdb50ea5377623e84989bb711b41d34d878f5a1cf43c3450986e215ac1c48d870ce1114e22985089b9f00d420840a79b9e029c09740ad815202b400f40f7825a373c21780f7025e104403f8035003d07a601981e89bb3113c24d4d07816203340478d069baf0f143d24dd58c7a1e926e9c42f087e0da26cccd991a212e360ec8b8c9ba317e41304cf9811e33e26c5cd8b063d373e079812c9b9b0dc41d54d1781ee345a3c3c3c906e20ce43c34dcb815e04ba6e4c2d3015e04c26e3c42f1959) (ReplayFast.packedGroup 6 0x2cbc5ab81d70a91017e02f8f06879f10246188c2b0bbd079e20481e71861017e21883cf0a0a2a0c53b84e50b62094c2978c3d00be0c14144443194ea094c76043cf8c46187c2828f05009107965308a5f15ee2bc412981e4826704cc57f43658b1e0d920f2c5050c460122099c1a10c263c0c6138f07026607921b2c39f079d0cd62e380d10bb9096e217825b009104ce282861b0c3e188c0f781ed01a208c40998bc7066904ce36786db0265095e53d8a790885079612b81e4866b08dc11985c7048a2a14543804884af07c406884e709ca2dec57685c703de07b40f98b6316762de429a807b051a0724380823683cb03440f281f115da2a0c54085050c36188c5bd8049048a095c11a8b630e0607b40f986f316762de429a807b051a07220f2c3050a0a16c452e81e50c4614bc784856303ca159420980c701960cd41b28431086e14f2784c305012a2972783c61f16552bfe30f8afe984f13ac6134f0584a62d62781c61f16a1012602581690092110a0d0c1b303422c82099cb41163a075c0994a5d83ca2972780c00f000e01c277fc00f000e01b277ece5f0082330405e4efb82120d8403a42358b8e08d237ac4e1004e0512360c0a50d821bd226bc4d702893be60b781449dd32d9c1808b509dcf09bc76f410384de040a6e0c2d31b812d4e1638b529cc71cdc1c24d81821e36040854c15999a385c27984570216398c60a4e35877e38d25e3cb67178e2d626dac4f31a952fa62b58d36976f0dc47134ba589060dc41de854d1b6a12720bccee71dd1053e1828bdd176e05e40bb816d17d22b840a78ba49def0b4c185438586320e1277ac11b01d20b040934ef389a213f41a585950a253bc626a8135063e1c9c37345478a8e073a777c4931c250f5e3a8875d0e1e1c8414882f704620f5a292c60304fa149269bc73b18fe34da13bc27719953bb623186289dd738342f7414f805e053a5cdcb91173605e45c14ee996122c340c78b149dcf3b9c0c2818116bd3b9e5a5818916893b962048a1296372c6c5778409162115de2bb85bc8ef7172c73285ee87a30f443bd47858efe1e1439d86b1093a127c2328417074d34de1d683ab084234da718c0b11c613b8e21f812a8cff192c33f4ee1857a33247174edf856a0bda253c3f1094d3b7622d868f09493b6e2ff868d1add3abe15f81229c8318fc34485871ac10026004824299d303c43018ce88f4f1a442ff87a699d309fc720468799561a1a648cc9108791476291851d195525e608d863d19d2127a091cc7f1822048a4bac47d093917ae23e8eae865717ac19547a18f422a32302c97912e91036223840c86d70fbc1b545d18c0a174271dc0bf1c75017e230805e9a9311fc6a4423985b208e2715c47d1c55128624484a09caf17fc3488e569c43046c63f8c110c7a388276cc2bf0ad6387276bc2e1199d3b562ff8ed09d93161c7684c598e463b22092c2bf18b1048e091812508e2107a769c72312393b461708d7e9d9f0f147404ecd8a5218b270ecc1118fe19d433b84711c393b2e2e684f50bdd36de15f87170e3e1d7c63f86b11b6e107a75bc27d1d6d3b263a8849c9d8f13b42f74ec59b720cac0a84ec38c66196a760c4050806090275fc02f1b710dce2c3837299c31a342ff8ce10c4a14a41444ebd8afe37b275cc6b11d0936be227826f1b5d1b2e36586cd18221d5475c4c07980e07e46be4ebb8d62313475ccdd908d233c2600c44f01c60b1c2fc8da509de11a46004761990a117c3b04eb78c0614a451d862a9af335e43d7427180a209c2733c0e3024935ee2278e848d1711e4509457d814215bc6074579879635ea2bacd95146d0f5e13582628683399c3a8427b8c7e1a2c33f857d0af212441ff84570aea110c0088340828f03c413d8146876709ec292437381660f5c1b983b29d6b18e423e8e851d67303432d4eb18d8a1caa757c6390a9e196a1f0c3e10b7d368e1b98da29d5b354c49c4eab8e4e1da26bec37307a235f2754c2e71c92099a65ec43501de32f210dc21b1cb5045608a81269d4f2c740b68b2a9d4b008c26e81449cdb05747364ea3809a06f2750cbf9144d3a7e10a82f89d3b1c7c3588c8c9c8b1b4417c4cdd879a127a602c4f706652fc66028cdd08d22fc26fcc2b71bf1104672284109d370ce464687511aab1cec6aa4e5b85b2396a74ccd830e3d3a5e15b82bf13e93a5607482bb02493a4e0a0813d04d125e615f89789d23156c1f485c09ad32b2c2d14cd19822318a295c09f1cd510f6345863f19a110b60598d6886d710f4216852b06d51e5e1eb87969d1f0b0463944b989721582639c47d18e53a0e01181448f1312b43c4432b8656105247dc64b1d051d6e3ad8bef11f53a3610a82fc8daf1b5c0904d71877635c2343cc970d0d3a2e1928e169d130f4c2514e8781360ac2742c47d09353a0e2bf86869d0308546404e7f842e0bf273ec2b70576274a73dc2d902ba08841054e798c120b746bf4e779c2e0c445914dbd890636f273ac4831925392e1b787449c5b08547254aaf955e11da228c4511951373e2288dcf1c591a1e30482e70d0d368630482e71b412dc62a88388865b2da41968b709ce703a46244e7186e238da72cc4831cb139be10882fc8f3f1c64238879e9cdb0b641054e6b82ba087c101436b80d20daa283c50702d12b5e26384c3062a2b5a734ce3b00e2))) (q (q (ReplayFast.packedGroup 6 0x1cb43708c2a84ab03040658ae9166e00ec6fa805e84a313f427d8b1f03e62cf2099c1d704a901260eb81d90a9601240998a8302022cc41288b3f04ab185c5a0425183b2075c596854b168601240998a8302022cc418280ff14de1bd436d86e5185a2cbc643862f131e0a244cd825504a2333c154812d166637e44aa4c87806a074432985550a9e0ac414e8bf308ee0e3c04e89910456285a616c54b03b2075c0248a830dea1b8c3a786df0f1e1b1409981011662008c06880dd080e37ec2a78b41185a187c59c4c2d806a12a41a1834b065e0e4c59b462f8366066c3648135163d04ce0eb8af303ae13742a581328377198414e82b0826700d40118133028901260c5818702e22ce40248b3082671b7c37086c50d7200041a180df080e04cc19786c9072618ba06dc1431772061c75286e10d721b7c362804d0216040401381bb185a000602c800101b530b60eb854b03b22cb40138101030e3a9436f86c50dc22d546438afd125a1ae43c78343191e0e4c59b834b1859323e26e89411aea155420385de990f102406f41bb977204040c3804d021624b475286e10d72009c0eb81d9165a152c0dd8c2d9672067c58f803d00a506ee026810b125a009c28581bb185a0d0c1a4834b15fa2cdc1c98db4985b016401d81f115d1306657e8b1097732c340eb8b3096f7074460f4b738e5e1aec02c4b6d8e4e1d3c18f85510a252d5659f81d716f52d0e53681d715012bf65b681d716692a0e5dc8af289c313841a4818b18561b7c371878f0e9e176425585148d932ce40eb8b72866300d41988c19185918be1a58b368aa71b9409a4335881200a4016809d001e0cd437a816b1e023bfc1a180ff18623ac406f4335881200a436f86e10d8a1cb406f8c3101fe0d0c037401583a2154c19a8a8315022cec0e98b1700662bf4699809d1b7200545bd8e53168635645aa8b6d01a2171c26f840900520374364862f0bb50cd60e881d903aa2c1c5378a6d006602745798d33002a36e47298b3f09b22d0c59783350aaa307450984f708122cd25a1c29d0b9e090a19acaf31ca62cfc19a8d591669154e0e88b2d169a29cc53881d7161200cc04e8af51a6600546478c870aa62d0a19ac40900520cd25a1c033183a36e425984f7169e2d1c2048029066a2d0c14e8242991f07442aa8c8795ea00cc60e8db909ee2d3c7298ee5168d21d60328d5a876703c41d94685885e342a324c2bf1c39190e723832e8bfb1ea4369863d083e318a2d8c02d00dd11d60578d0887570afc71086428753046c36b411188ae044216fc5ff07520eac19b8569088611d46f6423f8b62366a062c5ff190d025e29a8096816b11e423e8a28812f025c076812b0d0a02bc48d409781da388c09580af122203b409580af1216330416f8097018a3a1c33580c501da04ac05780b519820b7c231810d008231447118493005a3aac3e2801f01aa08fc26085cf0c910316076812b015e02d466082df08c604340208c8f050e09ac628809f0566124c20982af005a38ec2fe80c5191221ca2fecc8910e90316231801f080a035411f84b3097617842fe8d3d19fe110c1b7875b066e0bd438b873b07520f1448b409781da118c0868097018a04aa1d6c0ed1a15031605f891481733a7417d409781721bcc04b8c4b146d02e604b85dd07722b3c076812b013e3304159869b189628cc0628a0f017228842b58339075a1cf43d686750cee18f42fc89f318ee278a05cc5dd08ba331c07680b9191e04341438e38818b0f7c22c8a1914420dc42b58e35075617e439e89e30f5a31dc33a863d13e5025e06280971d053aae24984011dde0a6456b4e8388ba315204bcc610ca62b3c22e80ed1982124c3088e4d05be025a062c5dd08ba03b4095810d018a1f12711c0ed017604aa6f2c5ff1a7d36de2ff8c389a8317fc3478d409b2335d45b44d8384460c2a6b6c02f021529e616a828508c629e2627cc4f1ac5342e057812a99cf0a1c02d4c158566372a05bcccd0c2e305204bc45b094a128c24680ed0256331c05b8c55021a0ac41438611012e01c46b6835519cd140e08d8c72822712bc28185ef0c49016e2318089011e044c02d80eb191d044e68581129a6b050409e825e9a4305645518510817303bc05c4cbd821a06c408744038806090a658c3830b1a0d3262bc5910cad3116248809b071a314c23b48998906226261ec72f0d7601523b7c0ef0edd12e625784b8985713847414567872a159a613c0eb19792d5e01084d3069210241908aff9d5614520f0c1e1171d2bde39d8c7f0f3610843384aed889e0982575c0f104c52a1e75c87a2950b30346f24a7b8c7a046c1628e2294f31a446c84221844205746c98ebf037929de74c82f894eb10646c147898f12176a1ebc7511822046c15b8c6301c20f5a530c5ff0d1e315a52fc6330a5d133669084cc94bb1a6c252464788b61292290c5210c8e37b24bcc47d089e3a64773474b85ce333a379c68f159d1a161758cc08bbb117425145b19a6e1d422a4c7171b6e1b4463f84191a6914d61698cc08a5f09bc65844e5988a33aa21bc9791c421d42218c2bf1c3a190a1e7cc651d850cce272862683db0c3c3a541e58bfe1a120d0c4df079d04ce274833280bf0dfc1a3831e809306843098f03184e04cc0f2805f1e0e10c40f885050c3e188c0f681f3151601241298b0b15d6) (ReplayFast.packedGroup 6 0x15c20c5cab9163213ec2898193161a05c6182822f0b722c720a9c4fb14ca29a45358a67005a34cc31880dd0ece143a06ec1370dda1d3425681c90ae20a34147866f08e500e626d8039063d035601180bd160a136c1bd81f3163200e402b831e807313ec2c6872d007102fe1848b1c817b008c05e8ab902fe035205ec0bf09fa008c00080270a16074406380bd161a031c18280db15ca08bc016804302a629ac53384db0a6604ac57780dd06f60dfc04e8d331626020c78085ad06ba0d54106844304b219f406fc29905d9037601f807b02a60c3c09b81ed063e171439286e50d46304c0ad80cf01a2238c122824081b700b4063807f1c7607e40c58d7d013902f601684fd0a160c5c0e8826b02fa05c46098ae500fe38ec0208e5f013a118462a83d1017902fe011805780522bba013c0010046009c012802915de015c0d380dc80af075405f8abe804f00040ea802303a2015c25584fd01b62c245908033032e06646dc8b45157e009c5a740db80ae13f4255802303a2068406d81a5032a2c940198db9004e2ca206dc02300ae13f427d81a880af05ac00081d50046074402b8b09017e00cc06e8db9169e2d5c57a405780ae037c0b584db03a206b40ca8ae70a2a00cc03f80c10ed2027439380da835b008c02b80df15ca01660f88b0480af05ac0b884db061e000409b802300f6304c0d687670ed21db439386b90642015c0d0803b00b21a8c06b8af1032a2bba02bc16b000207540118b091642066402b8abe835b05ac26d851483532c140f98b188343068455d8195157106860ce81a7160905c626d86e716da1baa06fc16b01aa136c00081d50046074406e80bf01be0dec57f831e817f0744584802f1b722d3c05f8af481bf069c572802d018e351206ec1d1157200cc6dc8ac7017e2ada06ac4fd0692009426d8ef1026a154456f40bf8052136c03681a103ce1cb42a784ab00731db4287402789b600940c98027063e15542a885d90f1612a2013c72b0e5a1e3c3b685d90a9e12a2000c027166200e459a8023160e05240d581a5157a000457940278072009c0118b0703a209ac05f86dd029600bc2758af3157a146459c8193020224b205fc16b00722cd40118b0703a202fc5bd8e0f03c2065459f8b39157a2c7c27e8b5715e502fe0118b0700722cd426d8027068605ac0e88b2d006636e459f8c1d09d62ce42cb84a90ed21c9c579806d805230c201cc023160e00c60e88542804f008c58381d1004e150c59a402780462c1c013803100da06940d48b39157a0d2401c406d80462c1c0e88c2280732bcc55e8b310216040449f403180462c1c0e880330dba07440118b070066009c55e8af300022cd43638ec518090006010816b03a2008c5838033165a36e459f84d900621cac396872f0d8a1db435d80391662040400083490f222ce201cc16b032e06b458f8b3909fa0d242cb8512806300840e88023160e00cc6dc8b3f09b230c41a4878d1671009e0118b070a96074401781af167213440138b2d0b2e36e459f803102d6066458f84fd0a221d9c3b486e50e4e37dc57480bf008200540378ccd06f6301457986fd166900c60e8802f0db9009e0118b0703a22e3a011c54b1686076426e81d714de2cb40118abd005a031c01881b1008601b403880750072011c022810908862c7c54180270c261b240b984fd186e0562036c02d165a031c0d8804303a20c14117858b14de2d0c1a18171013a301c06a818b163e2ba406e8b391df6037a021c043020e01b20c5c1f51df903560d8802d027a01142f281070212141c129825d01aa393400f417186862cb40d880c703a20c14117858b14de2d0c007807f1dfe2ba4083810901be1b2406e8b1f04fe141a06fc3570c26110a06ec17309fa00fc5d040db86f60c7a018c143177207640eb8b2d00462af4063802d09ba152c5a181d11506009c06d8b3701be00c460c837f01ba1b84396831f06860d1459c8619036a360403a40dd818e00b40a28ef902d6062458f8b39034601142f280f100e20d840874031804e031c0168a6f006203743308133986634ca018c1451df2062458f8b3903461794665803081bb1b7c36284f3004e031c0168a6f026602741c784770b9617bc20380dd019e0344597829d182d037e0eb854b09ba07645968023157a050c5dc80db166e2a0c01380c701be05c436481890b2a0514371874f04a2144206fc1d70a962d5426e81d9165a008c55e80db166e2a0c013814318321054204837f06461cac3968b410d8a1b8418480df0dea09cc4fe4171806206d41ad8ccd00e9036e54180c701b62d54013802d1686050c0e88171013a0cd40078afd06b2190c037417194de0dec1c9838d183211dc20486fd0e561aac3628b2f01ba0a742e780cf0485036e54180c7005a29bc5a181d1026602741c9838d08ee172c3308eeb09ce036c364413394de02345f985cb0cc2036c59c8ad509ce3baa06dc661004e06240a286db0d9e036c0dd82b1165e0a2c14c8139048e2cca06dc3091681012601f8d208047075c01180db15e5008e0ec81d7165a152c1828143009230640e881330366062c117802301960d1c59b40238046137411780c1019609545748b3702e2017c1bf8b1f0e5207cc39f83651679062e2da8b408267152c0a1804918321b240998b5503161554270418b8692062c01184dd063e)) (q (ReplayFast.packedGroup 6 0x264e183bd137d00060e88023000207540048015004a299c5358b0917722c440238aef00920ac40138299007a031c04a8ab9021604044a085551295009e0118025008e074402482b10516000400a81d516122ee40048b1115de29ac5338533004e0a7401e80c70182032c55c8ae5162600ec080802100f6010c0e48b190de2011435b8052804f008c0128b0f008e074402482b10516000400a81d516122ee40048b1115de00d42998b0b053e091c01f8c53027201fc0608707013a1d3c1c98b13163a3094350858b0b6a009c2688b14804f030435085b50b562c5458c803900b2009a024c023004a00040ea80bf161100fe587828d007d011e0118001004a00245888015177207545848a6b14ce07440238b1301960122023c1d5161229ac53381d100ae2ae40238ae501820122023caef0042040418881d5161229ac533807b0076011c0c9817b008a2c545828b1909d2141409e839f0c82029423b86bf071e1adc6a5834300a9015e5358a67018e01260c5803c808f2bbc01d81010042014c35a86bd031601ec5358a6717e611dc1c780a507360e7c1bc8541163101160bd805e808701ec1cf86c1039100fe572807b161e091c70281c8804f2ae40e884fb007e2b9406d816b004d00fe27d8ab9007e06845828dff008a1de4038876b0686143a01fc4fd02fa012201cc4a90a220d2c27c84fd1572068402b8b04804b0054004800103aa00c45a3802516d22d740e880331b722be47078a7f14fa0784560810b0202189c2dc89490aa2153c4a0894b071a197c23b4025829207440ea8b471c1e2dac0b581a7032a2b040128b26804f01b46b54025819e3bca00ac0090002075401181d1002a30740a484f71811005600a84d116122c4401a8027004a2c4c1c9809d010601fc01c817102d6066c58284fd026a1bac3a7803f0686145201fc32f19ee114420883fb07ea10ac2d683b680732c4c55c835900710096013803514d6299c0128ab90362010c01f8b05008a1794038810906a6110c12e8506807f06c418280db045e00d40218595077229ac53384d10a1614cc2a5803f0ece03441a1807500e204243b780470c2216ea068c4fd0a1d00fe572803f09fa01ec37286ed0e9a056c0e480d11bfe2c62068c28b0afe07dc58781310b920b0415a8980804b1654268834b004a2b9402c81f1160a03440fc8b1881a313ec28980cf8aa61d9a02cc17f00b10096026809f00f600ec012402789a2031c06080cb15722b94589807b00761654012c02516320e7c5ff80270149009655c8ae50696009402fc1f31609011e2d58b1c804b13f40bf85131546304a00ac015162a009458840278e2a1b0a012cb09060a06cc0128027045d00f601a8132804b13a430d80950661005601e8543168d002600081d50046074400a80470012009401e8791169500f60d28148804b009426d830f0a66152c5848b15060a06cc01e8b1306fe0d1c02f87250e521bb439f8027045e0304572807b02ae0d940e480cf16320a2c0fb8b0f051a2c2c158861b0486187c2e78668807b16dc065822e8013011c02680150002075401181d101be2c245dc8b1515de042c0808009160a067c0f88ae5007a2c4c2db80cb01b900f601d802509b60d1c61e805e80132bbc08081d51612009426d8317061e00f40bd800916260d1c5b9805e80132bbc0808a6b14ce074406580d11616002458d81528013139c2e68eeb0552002406a40d182f6034409b803d0492055437386ff0d4a070c119418b8cbe2c720abc13700f600ec35140df808e005406f81d1006636e45ba8b5f009a0c5c57d810b020210240a9c4151289037e0e88790808f005400081d503a2011c06f8abf1c1e2b1206fc1d1035e07845a5404780462ae40118015162a074400081d5161206d4063804701bb02fc1174047802a008c58a800103aa2c24013c5b51639005600081d500460744013834306920d1400a8039807205240d281ab157d00e65338a6b16122ae45898305007206c4016822f00ea3c040388e3b008616b4084809d008a011c095820d0ede0e3433e825901be11da05ec457193d0056013834900020754011801515de2adc0f08af480db1b940b581a109fa09240ab40158046000400a802706920d140ea8bb9062e01b40e88a6714d60d14589834903aa2c2401c8ab9005a03541a18317017a0c6406e809d1a5e36347808d73142e16e46b740dd96260e340e88a6714d607545848039157200b406a808d08ee172c77584af096212d425b8b1d061216e430682b1045e31140dd823903421a8458583d3049216244ed89e113ca15ac58c40d58cc234cc1c68476817b0d1418b8e0d16122c4c58e85b90cca289c2a78a2880db2c2401c8b1b0179005601383450692136c18b800103aa152c5bd806d0812035455f8b49029203240b58199002a2c841bd84fd0dfa1cac396878f0eda177c2a7851081ab00e405ec415122501b65a781e1158d00e606380cb1585009e00081d50046009c01c8149161100e601381490071015e06380450bca05a403880f1198900e601380010046074405e8b0501aa015c0f88ae500f6136c29981ef03e62c3c58c858d09f600e41bf838106fa2c4c097806d0e4a1bb43a681c90ae22c7415c82c5061216e44bf406d81962bbc58c84fb161e2994534830f026e01b40a9818b0ece1d3425680dd0c76) (q (ReplayFast.packedGroup 6 0xc440d988890bfe38a40708c630daa304439e875117f206d40d5849d1bd632540cd41b58622119423d8e1711be244c4678d6307c615a43a388c283670adc4388193035206b421b8d95078a065c23c8156835b18e423e81ad100a0adc08d8c8b111106b671480e1100a11f431c82b70236318c1d486d318221c446328751194a0a44149865b19262fe424e85c70a66075426c83bd0bb61dcc2ac41a9832604c443887db023606b431c847d1c561fe42ff81a90ea206cc6088bfb0fcd06a66a781a9093906ce17383d6835b04c40c987db02360adc18887f7034e37ac21b87f10ff2151466780e905ce1f9a0c9c131032606943f241a98fda0ee41e283630fe9064e14584c3098e064c14584c3098e06a40c541ab90e2353c464849d07720f140cb8e11124906a6098887106220c346f580970f661fe43f8863d0572111c23c81a71b3636cc3d287510fce17dc2f98c7f02aa065433a845f0fea15b43f6869505ca2f9c18c831d0fde12b42ad87710aae2faa0d3c871078a065c3fa41a581da38a20cbc87107820ee446683631191055e18888dd1bd623a20a9c3eb06c504c6098887102a6065c44482b9034a055c08d8c7310f1055e0d3827304d618e4297815705720c343da88150ff6113c742826118ba1d443aa875d084617dc2f985d318fe1ccc3668721187619d40ca82f9101e15b440c820f026e05742948ea2834f0ae431c8c4705ee31c440a871f08323ae20d2c40102a6194c1458131091a2b5a0abc00d003a00640098157100e17c44be419988b61a6c1f24197898e04c414584c302a6064e329818a830b0fbc1b1415382620a2c26184c7030a054c40e818b8ca23bba0a9c185100a0c446f58193057221c46258e2502a61ec43ae8ceb032a065c0c58895118a117c0aa418b862237ac5fc818b093d065e1888deb1896389443881970782127a0cbcc4b0349054e35783111bd6064c0cb81530332230c5fc875118fe33ac65a888e833321c465a8198826f0ce41e0813683330ae431e83111bd6312c71283c1093e1d4463f86730be619d42b6856f083e065467587550e660ce418681990f721a540d38137826e04141a784d504e634a20d3c31100a2209c29486fb16ed054e0c98197062237ac4388c4b1c4a121c0a988c507fa0ce40d081a5996a22520d0c0e50f5633aa0cbc6af062237ac6258e2508be055443c83111bd60ae431e8871032e06643d786b117f2127c0cdc3c511b90666675819513c1065e22f831106261a544668527093e0da43a8804d18fe19cc20f85f1020a09ac6424193830a04c41888313103e23bc0b88deb0896312c4738bf90eaa1d743668721032623ac34a81970a4e117c1b48155009a2274072826f0209065e18887d9012a381c5b7404784fa011a0c9c13103260acc6e587d8832704c474f885101261f620c2c87102620adc64e8c110db21d443d8817f030a064c0ca88e717f223820cac63d0ad619d20c9cc9d18221d440bf81851c4a21e45fc849f11be062e46688dc830b21c40988889193a1b643d882b70c7a19d42b58c4b08b62974474417f862237ac4424171862223846f588ee82a70c444728deb11b104c60a98131056e046c6398edd10f104c6098880482af03fc006801d0032004c07e815702e2201c4bc881482e30adc08d8c4718e609bc44a4153826217fc24880ff003a004c0a980fd0072055c22a8859056a385440e88e511be05ae08d8d9882a71d2c442413182d604c470a85ed113504c60b58edd051621e40b888710262120431c8bf90ea6319432d854b0eba1c840b58edd0bfe0bdc1598dcb00ee1f240a9845f07f205fc3ea8dc30fa105fe1888315073101de2ff807682e309ac2ff82eb098e00741218cf510b105ae76e816b02e101de346807682e33854442413182fe191c0bf81710262385446f413191b238942ff89791d0a224c3a880f902a60ba439d845f1cba230c0988569078232ca0bfc1710bfe1a24346868f11be237446c8e2512f23a14449875d02a61c843108047106205ee1398e7e82e305ec34785ff08aa054c1888deb02e105ee2ff845502a611541888deb094a05c6442885902d725e443c415b8c06055e246845b1c9905563018153892603e47264139850a2ff209bc44d19dd04d619c83190e6904ce358897482133a1420c8d14820306045d740f39be6269206fc56b15ed03761e2856b047d035604a80d481b708ac29485c281ab26d406a80db01ba033c4d780df020203cc1d6893482030eb449b40f388f633ac3d786b1077a127206fcceb0f5e1ac422789ab106626a206eccfb1345036e06a8cfb15a201b407980dd01b6210c4208cf881bb01b40798ad1109e214467c40db819e26cc4d780db08f611e420989c881b733ac3d786b100da03b46ec892e81ab11d44d040d18d0a32ea067cc4b1365031e0b78bd280bf180c13e805e806b0b4430482790d2200d434040c183fe2f1a05fc2eb1b9501fe3248c7a80f7182475440718d1a3682036c0b10255017e22d869b1d9901661df854d0c663b0c2b5805795ee1e7202ac9a707da23f2029ccc90ce90126169812e808f03e43018d38808b00dc6dc40438c02146c316403f844a3bda01ec2250d2500e6009801d01fa393201ac5ff08be14743164027976206145d540258bfe148454e40238bfe29e200ac2d301ed002600483c11395) (ReplayFast.packedGroup 6 0x113407482bb09321d443aa8c110e121cec366811f1a22028c050846b022e1d0c2fa81230ff209c41378103020a008435280030dce1c0c28082370495048e465844d11aa11ec24c87530e6e0c4470b8e071815013e0cb87c7030a23042c58871009e048c45f888f08f63162091c185118232343a8872311221f9c23d8c8d0ea61cdc43883111c2e224c18c8c0a809f0afc2b6856f061a113c0718c0109de3aec365849f11221ee444787af0ea21d4c3aa837108f60ce465c8eaf024a1cdc39985f30146045c09b8051009d02e60f881850b1602e422780e3024605340fa849f0ea205a4757404f836a013c1a6831b0af907d646a88cb10660ce43a88c110e76047c0b4c09f1cf50536071814d11aa232c41a847b00a209cc5fa414d81c6113c186856f0ada0afc277849f0ebe3aec36587510ea61d543d78eaf024a1cdc3998cb9013e028c05083a5074611a408b85f3029a20bc41687b7036a04dc0278c0f06360d320a6c273020a0bec028820f0422396c422412381c6113c07f800d096a004c45888b3067211ec41987510eaa304439d8733044e047c04f8e7b1cb620ac039814d00a233945fa818f03122b3205cc185001a12d405c88b111661fac2268e0b01e209fc41985250eaa089c4158733185e296454a804d0a16339205cc1f1030a003425a801302d21fb43fc8c8d057e1d44091822705b2027c7368e5b0fba01cc3f0814d042202e45ee8bd90b6609320b4c1f111120afc07884630c060c4c16c82568273395c0c281390542228209cc4870672113415088a3115e20cc3a88c110e7637bc04f81390fd2038c0b482b3059a33c4445846b0bf21d0a0b4c22d098600640b4820883df06140bf81f103fe0a840f788bf119622c423d81f5093907be74d81ef03ee22ca0ffc18503fd04c60c288c101fa21c42b4817f026207fe4088e9b101d04c60c28131117e15a446080fd03de07dc0fcc2a1116507de64681f58c921d42098c185118221c41508569030a04c41888deb1c2e11ec0fa87510e7635c443541f59a1e25d43fb41318ad206142c581f303ea1cec3a888331b36113409841f58ad206142c58d71026215fc03f88ca83e722c445a8d711aae366a0bfc8a3114211346b8873b02fd07c62ff868d0cfd07be4518cf311a9079623d837117322bdc3388751083212620ecc8110a9a20720dacd2909aa13441c141a788f6296a0cbc0950f8d062e15e8dda830717e4406881903660af42b583411b3505ae62d865a82d30aac0e74157856a05aa0a7c3c51b361d5439987530e6e11e4226833906e20c646588e9a826323740c288c281fb1f1c098814f111206d40c580950bfe1a442488311001a007425e84b50026365c72b82d5044637cc32e830b055609e41418dd302a203f401c81690dde183c22a845f0c46231c1f98183160620c2098c13110d1053e0da818b026218f40a788b70fd61f342278157101a32d444685f9058622dc4388095116611ec6eb88b9030a23040f2417f8ea220ca0abc1b50262053c3f5818b02ae22da0a7c871001a007400c8013032e07640a781a702fe37cc403822304f20ab4185881b0d3a025423e8819176e20420d3c7c9059e1efa0bfc00d003a006400982d3059a201a0a7c197034e07640f787bf05a6124c1618401097a04b4220817f0d3a00fc141825b029e1f020bfc197034e07640f787bf05a604bc04f82c30bf2113c31e88710faa0f142b58dd7047e11f40bf891283df113c43882c30bf218f404a8df310220ef40f2c47b0f4907660cb818b0fa637cc40a4197834e062c43c8157858a046c2278c7319e2304436c87510f6221c40ca8bf9093e065c0ab41a78cd606d426184bd0f7a088c0ec85890d3a37cc3ed81a70fce078613c82cd061507660da81d90fce069c6f987da834f0b0c0da818b0fe6046c0748c9b06221fdc0d38deb0a8a1fc20ecc223036a21c413c82cd03b215ac3fa869d061507660da84750fb60b140c587f3059a18f433a8bed0f521a6434e8c650fee1fd415585eb0fc106d60da87c6839335e467541c380d614b430e41bb8d2207920dac131027221a20d6c463120a06b44f041b38622003400e80190026204c6f5881a835b1a7414284631ade11046af419b84462b620c9c1f70d01062e0988c6110d104c609887e5031606b40c9848d1c16312c44d418b835a064c0c5819b026206cc3798c4b184223ba0d9c24508b6123401c85ff18421fe20d6c19308b612340c5819b023604c443881ad03661f9c01c85ff19361fe20d9c45b03661fbc65d87bc8367194c26184b506f60dc424181b30fea157c02c8dc30a9a1fe43ce868f1566122a0d9c7bd056e046c0ad80e1001a004c34d815300be0fc43f687dd00e60eec1d48c49031a2b8a0d6c19310e206b42468e0b06222b3c70b86f30d36224c4f0889d090201643e48df1112106b60c9818b033621c40d687c71be221ba0d6c6390236121c1b881ad1c6e1b4c5fd41ad86222b3c347869b1c2e120c470805911b9064e0c988788317064c098828b03161fcc0d2c45b092610042528c4b0d1e2b5a0c5c19310f2069414584c3098e312c0c5419b90e2064c40a81310fb6066c40c80130032003400e848d1c16201c15a82ef0516130c25e86f3103e162417681ab8ad62d920cdc69b159d064e0c9819b100906a615c8194833721c40c981a9035a))))) (q (q (q (ReplayFast.packedGroup 6 0x58e370872d0df90586124885482ab109c6c2415394520c64507414f857e15220a6c2b7086d052e16b812e826f04dc648413999a6000a09bc3d5000504c62b6857c824736743b0411f9a6a059a081c44f17e103f62008ad6818f113466e40b99596366a05bc11b08fa3912050c16304cd0216241837b094e28d42a685dd07da0ee41ed8a1114460dc419c80b700e728ac22483190e6214346b3899c80bf19342e8404989be079a013c02700922e6c0ba817d1729009e02f8027030206245d6405f97062e040c78b84809305b40b980c6800f052c36e84b1000e073a01fc2ab05a6012404380850a8e124c096843508ed00e61e287851d9d000e001803f1009000e01c886918c2000a01cc00301fa00e402f8edd115d017e01c811f111100e6001848d01fa028401c88610c9e36ac47440398142000c01c848d1c1603f4438800d002602e43f488ab0332054c02f88a3114220a403983bb00a21f2c1f88ac28173000c01c8103057e0b6422d80b908b6064465d809310962d8a081c0a1000600e415f848d1c16003400987d50f7a1a6c0a9805f00de1f3c3e0805105b22b82050c7c7098619ac25e858b0b1221c42b5800308b6312c0c88cbb0126028201cc00308b603f4438800d003a006400980391116040c44b811f113a0afc2b584a50d2e226c31986750f5231943e48093197620fc6de8890823f29840014103894e1f2205cc3f1094500e61778003007e03f415d80b900720bb408188ad1a3e047c1f887ca823f03f44578871098612f445585890355040e24684010ca62b5a01cc45b091a17fc3478acf007102e60018a61000602e462588848173222471787af189a1ea4632863317ee11a43e386530006116c04984a319760fc46e9865a8007000c43c404f8672062a01fc00310f2013c01f8c4b08b6055407e88710f961f243eb8d410fb202e432787d4817338bc3d687810ad602e43e8809b09461f0c1dc8e808173153424185f90c661422027c03f009e31843e640a19ba62de2027c0030fa600fe01f8cfb034900fe07e800319f6229a001c7c7000600fc67d80fd017e22ba01fc871032e1f1c001804f08f603f418880b9007e02842b588ab030a22846a7875118fe11d444582bd1aba22b46f586951b7e2292050c3bd08f60dc45cc80a10cee0af4445815508be3a6c450403f90e203f41de847b06e20c4444f803f1732079405086770e820acc6f588a5047e027c097403f8926100425e85690ad622ac169822d0d3a02bc6e4803f04161104141825a81731f1c67d800281430ef423d8419084212646ab879a809f03f467d88a280071f1c0cb80fd10e2000c02780a111a2228c05c88d503f215ac1e283111db201fc3a888cf12ea37ac46940b990e223441e280fd114617fc1658ed71da222cc46985690f0a3a0415288468143065c3e3800301fa21c4050888101720ef423d849d0eba1c842ff8491174a22b46cb8d63199e227c2b482b305ce05fc445845f19c600e40e188288173065c3e38003110202844388ed7174a17fc768856905960ef445d87851c5a0a944d940a19102130c25e858910e2013c07e80a1020602e41de847b093a1e143a8811f1db238b40498850823f0ef423d849d0ea21cec6e6809f113e22f4391888d16f2154410d89a4817312d426183bd08f60dc418883130a96157c2b186531bd6047c5e781230f0a118c2ce850b093a1d4476c80b903e5048e091889f116a1fac11f8c01013e086c4464123857e01fc27787f0823f0ef41888313117a05c40a787851196168422f811f042e0da40348834823f142c29685a5042e20d2081c871077a11ec24e87530e6e0dc40498b711091028626184bd0b12013c07e8103115e028408f85510a9a212415388ee823f21c41de847b093a1d4c39b83710711028626184bd0b12040c25a80a10abe23bc2a68b78820721c41de847b01fa069c2b580a1093a1e143a882231a6e1c8c04f889b115a003400e82c90412082c72d8e6d02c2374c42682130b41028634c8b7e809f03f443884c3097a20444058819009e0b2c2c4881f034e15ac40e86990141013e00e800d00260064027880701fa202c40888710206047c76a881e823f20641de81a70305040e02784c3097a2064438881101fa202c2b48589092217fc76b81d9077a0c441898e9b0f0a203c2ce845f0a1600e405cc06706d1013e26184bd103221c440883bd08f603f4405804f101a02e408185690b1219ec2488ed71c1607643ed8d0f0f0a1d4471685a10e761ff410b8dcd039614ac3fd4103877a39e440f81a70ad606cc11f8d9b013e1d5c3c08e2d04361ff205cc4c3097a206407e880b10e230fc2c4881f034e15ac40e80a1956a36aa027c81910e203f440582cb103e069c151881c80071f1c0cb80fd10e2003400e801900260614460813103de000c408880b101e0dc40f8844d103e089c41987510ea61cec63f873718ca37bc04f804f100e0b6473d8e5b0ff61ff405082a11019028610880a10d2a20743198dbc81430c445ee8bdf0cda0c646de81b2809f07c440f8185101e11ec150880d1c5e0e140d9400390e203f40cb87c7030a230409881ef090e04e443081f10172000c45888b3117a223419c844d01d20b1c2fc88330ea230443a1846b1a21000e0cb87c7030a230407e8871090e0c3402788d50f76232c44e847b0672) (ReplayFast.packedGroup 6 0x27721b4c90d120e243c4898e2f063235243d44365922e0d84085836486c30c8c48340d1809e194c17782b101a2025c049804f01a20c8c65f890681a30bbc02786530562024c068433f93b201644ed40d186c2013c601845b021603441b28e89067e25844af836912cd0cfe19f890886d338bc62d8dc286cb23d4488805906ca0f7c4874365921a241c489833907fa1124250436181a20bbc02786530562116c04981a886bb25a402c8966835306a4744890911ea0cfe0db8c651b86243a0d4c909122206a43d78c4d11e6353447a43238c6614bc479410b999a185c08540d185de013c32982b101260342076c3611291034634d891681770b840e1404f8d2e02ec07680bb0d361bcc5198a371806034415280cf009e09ac085410d842a247417c87230e2d013e0ca82150bba0ee408682f51be20fb41ed8e33009d065615e82bf12ed013e38b8719009e31fc2b58a4114a6294452a8c7d08da0c8a086c8f7042a0afc17a8ed30e2d0346601897101a20cfc48e40d18bba37c41f683db01a2288450c8b53141d034651c8a41147e043451e40bb8d2e0d7434d819501a228cc34780ba809f1c5c38e873b18fe1e047168a53149e013c51f40bb98ee0d8c67d80ba86c709bc4f140bb854a033c10a82fd124e1c5c61283b918ea027c05d8362865f30941dc8459065e1c5c1b1cbe9124503460ca835d06c61a3c24680fd184a0d941f68e3101a230541b488ed01850da61b483790e2e05ec17b826f1336011c4f143798e7631fc0d48a430f0e29121b6c1d105610da6523863d0a5e32fc5204365924e0d1e48f863d0a5e0d1a1b1c19506ba1a6c524868f14ae18f41b0c52f197e27820cac68f06ba0d840ca8a37054a033c34d845b123232ec25183db0aca25c410a80e3057e10c436b856b08e2294c297855114820b645b14195946e116c1ae8361184a24641f68cbb07b627cc15c8363130626140ca898686c7327436c87b1035228821b0c69b14650d7634b894a86b7038c0af4347997e2472199c3cb124108f604a834681a7034c11e400f801e369a12dc4ed0665064e2ff81931ac105de263831504b605da089c4bb02250d5e68b812a847f1d8c1324177862608fa0acc17702b10d4e0ab89e0869f2b2c6f1434d928e09bc4ef415f8236057a1a5cdc31b5232721a4c4831d850d1e0498564817b12cc2608560808b115c2a180450179028630580a086830b1c4f1410d8f0e330c086433f984227ca19ac55d07c10cc6135825e865f027c63a40b7856e02da02cc48300b101260148048832f0c140cb42718c9609c2098c3bb1815028e0518130864711fc73142df89220b7a012c68d0049031634680c4847310ec61341b7858a17f201bc15d04721dd401b81b686430854029431f8ea625d218ec3710639057e15b86d681f703ec0af8264863b0eec695431b84b63b4218bc3ff06560db426641959b0e0652188c2731cdd0c361e68e80849b153412642f38a7a1582056c00301590a5e1e38cde84c70a5c14d826285e3262c675898c8597180c57542c9920e308447a42a7946233ac4ef41a384de068a151c07d0a6e36b214fc60307650a3e2bd8bf8851b04f409d81b684b3084412c428996a20bc45b3427185c60a7a12ecc671d09096e2c38003192d096613682f284af32ac6b0425584da2662129c41b19a1094615d80e90dad02c60588796849b0f2c2d042098166021c1044115823618f41628114848709e434882d11b05090615c818c820309fc3018eec804f0404013416789d6059a11fc3b7000504ce09987a283470af422782f70a5e119c74c418d8c6611f42278c5d1d0a09843a887530be617dc63f8c650cea3b0c26c85310f110436162819481db1174076810c830f131425b85a882eb16040588ee3076905be001848f1c2505b6047806708c2343473b833e820305d40c381a302022f5c0b68bb2820305bc0804175973e2e5c0c6817515a6068c5c34233830e2e7c5cb818d15a5061e0c38add03022b6a0c3c1871b1d088e189831500060f746a3421b8a7e1702004c009139e271c1e389c0841b121c73841ef9d4e2d420eac1d503dd07ce1e3896483c308940f041ef83de2e420ebc1f303ad018603086dc84170f2418c838683ff000410581ff1699082e0008b3a83ff074c58b41af805e06bc6dc862683f3180c66a826683eb362433381f483af075c5c941d597862e2c0ea8b9c83ef151c23b41d797b6075c5de41f58bc2179c294857683e707cc5d181d3178907ce0ea8b8c83e310d4219826283df38645dd41e796fa0c245a641e58b0a181c76841d9896e13242f741cf8bfe1a02030c0610215072e26c86f6822b0ebc1d88569013e045433c41c38c960a7a0dac2f90e2e1c7c0d9cc7f0d6204220d5c11b056e1b4417b41a788be17fc3468cfc834b10cc2a08cb683330a0c28f8626832f0c1c5a841919d5a24aa0c7c3cb150a370a0c5ceb3093101460288d00830b046c7474183981a19520bfc7931cfa25820becc990c2e39720b9c27f1885056e2028402810b1bcc0ad808511fa129c02a8df1019e17741dc83db1342359c0b9408591fa033c6f889cd010a2b3a0adc15b11f905ce15e8d5d0f5a1e044c4817317de26c20b9c9b10a1a168c2d2856b0a9a271a0adc27f01e2056c674805a82e318f415c82f718e229d438f416986b234920b3c4f50c55)) (q (ReplayFast.packedGroup 6 0x12141dc8009138a26f44e88ceb067a1ea40668df312b9033631e85f904a500261dc804b055a08b44d9825d049233ac3d78c4d0f5218cc1dc85f9037e111c23c83fd092a12140748c010236128477a8745066e027c1b78095019a04540048067126d09760df8843108226e44dd8d0712b630040a789328453240411489a0824f3134074811b024e0e74354425381d2046c725811484530a3c0df4061845223fc11480611be62562030c1bf08f20182114c1bf04520ab44d989011be6320c4ad42298bf2012c0df844708f20b0c6ea83cb078a23f44d489ab0eb2269a025c8fd037e11e402582ad136618cc24b875318ca196c0d6c0951b19012e1a189b1009606b434e81bf08f201d414182291b120ab418585d313660acc0768c4080eb01d44788903159106b60d682499be6255a0d6c9b1055a26cc0df8479019e0a8464180619b3e06fa025c285136223f415689b30c6608b41248343037e111c23c84950542018412282c70bf2012c3d2809500110186116869d08c606b4067804300c2041c4c442498a6a255a0dfc005135d01ae04b8956808b0a040358045037d08e63af8ce2845f11f40d54209850a016a0facb1d1dd2074c5a041e3889e3772056c0b3015907864c58955184226320d8c1b1121107662fb81d91a75036606c80d70d4d077651b89e3180225c20c1c54d0306378a0ecc4ff084906ce23d868a83630b2448d41a9889e038c3598dd882ef000c0598176826704cc1bf40a181421a1a0d2ce210e46274a0cec96112be02bc4b94177896a05da0cac497079a14346b4417d96c22d641248b2a821b05f41e5810c82fb25441e2894e82670f2c09940d1844e034206fc3bf01bd053e04a814e82db09fc16541698d2a07d2091cd4302450586173817c829f38440b6413588720692087c51f0c5504361de895281930afc06440af9a3233aa044c0af011e0222025cd1b1a3a10b4059858100ca021c0258206811302241ab410b81fa34b2083c0271c0208ca076c79d03661e8a068c58104123472067c69d03c1032638b814f182231fc23484671c3d030e75d871f05f102c632b808b8ba63352020c5d31926010402a408584de1e0a039cc5f0bd5018e23e825c80ab11f402a405d9b362b2c640405780da10fc0584055950e324a027c47d0bd60f146d8401f80022df2002c0050c8d004610a8b50800b007c002869f121500160278011000901261548970800b1a3c002404184a61e72002c0051235007e008804e800b013c002801181923092002c6970009003e31e8292800b00140078011091a013c34f866b08ba010422c8c5105da0ac433580fd005a078c0ee808b0092390c0878d730ede03ac3e2801e809300b41438e6880230014020845908ba3a2434d800f0bba013c1528e330aca05a402480850022245c2a780570f3a31fc717837880933144002404180aa00142ee804f0d3601041fb83591c2e0d541af80630686000c34f866b001e11742468c510c0a0bb4024810f1ae618ac3bd81d90471012608386110c2e110c554815b14c62a9455085c70091015634d8005009e177402083f700d60a943ad869f045e0d0c02a856500c6003c2468c510022245c039854f01862a7c14c8d328083010434f8e868083001402082a500061a6c007808518a201cc48b854f042a0a942ee845d0d3e12341c6856700ba0a6423b8435153e32f4117405d8bba0e34027802d0a9e0a9422e869f091a030c553822f033a06c423b805d197a2ed45f1829d01d62f840b08d2c818708542a78bda80e70afc15e895e80830a94002869b001e033c6288011832a28cc0868970801f025c002c9190d36116c002800f0352245a002c011009e00146a1845907be01041918cb5067d010631980ec8023003c1a3894a801f01cc00782bf12321a6c020400f8d36309448c800f054a013c00880d107b234ba039c2a511f9010647980e300b2245a008c32112dd003e1b0804f000a350c63b82a51466003c1b1894a801f0d0c02a8215001e0cbc17a400f857a278a002c005002616c2002c5b1001e0014008804106ad015e3198dbd0671013e0858697069601cc1f6804f18c21a3c61283b907b6373c50189f900ae28144fb89fb018604d202bca4d0c66015a1a5c07307ce309202bca4d1426015c52543399d86120450940578ad6015c1bf41a189120682085c04f0d36318450040c38ad627ea039cc61009e242a02cc54f042a3a7c36b84690f3d013e1ae83ed00b2013c34d868f08b604e451a8887184a284465d83b907b6286c51184830a9a0dc419c8073129a0d2c061897280e7042c039434b946a286c2a68653069627d415289b50aca08540658b4c86bb0164347891a81a30f4c6124059809e1a6c22d80d1054a0d942518cbb07b60df402c821506ba300c770833e80b326ac02c89a886bb33ec10a835d057e0da21bec45b09460ee41ed8cbb0c6626c450b8a1f1b7a0dc43d1873911310d96068804f06ca0d8604b8c7706c10d961b28c0306f90dfe2a6834886fb1a6c02780d1054a245c47a88fd11e60afc10a854f01c60be436b871908d20f3a190c63306410da631982f900a61c5c38c856b182231944b489ab128633c42a784691d850c8647a891111fa0afc2b5832086cb0344152804f0ca61a6c22d8365122e309422c8e89077236341b0810b06d10de64eb89d91a06) (q (ReplayFast.packedGroup 6 0x37f4519401380260a8450040138026035c4a44013922e0a2c43f887b0042289c0098bf913c21d7439080f30ca603640048311133209f410f808e8043032c0728003089e03cc742875d0e42245c4f0860308aa21f416c8311133209f410f803702ba07340548202802709bc15d844f01c612145fc80130ebe0bec0818d990ea2046460880211d2903ce1548a3281af032c62889e08197245c00182bb10fa36bc4a48b23144e32240518254811f28cc065811d01ae0afc51a8005054a28b4004844f1d0a245c3ae808f0e420c444cc40d79466032c06b8b5b05c20b6451a8a5f13c1039600480d98126245a06bc0cb023a0bbc139826f1332278416c8289000a1a840478916819727c415b80cb1466140c06ac0051459026e04d8008819b104c51340cb989628b44f88c9d18221d44060c4131d41023e00185ff12de21f410f808f0d1e1a245168a3308fa028c4a480e31bb21d446088c6313e20b8476885831b5e278413e804d02ba1e5430a8c99014b3b2c0dc40a38006339a047c96f0c8e02ac51689f102360adc0478a33045e31cc1358d651291023e4b78647145a02ac4f8887d003a39044a48a1f089e32746088751012a20cc50b40758006016a035c093001101862728258803b000c6b185ff0d1218fc2318093189e19a431280950b4d0066001888300b601ac51480191406025c4b8801d14660a1c13f899b13c601d45178df107da018203ac0e90576111c11c4061943200745198287133601ac0308a0f02a614341e480cb065901ae00188831645018600c8a03003a28cc03082871336085c0498095047a377a030c0031106016a00ec8831cee129c5178883003a053c2538a2f003a02545078a1902a60f1c6c8401d816a28a41dc83ef07d20f746cd8a0f143228843a983190e6e04c200cc003055a006413b89e3012e25c415089f31106008c6108a368033000c04b82ad12e2001451782a113e6220c05a80230ae9004e22780e3057609bc3658104801b0d3c1264003862a1f1c189800311ae1f1c03580930f8e0254030800d0986007400c84b5002600242b181511c0607fa035c4cb0f8e05dc03a809500d60184001848f062a130c20084b50c8a0a942af8dd30d422df203ac7c70006123c265817705420ab407e406b82721f1a030c2230f8d0146152800880770abc004403586ea14f41cc4009801206fc01a89b5107220f404b895700a2268401189a500760aa420989a302ae26b201dc035001226d441c883d004626942ff81bf13660ac46798ec9136226ac1e288fd12ea1d74390803b00b50146628803580c200244da892f006a0bbc1588ccf00a209bc17389a0806b06fc497844f001226d42ff8061134620f441c89a5055a1a444d980550ba601ac1218279006a0b4431380750616067c0fc406b855a26cc4d18009136a06fc4d0818512ae32b416b814b01a60302028c1bf199e0acc644805080c323f4004806100d626d2030c061011e30fc49782a1134a06fc6d789a0811f023c325816f125e06fc15489b308fa37643ae8721054226946d785ff0d1a20e44d08e79136205ec4c48583009b09f4026408f811e018449785d3055226cc0df847d1bb21d4c63286570d1a06b44d8408f801202ac4da406788c2019c728403b812e255c0df826b04fe0a1c11789a113120aec4d18ce319e626c2010c03b01ae00841fe80e501b21ab435f86e900761c24052808f0e86093c19d8158811f1c1437485f50bf608dc0ac824a80d702fc4ab4061801226d2025c033183e3b14729402981920afc17b40098052255c0df8009136611f46ca804b134500260048051882626b2025c009135a06fc15089a5057e104c4d984551952174c62e402991fa342c0df88fd0cd60354014844f01f2012c09782b31ba22682025c11d0252012a014c8fd023a00a407940159b82000c00a404b92ae20f441c808f014d00a617780290ca601ac3f087df125223c40478c69014d00a6335802912ae00244d68ccd08ae26cc335849301aa19846a8402992520354478400980a200a463b80a3001226940df844708f2126c3a88c7f00c224c4717804a80c301440148c7700c1028e04b80298052255a028c0510052255c0df844708f2126c3a88c7f19d632d44d04051837e00a400489a512b6014449981a3196a26da028c029012e256a014c1bf08f236544d180290c66012e15489b2805306fc22384791b4a26840148009134a0afc0df844708f2126c3a88c7f0ce617cc2fb85f1083e3abc04f875318ca01fc2b480c91b2a20ec02582a919120be44d9820f0bae196c0e282d91cda2ccc4c4826301e23362026c05f1476043a025c009134a06fc223847909361d44757809f01920afc135827f04fa0bec497898917de06a402888fd1362013466d89a6805300244d282bf037e111c23c849b0ea231fc33985f30bee1084092811702321d54399875318ca145c757807f081a102c01482a91366195441b853109b60c3c2238c0f01461d2401d87770ae6163c2c6804b06a207b2030c1bf001226940d189a080a309cc028404b888e11e40c14009837e11e40048d950542268a004c009059e255a004c2a1045201844d080090bf206fc223847907fa12144d18ceb05861ebc6ea81270491002602581bf088e11e400484990ea231fc67589bd137208b41f7825c8013012c0df847907fa) (ReplayFast.packedGroup 6 0x4a44af8ceb0f52319472c809512cd04a60678126809f00144b6808f1256113c00482a112c2395c3d38021009e25a2093c0950065024616980908113002c0444125800a0d344ff411f83ba252a008c1d1002101160e8804480970744025401783a2005a004c2ab001103460e880d082330cd4004411783a206ba003c1d1000d04560e88c28821f0744110410583a2314a081c1d10a8d03f60e88e4e81f3074460d40f783a2379a043c1d1010d03ce0f5800881cb087400440d983a21592060c2e708aa383465484f30182178c05040a785520b643508be48123024405340d78bd22862033c9e30aaa2762001c00300cd0136001804c8143000c05040898006022206ac003047d033600183168197000c0b440c5800604d2060c00302c100960018024817b000c64c40bb8006345a059c0030189008e00180228157000c29040a78006029a054c00301ed02760018cd68127000c655408f850a016e001800b00b5020e0fd802680d3118c31540359d8617ac4fa402b854200144f78a31058a0b0c4b682cf13bd006e00d82a103bd006e0f48033072e0e5403482ab0036348c6518561099e00cc1bd802b168e2c245a48b4501062d2a015c03306f60aac004808f0126074c59b802b006a2f02015c1d3030200ac0418b00805700ac041814502c62f32049cb130042166c58a408f811e2ea401a8ba6811f074c5e58bc9006b166c010401b80660e5c1ca8069003629cc5388034803714ec29c81e900660e5c1c8839500d20aac0048a9b00660aac004803514da074c010801b0b262a5a041c4e3005606241a28d8b09ad01a60198391011e0aac05e8ec70612096c331806904b6020c179408f80660e5c706408382aa10cc314408182b611da034c429087218a2022c00309721584262853904ad00ce15582ad004236341c580810006023c0a482ab183e307425884b30016066400183030556002415680931bc2023c0a48c1d09d600cc0108d8d0286002c3488069143228dc1e580450ea21d4c60886f90e6e076c2bc83890382246406f846f0032029c51080b3129625c4735834119e1011601083cb05560ab424b8de31b36283c2278a29008a252a034c2ab055a37840478149183e307414184eb004236342a1808314363b0c3d186b1092e281c3cc8069121d020e001802107960aac1568de1011e052460f8c1d050613ac0198d8d0a860e2c0058005054239940548083041202742bc865b0f461ac424b81e3127d02761e58737063d020e04e83fb01062ac455740a98f3230e40348433087234ca049c08f02920aac60f8c1d096212cc15680211b1a150c0028a15145e024c3488a3106fe0a84706879d0f4627bc5128c7f0e72082c6758a0d1876277a049c0030016066201fc2a1007d023e1c582ab00120ab40108d8d011e07fc01bc2ab00122a3c5408036811f0aac15680211b1a0e2c040c20f03cd00de15582a10021006e5488a9308ed005e6b684f08023021c04081f68017002c0088864802733344894011802e004c42e8011110e006c400811b1b2a38ac23c8883082621ca00dc0a90023004c42e801b0022200401b809710aa3b9c3f14011802621740088017027612fc0498883011e02dc11787e3041e09ac3468edb19d2041c411409399da004200dc01310ba024c40082b70035024e009885d0022005c01b809710aa1f8c4bc86831105006e00180170e3e1ac45fc88730e2e3044009885d0022046c75d8c63194e1b443f180e110aa11ec23e8ccd1c2e18244368883064a09ea009c01b0026221a00dc01b002e0aa444180bb10020afc07686331b7a0302008c021002221740558017019620040498887057e04cc036809b10d9032e008885d0177005c09f814104e2025c44387e30346215416d87c480db11f4036409388fa04fc0a081c3054a0acc004806d80b2085420d8a76802704fc0a080ba80230044009888280cb03e403640138026005c04b87e312f2024a009c011002e200404780ab016e08bc107826b00261f8c10b87c51046019414640ab8022220a047c2b7002e140c4414011811e02ac0088017110e0084400814d079603063e2809510d902ae00880a9910e02a4049c09310a902a604b87e30346005a049c0f90c060b94749408f85522172008c2af0d1202ac31f8193199e0b9c68980170012104c008881713c222a40ab88da806f182409e814105d203e4134401b8012024c3e24017800a21da005c03706060c2415582ad027e04f400581870409002e00184c5003600dc183800b002e12dc2648303023e0c241558009027e04ec0a081d51712075c1238854806f000c262801b011e0c140058017096e1324180811f006e2152047c13b027a023c0f78822811f0a0c155830b056604ec004813f03e900de09e814102f9008606a8013800621f40098a35004225bc04489168027004c4b780bf122d004e01b8a01011e252400980e313e2318c15b8c110a061d440608a32811f00dc500887d012e25bc00989f1011e28cc1178c5113c209540518916811f00dc500809712de008451a801313e2104c6678a2705ce0d4a01bc037122e023c6f9896e811f023c519847d122e25241558009002637644f8875318ca396404a8a16811f245c6f9896f0042365c51a40378006025c4b78021146a21f40114021802627c4010801313e2365423c80cc8043)))) (q (q (ReplayFast.packedGroup 6 0x32c4ce4061801604da023c11d007e011c00582eb0151011e08e803f012e01944a6806112760ae4023847d001605c40da8c5d01da09ac10785d31d86152c65a89391ba20724136844d07721664496893f00420ca461c852d018a16fa032c455008e01942038061034632d442b88530482274a032c047089e01844fa808500a9011e08e8047013a28da023c11d007e0184032847b012e104c4f9807502e2011c006409d882600fa032c065023a00fa032c45500ca025406b8ca880cb104c48c4061812e0aa40328061012e124c08e800b013a253450d803f07fe115404980990c6211dc1bb80bb195d027608e8633007e11540498cfb012e23ca049c44f00c602162e98ca880c30aa404b806100cb28dc63b807480c30184044891a80c301442aa809706921e743d18c7f0d6238bc6bd893905b623ca02ec0bd0c2a029202bc2150041012600182bf056e05fc4fa8d3113e500fe0018049012e017401f893d1be623ca01fc03f1be600fc02e8097009e27f44f3847900ae02540ba89f913f620cc1de83710ea21d4c39d8c6500c228142f680650256027c18e82df08be27da032c9e7001610bc0698ce1013a174c6498a0280c331fc675806480af11e41fe89e7004202fc502806113f2015c4fd80dd1c4e0e840d08065996a2752030c63d1bc61d4463f80df19d627ec03289d4807f0174057806100ba00fc50282eb00ba025c02789e7199e0db450180550ba6333c5018097009e04b42178ce1004201de0c7809b13f100fe04b804f00c2002c00482ad00ee27d416b86910bfe06ec01f8dc51b8e007c0898de9012501de1698009055a00fc096800101a63ad45e38691146d018602e806113da27f415682cf016a02144ee406180ba025c027806100ee02be167890a80c311e402e808513ce00241568bf913e61d4c63280611d85021604b804f015d01de4ea89d300120ab44f18eb500c300fc000405d996a017404480610346241a030c08900ba32d41778097009e018404289e513a6344c03b836d13c600840c7809b13b102161378c89056a2422030c05d196a27744f68a2b12f2344c514405d996a025c027894511e6025c49c893b08f2025c05780bf1299013e223844f12890126001804900a2013c02e82a119f6242a02ec09700ba018404281a319f623ca042ccfb120d01d64a581a313c5018604b894d13ca09bc64482b31b96246a02ec09705c617fc69f868d004208546e58907010a23ca027c9dd05420aa404b805113fa28a44a2826f034635ec515875d05c617fc69f868d0e423a34010404998ee000a006c99b04e6252a001c00b0006003413f807511e9003647a800d12e201244b1800512da24ac6bd87570f021d74390875318ca000c301847d009e00840bd895504fa01ac1b6854f1d3e3b0c32b82b312e6174c6bf8db70ad20c344b2404f8006013c02e807112e50176002896d1256113c00689710092258c028896100aa3ad426c86390b1635ec3aa87330ea631943a88c7f0006180c23e88030ffe38fc120817115da19d42ea826b04e610842fb8531024634a40e5829712c9013e00689710092258c002896d125635ec3ae87210ea6319423e800306da0c4447d895512e631042e98eb6809300344b8804f11e90036156800d12563144001400d800600343a58972801b258c01d800d0eba1c8418889550552002c71f82f71d3e0be41358021041e032a006c00512da2fe402e4003800a25b44af8003125600344b1826f009225c4154817f19120176209896a8093257c002896d000624ac0068963034625cc13781290ca635ec1b6875d0e420bdc17e82b3042a37943468020801b00144b682ad000600344b8847d1256113c030400d801a025447a40038252002c02e80490006333470b84f30bfe17a42f1831b06d9000e47a805d0005012602e896312be00144b689730bf20af405c896b088e11e41308049033902e64af805d12c60af4002896d199a174c62e841312e101764af82ad12e201744b980b9000a25b423e82a1199a25846dd85d301da324a05cc00512da0ab44b8847d12d6111c030c2a10339017600580228007258c094800512da25ac22384790006008410a806112e6003405c897106da0dcc4b483c500ba15a476a40b992c600144b6896b088e11e4001802100c225cc005801c80c304a410a895f000a25b42fc82bd017225c4154896119d637543d883cd0e42259417a826b1aed000e002896d12d611e422389630252257c00185d3026225cc2fc82bd18d625c415486650cce258417680611baa25541dc822b04362efa098c095001904be679836c8007258c0058003055225c405c89730bfe118c3468d3f052a02ca05cc0b912bd000e002896d08f2111c4b1812912be002c4b0836d02fe04bc4b985f91baa025400181f312cd04be21e800c8253257c002896d0012258c01d805112e225844bc892b02521d74390800512da25e4495800b1dbe09b44aa80a311e904a6005812912d639dc47a4129800a2fe44b640b9800a25b423e8e2f18d61ebc2e986b1199a2fe44b5400d801a01ac47a400d8252259c097800512da00841e589630aa208540068d63082615a44b580b90b4100362ff896312e20db40068ec912d10036002896d079608547688569001a3a0420b8d550efd04be0828ebc8253395c019404f809e25cc00482a112c2) (ReplayFast.packedGroup 6 0x14a40dc830b03f607d200ac2c1058a2792000c1270066008400482ad001e0004348801500360114141819706562464109807313290056348849100320022000c12700120ab4001811d0002005400d8a8b00332a24008801e802b09e40d8400180660ab4000800b0132382421d80ef01d6042a000c009055a0c1c00d83090606049c0198021000604740078099011a00040ff8a8f006e021c00881030a9e02040f8811e80030024156804b01fa013c0008eb51231004e04a89f88007000c044800d0026242a007c00d13ce003c4fa80130032008400a893b1802033c4e94015801a00544f34019801a279c00482ad13e6003c23e854f006a1e8c3588dd91276005604789088027002c0018015007d003e00689e700120ab44f9847d00160b5434880231cae1e9c0e7893b004227ac318844f0a9e0f140c5400d80920034035800f00260bbc1b68064802701446798056801f00340358049008e000c00789f3146e0144014821504222464135802113360064294811f021e3ada007c00d008e000c00787511af62fe40098051127627d44f68e3d18d9004e0238003001e1d44742844d088a00e438b82f704d62fe46bd879d00d608541088021004a18cc6368dbd0ba60184294862b0082004c4794041888221d41b5893e801f11f4024806b0072011c00182ef1822003c2388041089e038c75d8daf0ebe018c3d182f70ba6196c139805506da08546de802100c23adc483809500cd01864c8809511f10156608800f08e2011c0018041089e018c23e80391d761e8c32d84d901c61d7c17b82731af61d5439985d31b5e11ac63f800d00d61214028885b10be27d44e9898d031a192468a81d9187617542988591084227a40e58d29052d0106608800f08e231fc23e8049001a01ac01c804700060bbc002804100a2216c42f893b13ea118c0148c6d01da19240d281091a2a09ac2e9865b0a6204043be8755083210842fb85f3199a1644350850b0a4e1ccc0e589ed052e27a2020cc11001e11c463f847d009201ac01c804700060bbc1b6821504220084012802918da31e407686491a2a09ac13a85d30cb614c42f885f70be61c3426c8041104220943b240419d6e14a40348938804b002c4a6899d0146246a007c47d001a01ac01c8047000625ec0908d1113ea03844f280510a4a08444ce400d80720124023800305de0a2c08d836d001a11f4281897b00aa003c4a68a2b00823332007c0470006003401c85030c7208bc23e804905de0a2c1b6811b00d6003c12280710042085c65282750e1e107438582a30525003e023800300920bbc145836d001a015401c85030c7211f408d800b001e25140c8845500d9003e0068047000608bc135863900d600e4005800f0042085c6528c1118c6354c070898b10ea241a007c57f0049003602482ef05160db40238003023601ac01c800b00c228dc0148d950c7a06dc6108e2114f609ac05a8de10e22278c3a882310132003c30180751296003475d827308a605743d78a0f01aa19d40638079043101d600c80f11d16051c0888e5504c901860238003009201d44f18daf00c101d60238003023601ac01c804905ce01c4010821713360574404827d04be252c1188ebb09de1c4c148406b807201240238003001601ac08d80b702be0be41d5825101c21b4451b89e3018202d2035c04900d600e4023800301860186030894a80d700e4023800308fa06d406182f914ee1c6438f86d1089a319435884710cb225d403585d312762534027893f034e103c2ff8ec9021901b63698c110e22319465282911926008411885d3016501ae02380031d0a113420d8bf908fa00e405b81b505f21b5c38c847118ca19642e98ccd13da28ac5058051034e01b4010403980920bbc01c836d008e000c15b806580d6242201cc04700060afc15d804900a201944f289e30bfe33cc7688ec9004215a401c89da80cb01440238003057e0acc02482ef000a180c0328075129a0a7c13f80f104c601fc3a98c6500fa174c776806901f21a842d785b503fd01fe0058bf9145639dc48d407d809228dc02880010cad01d60248a3700a20bbc6bd87530eba31943908311133a149413e8075004201ee75b8529021d01d6002858b0a9e1a8405840658c0601440248cf31da23b2401085690b06085403280751296288422783c50f0a127c2d0875d0e42000417e81fd05360cc203ac60300a2002c23e854f0072250c6ec87530eba319439086570622174c026899280cb01446798021042a180c768856905de3b2408280490016118c14f817304fe03c411d80a100f6059c030847d0072264c0ca8a090a4605e2030c0191231015631c811b056e11f42238bf902ae3ad402a875118221c3c20e8c6305220a4c03e80e7046a1c040e340498552011c00180490566333c74b4049882600ec0248021042a0aa4023800305f21c5c38f8c110d623aec5fc894513da354c62889dc8093104c67680610366011c32982a9009200ec001800b00ca27d4064802905f209ac107821101962632032c0470ca60aa4024803b0006046c6ca81ab0da209ac17c820f04220192030c03b0552011c001855b00c21a5403a89ed14560eac0a682110772244c06d899480eb1a5402386530552012401d8003088e11e46448bf914ee09ac3a8820f04220194710807f121215a474840658016)) (q (ReplayFast.packedGroup 5 0x400189ff00a208541088021132e09f403d401180020014003896d01c6000c4ff835b13de0aa40288a2f002228c415f863300a60be402c85690e2e1c640108c1118ca399c6de809f142a368c50e839f122a0b6411383e917b100460028001000627fc003896d06b627bc1548a2f00a2180c071800b092223ec73c80210ad2153c2c381e50b06287400887190e361c7463286cd0f02195c740859f0ba60ee41df83c30a16017c0268a15141a0c6c0668997064e2894139836708963282008c0050002001c4b6800313fe0d6c4f78051055239e448a858305ba30fc301800b05fa0c4413589970f2a0574026821f00b9003e62389ee801b0004002800712da000c4ff82bf056e28c447d89ee80130004002800313fe31bc5184007800a000404489148007000c01980050002025448a40038d3a000400282a113de0024001896d000e00ac16089df04f2066a001c009000600cc00580908013000400289148007000400683050542000c004800f1cae00aa007caad155600445df400d800e000401e802a800f2d9c001c001000a0b4c4b682b30006251c15089ef151a1b6416a82cd0f620a9a001c0050002023c48a4001800600344858003001a00041548a03000e281423e8051001e27f45fc875318ca3b0c2aa8012801f000c00680010552280c0038a050c66002c73b8455012624f2003c00119e6008400680030bfe000402882a91406153c23e886310ce3b44764856913f60f144ba87850ea21d4c2ce8c810e763194109865b0cae11b431b863509a61d1c1d3833b1a4d000e1508001801a003c0018001000e00544fe800d140a104c6fe8a02802b11e40068001000e28140018d95001d001e000800f001a001c34686890042280c1b6801513fa111c03b4015801a005449e844f00ed005623e800d001633342e98c930f461ac424b89f71d1639dc199849c800f00040078003001a002c0038021002a333c72082b313f60f144858017003a24f200bc44f0f410056003802100020034501836d013603cc68289f8800f17fc000800b192a15fc1b680ab01ca03cc2de40018002395c00082250d3a0024001800f019e005400b8019000e0a0c294830b022e16f41008e1a800f0024003811501f22efc17f86268033003c0018001019e005408e8019003607844ce401b844a1a74004801f00462aac5568010802f003c0018001019e005400482ad0a96005c07b801b03be007a011c2ff0105007e112869d00122efc17f80270466041c0b2802d0dde010a00bc54b019e005400482ad023a0a0c00c8031002e383408f804f1d69006e4ce899b133e0bc423e816a8033089434e80090506) (q (ReplayFast.packedGroup 4 0x2c628894680130004002800b128e0024078860304fe004c00189ff055228bc028800712da0b640b68267053a0034010854f001e0afc51884911c922f5454c8c3501b1003e0068001000a002c4a3800905b205b414e827f01e2180c133801300062f4472480a6801b0004002800b128e002413f82d9002600345e88227122900260028001000627fc1548a2f000e25b44ef82bb001e00846798008801f0004002800712da277c074800313fe0aec008400b801e00840008005000e25b400189ff0016277c15d80ff024a038c62389ef00230aa40288059145d003e0008005000e25b400189ff0016003c154803b082627bc5128c9d02361b4c48a8ced012a28c41768a150c7a03441068a1c801f0004002800712da000c4ff800b13be0aec07f8125145e003c004ca310c660022007c003025e0014000800301fe002c09289ff000e25b4028800e8017180c07f8001000a001c4b6800313fe0044107801313de327462382b702361b4c36c826b04e61c4463287b1132e005401d8a2f0c720a4c14881c1046203ec0ae879504ca398417380f5146219d42b4820700160084350808b18ad002e0ae8005000200ec5178603001614a46c981bd0c5600bc2e980ad00de39d408c8a14802b083c0008005000627fc005821506da032c0104013800a) (ReplayFast.packedGroup 1 0x28001122a000c1358001000a002c02d894680070004002800712da000c4ff800913de0adc08d800d1ce6277a006c001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19904 : (runProg 6 (evenMask 217) (s19904,get4 s19904 0) p19904).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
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
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h26 h64 h70 h78 h87 h90 h94 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u23 := (R u87 Z1148 87)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s19904 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4202 u26 26) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z1192 87),(R (R Z5613 u26 26) u90 90),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u109 (R u107 Z2139 107) 109),(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4456 u26 26) u90 90),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1456,(R (R Z6278 u16 16) u80 80),Z1456,Z1456⟩,(R u45 Z2335 45),Z3260⟩,⟨⟨Z579,(R Z4802 u8 8),Z579,Z579⟩,⟨(R u94 Z1653 94),(R Z7222 u74 74),(R u94 Z1653 94),(R u94 Z1653 94)⟩,(R u49 Z2588 49),Z3557⟩,⟨⟨Z1000,Z5276,Z1000,Z1000⟩,⟨Z1960,Z7399,Z1960,Z1960⟩,(R u87 Z2823 87),Z3829⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4261 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1234 87),(R (R Z5636 u26 26) u90 90),(R u87 Z1234 87),(R u87 Z1234 87)⟩,(R u43 Z2222 43),(R u124 Z3097 124)⟩,⟨⟨Z315,Z4520,Z315,Z315⟩,⟨(R u94 (R u78 Z1548 78) 94),Z6502,(R u94 (R u78 Z1548 78) 94),(R u94 (R u78 Z1548 78) 94)⟩,(R Z2482 u110 110),Z3314⟩,⟨⟨(R Z747 u16 16),(R Z4860 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1755,(R (R Z7308 u16 16) u80 80),Z1755,Z1755⟩,(R u124 Z2665 124),Z3619⟩,⟨⟨Z1024,(R (R Z5431 u26 26) u90 90),Z1024,Z1024⟩,⟨Z2009,Z7463,Z2009,Z2009⟩,(R Z2864 u64 64),Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4326,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1304 u90 90),Z5691,(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u107 Z2240 107),(R u109 Z3137 109)⟩,⟨⟨(R u70 Z382 70),Z4596,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1584,(R (R Z6772 u16 16) u80 80),Z1584,Z1584⟩,(R u113 Z2515 113),Z3388⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4983 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,(R (R (R Z7331 u16 16) u64 64) u80 80),Z1833,Z1833⟩,(R u113 Z2718 113),Z3708⟩,⟨⟨Z1042,Z5474,Z1042,Z1042⟩,⟨Z2054,Z7592,Z2054,Z2054⟩,Z2890,(R Z3988 u8 8)⟩⟩,⟨⟨⟨Z178,(R (R Z4428 u26 26) u90 90),Z178,Z178⟩,⟨Z1408,(R (R (R Z6172 u16 16) u74 74) u80 80),Z1408,Z1408⟩,(R u107 Z2277 107),(R u94 Z3191 94)⟩,⟨⟨Z512,Z4692,Z512,Z512⟩,⟨(R u87 Z1613 87),(R Z6862 u64 64),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u49 Z2531 49),Z3495⟩,⟨⟨(R u87 Z979 87),(R (R Z5236 u26 26) u90 90),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1883,(R (R (R Z7361 u16 16) u64 64) u80 80),Z1883,Z1883⟩,Z2782,Z3767⟩,⟨⟨(R u94 Z1132 94),(R (R Z5594 u26 26) u90 90),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2087,Z7708,Z2087,Z2087⟩,(R u124 Z2973 124),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4208,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1198 87),(R (R Z5618 u26 26) u90 90),(R u87 Z1198 87),(R u87 Z1198 87)⟩,Z2175,(R u107 Z3044 107)⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R (R Z4468 u26 26) u90 90),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R Z1460 u90 90),(R (R (R Z6290 u16 16) u64 64) u80 80),(R Z1460 u90 90),(R Z1460 u90 90)⟩,(R u45 (R u43 Z2394 43) 45),(R u124 Z3291 124)⟩,⟨⟨Z611,(R (R (R Z4827 u8 8) u26 26) u90 90),Z611,Z611⟩,⟨(R u94 Z1666 94),(R (R Z7295 u16 16) u80 80),(R u94 Z1666 94),(R u94 Z1666 94)⟩,(R u113 Z2617 113),Z3572⟩,⟨⟨Z1004,(R (R Z5314 u26 26) u90 90),Z1004,Z1004⟩,⟨(R Z1967 u6 6),Z7412,(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2834,Z3842⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4272,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1245,(R (R Z5641 u26 26) u90 90),Z1245,Z1245⟩,(R u107 Z2227 107),(R u124 Z3101 124)⟩,⟨⟨(R u87 Z329 87),Z4538,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u94 (R u78 Z1555 78) 94),Z6622,(R u94 (R u78 Z1555 78) 94),(R u94 (R u78 Z1555 78) 94)⟩,(R u49 Z2490 49),Z3323⟩,⟨⟨Z767,Z4922,Z767,Z767⟩,⟨Z1771,(R (R Z7318 u16 16) u80 80),Z1771,Z1771⟩,(R u124 Z2672 124),Z3635⟩,⟨⟨Z1028,(R (R Z5435 u26 26) u90 90),Z1028,Z1028⟩,⟨Z2018,Z7469,Z2018,Z2018⟩,Z2868,Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4344,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1362,Z5748,Z1362,Z1362⟩,(R u43 Z2244 43),(R u109 Z3145 109)⟩,⟨⟨(R u70 Z392 70),Z4616,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u87 Z1600 87),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u113 Z2519 113),Z3420⟩,⟨⟨(R Z930 u90 90),(R (R Z4987 u26 26) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1853,(R (R Z7337 u16 16) u80 80),Z1853,Z1853⟩,(R u113 Z2726 113),Z3733⟩,⟨⟨(R Z1068 u23 23),Z5482,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2061,Z7612,Z2061,Z2061⟩,Z2916,(R Z4004 u8 8)⟩⟩,⟨⟨⟨Z186,(R (R Z4432 u26 26) u90 90),Z186,Z186⟩,⟨Z1412,(R (R Z6235 u16 16) u80 80),Z1412,Z1412⟩,(R u45 Z2301 45),(R Z3205 u110 110)⟩,⟨⟨(R u43 Z531 43),Z4716,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1617,(R (R Z7055 u16 16) u80 80),Z1617,Z1617⟩,(R u113 Z2551 113),Z3505⟩,⟨⟨Z986,(R (R Z5240 u26 26) u90 90),Z986,Z986⟩,⟨Z1887,(R (R Z7377 u16 16) u80 80),Z1887,Z1887⟩,Z2787,Z3794⟩,⟨⟨(R u70 Z1140 70),(R (R Z5599 u26 26) u90 90),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2091,(R Z7811 u64 64),Z2091,Z2091⟩,(R u124 Z2984 124),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4224,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1212,(R (R Z5624 u26 26) u90 90),Z1212,Z1212⟩,(R (R Z2203 u74 74) u110 110),(R u124 Z3085 124)⟩,⟨⟨(R u70 Z286 70),Z4484,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R Z1489 u30 30),Z6326,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u109 (R u107 Z2420 107) 109),(R u124 Z3297 124)⟩,⟨⟨(R Z615 u74 74),(R (R (R Z4831 u8 8) u26 26) u90 90),(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7300 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2650 u60 60),Z3591⟩,⟨⟨Z1008,(R (R Z5344 u26 26) u90 90),Z1008,Z1008⟩,⟨(R u70 Z1979 70),Z7424,(R u70 Z1979 70),(R u70 Z1979 70)⟩,Z2844,Z3848⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4292,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1254,(R (R Z5646 u26 26) u90 90),Z1254,Z1254⟩,(R u107 Z2232 107),Z3105⟩,⟨⟨Z335,Z4556,Z335,Z335⟩,⟨(R u94 (R Z1567 u90 90) 94),Z6660,(R u94 (R Z1567 u90 90) 94),(R u94 (R Z1567 u90 90) 94)⟩,(R u113 Z2507 113),Z3328⟩,⟨⟨(R Z776 u77 77),Z4954,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1780,(R (R Z7322 u16 16) u80 80),Z1780,Z1780⟩,(R u49 Z2682 49),Z3653⟩,⟨⟨Z1032,(R (R Z5439 u26 26) u90 90),Z1032,Z1032⟩,⟨Z2044,Z7526,Z2044,Z2044⟩,Z2879,Z3886⟩⟩,⟨⟨⟨Z161,Z4368,Z161,Z161⟩,⟨Z1387,Z5800,Z1387,Z1387⟩,(R u107 Z2269 107),Z3153⟩,⟨⟨(R u1 Z414 1),Z4636,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1605,Z6788,Z1605,Z1605⟩,(R u49 Z2523 49),Z3460⟩,⟨⟨(R Z934 u90 90),Z5032,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1862,(R (R (R Z7342 u16 16) u64 64) u80 80),Z1862,Z1862⟩,Z2750,Z3758⟩,⟨⟨Z1095,Z5490,Z1095,Z1095⟩,⟨Z2076,Z7644,Z2076,Z2076⟩,Z2942,(R Z4020 u8 8)⟩⟩,⟨⟨⟨Z190,(R (R Z4444 u26 26) u90 90),Z190,Z190⟩,⟨Z1421,(R (R Z6246 u16 16) u80 80),Z1421,Z1421⟩,(R u45 Z2311 45),(R Z3232 u64 64)⟩,⟨⟨(R u107 Z548 107),(R Z4736 u8 8),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1630,(R (R (R Z7174 u16 16) u74 74) u80 80),Z1630,Z1630⟩,(R u113 Z2555 113),Z3521⟩,⟨⟨Z992,(R (R Z5245 u26 26) u90 90),Z992,Z992⟩,⟨(R u45 Z1892 45),(R (R Z7383 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2809 u23 23),Z3810⟩,⟨⟨(R u87 Z1180 87),(R (R Z5604 u26 26) u90 90),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2095,Z7838,Z2095,Z2095⟩,Z2999,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4240,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1224 u8 8) u23 23),(R (R Z5630 u26 26) u90 90),(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,(R u43 Z2213 43),(R u124 Z3092 124)⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4500,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u94 Z1496 94),Z6454,(R u94 Z1496 94),(R u94 Z1496 94)⟩,(R Z2457 u16 16),(R u124 Z3303 124)⟩,⟨⟨(R u45 Z633 45),(R (R (R Z4836 u8 8) u26 26) u90 90),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1742,(R (R Z7304 u16 16) u80 80),Z1742,Z1742⟩,(R Z2654 u60 60),Z3615⟩,⟨⟨Z1018,(R (R Z5348 u26 26) u90 90),Z1018,Z1018⟩,⟨(R Z1990 u110 110),Z7440,(R Z1990 u110 110),(R Z1990 u110 110)⟩,Z2856,Z3866⟩⟩,⟨⟨⟨Z88,(R (R Z4318 u26 26) u90 90),Z88,Z88⟩,⟨Z1292,Z5661,Z1292,Z1292⟩,(R u107 Z2236 107),(R u45 Z3115 45)⟩,⟨⟨Z344,Z4576,Z344,Z344⟩,⟨Z1576,(R (R Z6764 u16 16) u80 80),Z1576,Z1576⟩,(R u113 Z2511 113),Z3357⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4979 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1789 43),(R (R Z7327 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2708 113),Z3677⟩,⟨⟨Z1037,Z5455,Z1037,Z1037⟩,⟨Z2049,Z7567,Z2049,Z2049⟩,Z2886,Z3926⟩⟩,⟨⟨⟨Z165,(R (R Z4424 u26 26) u90 90),Z165,Z165⟩,⟨Z1393,Z5972,Z1393,Z1393⟩,(R u107 Z2273 107),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z474,Z4676,Z474,Z474⟩,⟨(R u87 Z1609 87),Z6824,(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R u49 Z2527 49),Z3467⟩,⟨⟨(R Z959 u23 23),Z5210,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1876,(R (R (R Z7352 u16 16) u64 64) u80 80),Z1876,Z1876⟩,Z2757,Z3762⟩,⟨⟨Z1108,(R (R Z5590 u26 26) u90 90),Z1108,Z1108⟩,⟨Z2080,Z7661,Z2080,Z2080⟩,(R (R Z2968 u26 26) u60 60),(R Z4048 u8 8)⟩⟩,⟨⟨⟨Z194,(R (R Z4452 u26 26) u90 90),Z194,Z194⟩,⟨(R u124 Z1446 124),(R (R Z6262 u16 16) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u45 Z2330 45),Z3237⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4786 u8 8) u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z7181 u16 16) u74 74) u80 80),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,Z2575,Z3528⟩,⟨⟨Z996,Z5257,Z996,Z996⟩,⟨Z1939,(R (R Z7392 u16 16) u80 80),Z1939,Z1939⟩,Z2818,Z3821⟩,⟨⟨(R u87 Z1184 87),(R (R Z5609 u26 26) u90 90),(R u87 Z1184 87),(R u87 Z1184 87)⟩,Z2100,(R u43 Z3018 43),Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4203 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1195 87),(R (R Z5615 u26 26) u90 90),(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R u109 (R u107 Z2140 107) 109),(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4462 u26 26) u90 90),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u124 Z1457 124),(R (R Z6280 u16 16) u80 80),(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R u45 Z2337 45),Z3261⟩,⟨⟨(R Z588 u16 16),(R Z4804 u8 8),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u94 Z1655 94),(R Z7279 u74 74),(R u94 Z1655 94),(R u94 Z1655 94)⟩,(R u113 Z2602 113),Z3559⟩,⟨⟨Z1001,Z5283,Z1001,Z1001⟩,⟨Z1964,Z7401,Z1964,Z1964⟩,(R u87 Z2828 87),Z3830⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4262 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1235 87),(R (R Z5637 u26 26) u90 90),(R u87 Z1235 87),(R u87 Z1235 87)⟩,(R u43 Z2224 43),(R u124 Z3098 124)⟩,⟨⟨Z318,Z4524,Z318,Z318⟩,⟨(R u94 Z1549 94),Z6552,(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R (R Z2483 u80 80) u110 110),Z3317⟩,⟨⟨(R Z748 u16 16),(R Z4887 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1756,(R (R Z7309 u16 16) u80 80),Z1756,Z1756⟩,(R u124 Z2668 124),Z3620⟩,⟨⟨Z1025,(R (R Z5432 u26 26) u90 90),Z1025,Z1025⟩,⟨Z2012,Z7464,Z2012,Z2012⟩,(R Z2865 u64 64),Z3878⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4328,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1305 u90 90),Z5723,(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u107 Z2241 107),(R u109 Z3139 109)⟩,⟨⟨(R u70 Z383 70),Z4600,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1585,(R (R Z6773 u16 16) u80 80),Z1585,Z1585⟩,(R u113 Z2516 113),Z3390⟩,⟨⟨Z883,(R (R Z4984 u26 26) u90 90),Z883,Z883⟩,⟨Z1837,(R (R Z7332 u16 16) u80 80),Z1837,Z1837⟩,(R u113 Z2719 113),Z3716⟩,⟨⟨Z1050,Z5476,Z1050,Z1050⟩,⟨Z2055,Z7593,Z2055,Z2055⟩,Z2892,(R Z3992 u8 8)⟩⟩,⟨⟨⟨Z182,(R (R Z4429 u26 26) u90 90),Z182,Z182⟩,⟨Z1409,(R Z6202 u74 74),Z1409,Z1409⟩,(R u124 (R u107 Z2278 107) 124),(R u94 Z3193 94)⟩,⟨⟨(R u43 Z519 43),Z4696,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1614,(R Z6873 u64 64),Z1614,Z1614⟩,(R u49 Z2532 49),Z3496⟩,⟨⟨(R u87 Z980 87),(R (R Z5237 u26 26) u90 90),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1884,(R (R Z7373 u16 16) u80 80),Z1884,Z1884⟩,Z2783,Z3773⟩,⟨⟨(R u94 (R u70 Z1135 70) 94),(R (R Z5596 u26 26) u90 90),(R u94 (R u70 Z1135 70) 94),(R u94 (R u70 Z1135 70) 94)⟩,⟨Z2088,Z7744,Z2088,Z2088⟩,(R u124 Z2975 124),(R (R Z4070 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4212,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1199 87),(R (R Z5619 u26 26) u90 90),(R u87 Z1199 87),(R u87 Z1199 87)⟩,Z2176,(R u107 Z3045 107)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4472,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1466,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1466,Z1466⟩,(R u45 (R u43 Z2395 43) 45),Z3292⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R (R (R Z4828 u8 8) u26 26) u90 90),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R Z1676 u80 80),(R (R Z7296 u16 16) u80 80),(R Z1676 u80 80),(R Z1676 u80 80)⟩,Z2628,Z3581⟩,⟨⟨Z1005,(R (R Z5340 u26 26) u90 90),Z1005,Z1005⟩,⟨(R Z1969 u6 6),Z7413,(R Z1969 u6 6),(R Z1969 u6 6)⟩,Z2840,Z3843⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4276,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1246,(R (R Z5642 u26 26) u90 90),Z1246,Z1246⟩,(R u107 Z2228 107),(R u124 Z3102 124)⟩,⟨⟨Z331,Z4540,Z331,Z331⟩,⟨(R u94 (R u78 Z1559 78) 94),(R Z6626 u64 64),(R u94 (R u78 Z1559 78) 94),(R u94 (R u78 Z1559 78) 94)⟩,(R u49 Z2496 49),Z3324⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z4924 u26 26) u90 90),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1774,(R (R (R Z7319 u16 16) u64 64) u80 80),Z1774,Z1774⟩,Z2673,Z3637⟩,⟨⟨Z1029,(R (R Z5436 u26 26) u90 90),Z1029,Z1029⟩,⟨Z2020,Z7502,Z2020,Z2020⟩,Z2875,Z3883⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4356,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1381,Z5768,Z1381,Z1381⟩,(R u43 Z2246 43),(R u109 Z3147 109)⟩,⟨⟨(R u70 Z395 70),Z4620,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1602,Z6779,Z1602,Z1602⟩,(R u113 Z2520 113),Z3432⟩,⟨⟨(R Z931 u90 90),(R (R Z4989 u26 26) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1856,(R (R Z7338 u16 16) u80 80),Z1856,Z1856⟩,Z2734,Z3735⟩,⟨⟨(R u87 Z1070 87),Z5483,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2063,Z7613,Z2063,Z2063⟩,(R u113 Z2924 113),(R Z4008 u8 8)⟩⟩,⟨⟨⟨Z187,(R (R Z4436 u26 26) u90 90),Z187,Z187⟩,⟨Z1413,(R (R Z6236 u16 16) u80 80),Z1413,Z1413⟩,(R u45 Z2308 45),Z3211⟩,⟨⟨(R u107 Z542 107),Z4720,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u87 Z1618 87),(R (R Z7057 u16 16) u80 80),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2552 113),Z3506⟩,⟨⟨Z989,(R (R Z5241 u26 26) u90 90),Z989,Z989⟩,⟨Z1888,(R (R Z7378 u16 16) u80 80),Z1888,Z1888⟩,Z2795,Z3795⟩,⟨⟨(R u94 (R u70 Z1141 70) 94),(R (R Z5601 u26 26) u90 90),(R u94 (R u70 Z1141 70) 94),(R u94 (R u70 Z1141 70) 94)⟩,⟨Z2092,(R Z7814 u64 64),Z2092,Z2092⟩,(R u124 Z2986 124),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4232,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1214,(R (R Z5626 u26 26) u90 90),Z1214,Z1214⟩,(R (R Z2204 u74 74) u110 110),(R u124 Z3087 124)⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4492,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R Z1490 u30 30),Z6328,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u109 (R u107 Z2421 107) 109),Z3299⟩,⟨⟨(R Z616 u80 80),(R (R (R Z4832 u8 8) u26 26) u90 90),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7301 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2651,Z3595⟩,⟨⟨Z1009,(R (R Z5345 u26 26) u90 90),Z1009,Z1009⟩,⟨(R u70 Z1982 70),Z7426,(R u70 Z1982 70),(R u70 Z1982 70)⟩,Z2850,Z3849⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4308,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1275 u26 26),(R (R Z5648 u26 26) u90 90),(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R u107 Z2233 107),(R u45 Z3108 45)⟩,⟨⟨(R u87 Z336 87),Z4560,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1572,(R Z6697 u64 64),Z1572,Z1572⟩,(R u113 Z2508 113),Z3339⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4955,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1781,(R (R Z7324 u16 16) u80 80),Z1781,Z1781⟩,(R u49 Z2688 49),Z3654⟩,⟨⟨Z1033,(R (R Z5441 u26 26) u90 90),Z1033,Z1033⟩,⟨Z2046,(R Z7530 u64 64),Z2046,Z2046⟩,Z2883,Z3898⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4421 u26 26) u90 90),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1388,Z5821,Z1388,Z1388⟩,(R u107 Z2270 107),Z3158⟩,⟨⟨(R u65 Z446 65),Z4644,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u87 Z1606 87),(R Z6792 u64 64),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u49 Z2524 49),Z3462⟩,⟨⟨Z936,Z5038,Z936,Z936⟩,⟨Z1867,(R (R Z7348 u16 16) u80 80),Z1867,Z1867⟩,Z2753,Z3759⟩,⟨⟨Z1096,(R (R Z5587 u26 26) u90 90),Z1096,Z1096⟩,⟨Z2077,Z7647,Z2077,Z2077⟩,Z2946,(R Z4032 u8 8)⟩⟩,⟨⟨⟨Z191,(R (R Z4446 u26 26) u90 90),Z191,Z191⟩,⟨Z1430,(R (R Z6248 u16 16) u80 80),Z1430,Z1430⟩,(R u45 Z2312 45),(R Z3234 u64 64)⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4738 u8 8) u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R (R Z7175 u16 16) u74 74) u80 80),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u113 Z2556 113),Z3522⟩,⟨⟨Z993,(R (R Z5246 u26 26) u90 90),Z993,Z993⟩,⟨(R u109 Z1918 109),(R (R Z7388 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2810 u23 23),Z3813⟩,⟨⟨(R u87 Z1181 87),(R (R Z5606 u26 26) u90 90),(R u87 Z1181 87),(R u87 Z1181 87)⟩,Z2096,(R u43 Z3011 43),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4246,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1230 87),(R (R Z5631 u26 26) u90 90),(R u87 Z1230 87),(R u87 Z1230 87)⟩,(R u43 Z2214 43),(R u124 Z3093 124)⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4508,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u94 Z1497 94),Z6456,(R u94 Z1497 94),(R u94 Z1497 94)⟩,(R (R Z2458 u16 16) u64 64),(R u124 Z3307 124)⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4837 u8 8) u26 26) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1743,(R (R Z7305 u16 16) u80 80),Z1743,Z1743⟩,(R u124 Z2659 124),Z3616⟩,⟨⟨Z1020,(R (R Z5350 u26 26) u90 90),Z1020,Z1020⟩,⟨Z1996,Z7448,Z1996,Z1996⟩,Z2859,Z3868⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4319 u26 26) u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1293,Z5662,Z1293,Z1293⟩,(R u107 Z2237 107),(R u45 Z3117 45)⟩,⟨⟨(R u87 Z346 87),Z4584,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1578,(R (R Z6765 u16 16) u80 80),Z1578,Z1578⟩,(R u113 Z2512 113),Z3359⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4980 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1801 43),(R (R Z7328 u16 16) u80 80),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u113 Z2712 113),Z3680⟩,⟨⟨Z1039,Z5457,Z1039,Z1039⟩,⟨Z2050,Z7568,Z2050,Z2050⟩,Z2887,Z3970⟩⟩,⟨⟨⟨Z172,(R (R Z4425 u26 26) u90 90),Z172,Z172⟩,⟨Z1394,Z5984,Z1394,Z1394⟩,(R u124 (R u107 Z2274 107) 124),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4678,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1610,(R Z6828 u64 64),Z1610,Z1610⟩,(R u49 Z2528 49),Z3488⟩,⟨⟨(R Z962 u23 23),Z5211,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1879,(R (R Z7354 u16 16) u80 80),Z1879,Z1879⟩,Z2774,Z3763⟩,⟨⟨(R (R Z1120 u6 6) u30 30),(R (R Z5591 u26 26) u90 90),(R (R Z1120 u6 6) u30 30),(R (R Z1120 u6 6) u30 30)⟩,⟨Z2084,Z7663,Z2084,Z2084⟩,(R (R Z2970 u26 26) u60 60),Z4056⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4453 u26 26) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1447,(R (R Z6264 u16 16) u80 80),Z1447,Z1447⟩,(R u45 Z2331 45),Z3246⟩,⟨⟨(R u107 Z558 107),(R Z4795 u8 8),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z7183 u16 16) u74 74) u80 80),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2576 49),Z3546⟩,⟨⟨Z997,Z5258,Z997,Z997⟩,⟨Z1943,(R (R Z7393 u16 16) u80 80),Z1943,Z1943⟩,(R u87 Z2820 87),Z3823⟩,⟨⟨(R u87 Z1185 87),(R (R Z5610 u26 26) u90 90),(R u87 Z1185 87),(R u87 Z1185 87)⟩,Z2101,(R u43 Z3019 43),Z4192⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4204 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1196 87),(R (R Z5616 u26 26) u90 90),(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u109 (R u107 Z2141 107) 109),(R u107 Z3041 107)⟩,⟨⟨(R u65 Z232 65),(R (R Z4464 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u124 Z1458 124),(R (R Z6286 u16 16) u80 80),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u45 (R u43 Z2383 43) 45),Z3262⟩,⟨⟨(R Z590 u16 16),(R Z4809 u8 8),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u94 Z1662 94),(R (R Z7293 u16 16) u80 80),(R u94 Z1662 94),(R u94 Z1662 94)⟩,(R u113 Z2605 113),Z3560⟩,⟨⟨Z1002,Z5290,Z1002,Z1002⟩,⟨(R Z1965 u6 6),Z7406,(R Z1965 u6 6),(R Z1965 u6 6)⟩,(R u87 Z2831 87),Z3831⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4263 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1236 87),(R (R Z5638 u26 26) u90 90),(R u87 Z1236 87),(R u87 Z1236 87)⟩,(R u43 Z2225 43),(R u124 Z3099 124)⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4532,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u94 (R u78 Z1553 78) 94),Z6602,(R u94 (R u78 Z1553 78) 94),(R u94 (R u78 Z1553 78) 94)⟩,(R (R Z2484 u80 80) u110 110),Z3319⟩,⟨⟨(R Z749 u16 16),(R Z4899 u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1768,(R (R Z7310 u16 16) u80 80),Z1768,Z1768⟩,(R u124 Z2669 124),Z3632⟩,⟨⟨Z1026,(R (R Z5433 u26 26) u90 90),Z1026,Z1026⟩,⟨Z2015,(R Z7467 u64 64),Z2015,Z2015⟩,(R Z2866 u64 64),Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4336,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1360,Z5730,Z1360,Z1360⟩,Z2242,(R u109 Z3141 109)⟩,⟨⟨Z386,Z4604,Z386,Z386⟩,⟨Z1588,(R (R Z6774 u16 16) u80 80),Z1588,Z1588⟩,(R u113 Z2517 113),Z3417⟩,⟨⟨(R Z907 u26 26),(R (R Z4985 u26 26) u90 90),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1849,(R (R Z7333 u16 16) u80 80),Z1849,Z1849⟩,(R u113 Z2720 113),Z3719⟩,⟨⟨(R Z1064 u23 23),Z5477,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2057,Z7608,Z2057,Z2057⟩,Z2893,(R (R (R Z3998 u8 8) u26 26) u90 90)⟩⟩,⟨⟨⟨Z184,(R (R Z4430 u26 26) u90 90),Z184,Z184⟩,⟨Z1410,(R (R Z6233 u16 16) u80 80),Z1410,Z1410⟩,(R u45 Z2299 45),(R u94 Z3197 94)⟩,⟨⟨(R u43 Z522 43),Z4704,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u87 Z1615 87),(R (R Z7053 u16 16) u80 80),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u113 Z2549 113),Z3498⟩,⟨⟨(R u87 Z981 87),(R (R Z5238 u26 26) u90 90),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1885,(R (R Z7374 u16 16) u80 80),Z1885,Z1885⟩,Z2784,Z3774⟩,⟨⟨(R u94 Z1136 94),(R (R Z5597 u26 26) u90 90),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2089,(R Z7747 u64 64),Z2089,Z2089⟩,Z2978,(R (R Z4072 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4216,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1200 87),(R (R Z5620 u26 26) u90 90),(R u87 Z1200 87),(R u87 Z1200 87)⟩,Z2178,(R u124 Z3079 124)⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z4476,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1477,Z6304,Z1477,Z1477⟩,(R u109 (R u107 Z2409 107) 109),(R u124 Z3295 124)⟩,⟨⟨(R (R Z613 u74 74) u80 80),(R (R (R Z4829 u8 8) u26 26) u90 90),(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨Z1678,(R (R Z7297 u16 16) u80 80),Z1678,Z1678⟩,Z2647,Z3587⟩,⟨⟨Z1006,(R (R Z5341 u26 26) u90 90),Z1006,Z1006⟩,⟨(R u70 Z1973 70),Z7415,(R u70 Z1973 70),(R u70 Z1973 70)⟩,Z2841,Z3845⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4280,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1247,(R (R Z5643 u26 26) u90 90),Z1247,Z1247⟩,(R u107 Z2229 107),(R u124 Z3103 124)⟩,⟨⟨(R u87 Z332 87),Z4548,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u94 (R u78 Z1561 78) 94),(R Z6628 u64 64),(R u94 (R u78 Z1561 78) 94),(R u94 (R u78 Z1561 78) 94)⟩,(R u49 Z2505 49),Z3325⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z4939 u26 26) u90 90),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1778,(R (R Z7320 u16 16) u80 80),Z1778,Z1778⟩,(R u124 Z2674 124),Z3639⟩,⟨⟨Z1030,(R (R Z5437 u26 26) u90 90),Z1030,Z1030⟩,⟨Z2021,Z7507,Z2021,Z2021⟩,Z2876,Z3884⟩⟩,⟨⟨⟨Z141,Z4364,Z141,Z141⟩,⟨Z1382,Z5778,Z1382,Z1382⟩,(R u43 Z2247 43),(R u109 Z3150 109)⟩,⟨⟨(R Z404 u80 80),Z4624,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u87 Z1603 87),Z6781,(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R u113 Z2521 113),Z3434⟩,⟨⟨Z932,(R (R Z4990 u26 26) u90 90),Z932,Z932⟩,⟨Z1858,(R (R Z7339 u16 16) u80 80),Z1858,Z1858⟩,Z2748,Z3737⟩,⟨⟨(R u87 Z1082 87),Z5487,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2066,Z7625,Z2066,Z2066⟩,(R u113 Z2928 113),(R Z4012 u8 8)⟩⟩,⟨⟨⟨Z188,(R (R Z4438 u26 26) u90 90),Z188,Z188⟩,⟨Z1418,(R (R Z6242 u16 16) u80 80),Z1418,Z1418⟩,(R u45 Z2309 45),Z3226⟩,⟨⟨(R u107 Z545 107),Z4730,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1621,(R (R Z7064 u16 16) u80 80),Z1621,Z1621⟩,(R u113 Z2553 113),Z3517⟩,⟨⟨Z990,(R (R Z5242 u26 26) u90 90),Z990,Z990⟩,⟨Z1889,(R (R Z7379 u16 16) u80 80),Z1889,Z1889⟩,Z2801,Z3799⟩,⟨⟨(R u87 Z1175 87),(R (R Z5602 u26 26) u90 90),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2093,(R Z7816 u64 64),Z2093,Z2093⟩,Z2989,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4236,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1216,(R (R Z5627 u26 26) u90 90),Z1216,Z1216⟩,(R (R Z2206 u74 74) u110 110),(R u124 Z3089 124)⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z4496,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u94 Z1493 94),Z6332,(R u94 Z1493 94),(R u94 Z1493 94)⟩,Z2435,(R u124 Z3301 124)⟩,⟨⟨(R (R Z617 u74 74) u80 80),(R (R (R Z4833 u8 8) u26 26) u90 90),(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7302 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R Z2652 u60 60),Z3613⟩,⟨⟨Z1016,(R (R Z5346 u26 26) u90 90),Z1016,Z1016⟩,⟨(R u70 Z1985 70),Z7429,(R u70 Z1985 70),(R u70 Z1985 70)⟩,Z2852,Z3854⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4312,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1278 u26 26),(R (R Z5649 u26 26) u90 90),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u107 Z2234 107),(R u45 Z3111 45)⟩,⟨⟨(R u87 Z340 87),Z4568,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1573,(R Z6708 u64 64),Z1573,Z1573⟩,(R u113 Z2509 113),Z3351⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4958,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1782,(R (R Z7325 u16 16) u80 80),Z1782,Z1782⟩,(R u49 Z2694 49),Z3671⟩,⟨⟨Z1034,(R (R Z5442 u26 26) u90 90),Z1034,Z1034⟩,⟨Z2047,Z7542,Z2047,Z2047⟩,Z2884,Z3906⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4422 u26 26) u90 90),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1389,Z5841,Z1389,Z1389⟩,(R u124 (R u107 Z2271 107) 124),(R Z3179 u64 64)⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z4648,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u87 Z1607 87),Z6794,(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u49 Z2525 49),Z3464⟩,⟨⟨(R Z957 u23 23),(R (R Z5195 u26 26) u90 90),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1870,(R (R Z7349 u16 16) u80 80),Z1870,Z1870⟩,Z2754,Z3760⟩,⟨⟨Z1099,(R (R Z5588 u26 26) u90 90),Z1099,Z1099⟩,⟨Z2078,Z7648,Z2078,Z2078⟩,Z2952,(R Z4036 u8 8)⟩⟩,⟨⟨⟨Z192,(R (R Z4448 u26 26) u90 90),Z192,Z192⟩,⟨(R (R Z1437 u26 26) u60 60),(R (R Z6250 u16 16) u80 80),(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,(R u109 Z2323 109),(R Z3235 u64 64)⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4771 u8 8) u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R (R Z7176 u16 16) u74 74) u80 80),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u113 Z2557 113),Z3524⟩,⟨⟨Z994,Z5247,Z994,Z994⟩,⟨(R u109 Z1924 109),(R (R Z7390 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2815,Z3818⟩,⟨⟨(R u87 Z1182 87),(R (R Z5607 u26 26) u90 90),(R u87 Z1182 87),(R u87 Z1182 87)⟩,Z2097,(R u43 Z3015 43),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4248,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1231 87),(R (R Z5633 u26 26) u90 90),(R u87 Z1231 87),(R u87 Z1231 87)⟩,(R u43 Z2218 43),(R u124 Z3094 124)⟩,⟨⟨(R u70 Z296 70),Z4512,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u94 Z1499 94),Z6476,(R u94 Z1499 94),(R u94 Z1499 94)⟩,(R (R Z2459 u16 16) u64 64),(R u124 Z3308 124)⟩,⟨⟨Z724,(R Z4847 u8 8),Z724,Z724⟩,⟨Z1745,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1745,Z1745⟩,(R u124 Z2662 124),Z3617⟩,⟨⟨Z1021,(R (R Z5351 u26 26) u90 90),Z1021,Z1021⟩,⟨Z2003,Z7449,Z2003,Z2003⟩,(R Z2861 u64 64),Z3873⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4320 u26 26) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1301 u90 90),Z5678,(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u107 Z2238 107),(R u45 Z3121 45)⟩,⟨⟨Z348,Z4588,Z348,Z348⟩,⟨Z1579,(R (R Z6766 u16 16) u80 80),Z1579,Z1579⟩,(R u113 Z2513 113),Z3382⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4981 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1815 107),(R (R Z7329 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2713 113),Z3684⟩,⟨⟨Z1040,Z5460,Z1040,Z1040⟩,⟨Z2051,Z7570,Z2051,Z2051⟩,Z2888,(R Z3976 u8 8)⟩⟩,⟨⟨⟨Z175,(R (R Z4426 u26 26) u90 90),Z175,Z175⟩,⟨Z1395,Z5992,Z1395,Z1395⟩,(R u107 Z2275 107),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4680,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1611,(R Z6847 u64 64),Z1611,Z1611⟩,(R u49 Z2529 49),Z3491⟩,⟨⟨(R u87 Z967 87),Z5218,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1881,(R (R Z7355 u16 16) u80 80),Z1881,Z1881⟩,Z2776,Z3764⟩,⟨⟨(R u94 (R u70 Z1129 70) 94),(R (R Z5592 u26 26) u90 90),(R u94 (R u70 Z1129 70) 94),(R u94 (R u70 Z1129 70) 94)⟩,⟨Z2085,(R Z7666 u64 64),Z2085,Z2085⟩,(R Z2971 u26 26),Z4060⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4454 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u124 Z1448 124),(R (R Z6266 u16 16) u80 80),(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u45 Z2332 45),Z3250⟩,⟨⟨Z559,(R (R (R Z4800 u8 8) u26 26) u90 90),Z559,Z559⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z7184 u16 16) u74 74) u80 80),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u49 Z2579 49),Z3553⟩,⟨⟨Z998,Z5267,Z998,Z998⟩,⟨Z1949,(R (R (R Z7394 u16 16) u64 64) u80 80),Z1949,Z1949⟩,Z2821,Z3825⟩,⟨⟨(R u87 Z1187 87),(R (R Z5611 u26 26) u90 90),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u45 (R u43 Z2103 43) 45),(R u124 (R u107 Z3028 107) 124),Z4196⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4206,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1197 87),(R (R Z5617 u26 26) u90 90),(R u87 Z1197 87),(R u87 Z1197 87)⟩,Z2155,(R u107 Z3042 107)⟩,⟨⟨(R u65 Z239 65),(R (R Z4466 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u124 Z1459 124),(R (R Z6288 u16 16) u80 80),(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R u45 (R u43 Z2393 43) 45),Z3263⟩,⟨⟨Z599,(R (R (R Z4826 u8 8) u26 26) u90 90),Z599,Z599⟩,⟨(R u94 Z1664 94),(R (R Z7294 u16 16) u80 80),(R u94 Z1664 94),(R u94 Z1664 94)⟩,(R u113 Z2616 113),Z3561⟩,⟨⟨Z1003,Z5296,Z1003,Z1003⟩,⟨(R Z1966 u6 6),(R Z7410 u64 64),(R Z1966 u6 6),(R Z1966 u6 6)⟩,(R u87 Z2833 87),Z3837⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4268,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1237 87),(R (R Z5639 u26 26) u90 90),(R u87 Z1237 87),(R u87 Z1237 87)⟩,(R u107 Z2226 107),(R u124 Z3100 124)⟩,⟨⟨Z328,Z4536,Z328,Z328⟩,⟨(R u94 Z1554 94),Z6614,(R u94 Z1554 94),(R u94 Z1554 94)⟩,(R Z2486 u80 80),Z3321⟩,⟨⟨Z750,(R Z4903 u8 8),Z750,Z750⟩,⟨Z1769,(R (R Z7313 u16 16) u80 80),Z1769,Z1769⟩,(R u124 Z2671 124),Z3633⟩,⟨⟨Z1027,(R (R Z5434 u26 26) u90 90),Z1027,Z1027⟩,⟨Z2017,Z7468,Z2017,Z2017⟩,Z2867,Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4340,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1361,Z5736,Z1361,Z1361⟩,(R u43 Z2243 43),(R u109 Z3143 109)⟩,⟨⟨(R u70 Z391 70),Z4608,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1591,(R (R Z6777 u16 16) u80 80),Z1591,Z1591⟩,(R u113 Z2518 113),Z3418⟩,⟨⟨(R Z908 u26 26),(R (R Z4986 u26 26) u90 90),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1850,(R (R Z7336 u16 16) u80 80),Z1850,Z1850⟩,(R u113 Z2725 113),Z3722⟩,⟨⟨(R Z1065 u23 23),Z5481,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2060,(R Z7611 u64 64),Z2060,Z2060⟩,(R u49 Z2902 49),(R (R (R Z4000 u8 8) u26 26) u90 90)⟩⟩,⟨⟨⟨Z185,(R (R Z4431 u26 26) u90 90),Z185,Z185⟩,⟨Z1411,(R (R Z6234 u16 16) u80 80),Z1411,Z1411⟩,(R u45 Z2300 45),(R u94 Z3202 94)⟩,⟨⟨(R u43 Z525 43),Z4708,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u87 Z1616 87),(R (R Z7054 u16 16) u80 80),(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u113 Z2550 113),Z3500⟩,⟨⟨Z982,(R (R Z5239 u26 26) u90 90),Z982,Z982⟩,⟨Z1886,(R (R (R Z7376 u16 16) u64 64) u80 80),Z1886,Z1886⟩,Z2786,Z3793⟩,⟨⟨(R u94 (R u70 Z1138 70) 94),(R (R Z5598 u26 26) u90 90),(R u94 (R u70 Z1138 70) 94),(R u94 (R u70 Z1138 70) 94)⟩,⟨Z2090,(R Z7802 u64 64),Z2090,Z2090⟩,(R u124 Z2983 124),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4220,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1201,(R (R Z5623 u26 26) u90 90),Z1201,Z1201⟩,(R Z2202 u110 110),(R u124 Z3082 124)⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z4480,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1480,Z6312,Z1480,Z1480⟩,(R u109 (R u107 Z2419 107) 109),(R u124 Z3296 124)⟩,⟨⟨(R (R Z614 u74 74) u80 80),(R (R (R Z4830 u8 8) u26 26) u90 90),(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7299 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z2649 u60 60),Z3589⟩,⟨⟨Z1007,(R (R Z5342 u26 26) u90 90),Z1007,Z1007⟩,⟨(R u70 Z1976 70),Z7423,(R u70 Z1976 70),(R u70 Z1976 70)⟩,Z2843,Z3847⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4284,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1253,(R (R Z5645 u26 26) u90 90),Z1253,Z1253⟩,(R u107 Z2230 107),(R u124 Z3104 124)⟩,⟨⟨(R u87 Z334 87),Z4552,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u94 (R u78 Z1565 78) 94),Z6658,(R u94 (R u78 Z1565 78) 94),(R u94 (R u78 Z1565 78) 94)⟩,(R u113 Z2506 113),Z3326⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z4953 u26 26) u90 90),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1779,(R (R Z7321 u16 16) u80 80),Z1779,Z1779⟩,Z2677,Z3641⟩,⟨⟨Z1031,(R (R Z5438 u26 26) u90 90),Z1031,Z1031⟩,⟨Z2043,(R Z7511 u64 64),Z2043,Z2043⟩,Z2877,Z3885⟩⟩,⟨⟨⟨Z156,Z4366,Z156,Z156⟩,⟨Z1385,Z5794,Z1385,Z1385⟩,(R u43 Z2249 43),(R u109 Z3151 109)⟩,⟨⟨Z406,Z4628,Z406,Z406⟩,⟨Z1604,Z6785,Z1604,Z1604⟩,Z2522,Z3439⟩,⟨⟨(R Z933 u90 90),Z5029,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1859,(R (R Z7341 u16 16) u80 80),Z1859,Z1859⟩,Z2749,Z3756⟩,⟨⟨Z1093,Z5489,Z1093,Z1093⟩,⟨(R Z2072 u8 8),Z7639,(R Z2072 u8 8),(R Z2072 u8 8)⟩,(R u113 Z2937 113),(R Z4016 u8 8)⟩⟩,⟨⟨⟨Z189,(R (R Z4440 u26 26) u90 90),Z189,Z189⟩,⟨Z1419,(R (R Z6244 u16 16) u80 80),Z1419,Z1419⟩,(R u45 Z2310 45),Z3229⟩,⟨⟨(R u107 Z547 107),Z4732,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1625,(R (R (R Z7173 u16 16) u74 74) u80 80),Z1625,Z1625⟩,(R u113 Z2554 113),Z3519⟩,⟨⟨Z991,(R (R Z5243 u26 26) u90 90),Z991,Z991⟩,⟨Z1890,(R (R (R Z7382 u16 16) u64 64) u80 80),Z1890,Z1890⟩,Z2804,Z3800⟩,⟨⟨(R u87 Z1179 87),(R (R Z5603 u26 26) u90 90),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2094,Z7819,Z2094,Z2094⟩,(R Z2997 u90 90),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4238,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1219,(R (R Z5628 u26 26) u90 90),Z1219,Z1219⟩,(R u43 Z2212 43),(R u124 Z3091 124)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4498,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u94 Z1494 94),Z6338,(R u94 Z1494 94),(R u94 Z1494 94)⟩,(R Z2456 u64 64),(R u124 Z3302 124)⟩,⟨⟨(R u45 Z631 45),(R (R (R Z4834 u8 8) u26 26) u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1731,(R (R Z7303 u16 16) u80 80),Z1731,Z1731⟩,(R Z2653 u60 60),Z3614⟩,⟨⟨Z1017,(R (R Z5347 u26 26) u90 90),Z1017,Z1017⟩,⟨(R u70 Z1988 70),(R Z7433 u64 64),(R u70 Z1988 70),(R u70 Z1988 70)⟩,Z2853,Z3861⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4317 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1279 u26 26),(R (R Z5652 u26 26) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u107 Z2235 107),(R u45 Z3113 45)⟩,⟨⟨(R u87 Z343 87),Z4572,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1575,(R (R (R Z6748 u16 16) u74 74) u80 80),Z1575,Z1575⟩,(R u113 Z2510 113),Z3353⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4959,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1784,(R (R Z7326 u16 16) u80 80),Z1784,Z1784⟩,(R u49 Z2700 49),Z3672⟩,⟨⟨Z1036,Z5443,Z1036,Z1036⟩,⟨Z2048,(R Z7545 u64 64),Z2048,Z2048⟩,Z2885,Z3910⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4423 u26 26) u90 90),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1391,Z5871,Z1391,Z1391⟩,(R u107 Z2272 107),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z463,Z4656,Z463,Z463⟩,⟨Z1608,Z6801,Z1608,Z1608⟩,(R u49 Z2526 49),Z3465⟩,⟨⟨(R Z958 u23 23),(R (R Z5209 u26 26) u90 90),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1873,(R (R Z7350 u16 16) u80 80),Z1873,Z1873⟩,Z2755,Z3761⟩,⟨⟨Z1102,(R (R Z5589 u26 26) u90 90),Z1102,Z1102⟩,⟨Z2079,(R Z7651 u64 64),Z2079,Z2079⟩,Z2963,(R Z4044 u8 8)⟩⟩,⟨⟨⟨Z193,(R (R Z4450 u26 26) u90 90),Z193,Z193⟩,⟨Z1445,(R (R Z6252 u16 16) u80 80),Z1445,Z1445⟩,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z3236 u64 64)⟩,⟨⟨(R u107 Z556 107),(R Z4782 u8 8),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z7177 u16 16) u74 74) u80 80),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u113 Z2558 113),Z3525⟩,⟨⟨Z995,Z5256,Z995,Z995⟩,⟨(R u109 Z1925 109),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u87 Z2817 87),Z3820⟩,⟨⟨(R u87 Z1183 87),(R (R Z5608 u26 26) u90 90),(R u87 Z1183 87),(R u87 Z1183 87)⟩,Z2098,(R u43 Z3016 43),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4252,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1233 87),(R (R Z5634 u26 26) u90 90),(R u87 Z1233 87),(R u87 Z1233 87)⟩,(R u43 Z2221 43),(R u124 Z3096 124)⟩,⟨⟨Z300,Z4516,Z300,Z300⟩,⟨(R Z1518 u77 77),Z6478,(R Z1518 u77 77),(R Z1518 u77 77)⟩,(R (R Z2460 u16 16) u64 64),(R u124 Z3309 124)⟩,⟨⟨(R Z746 u16 16),(R Z4857 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1754,(R (R Z7307 u16 16) u80 80),Z1754,Z1754⟩,(R u124 Z2663 124),Z3618⟩,⟨⟨Z1022,Z5372,Z1022,Z1022⟩,⟨Z2006,(R Z7452 u64 64),Z2006,Z2006⟩,(R Z2862 u64 64),Z3874⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4324,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1302 u90 90),Z5685,(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u107 Z2239 107),(R u109 Z3134 109)⟩,⟨⟨(R u70 Z380 70),Z4592,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1582,(R (R Z6767 u16 16) u80 80),Z1582,Z1582⟩,(R u113 Z2514 113),Z3385⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4982 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1819 107),(R (R Z7330 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2714 113),Z3691⟩,⟨⟨Z1041,Z5473,Z1041,Z1041⟩,⟨Z2052,Z7584,Z2052,Z2052⟩,Z2889,(R Z3984 u8 8)⟩⟩,⟨⟨⟨Z176,(R (R Z4427 u26 26) u90 90),Z176,Z176⟩,⟨Z1407,(R (R (R Z6170 u16 16) u74 74) u80 80),Z1407,Z1407⟩,(R u124 (R u107 Z2276 107) 124),(R u94 Z3188 94)⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4688,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u87 Z1612 87),Z6858,(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u49 Z2530 49),Z3493⟩,⟨⟨Z970,(R (R Z5235 u26 26) u90 90),Z970,Z970⟩,⟨Z1882,(R (R Z7357 u16 16) u80 80),Z1882,Z1882⟩,Z2781,Z3765⟩,⟨⟨(R u70 Z1131 70),(R (R Z5593 u26 26) u90 90),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2086,(R Z7672 u64 64),Z2086,Z2086⟩,(R (R Z2972 u26 26) u60 60),Z4062⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4455 u26 26) u90 90),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u124 Z1449 124),(R (R Z6268 u16 16) u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u45 Z2334 45),Z3258⟩,⟨⟨Z565,(R Z4801 u8 8),Z565,Z565⟩,⟨(R u94 Z1652 94),(R (R (R (R Z7187 u16 16) u64 64) u74 74) u80 80),(R u94 Z1652 94),(R u94 Z1652 94)⟩,(R u49 Z2587 49),Z3555⟩,⟨⟨Z999,Z5273,Z999,Z999⟩,⟨Z1955,(R (R (R Z7396 u16 16) u64 64) u80 80),Z1955,Z1955⟩,(R u87 Z2822 87),Z3826⟩,⟨⟨(R u87 Z1190 87),(R (R Z5612 u26 26) u90 90),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u109 (R u107 Z2129 107) 109),(R u124 (R u107 Z3031 107) 124),(R (R Z4201 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19904 ok19904)
