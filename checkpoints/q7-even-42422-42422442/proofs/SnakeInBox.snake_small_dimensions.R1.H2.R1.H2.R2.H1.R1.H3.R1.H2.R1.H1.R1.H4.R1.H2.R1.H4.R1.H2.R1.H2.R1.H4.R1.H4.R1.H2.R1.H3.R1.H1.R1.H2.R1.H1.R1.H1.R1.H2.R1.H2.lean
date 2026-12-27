import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s24541 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473789) (lf 57349) (lf 57349)) (node (lf 57728185999369) (lf 8855211861385427648542) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485861384) (lf 927847084408291392) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16175177957) (lf 127557308317776) (lf 16175177957) (lf 16175177957))) (node (node (lf 84122371432581) (lf 14227767331) (lf 84122371432581) (lf 84122371432581)) (node (lf 130304812916909) (lf 774711502937882664) (lf 130304812916909) (lf 130304812916909)) (node (lf 132505178546321) (lf 90169080578056) (lf 132505178546321) (lf 132505178546321)) (node (lf 66528306159701) (lf 6567833617236861780010) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 936845489248256136) (lf 711647914283483152) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3691405351) (lf 1015854) (lf 3691405351) (lf 3691405351)) (node (lf 680011) (lf 1071946878649925644) (lf 680011) (lf 680011)) (node (lf 3162371) (lf 1153051262549065832) (lf 3162371) (lf 3162371))) (node (node (lf 1261716) (lf 10200924184) (lf 1261716) (lf 1261716)) (node (lf 4362526751) (lf 13422788680) (lf 4362526751) (lf 4362526751)) (node (lf 6778560549) (lf 8560136005003482988558) (lf 6778560549) (lf 6778560549)) (lf 3195205))) (node (node (node (lf 1597579) (lf 1008913528579162128) (lf 1597579) (lf 1597579)) (node (lf 128105521225897) (lf 109961766567966) (lf 128105521225897) (lf 128105521225897)) (node (lf 1925323) (lf 9371954909019137376334) (lf 1925323) (lf 1925323)) (node (lf 9372026984762366017742) (lf 8560036937906308562980) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2885787659) (lf 954870335600754742) (lf 2885787659) (lf 2885787659)) (node (lf 7449468971) (lf 11275305000) (lf 7449468971) (lf 7449468971)) (node (lf 134704470204565) (lf 6936714436824497684488) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 1153024870108856362) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295408787) (lf 116557896908816) (lf 14295408787) (lf 14295408787)) (node (lf 31339772715033) (lf 1144019866924613678) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321749) (lf 846773490995822604) (lf 6510321749) (lf 6510321749)) (lf 3293453)) (node (node (lf 1351843) (lf 10201530392) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 139653010145376) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 129753378816036) (lf 16577798375) (lf 16577798375)) (lf 3424597))) (node (node (node (lf 11074183301) (lf 13087522846) (lf 11074183301) (lf 11074183301)) (node (lf 1053936882281627786) (lf 8264979101420431556638) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100949364644900102929432590) (lf 122608163454988) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577312605488510795824) (lf 9002803831672416895012) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 43433863553039) (lf 1008916280780783688) (lf 43433863553039) (lf 43433863553039)) (node (lf 62125695672337) (lf 100067101294636) (lf 62125695672337) (lf 62125695672337)) (node (lf 1777815) (lf 1153022668803866632) (lf 1777815) (lf 1777815)) (node (lf 17114816755) (lf 8707709976285125509168) (lf 17114816755) (lf 17114816755))) (node (node (lf 12282224791) (lf 864770301345923088) (lf 12282224791) (lf 12282224791)) (node (lf 101717040758936) (lf 102266795671606) (lf 101717040758936) (lf 101717040758936)) (node (lf 1585320401457315920) (lf 140751447654412) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178789)) (node (node (lf 88858040197222780681601030) (lf 9371810764144247308312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1614019) (lf 9372026953419035902006) (lf 1614019) (lf 1614019)) (node (lf 108807751488355205487591464) (lf 127554758180906) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 107215269134382) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416805) (lf 927828392710619166) (lf 59926672416805) (lf 59926672416805)) (node (lf 62128917192721) (lf 1044951124644003900) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419314353) (lf 1153049058962374692) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 26939175854093) (lf 83572547584016) (lf 26939175854093) (lf 26939175854093)) (node (lf 864788446778294416) (lf 8855337969871575646252) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8120967257) (lf 12616957964) (lf 8120967257) (lf 8120967257)) (node (lf 141304358985967) (lf 1153052358839484472) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 828746454143238280) (lf 7379409281792660979736) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548349) (lf 12483231802) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 134149948997646) (lf 1990887) (lf 1990887)) (lf 3162419)) (node (node (lf 57727112241189) (lf 1008889887736987672) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217785703672605851654) (lf 954865383637680186) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726091) (lf 129754318340146) (lf 15906726091) (lf 15906726091)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402149) (lf 837756396002197534) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035209) (lf 9371900858127027437632) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080994218402152620) (lf 129757942218856) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 110512261111941) (lf 15033720928) (lf 110512261111941) (lf 110512261111941)) (node (lf 1062952877965025450) (lf 900812289283047464) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 679955) (lf 97865662087176) (lf 679955) (lf 679955)) (node (lf 134706416615636) (lf 8707655929791062081578) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1812111379) (lf 774698303832293392) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669491) (lf 900819985864507438) (lf 135802102669491) (lf 135802102669491)) (node (lf 614427) (lf 1044926379994693644) (lf 614427) (lf 614427)) (lf 3326211)) (node (node (lf 1540244) (lf 900803493190025240) (lf 1540244) (lf 1540244)) (node (lf 8523358239) (lf 131955220676686) (lf 8523358239) (lf 8523358239)) (node (lf 15638241445) (lf 1153035863346249742) (lf 15638241445) (lf 15638241445)) (lf 3162439))) (node (node (node (lf 1089541) (lf 1144021517400522768) (lf 1089541) (lf 1089541)) (node (lf 8560081976655523119240) (lf 131951999451166) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15906513099) (lf 1008922872817385556) (lf 15906513099) (lf 15906513099)) (node (lf 1144046262788341966) (lf 6789167521225479897124) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 13624270987) (lf 878307492936286266) (lf 13624270987) (lf 13624270987)) (node (lf 61026049777679) (lf 7084387486198430908456) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098995421161226388) (lf 6789149491433807593480) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 66528440295481) (lf 1153051258388316202) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 954846693886673028) (lf 9664692240) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 66524816023593) (lf 954876376337989678) (lf 66524816023593) (lf 66524816023593)) (node (lf 778319) (lf 140749299908620) (lf 778319) (lf 778319)) (lf 3522833)) (node (node (lf 1351717) (lf 7379517368183718068248) (lf 1351717) (lf 1351717)) (node (lf 35738222010417) (lf 1015928) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040911015) (lf 96768163708966) (lf 16040911015) (lf 16040911015)) (lf 3359063))) (node (node (node (lf 1006706695) (lf 878301994170105896) (lf 1006706695) (lf 1006706695)) (node (lf 26941055131685) (lf 7379562407478526738462) (lf 26941055131685) (lf 26941055131685)) (node (lf 8191291231262545068174) (lf 14966439950) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192107217) (lf 8560118002699601379364) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 113809185431691) (lf 1008922877850550356) (lf 113809185431691) (lf 113809185431691)) (node (lf 62126769446929) (lf 116559775957036) (lf 62126769446929) (lf 62126769446929)) (node (lf 2023647) (lf 1153035862943596552) (lf 2023647) (lf 2023647)) (node (lf 16846250171) (lf 9003056039848619868208) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759301641) (lf 900799098633388048) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094124075) (lf 116560447045686) (lf 4094124075) (lf 4094124075)) (node (lf 140752589668568) (lf 140753326931980) (lf 140752589668568) (lf 140752589668568)) (lf 3326245)) (node (node (lf 88859811120685952352403462) (lf 900803496679899160) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940559313576148996) (lf 7600923351756606799930) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789388457) (lf 97868346441776) (lf 132506789388457) (lf 132506789388457)) (lf 3228003))) (node (node (node (lf 40134926016521) (lf 10939760686) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538124849165) (lf 8855392005370522796062) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027448465) (lf 140753462091886) (lf 14027448465) (lf 14027448465)) (node (lf 9445818464106941382832) (lf 6936741474914936373286) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 44533509398543) (lf 7822104113566684741648) (lf 44533509398543) (lf 44533509398543)) (node (lf 1080969475564830864) (lf 9371900847131911159852) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 8120901657) (lf 15838576652) (lf 8120901657) (lf 8120901657)) (node (lf 1153061709118554334) (lf 8560226102284798001212) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 972878684850651272) (lf 711652312061558808) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 68723839311917) (lf 113262583201856) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925315) (lf 6936714440123032567822) (lf 1925315) (lf 1925315)) (lf 3244349)) (node (node (lf 31338833174537) (lf 1143997876692516888) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486430125394151096454) (lf 1008908579434659898) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943787) (lf 127555697705016) (lf 16040943787) (lf 16040943787)) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 878285499884830736) (lf 1335429) (lf 1335429)) (node (lf 128104447402121) (lf 954849988058660894) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262138234951729288) (lf 8265096218100487585864) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 69826572574767) (lf 130857722298476) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 110512261243017) (lf 1015843) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288719403) (lf 100066832859176) (lf 3288719403) (lf 3288719403)) (node (lf 1728659) (lf 114358336749576) (lf 1728659) (lf 1728659)) (node (lf 16443539668) (lf 6936804527508742930474) (lf 16443539668) (lf 16443539668))) (node (node (lf 12013707411) (lf 864770297587679248) (lf 12013707411) (lf 12013707411)) (node (lf 1107986675685277862) (lf 864793387331960878) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1826971) (lf 846770192460890124) (lf 1826971) (lf 1826971)) (lf 3547567)) (node (node (lf 122056462254230) (lf 100065759117336) (lf 122056462254230) (lf 122056462254230)) (node (lf 3959808031) (lf 123159530176596) (lf 3959808031) (lf 3959808031)) (node (lf 16443547845) (lf 129752305074196) (lf 16443547845) (lf 16443547845)) (lf 3490121))) (node (node (node (lf 4630585349) (lf 878304192119652376) (lf 4630585349) (lf 4630585349)) (node (lf 32438747504683) (lf 6863008537417445982238) (lf 32438747504683) (lf 32438747504683)) (node (lf 15839396042) (lf 1080987064193646688) (lf 15839396042) (lf 15839396042)) (node (lf 62129856946225) (lf 8707628904894762926116) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9887652990688889487364) (lf 107214866972730) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941189365777) (lf 9371810772940340330536) (lf 26941189365777) (lf 26941189365777)) (node (lf 974919) (lf 1153014972222357512) (lf 974919) (lf 974919)) (node (lf 13872496543863466033208) (lf 7231925414389403238448) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3691241495) (lf 7600878292670588829712) (lf 3691241495) (lf 3691241495)) (node (lf 11511308769138242404392) (lf 1144027563506122798) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1827023) (lf 140749836845068) (lf 1827023) (lf 1827023)) (lf 3424537)) (node (node (lf 95119098552453) (lf 7822257240352062128152) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197728433) (lf 8264979114614571089974) (lf 141300197728433) (lf 141300197728433)) (node (lf 66528037642343) (lf 129753513033766) (lf 66528037642343) (lf 66528037642343)) (lf 3359067))) (node (node (node (lf 9597689991) (lf 11544059948) (lf 9597689991) (lf 9597689991)) (node (lf 33538124898341) (lf 9371810767442782191646) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843434569) (lf 14966816828) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419363505) (lf 8560136017098110894116) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 711647915559436422) (lf 1080987068958376032) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 132503030833321) (lf 11543740460) (lf 132503030833321) (lf 132503030833321)) (node (lf 2023575) (lf 9529573388) (lf 2023575) (lf 2023575)) (node (lf 14020088513050675347548) (lf 9003083061446384140336) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10330573028832560988180) (lf 79173159682064) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 103916399583387) (lf 12214829110) (lf 103916399583387) (lf 103916399583387)) (node (lf 876647) (lf 91268994875406) (lf 876647) (lf 876647)) (lf 3260711)) (node (node (lf 1035927981128999074) (lf 9371873814539030609944) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 15369576645) (lf 7600959380553625829434) (lf 15369576645) (lf 15369576645)) (node (lf 8855486620552901755048) (lf 127555160834096) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3211625))) (node (node (node (lf 79791760605869320014209030) (lf 13087719478) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90673421238059478307602444) (lf 1008893186271871006) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15101206729) (lf 1044909887320064008) (lf 15101206729) (lf 15101206729)) (node (lf 16577896691) (lf 9002803832771928522790) (lf 16577896691) (lf 16577896691))) (node (node (lf 44533509398537) (lf 6346391609265000529936) (lf 44533509398537) (lf 44533509398537)) (node (lf 837769598262853778) (lf 12482723886) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101272265) (lf 765702099425329164) (lf 15101272265) (lf 15101272265)) (node (lf 141304358904001) (lf 1153049060572987452) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1269907) (lf 92369177608216) (lf 1269907) (lf 1269907)) (node (lf 12685107373) (lf 12885884992) (lf 12685107373) (lf 12685107373)) (node (lf 8929278100447367282850) (lf 6936741461720796839950) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3350935)) (node (node (lf 26940786647049) (lf 6715371534432717832222) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874309) (lf 102262903865402) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 107764756545596) (lf 1941613) (lf 1941613)) (lf 3506553)))) (node (node (node (node (lf 1335431) (lf 13087408144) (lf 1335431) (lf 1335431)) (node (lf 101716168319113) (lf 1144001175226794014) (lf 101716168319113) (lf 101716168319113)) (node (lf 7181295691) (lf 1144024264971616328) (lf 7181295691) (lf 7181295691)) (node (lf 132507192090831) (lf 17181818990) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7379454317793297612932) (lf 17046683683) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3154468903) (lf 116559507521576) (lf 3154468903) (lf 3154468903)) (node (lf 102762089264516544363790356) (lf 134149546344456) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121147495) (lf 7674692304856976687146) (lf 8121147495) (lf 8121147495))) (node (node (lf 46730922074131) (lf 102264245534736) (lf 46730922074131) (lf 46730922074131)) (node (lf 1107986125593821334) (lf 900825483422728238) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056395) (lf 1071950177184858124) (lf 2056395) (lf 2056395)) (lf 3293449)) (node (node (lf 303139) (lf 113259898847256) (lf 303139) (lf 303139)) (node (lf 8523276335) (lf 139652204838996) (lf 8523276335) (lf 8523276335)) (node (lf 7449944167) (lf 101166076067876) (lf 7449944167) (lf 7449944167)) (lf 3490127))) (node (node (node (lf 4630814725) (lf 107212585271320) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 819742001921966110) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 61028331806735) (lf 14161084424) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722499121) (lf 6789194542823244169252) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1171471) (lf 1008913531800387648) (lf 1171471) (lf 1171471)) (node (lf 62125695688721) (lf 1008898683830009896) (lf 62125695688721) (lf 62125695688721)) (node (lf 1777875) (lf 9002803816279254106120) (lf 1777875) (lf 1777875)) (node (lf 8523849851) (lf 8707691961886615994416) (lf 8523849851) (lf 8523849851))) (node (node (lf 12282175639) (lf 8855274904083629555728) (lf 12282175639) (lf 12282175639)) (node (lf 106115288604825) (lf 1144037459110920238) (lf 106115288604825) (lf 106115288604825)) (node (lf 12986944728738600517712) (lf 1062952873400696844) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359007)) (node (node (lf 8412490009117514285188) (lf 9371783742546483036184) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140750441906352) (lf 900819989085880374) (lf 140750441906352) (lf 140750441906352)) (node (lf 62129453998121) (lf 101166478721066) (lf 62129453998121) (lf 62129453998121)) (lf 3408225))) (node (node (node (lf 10134610055) (lf 1335342) (lf 10134610055) (lf 10134610055)) (node (lf 59927477723179) (lf 900806794946347038) (lf 59927477723179) (lf 59927477723179)) (node (lf 62127843434513) (lf 1062972118612672548) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419347153) (lf 1153029267752779812) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 927828394321764486) (lf 131954482577520) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 106114751733905) (lf 819749698234925100) (lf 106114751733905) (lf 106114751733905)) (node (lf 5973385289) (lf 11140382732) (lf 5973385289) (lf 5973385289)) (node (lf 14020088509751603462204) (lf 1153024871048380472) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 84122774184073) (lf 86871619387416) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126003273486450842) (lf 113262180548666) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1990885) (lf 114358739402766) (lf 1990885) (lf 1990885)) (lf 3260715)) (node (node (lf 1384489) (lf 954846692208443416) (lf 1384489) (lf 1384489)) (node (lf 15369543813) (lf 927843785873408058) (lf 15369543813) (lf 15369543813)) (node (lf 7315742763) (lf 17181311024) (lf 7315742763) (lf 7315742763)) (lf 3375473))) (node (node (node (lf 110510650499207) (lf 13087801408) (lf 110510650499207) (lf 110510650499207)) (node (lf 130303739125925) (lf 86869741076510) (lf 130303739125925) (lf 130303739125925)) (node (lf 15101206673) (lf 6272532570977943535624) (lf 15101206673) (lf 15101206673)) (node (lf 16846315699) (lf 1153022670817132582) (lf 16846315699) (lf 16846315699))) (node (node (lf 114910844559503) (lf 7084261372214724771856) (lf 114910844559503) (lf 114910844559503)) (node (lf 1499191) (lf 14227767342) (lf 1499191) (lf 1499191)) (node (lf 761939) (lf 846766893925957644) (lf 761939) (lf 761939)) (node (lf 141304291786944) (lf 1153049061915164752) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 12550660251) (lf 6715389545532692463640) (lf 12550660251) (lf 12550660251)) (node (lf 4362559535) (lf 116561655005256) (lf 4362559535) (lf 4362559535)) (node (lf 7047258149) (lf 6936804512115580141582) (lf 7047258149) (lf 7047258149)) (lf 3506497)) (node (node (lf 57727112224777) (lf 756691606870229022) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877828) (lf 900825486644019264) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 68726792429613) (lf 17181409340) (lf 68726792429613) (lf 68726792429613)) (lf 3375485))))) (node (node (node (node (node (lf 90117) (lf 3506557) (lf 90117) (lf 90117)) (node (lf 97318121824421) (lf 9371720695450234617886) (lf 97318121824421) (lf 97318121824421)) (node (lf 110514274869385) (lf 927847084676726848) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057823917) (lf 129756331606096) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 92918464454789) (lf 14228414548) (lf 92918464454789) (lf 92918464454789)) (node (lf 130304812884133) (lf 11274666024) (lf 130304812884133) (lf 130304812884133)) (node (lf 132506252353681) (lf 91268592222216) (lf 132506252353681) (lf 132506252353681)) (node (lf 68727597867109) (lf 6789194546121779052586) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 114361021636750) (lf 9371657637358869921808) (lf 114361021636750) (lf 114361021636750)) (node (lf 93696104703966975552176150) (lf 17046683694) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1007699) (lf 140748494503948) (lf 1007699) (lf 1007699)) (node (lf 3195139) (lf 1153055660595642472) (lf 3195139) (lf 3195139))) (node (node (lf 12617728148) (lf 819738698689396760) (lf 12617728148) (lf 12617728148)) (node (lf 8523358263) (lf 139651399532616) (lf 8523358263) (lf 8523358263)) (node (lf 15906709733) (lf 8707709957593427836942) (lf 15906709733) (lf 15906709733)) (lf 3227973))) (node (node (node (lf 1335443) (lf 1080971122617221136) (lf 1335443) (lf 1335443)) (node (lf 128104984289417) (lf 113260301500446) (lf 128104984289417) (lf 128104984289417)) (node (lf 1663115) (lf 1144027563506466894) (lf 1663115) (lf 1663115)) (node (lf 1144046262788374758) (lf 1153012775078117412) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 2885804043) (lf 107214598537270) (lf 2885804043) (lf 2885804043)) (node (lf 61026049810447) (lf 139649252048936) (lf 61026049810447) (lf 61026049810447)) (node (lf 1098997070630109380) (lf 8560027915313891016712) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17114783975) (lf 1153029268155433002) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268876933) (lf 123154966773776) (lf 10268876933) (lf 10268876933)) (node (lf 66524279136297) (lf 109959216431150) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389402717) (lf 1044931877552914444) (lf 8389402717) (lf 8389402717)) (lf 3293455)) (node (node (lf 1368227) (lf 10201563160) (lf 1368227) (lf 1368227)) (node (lf 4362575929) (lf 16107110512) (lf 4362575929) (lf 4362575929)) (node (lf 15638257863) (lf 134151425392676) (lf 15638257863) (lf 15638257863)) (lf 3473749))) (node (node (node (lf 13221666949) (lf 89620801880094) (lf 13221666949) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 8855274911780210950174) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405666967695) (lf 129757338238988) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312605488242360368) (lf 1153018272636338212) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 43433863667727) (lf 1080973874818842696) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737416572945) (lf 102266124582956) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728711) (lf 7231970428395444469768) (lf 1728711) (lf 1728711)) (node (lf 17114816747) (lf 1153024870511509552) (lf 17114816747) (lf 17114816747))) (node (node (lf 12282159239) (lf 864770301614358544) (lf 12282159239) (lf 12282159239)) (node (lf 105565532782744) (lf 105565330604086) (lf 105565532782744) (lf 105565532782744)) (node (lf 141302345441489) (lf 1062977062656868364) (lf 141302345441489) (lf 141302345441489)) (lf 3227941)) (node (node (lf 88859811120685952419553314) (lf 7600959361861928157208) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630403) (lf 1144014369366933558) (lf 1630403) (lf 1630403)) (node (lf 108807751488355205353373736) (lf 129753781469226) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3539297))) (node (node (node (lf 1122313) (lf 116561319460910) (lf 1122313) (lf 1122313)) (node (lf 33538393350157) (lf 927828392979054622) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027448521) (lf 1062972120223285308) (lf 14027448521) (lf 14027448521)) (node (lf 141303419117745) (lf 1153051257985663012) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 44531361898509) (lf 6715299469142098378768) (lf 44531361898509) (lf 44531361898509)) (node (lf 1080969475564863656) (lf 900814491527741484) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6510288921) (lf 13153894412) (lf 6510288921) (lf 6510288921)) (node (lf 141304358953199) (lf 1153055657374416952) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 972861642219094152) (lf 7600770210677578252312) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738222026797) (lf 12483264570) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892547) (lf 17181032462) (lf 1892547) (lf 1892547)) (lf 3359031)) (node (node (lf 31339370061863) (lf 1080947481506611224) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893181639) (lf 9371900854828492554298) (lf 13893181639) (lf 13893181639)) (node (lf 15906726059) (lf 17181327410) (lf 15906726059) (lf 15906726059)) (lf 3506545)))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (node (lf 101716705222823) (lf 864777994169073694) (lf 101716705222823) (lf 101716705222823)) (node (lf 8560262142083443769540) (lf 105561438748736) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1957999) (lf 130857453863016) (lf 1957999) (lf 1957999))) (node (node (lf 92919001391241) (lf 15033983072) (lf 92919001391241) (lf 92919001391241)) (node (lf 1062952877763674276) (lf 954855485616799784) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1745107) (lf 101164197019656) (lf 1745107) (lf 1745107)) (node (lf 16443654372) (lf 9002803834970951778346) (lf 16443654372) (lf 16443654372))) (node (node (lf 3422724115) (lf 94567664025616) (lf 3422724115) (lf 3422724115)) (node (lf 101717107859607) (lf 1008906378532012078) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007643) (lf 792726996127137804) (lf 1007643) (lf 1007643)) (lf 3350935)) (node (node (lf 1302559) (lf 927825091356901400) (lf 1302559) (lf 1302559)) (node (lf 3959873583) (lf 13825409102) (lf 3959873583) (lf 3959873583)) (node (lf 16443613413) (lf 1153055654555844622) (lf 16443613413) (lf 16443613413)) (lf 3211591))) (node (node (node (lf 872488965) (lf 10939990040) (lf 872488965) (lf 872488965)) (node (lf 8560118005452542083208) (lf 10604183582) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15906513093) (lf 1080980467123880020) (lf 15906513093) (lf 15906513093)) (node (lf 1144045712696983758) (lf 6936741473815424745508) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 11476885643) (lf 900827140340645946) (lf 11476885643) (lf 11476885643)) (node (lf 7449468943) (lf 7822257249148155150376) (lf 7449468943) (lf 7449468943)) (node (lf 729159) (lf 8560036922513145774088) (lf 729159) (lf 729159)) (node (lf 66528306077753) (lf 9003083058147849257002) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237015) (lf 139647641436176) (lf 1237015) (lf 1237015)) (node (lf 66524816023577) (lf 1008919572671741998) (lf 66524816023577) (lf 66524816023577)) (node (lf 1040479) (lf 1044936275599491084) (lf 1040479) (lf 1040479)) (lf 3178773)) (node (node (lf 10773096719422698307588) (lf 819738703118647320) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1441187618913452080) (lf 17046683768) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16577781927) (lf 101166210285606) (lf 16577781927) (lf 16577781927)) (lf 3424599))) (node (node (node (lf 2617319431) (lf 900827139132686376) (lf 2617319431) (lf 2617319431)) (node (lf 33538393350187) (lf 7600923336363444011038) (lf 33538393350187) (lf 33538393350187)) (node (lf 8781650092016033906830) (lf 140751649488910) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107185) (lf 8707691955289546227748) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 87420906365063) (lf 1080980471888609364) (lf 87420906365063) (lf 87420906365063)) (node (lf 91882494649641645491191848) (lf 123156845821996) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1826967) (lf 9003056017858387312648) (lf 1826967) (lf 1826967)) (node (lf 1144052310303654074) (lf 1153049059767681072) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 31337759285257) (lf 8855446040869469945872) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064487979) (lf 123157516910646) (lf 33539064487979) (lf 33539064487979)) (node (lf 140752589668560) (lf 140753461166092) (lf 140752589668560) (lf 140752589668560)) (lf 3162407)) (node (node (lf 100616656707719) (lf 9371846792941266337816) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115941660810297348) (lf 7822284280641524072506) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789159081) (lf 101166881374256) (lf 132506789159081) (lf 132506789159081)) (lf 3309923))) (node (node (node (lf 40134926082057) (lf 13087244334) (lf 40134926082057) (lf 40134926082057)) (node (lf 59927477723173) (lf 954849990474891294) (lf 59927477723173) (lf 59927477723173)) (node (lf 123709085573321) (lf 9126903816) (lf 123709085573321) (lf 123709085573321)) (node (lf 9445818463007429755056) (lf 6789194543922755797030) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 26939175837705) (lf 8855121781696298680336) (lf 26939175837705) (lf 26939175837705)) (node (lf 11289920813158002606098) (lf 1080958476622889004) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15101272277) (lf 15972810764) (lf 15101272277) (lf 15101272277)) (node (lf 1153061708850118878) (lf 8707800054874742849596) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1269787) (lf 711652312329994264) (lf 1269787) (lf 1269787)) (node (lf 1423172670715281452) (lf 116561118134336) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1925283) (lf 6936723447322287325198) (lf 1925283) (lf 1925283)) (lf 3277117)) (node (node (lf 57728185999399) (lf 1143997876692549656) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 1080966173204283450) (lf 1646665) (lf 1646665)) (node (lf 16846250155) (lf 129754720993336) (lf 16846250155) (lf 16846250155)) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 774708755769425936) (lf 1597573) (lf 1597573)) (node (lf 101716705222821) (lf 1008893184392413214) (lf 101716705222821) (lf 101716705222821)) (node (lf 8560262142083443769480) (lf 9371900862525073948744) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129856700463) (lf 134156257230956) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 6198790635083801870468) (lf 1335420) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 61026184060971) (lf 102265856147496) (lf 61026184060971) (lf 61026184060971)) (node (lf 1744981) (lf 127552476479496) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 8707691958588081111082) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 900799095143514128) (lf 12013723795) (lf 12013723795)) (node (lf 1107986675685277846) (lf 1008908577555300398) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1728715) (lf 936842186350477324) (lf 1728715) (lf 1728715)) (lf 3178761)) (node (node (lf 122056462254222) (lf 102264782405656) (lf 122056462254222) (lf 122056462254222)) (node (lf 8523309103) (lf 131955623329876) (lf 8523309103) (lf 8523309103)) (node (lf 16443547813) (lf 91270471270436) (lf 16443547813) (lf 16443547813)) (lf 3359055))) (node (node (node (lf 2483134469) (lf 954870333587488792) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 7084369466302363254814) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15839346884) (lf 1144046255204139120) (lf 15839346884) (lf 15839346884)) (node (lf 62129856913489) (lf 8781415881189735350308) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1206988890464952330) (lf 1144021520219095098) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 62125695688749) (lf 7822320299542938452008) (lf 62125695688749) (lf 62125695688749)) (node (lf 581655) (lf 6789194527430081380360) (lf 581655) (lf 581655)) (node (lf 13872496543862660726840) (lf 8707664940288851722288) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10268893331) (lf 819734305072136208) (lf 10268893331) (lf 10268893331)) (node (lf 106115288719529) (lf 1080980466318344238) (lf 106115288719529) (lf 106115288719529)) (node (lf 2089183) (lf 882808885621522444) (lf 2089183) (lf 2089183)) (lf 3473689)) (node (node (lf 125905692598437) (lf 8855274908481676066840) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197695665) (lf 837769594571014198) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129454227529) (lf 17181229094) (lf 62129454227529) (lf 62129454227529)) (lf 3391835))) (node (node (node (lf 10134560903) (lf 13087637548) (lf 10134560903) (lf 10134560903)) (node (lf 24741897609229) (lf 7600959365160463040542) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523123217) (lf 13959323728) (lf 44535523123217) (lf 44535523123217)) (node (lf 141303419347177) (lf 8707709969688055742500) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7600770206283894702214) (lf 123158389522528) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 106114751766673) (lf 139649520484396) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076798002143725928598) (lf 846754799297871884) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 14020088513050675347516) (lf 1153055656837546032) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 84628054252196339615170568) (lf 1143993478646005776) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 138001394393259) (lf 139650191573046) (lf 138001394393259) (lf 138001394393259)) (node (lf 106994141370981130044981282) (lf 96766553096206) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162411)) (node (node (lf 1035920284480454790) (lf 8265096191712208519192) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 117111478853765) (lf 8265042167208377647162) (lf 117111478853765) (lf 117111478853765)) (node (lf 1049465172316979368) (lf 129754184122416) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3309929))) (node (node (node (lf 79791760605869320014209028) (lf 12483584058) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 97318390292645) (lf 1080950780041494558) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174948553) (lf 140746615259144) (lf 16174948553) (lf 16174948553)) (node (lf 16846332147) (lf 1153018272770555942) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035389090457605750792) (lf 711647909048991760) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1089973376620322978) (lf 12885426222) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15101272217) (lf 792723697592205324) (lf 15101272217) (lf 15101272217)) (node (lf 141304358772929) (lf 1153051259596275772) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1269899) (lf 7822176175558769311768) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 12885917760) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 6789194530728616263694) (lf 1876069) (lf 1876069)) (lf 3375425)) (node (node (lf 57727649128485) (lf 6862945487022662680606) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535120437257) (lf 1144016568390189114) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930667) (lf 114361826410556) (lf 68727060930667) (lf 68727060930667)) (lf 3539321)))) (node (node (node (node (lf 1597575) (lf 878301992559493136) (lf 1597575) (lf 1597575)) (node (lf 128105521160357) (lf 100066161770526) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302214667) (lf 8855392031758801862734) (lf 5302214667) (lf 5302214667)) (node (lf 140203907735783) (lf 17181868148) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7379454317793767399558) (lf 17046986878) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 25841409253391) (lf 123156577386536) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762974726248130400632852) (lf 17180983304) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147447) (lf 8560136020396645777450) (lf 8121147447) (lf 8121147447))) (node (node (lf 46730922074117) (lf 105562780467216) (lf 46730922074117) (lf 46730922074117)) (node (lf 1515577) (lf 927847081589604398) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 140748897206284) (lf 1663131) (lf 1663131)) (lf 3326217)) (node (node (lf 319523) (lf 116558433779736) (lf 319523) (lf 319523)) (node (lf 8523276319) (lf 131956428636256) (lf 8523276319) (lf 8523276319)) (node (lf 7047274535) (lf 103365099356196) (lf 7047274535) (lf 7047274535)) (lf 3539279))) (node (node (node (lf 10000343173) (lf 1144021517937393688) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431499) (lf 9371765731446508404766) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929465414) (lf 950362884595482632) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129454063665) (lf 6936768495413189017636) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 43431850270731) (lf 1080971125838446656) (lf 43431850270731) (lf 43431850270731)) (node (lf 62125695672361) (lf 1144006672785571880) (lf 62125695672361) (lf 62125695672361)) (node (lf 1827033) (lf 1153018270757289992) (lf 1827033) (lf 1827033)) (node (lf 8389615723) (lf 9002839867066505691184) (lf 8389615723) (lf 8389615723))) (node (node (lf 10671546515) (lf 837748703581650960) (lf 10671546515) (lf 10671546515)) (node (lf 864792845495894168) (lf 131949717749806) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 12986944728738600517712) (lf 1071960072789655564) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440927)) (node (node (lf 1026913085091496068) (lf 7379562404179991855128) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 140750441873584) (lf 9371846809433940754486) (lf 140750441873584) (lf 140750441873584)) (node (lf 66527500509225) (lf 103365502009386) (lf 66527500509225) (lf 66527500509225)) (lf 3440993))) (node (node (node (lf 11208351879) (lf 1597486) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964941) (lf 900806795214782494) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192777) (lf 140752454975524) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419347121) (lf 1153035864822644772) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 927828394254614662) (lf 1144046259834699888) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 132504104607913) (lf 9371765739143089799212) (lf 132504104607913) (lf 132504104607913)) (node (lf 8120901717) (lf 11408850956) (lf 8120901717) (lf 8120901717)) (node (lf 2089087) (lf 1153029269094957112) (lf 2089087) (lf 2089087))) (node (node (lf 101715094462613) (lf 6715326495137909162008) (lf 101715094462613) (lf 101715094462613)) (node (lf 1126003273486385306) (lf 116560715481146) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1876163) (lf 127552879132686) (lf 1876163) (lf 1876163)) (lf 3309867)) (node (node (lf 26940786663461) (lf 9371900836136794882072) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670170696942895236) (lf 927843786141843514) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449960491) (lf 101167015591986) (lf 7449960491) (lf 7449960491)) (lf 3408241))) (node (node (node (lf 92919001325703) (lf 13423108168) (lf 92919001325703) (lf 92919001325703)) (node (lf 130304812884139) (lf 1144001175227400222) (lf 130304812884139) (lf 130304812884139)) (node (lf 16174948497) (lf 6493893499862860808200) (lf 16174948497) (lf 16174948497)) (node (lf 9224480056519836713138) (lf 7231970444888118886438) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114910844559497) (lf 7379409277394614468624) (lf 114910844559497) (lf 114910844559497)) (node (lf 3825655859) (lf 15033172014) (lf 3825655859) (lf 3825655859)) (node (lf 761931) (lf 936838887815544844) (lf 761931) (lf 761931)) (node (lf 141304291655872) (lf 1153051260938453072) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 12550627475) (lf 7600833261072361553944) (lf 12550627475) (lf 12550627475)) (node (lf 4362559519) (lf 123158724870216) (lf 4362559519) (lf 4362559519)) (node (lf 7315693637) (lf 1153022669206519822) (lf 7315693637) (lf 7315693637)) (lf 3522881)) (node (node (lf 31339370061833) (lf 756691607138664478) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135164195684672269221896) (lf 900825486912454720) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13429788191944845590572) (lf 114362363281476) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3391869))))) (node (node (node (node (node (lf 90119) (lf 3359103) (lf 90119) (lf 90119)) (node (lf 101716168335525) (lf 10603577374) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035269) (lf 9371873836529263165504) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175177901) (lf 134154378182736) (lf 16175177901) (lf 16175177901))) (node (node (lf 110510650499205) (lf 14227767363) (lf 110510650499205) (lf 110510650499205)) (node (lf 846773498580123812) (lf 819747494782418984) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8855446076609906933904) (lf 93467615510536) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 68727597867093) (lf 6936768498711723900970) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114361021636744) (lf 756683905322778640) (lf 114361021636744) (lf 114361021636744)) (node (lf 101717107957927) (lf 837769590141796398) (lf 101717107957927) (lf 101717107957927)) (node (lf 679963) (lf 792724797103849484) (lf 679963) (lf 679963)) (node (lf 3252619) (lf 1153055660864077932) (lf 3252619) (lf 3252619))) (node (node (lf 1540250) (lf 837753097467314200) (lf 1540250) (lf 1540250)) (node (lf 4362461215) (lf 116562057658446) (lf 4362461215) (lf 4362461215)) (node (lf 16443580645) (lf 8781496933888400261134) (lf 16443580645) (lf 16443580645)) (lf 3293509))) (node (node (node (lf 1597587) (lf 89619862355984) (lf 1597587) (lf 1597587)) (node (lf 6789194545579406164104) (lf 116558836432926) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15772278987) (lf 1144027563506499662) (lf 15772278987) (lf 15772278987)) (node (lf 1080995317913796814) (lf 6494019616045590200356) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10403045515) (lf 1144021519950659638) (lf 10403045515) (lf 10403045515)) (node (lf 3154436111) (lf 6863008542915004121128) (lf 3154436111) (lf 3154436111)) (node (lf 972894631594852500) (lf 1153011673687425032) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17114783927) (lf 9003056036550084984874) (lf 17114783927) (lf 17114783927))) (node (node (lf 14295441557) (lf 131951059927056) (lf 14295441557) (lf 14295441557)) (node (lf 66524279136281) (lf 109959484866606) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369941) (lf 1062946276330831884) (lf 8389369941) (lf 8389369941)) (lf 3375377)) (node (node (lf 1400995) (lf 139648178307096) (lf 1400995) (lf 1400995)) (node (lf 4362575921) (lf 16107143280) (lf 4362575921) (lf 4362575921)) (node (lf 15638257831) (lf 17181212708) (lf 15638257831) (lf 15638257831)) (lf 3490133))) (node (node (node (lf 13221798021) (lf 107212987924510) (lf 13221798021) (lf 13221798021)) (node (lf 1053944578863022218) (lf 837756400163045406) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405532684431) (lf 17181597708) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312604388730732592) (lf 8707664933691781955620) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 81605370723237347941498886) (lf 109964250021960) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62126769446953) (lf 105564659515436) (lf 62126769446953) (lf 62126769446953)) (node (lf 2023635) (lf 7674692286165279014920) (lf 2023635) (lf 2023635)) (node (lf 17114816699) (lf 9002893910262034235440) (lf 17114816699) (lf 17114816699))) (node (node (lf 6715326495144419672198) (lf 7822320286348798918672) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1531963) (lf 109963377180726) (lf 1531963) (lf 1531963)) (node (lf 1153045214564909264) (lf 1099005860212703244) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3260709)) (node (node (lf 88859811084653856798556166) (lf 7822320290746845429784) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663171) (lf 1144014369366966326) (lf 1663171) (lf 1663171)) (node (lf 132506789404841) (lf 134151828045866) (lf 132506789404841) (lf 132506789404841)) (lf 3162467))) (node (node (node (lf 22541666230281) (lf 123158389325870) (lf 22541666230281) (lf 22541666230281)) (node (lf 59927477755949) (lf 9371873817837565493278) (lf 59927477755949) (lf 59927477755949)) (node (lf 15101206735) (lf 140750642372676) (lf 15101206735) (lf 15101206735)) (node (lf 9445818464107210014896) (lf 1153052357497307172) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 26939175854089) (lf 7379382255796850196496) (lf 26939175854089) (lf 26939175854089)) (node (lf 1080961228892078224) (lf 9371846803936382615596) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8120901705) (lf 13959299084) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099734106334) (lf 7674728343549600366652) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 972878684850667668) (lf 7822131139562495524888) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 68723839311931) (lf 139650460008506) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892515) (lf 6493992582353198022670) (lf 1892515) (lf 1892515)) (lf 3277113)) (node (node (lf 26940786663433) (lf 1080947481775046680) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512007) (lf 8855446063959214129210) (lf 13490512007) (lf 13490512007)) (node (lf 16846282987) (lf 103366441533496) (lf 16846282987) (lf 16846282987)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 1138821) (lf 1138821)) (node (lf 97318121824393) (lf 900806791724908574) (lf 97318121824393) (lf 97318121824393)) (node (lf 7969930299079227113608) (lf 1144019866925072448) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129856929871) (lf 134155988795496) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 110511187435657) (lf 1335416) (lf 110511187435657) (lf 110511187435657)) (node (lf 1062952877965025444) (lf 92367298609192) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1728707) (lf 103363220307976) (lf 1728707) (lf 1728707)) (node (lf 16443654356) (lf 1153018273038991402) (lf 16443654356) (lf 16443654356))) (node (node (lf 10134659219) (lf 9371720687753653223440) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 100063611633710) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608356753915930) (lf 801734195516096524) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3482023)) (node (node (lf 10551960965571011592206) (lf 1080947480969199640) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 3959873567) (lf 13825441870) (lf 3959873567) (lf 3959873567)) (node (lf 15906676933) (lf 93468420816916) (lf 15906676933) (lf 15906676933)) (lf 3424585))) (node (node (node (lf 1409359877) (lf 13087473688) (lf 1409359877) (lf 1409359877)) (node (lf 8560118009301034123400) (lf 10604216350) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 129756332376260) (lf 9372026969911710318676) (lf 129756332376260) (lf 129756332376260)) (node (lf 1974385) (lf 7674611236765148987428) (lf 1974385) (lf 1974385))) (node (node (lf 13624500363) (lf 954870335869190202) (lf 13624500363) (lf 13624500363)) (node (lf 1450033) (lf 837761897989619752) (lf 1450033) (lf 1450033)) (node (lf 974937) (lf 1153012773199069192) (lf 974937) (lf 974937)) (node (lf 13872496543863466164312) (lf 1153052357899960362) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2080579607) (lf 7084369458605781860368) (lf 2080579607) (lf 2080579607)) (node (lf 66524279021593) (lf 113257751363630) (lf 66524279021593) (lf 66524279021593)) (node (lf 778271) (lf 1062950674377408524) (lf 778271) (lf 778271)) (lf 3375385)) (node (node (lf 88255274378863047984037892) (lf 9371765728147973521432) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557171377) (lf 17046683772) (lf 106115557171377) (lf 106115557171377)) (node (lf 15503777959) (lf 114360350015526) (lf 15503777959) (lf 15503777959)) (lf 3473751))) (node (node (node (lf 4764803079) (lf 1008913530189774888) (lf 4764803079) (lf 4764803079)) (node (lf 26941055131661) (lf 864777997927317534) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 14966669354) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 1153022670682914852) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 113809185431687) (lf 116561319788628) (lf 113809185431687) (lf 113809185431687)) (node (lf 106114751766697) (lf 131952938975276) (lf 106114751766697) (lf 106114751766697)) (node (lf 2023623) (lf 1153049057083326472) (lf 2023623) (lf 2023623)) (node (lf 68727732084845) (lf 9003074054247129382960) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10330428896601853558792) (lf 1008885489690476560) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3959840811) (lf 131953610063926) (lf 3959840811) (lf 3959840811)) (node (lf 1153045214564909264) (lf 140753863868428) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3211559)) (node (node (lf 127005875298439) (lf 8855364980474223640600) (lf 127005875298439) (lf 127005875298439)) (node (lf 11953940565910645915652) (lf 8855301948771138011194) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1080992019110461640) (lf 103365904662576) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342691))) (node (node (node (lf 79791760605864921497911300) (lf 139651063988270) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403915789) (lf 9371900839435329765406) (lf 59926403915789) (lf 59926403915789)) (node (lf 132505178595529) (lf 747672307484426248) (lf 132505178595529) (lf 132505178595529)) (node (lf 1990771) (lf 7231916401692590342182) (lf 1990771) (lf 1990771))) (node (node (lf 44531361882121) (lf 684626316250775568) (lf 44531361882121) (lf 44531361882121)) (node (lf 133603213631667) (lf 9372026947921477763116) (lf 133603213631667) (lf 133603213631667)) (node (lf 14564368585) (lf 16375513100) (lf 14564368585) (lf 14564368585)) (node (lf 1148555360443678942) (lf 8707908141265799938108) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 3959676955) (lf 9371657641756916432920) (lf 3959676955) (lf 3959676955)) (node (lf 106115557187757) (lf 123158187999296) (lf 106115557187757) (lf 106115557187757)) (node (lf 1990851) (lf 6494019603950962294798) (lf 1990851) (lf 1990851)) (lf 3244351)) (node (node (lf 57727112241161) (lf 756691601904173086) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874311) (lf 1080966173472718906) (lf 57729796874311) (lf 57729796874311)) (node (lf 15772246187) (lf 134152767569976) (lf 15772246187) (lf 15772246187)) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 107212047761424) (lf 1138823) (lf 1138823)) (node (lf 97318121808009) (lf 86869472034846) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443753096) (lf 1080973870054113352) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 69826438094895) (lf 17181802604) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7379382255801213173892) (lf 1015875) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288719375) (lf 105564391079976) (lf 3288719375) (lf 3288719375)) (node (lf 64327135043605) (lf 129751499767816) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147507) (lf 9002839863767970807850) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013756563) (lf 79173159075856) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 102262634922030) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056403) (lf 1044928579017981964) (lf 2056403) (lf 2056403)) (lf 3211529)) (node (node (lf 122056462221454) (lf 105563317338136) (lf 122056462221454) (lf 122056462221454)) (node (lf 8523309087) (lf 14228062292) (lf 8523309087) (lf 8523309087)) (node (lf 15369543845) (lf 93469494558756) (lf 15369543845) (lf 15369543845)) (lf 3440975))) (node (node (node (lf 4630618117) (lf 1080971123154092056) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267570048622626) (lf 8264961087021922041886) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 15839396036) (lf 1144046255204171888) (lf 15839396036) (lf 15839396036)) (node (lf 62129856913457) (lf 1153014974101405732) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1206988890263601156) (lf 900827140743299136) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 35737416622097) (lf 8265069178910537269288) (lf 35737416622097) (lf 35737416622097)) (node (lf 974871) (lf 8560081958509419560968) (lf 974871) (lf 974871)) (node (lf 13872496542763149099064) (lf 9002812845468741419056) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10671562903) (lf 9371765723749927010320) (lf 10671562903) (lf 10671562903)) (node (lf 106115288719513) (lf 1144030862041055278) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826975) (lf 936852081955274764) (lf 1826975) (lf 1826975)) (lf 3490073)) (node (node (lf 774711505958748292) (lf 837753101628162072) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 106115490054320) (lf 7379562420672666271798) (lf 106115490054320) (lf 106115490054320)) (node (lf 66528037642313) (lf 96768432144426) (lf 66528037642313) (lf 66528037642313)) (lf 3318163))) (node (node (node (lf 11208302727) (lf 878301994438541356) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964965) (lf 7822320294045380313118) (lf 59926403964965) (lf 59926403964965)) (node (lf 62128917192783) (lf 2097375) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057856721) (lf 8781496945983028166692) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 927820697673220230) (lf 123158389555296) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 132504104607917) (lf 6863008545114027376684) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777753) (lf 9932275724) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675216444) (lf 1153055656971763762) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10330573028832560988168) (lf 1143993478646038544) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 846779546229620890) (lf 105565599039546) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1892581) (lf 101164599672846) (lf 1892581) (lf 1892581)) (lf 3195179)) (node (node (lf 8486322021408760414342) (lf 8855392002071987912728) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15369674949) (lf 900822188377571386) (lf 15369674949) (lf 15369674949)) (node (lf 1080992019110232232) (lf 130853695766576) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3309933))) (node (node (node (lf 84122371432583) (lf 13087752250) (lf 84122371432583) (lf 84122371432583)) (node (lf 103915728511147) (lf 1080950780309930014) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027399313) (lf 78074452492296) (lf 14027399313) (lf 14027399313)) (node (lf 16443662515) (lf 8560118003799113007142) (lf 16443662515) (lf 16443662515))) (node (node (lf 97316511015049) (lf 86871082516496) (lf 97316511015049) (lf 97316511015049)) (node (lf 1089971177395601554) (lf 13422362670) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14564270233) (lf 801730896981164044) (lf 14564270233) (lf 14564270233)) (node (lf 141303419248833) (lf 1153055657642852412) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1532059) (lf 756688308603781144) (lf 1532059) (lf 1532059)) (node (lf 105565801365676) (lf 139650862661696) (lf 105565801365676) (lf 105565801365676)) (node (lf 7315726437) (lf 6936768483318561112078) (lf 7315726437) (lf 7315726437)) (lf 3408193)) (node (node (lf 31338833158153) (lf 7379454321087469649950) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259970569) (lf 1144016568390221882) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930661) (lf 127555966140476) (lf 68727060930661) (lf 68727060930661)) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 878307490117713936) (lf 1204363) (lf 1204363)) (node (lf 128104447385737) (lf 102265185058846) (lf 128104447385737) (lf 128104447385737)) (node (lf 7181262859) (lf 9371900865823608832078) (lf 7181262859) (lf 7181262859)) (node (lf 132507192058063) (lf 6494001601647080685604) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7379454317793767399556) (lf 17047249022) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 61026049810471) (lf 131952670539816) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311307415701) (lf 6125057697579801018376) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800631) (lf 8707709972986590625834) (lf 8523800631) (lf 8523800631))) (node (node (lf 1243039678052057092) (lf 109960827043856) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35737953558553) (lf 105561169854510) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056347) (lf 801737494051029004) (lf 2056347) (lf 2056347)) (lf 3178765)) (node (node (lf 352291) (lf 123155503644696) (lf 352291) (lf 352291)) (node (lf 8523210783) (lf 15033368672) (lf 8523210783) (lf 8523210783)) (node (lf 7449927719) (lf 114360215797796) (lf 7449927719) (lf 7449927719)) (lf 3375445))) (node (node (node (lf 11074084997) (lf 107212987285534) (lf 11074084997) (lf 11074084997)) (node (lf 837764100167843978) (lf 7084387480700872769566) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100948774286038799349235726) (lf 140751649439752) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13577312605488510992464) (lf 8560081973902582349860) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 25840603766799) (lf 107215269625920) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737416605713) (lf 11543101484) (lf 35737416605713) (lf 35737416605713)) (node (lf 1777863) (lf 8560117987306438590472) (lf 1777863) (lf 1777863)) (node (lf 8389615675) (lf 7674692308155511570480) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 837748703850086416) (lf 12282159251) (lf 12282159251)) (node (lf 105565532897448) (lf 8322482222) (lf 105565532897448) (lf 105565532897448)) (node (lf 1585320401457348696) (lf 140750105313292) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473695)) (node (node (lf 1026915284114751620) (lf 7600923333064909127704) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1153027620096901296) (lf 9371873831031705026614) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 108807456308923179341512744) (lf 107763548586026) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3473761))) (node (node (node (lf 13355835527) (lf 107214597963822) (lf 13355835527) (lf 13355835527)) (node (lf 33538393350181) (lf 9371846796239801221150) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750363153) (lf 140752455024682) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057660081) (lf 8707908128071660404772) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1187857) (lf 139651063988348) (lf 1187857) (lf 1187857)) (node (lf 132503030800529) (lf 837764096744439852) (lf 132503030800529) (lf 132503030800529)) (node (lf 5973385241) (lf 11811553292) (lf 5973385241) (lf 5973385241)) (node (lf 14093884496544902529118) (lf 9003056044246666379320) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 101715094446217) (lf 6862900447727854010392) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224218816401005428890) (lf 123157785346106) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876131) (lf 129751902421006) (lf 1876131) (lf 1876131)) (lf 3391789)) (node (node (lf 31338833174565) (lf 8855446045267516456984) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 8265096210403906191418) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 103366038880306) (lf 16040960235) (lf 16040960235)) (lf 3441009))) (node (node (node (lf 110511187370119) (lf 13423370312) (lf 110511187370119) (lf 110511187370119)) (node (lf 103915728511141) (lf 1144001175227432990) (lf 103915728511141) (lf 103915728511141)) (node (lf 132506252353737) (lf 6789041405042750504968) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007157) (lf 1153049059096592422) (lf 2007157) (lf 2007157))) (node (node (lf 96766755192968) (lf 8855148803294062952464) (lf 96766755192968) (lf 96766755192968)) (node (lf 31339772796967) (lf 16107044910) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007709) (lf 1044925280483049484) (lf 1007709) (lf 1007709)) (node (lf 1157564758318907584) (lf 1153055658985029712) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 12550627467) (lf 774702706844860440) (lf 12550627467) (lf 12550627467)) (node (lf 8523358267) (lf 131954818023496) (lf 8523358267) (lf 8523358267)) (node (lf 7315693605) (lf 7231970431693979353102) (lf 7315693605) (lf 7315693605)) (lf 3547567)) (node (node (lf 57728186064937) (lf 9371702681051725103134) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135754527523827993837576) (lf 9371846814931498893376) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16175177963) (lf 129755526299716) (lf 16175177963) (lf 16175177963)) (lf 3416479))))) (node (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (node (lf 92919941079177) (lf 819741997224280094) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455598217) (lf 954868682172563520) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676909) (lf 17181573200) (lf 15906676909) (lf 15906676909))) (node (node (lf 92919001325701) (lf 14228676692) (lf 92919001325701) (lf 92919001325701)) (node (lf 1062946280693907620) (lf 837761893560336424) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 696403) (lf 96766150443016) (lf 696403) (lf 696403)) (node (lf 66528306045013) (lf 7231916403891613597738) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1204243) (lf 7822176171160722800656) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 864791188308672558) (lf 101717107957911) (lf 101717107957911)) (node (lf 1007691) (lf 846767993437601804) (lf 1007691) (lf 1007691)) (node (lf 3293443) (lf 1153055660998295662) (lf 3293443) (lf 3293443))) (node (node (lf 12617728148) (lf 864774695634190360) (lf 12617728148) (lf 12617728148)) (node (lf 8523358255) (lf 123159127523406) (lf 8523358255) (lf 8523358255)) (node (lf 15638241477) (lf 9002947934765865107470) (lf 15638241477) (lf 15638241477)) (lf 3342661))) (node (node (node (lf 7158066364012550996100) (lf 107212048400400) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560118009301034123428) (lf 123155906297886) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027415749) (lf 8855446078252865290324) (lf 14027415749) (lf 14027415749)) (node (lf 1144046262788374734) (lf 6567806592340562624548) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 11476787339) (lf 864793393975787578) (lf 11476787339) (lf 11476787339)) (node (lf 7449468967) (lf 9371765736944066543656) (lf 7449468967) (lf 7449468967)) (node (lf 1098997070630109332) (lf 6494001586253917896712) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577781943) (lf 1153049059365027882) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408773) (lf 9664659472) (lf 14295408773) (lf 14295408773)) (node (lf 35737953443865) (lf 1144024264971190318) (lf 35737953443865) (lf 35737953443865)) (node (lf 794719) (lf 1098975073886666764) (lf 794719) (lf 794719)) (lf 3490065)) (node (node (lf 1466531) (lf 6863008534118911098904) (lf 1466531) (lf 1466531)) (node (lf 4362543153) (lf 139654083887216) (lf 4362543153) (lf 4362543153)) (node (lf 16040911047) (lf 93469628776486) (lf 16040911047) (lf 16040911047)) (lf 3539285))) (node (node (node (lf 1105927) (lf 11275624488) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 837756400431480862) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 17181696012) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303419363565) (lf 6936804524210208047140) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 87420906365067) (lf 1144024264971190307) (lf 87420906365067) (lf 87420906365067)) (node (lf 62125695639569) (lf 109962706092076) (lf 62125695639569) (lf 62125695639569)) (node (lf 1728663) (lf 8560136001704948105224) (lf 1728663) (lf 1728663)) (node (lf 16846315707) (lf 1153035865627951152) (lf 16846315707) (lf 16846315707))) (node (node (lf 1253401) (lf 8855337954478412857360) (lf 1253401) (lf 1253401)) (node (lf 4094124083) (lf 113261912113206) (lf 4094124083) (lf 4094124083)) (node (lf 123709958062288) (lf 140753058463756) (lf 123709958062288) (lf 123709958062288)) (lf 3309861)) (node (node (lf 88859811120682653817520134) (lf 8855337958876459368472) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 7379562422871689527354) (lf 1613893) (lf 1613893)) (node (lf 132506789388489) (lf 17181261866) (lf 132506789388489) (lf 132506789388489)) (lf 3195235))) (node (node (node (lf 40133852274697) (lf 131954482479150) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926672416781) (lf 8265096195010743402526) (lf 59926672416781) (lf 59926672416781)) (node (lf 16174948559) (lf 140751447679056) (lf 16174948559) (lf 16174948559)) (node (lf 8892402629997261095088) (lf 1153055656032239652) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 44531361898505) (lf 7600743184681767469072) (lf 44531361898505) (lf 44531361898505)) (node (lf 1080969475564863632) (lf 9371873825534146887724) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 5973286937) (lf 15570108428) (lf 5973286937) (lf 5973286937)) (node (lf 1153061709118619870) (lf 8560172059089269456956) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 972878684850667656) (lf 8855148807692109463576) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 68723570860077) (lf 109964048269376) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990891) (lf 6789140487533087719438) (lf 1990891) (lf 1990891)) (lf 3178813)) (node (node (lf 57727649128487) (lf 9372026936926361485336) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503843527) (lf 1008908579166224442) (lf 15503843527) (lf 15503843527)) (node (lf 16040943819) (lf 114361557975096) (lf 16040943819) (lf 16040943819)) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 128104984289447) (lf 927828389891784734) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560226109437932765320) (lf 1144019866925105216) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826572574799) (lf 17181769832) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 110512261177481) (lf 1597560) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941189349415) (lf 1144006672784932904) (lf 26941189349415) (lf 26941189349415)) (node (lf 1990867) (lf 107761266884616) (lf 1990867) (lf 1990867)) (node (lf 134706416615636) (lf 8707664936990316838954) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10403094675) (lf 9664053264) (lf 10403094675) (lf 10403094675)) (node (lf 828762948696850582) (lf 100063880069166) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 2056415) (lf 828755793682972684) (lf 2056415) (lf 2056415)) (lf 3514795)) (node (node (lf 999886538786652302) (lf 1143997876691910680) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523309111) (lf 139651802185806) (lf 8523309111) (lf 8523309111)) (node (lf 15906676901) (lf 96766955749396) (lf 15906676901) (lf 15906676901)) (lf 3457353))) (node (node (node (lf 2483101701) (lf 878301993096364056) (lf 2483101701) (lf 2483101701)) (node (lf 8560118009301034107016) (lf 139648580960286) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13960298692) (lf 1144030862041350228) (lf 13960298692) (lf 13960298692)) (node (lf 62129856946281) (lf 8560054952304818077732) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 909820593553129611) (lf 1080971125435793466) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 35737416622125) (lf 9371783751342576058408) (lf 35737416622125) (lf 35737416622125)) (node (lf 729111) (lf 6936741458422261956616) (lf 729111) (lf 729111)) (node (lf 13872496543863466164280) (lf 1153055656434892842) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3691192343) (lf 7379517363785671557136) (lf 3691192343) (lf 3691192343)) (node (lf 11511056563710617518104) (lf 113258019799086) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1843423) (lf 1098979471933243404) (lf 1843423) (lf 1843423)) (lf 3408153)) (node (node (lf 10773348921001831055364) (lf 7600896311467144855576) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 141300197728441) (lf 7084387493895012302902) (lf 141300197728441) (lf 141300197728441)) (node (lf 1908841) (lf 127554489745446) (lf 1908841) (lf 1908841)) (lf 3490135))) (node (node (node (lf 2617368583) (lf 1080971124227833896) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416811) (lf 864777998195752990) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750412361) (lf 14161412144) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419363537) (lf 7674692301558441803812) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 113810124972175) (lf 1144030866671910996) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318390276241) (lf 11543707692) (lf 97318390276241) (lf 97318390276241)) (node (lf 1630359) (lf 1153055654153191432) (lf 1630359) (lf 1630359)) (node (lf 68727329366077) (lf 1153051258790969392) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10330573011789929414664) (lf 1080943083728535568) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 103916399648939) (lf 12214796342) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 90169483231246) (lf 843877) (lf 843877)) (lf 3227943)) (node (node (lf 819747502366670982) (lf 927825094444171288) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14295834821) (lf 864793391090106426) (lf 14295834821) (lf 14295834821)) (node (lf 1080992019110461608) (lf 114361021104176) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3178857))) (node (node (node (lf 79791760605869319544422404) (lf 12215148598) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59927477723149) (lf 8855446048566051340318) (lf 59927477723149) (lf 59927477723149)) (node (lf 123709085573265) (lf 792708304429219848) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852679219) (lf 8560081975002093977638) (lf 7852679219) (lf 7852679219))) (node (node (lf 44533509398541) (lf 684626316519211024) (lf 44533509398541) (lf 44533509398541)) (node (lf 133602945163411) (lf 12214255662) (lf 133602945163411) (lf 133602945163411)) (node (lf 14564368537) (lf 2097164) (lf 14564368537) (lf 14564368537)) (node (lf 141304358904033) (lf 9003056046445689634876) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1302683) (lf 756688303369289752) (lf 1302683) (lf 1302683)) (node (lf 12953559227) (lf 131954281152576) (lf 12953559227) (lf 12953559227)) (node (lf 1990819) (lf 6789167509130851991566) (lf 1990819) (lf 1990819)) (lf 3277119)) (node (node (lf 31339370061861) (lf 92369580261406) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729259986953) (lf 9372026955618059157562) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 17181376568) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473785)))) (node (node (node (node (lf 1204359) (lf 10939924496) (lf 1204359) (lf 1204359)) (node (lf 128104984289445) (lf 86869740470302) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663051) (lf 1144024264971583560) (lf 1663051) (lf 1663051)) (node (lf 140203907735787) (lf 134156391448686) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7379454313395251101828) (lf 1597564) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7449485359) (lf 109962437656616) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400632900) (lf 130851011411976) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523817079) (lf 1153022671085568042) (lf 8523817079) (lf 8523817079))) (node (node (lf 1220629) (lf 100065222246416) (lf 1220629) (lf 1220629)) (node (lf 1107986675685179542) (lf 102262903357486) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1728667) (lf 1062942977795899404) (lf 1728667) (lf 1728667)) (lf 3227913)) (node (node (lf 999886538786652302) (lf 109961363914776) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 3691372575) (lf 14228095060) (lf 3691372575) (lf 3691372575)) (node (lf 9003074085041038983332) (lf 96768029491236) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3457359))) (node (node (node (lf 4630683653) (lf 89620399226904) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 819742001653530654) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 139646433460344) (lf 1695823) (lf 1695823)) (node (lf 62129722695729) (lf 6567833613938326896676) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1206988890464952324) (lf 954870336271843392) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 62126769446959) (lf 954855488301465640) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038938879508502) (lf 8707655911099364409352) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2056315) (lf 8560118009296671146032) (lf 2056315) (lf 2056315))) (node (node (lf 10268893319) (lf 7379535378184181071888) (lf 10268893319) (lf 10268893319)) (node (lf 101717107875993) (lf 1080987063388209198) (lf 101717107875993) (lf 101717107875993)) (node (lf 1843297) (lf 1044938474622779404) (lf 1843297) (lf 1843297)) (lf 3522841)) (node (node (lf 1026915284316102818) (lf 837753101896597528) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 140750441906360) (lf 7600923349557583544374) (lf 140750441906360) (lf 140750441906360)) (node (lf 66528037642281) (lf 97867943788586) (lf 66528037642281) (lf 66528037642281)) (lf 3375457))) (node (node (node (lf 13355786375) (lf 837764099630121004) (lf 13355786375) (lf 13355786375)) (node (lf 33538124898317) (lf 8855337962174994251806) (lf 33538124898317) (lf 33538124898317)) (node (lf 53331750412305) (lf 1004406082002976804) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057856689) (lf 1153024869706203172) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 927828394321764490) (lf 131952335093872) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 132503030833297) (lf 7600878308063751618604) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510288981) (lf 11006148620) (lf 6510288981) (lf 6510288981)) (node (lf 14020088513050138345532) (lf 8560136028093227171896) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10330573028832560971784) (lf 711652307095502872) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1126003273486450858) (lf 109963645616186) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1925349) (lf 103363622961166) (lf 1925349) (lf 1925349)) (lf 3244331)) (node (node (lf 1035927981061849222) (lf 954846691940007960) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295801989) (lf 9371846811632964010042) (lf 14295801989) (lf 14295801989)) (node (lf 1080992018976014504) (lf 134152230699056) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3285391))) (node (node (node (lf 92918464454791) (lf 12886237248) (lf 92918464454791) (lf 92918464454791)) (node (lf 130304007577771) (lf 9372026940224896368670) (lf 130304007577771) (lf 130304007577771)) (node (lf 16175079633) (lf 6051171642093026263048) (lf 16175079633) (lf 16175079633)) (node (lf 16577880243) (lf 9002839861568947552294) (lf 16577880243) (lf 16577880243))) (node (node (lf 114908697059465) (lf 6862900443329807499280) (lf 114908697059465) (lf 114908697059465)) (node (lf 1089973376418857106) (lf 13825065006) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1008925627771322520) (lf 828752495148040204) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 141304291786976) (lf 1153055658179723332) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 10671579275) (lf 94568200896536) (lf 10671579275) (lf 10671579275)) (node (lf 4362559543) (lf 113263120072776) (lf 4362559543) (lf 4362559543)) (node (lf 7047258181) (lf 1153018271159943182) (lf 7047258181) (lf 7047258181)) (lf 3440961)) (node (node (lf 57728185999397) (lf 8855193846986918133790) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874249) (lf 7822320312737077985344) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930605) (lf 129754989428796) (lf 68727060930605) (lf 68727060930605)) (lf 3219847)))) (node (node (node (node (lf 1335435) (lf 900827137522073616) (lf 1335435) (lf 1335435)) (node (lf 101716705222793) (lf 105563719991326) (lf 101716705222793) (lf 101716705222793)) (node (lf 1695947) (lf 1008919574550937678) (lf 1695947) (lf 1695947)) (node (lf 140203907735759) (lf 6789149506826970382372) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1006739467) (lf 878304194132918326) (lf 1006739467) (lf 1006739467)) (node (lf 3154468879) (lf 11275272232) (lf 3154468879) (lf 3154468879)) (node (lf 134704738771093) (lf 6493992579054663139336) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783987) (lf 8781496949281563050026) (lf 17114783987) (lf 17114783987))) (node (node (lf 10268876947) (lf 113259361976336) (lf 10268876947) (lf 10268876947)) (node (lf 66524816023607) (lf 105561438289966) (lf 66524816023607) (lf 66524816023607)) (node (lf 1126021966727823514) (lf 828759092217905164) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3244301)) (node (node (lf 417827) (lf 131951596797976) (lf 417827) (lf 417827)) (node (lf 11732696719620588355630) (lf 15033401440) (lf 11732696719620588355630) (lf 11732696719620588355630)) (node (lf 16040927463) (lf 127554355527716) (lf 16040927463) (lf 16040927463)) (lf 3391829))) (node (node (node (lf 13221568645) (lf 10940039198) (lf 13221568645) (lf 13221568645)) (node (lf 1053944578930204834) (lf 7822257243650597011486) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 100949364644900102929465358) (lf 122606552645644) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488510992432) (lf 8707655926492527198244) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 43432789811215) (lf 954873085252239432) (lf 43432789811215) (lf 43432789811215)) (node (lf 62126769446957) (lf 94566053429292) (lf 62126769446957) (lf 62126769446957)) (node (lf 2023641) (lf 9002839845076273135624) (lf 2023641) (lf 2023641)) (node (lf 8523833403) (lf 8560136023695180660784) (lf 8523833403) (lf 8523833403))) (node (node (lf 10671546503) (lf 7600923328666862616592) (lf 10671546503) (lf 10671546503)) (node (lf 105565532897432) (lf 139646433427502) (lf 105565532897432) (lf 105565532897432)) (node (lf 1585320401457348688) (lf 140750642249740) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522847)) (node (node (lf 30239724216359) (lf 864774699660869656) (lf 30239724216359) (lf 30239724216359)) (node (lf 565315) (lf 9371900852629469298742) (lf 565315) (lf 565315)) (node (lf 108807751456828358694338600) (lf 114360618450986) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490145))) (node (node (node (lf 13356032135) (lf 107214866432046) (lf 13356032135) (lf 13356032135)) (node (lf 26941055082509) (lf 7822347315643144585246) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843385361) (lf 950367286131720252) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419314385) (lf 9003056033251550101540) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9346855575561) (lf 684626311284719632) (lf 9346855575561) (lf 9346855575561)) (node (lf 132504104607889) (lf 9371783753541599313964) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510288969) (lf 12348489740) (lf 6510288969) (lf 6510288969)) (node (lf 141304358985975) (lf 1153049060304551992) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 119307280490633) (lf 7084261376612771282968) (lf 119307280490633) (lf 119307280490633)) (node (lf 1126002723126591642) (lf 131953878499386) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925351) (lf 130851414065166) (lf 1925351) (lf 1925351)) (lf 3211569)) (node (node (lf 22542605918217) (lf 1008889887468552216) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302198343) (lf 8855392020763685584954) (lf 5302198343) (lf 5302198343)) (node (lf 16846266603) (lf 127555295051826) (lf 16846266603) (lf 16846266603)) (lf 3457393))) (node (node (node (lf 110512261111943) (lf 13826023502) (lf 110512261111943) (lf 110512261111943)) (node (lf 130304007577765) (lf 94569274638376) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085524113) (lf 6936615357632695353352) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727597867123) (lf 1153055656166457382) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 114358941237384) (lf 711647914015047696) (lf 114358941237384) (lf 114358941237384)) (node (lf 3825655847) (lf 983086) (lf 3825655847) (lf 3825655847)) (node (lf 761883) (lf 1062939679260966924) (lf 761883) (lf 761883)) (node (lf 141303352131776) (lf 9003074085033454960744) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 12684845205) (lf 9371720692151699734552) (lf 12684845205) (lf 12684845205)) (node (lf 4362526767) (lf 13422755912) (lf 4362526767) (lf 4362526767)) (node (lf 7852564549) (lf 7674692289463813898254) (lf 7852564549) (lf 7852564549)) (lf 3178821)) (node (node (lf 57727649128457) (lf 94568603549726) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877768) (lf 8265069192104676802624) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726061) (lf 17181474884) (lf 15906726061) (lf 15906726061)) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p24541 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f962458fe49f5b122c7d650378f8640d63bd83aaa0670f4421a4f5b8c861f7e3f087de832f1a940cb8fe69e4739bc1008f228ff71ac4188c3110ff5065e36281791eb6065a814c4e9205140c680b86b0832f14d40a08179032d40be2da83fea05b133c2668312a057107c28f479f8a4a1e7a814c151204f3e9c35843118ffa1fa2187c30f09a20c423cfc6b90d2e121c26d86850f3d40960968fbca0471bc41db4ffd9ffa1ab2810c125027213bc0b2501f890e1a1424d4fc98a6a3f2280ec44301ad20260468f348f3f126c3cf87a50ffa1f043f4880910061ab436e901b8c5e1b4280ccf370301405e2e087e8a02b020403a80269f73149c27085231f711d8e4038762a0271fa43584fd19fa20582808c8050fcd1ea640387a9096d403e34f86a30ae140362998fed09a21b9a2a2c52f08fa13c42a2477b8efa1dea406c80d0f2f1f843cb500b80ce05527adcf5b06b5402627290078b6a1aca802c36f0769400e0b78fd28a73137c22d85389e5b033c7965001891e147a7ffcf3703093ff625883fe9ff711dc2a24ff980ce053a78ec5351e39132626484d11e391cfe3be873e9fef11e42a34ff58f761cc63f687309fe704840134ff18c3e111a7f7c533032214743734fed8a663c527f5c4430c493fa636186c10ae13f9e29986c50dd9129e24584a69fcb0f3c2514fe388d2107c2174fe18b0618227efc1411e293f7608b81509fb7122c25147bf8f821efa04ec11105e1026e04d800b01393f6636283749faf1af41b286d49fab185c30d85709fa714d40a081909fa301d40408f3693ef04fc4fb4fcf82ee031c0c74fbd89ba121c7de4fcd8f7e1f043bc4805900e20127e5c1790a6a3c741ac813b02820bd27e4c1411e393f1e091811f004d152629785489f8b3cc436a4fc38ffa1fea7e0c7a50f82200c36a4fbf9e623c5a3d0c7ed0f413ef624d81511f771e7c3fe872e9f731b5429e8f319e621fea7dbc0bf01e53ed63df87c10fe13ece09c86a506253ec635c86d49eaf14bc7ab41ad807206b27d7c4ed09493eb61e784a48e970cac27481548b5b01b43a587f50e2516ae2d685ab09a53eae3628fa98d4a1b9a08ac5670ad6045417b4fa78fe23e963e087349f47160c2e74f898b4a3e223b7c5a90c4502ae055851e8eb31dbc3eb87589f43178c11f4f9f87620dd27b1c1a71ec53e762ed82a3014608da107c5a5041e3dea7cdc05909a51dae3eb876a9f33028c14d82369f2f029c1204f95834e19e417a47858f6a1e127c9c7cd0e813e461ca8a1e9f1f0f940134769814202d21e5c3bf092a0f2a3a1c7430fca1da41b54f8d89da134a7c5c5dd0c1105ee0be817b004d3e2602d81d685970ea416547018e020022381c70300113e1e2c786089e1b068478647618fea1d8239bc1550e231c4439b4f858a3210c20ddc1a10b1206ea7c1c58f1f0306840dd4f7f80ba134a7bec05f09a53dee02d81d29ef3164c0dbc1a1036d3d8e0888f628f9b1fd43a5474f834201142ca81ba8e0b1c143a7470b8aa61c2c3e644458786017422285a707d108d62ec82349eef177c2f0851e839b15c401381cd0ae2009c3538f7582860c5a0dec1a10b2619d40de800f05e93dce050824d04653dc63a687558fee1d527b2c20303423dc40dc85550aae3d927b8c00b001a074c2af82409edf178c1204f6d834200340de47678142095c1b582330ea61d9a7b5c1a103793da61e080450b2a0f6a7b3c1a10b1206da3a9c7f50ea53d960e9801504811f5679b81868bf717ec05a87d50e431ed439047838e3e1f943c14f638cea0bda0dac1a103693d860d080450b2a06e27afc7e50e853d762f680ad04851f2638287c90aa53d6e0538f598bd209027abc4eb0a8d3d5614086089ea70674027829b03891ce640387389ea3161c2e640d98a3610ba06bc0d7002a03627a7c1a702e205d417b4f4d924e26840338b7e95c7012c2cd81c495032a042dc8ae29e97069c79b8027022206027a4c22d044a16242e64f478b9a085c2c1828a94b302b428f4a57897612e405280a90a3d1c3e05385e30489197e32f89f514b216dc52b470d8fde1fc4386870f0f1e1cd41ff84b302a53cfe3f0878e88ff14bc278847f0a8d27e65108a2b0b6a28a24fbc0cb1e7d197e32f89f90b6a27da32fc5b90b7629ca2ebc65f0bab175c2aa85d485d3198c1744f458a5e122c27584d29e87079c0ed8ca29e8314bc232841f08913cfe0b7818e9e7b17a431246c98bd60902363c6c90d8e15c220ac177004d103e20a84bd081d3cee0d0859503793ce605e8f388bcb179c2f2851e9e73255c06089629e6f05c40b980269e6b13d40b345c38f7217063fe879e8a9f170c2a785c09e6705dc0574f318ffa1ee2115c1a1034608aa797c53309a61b7c28f47998e1e1e62796c53107c6107c23184489e571b143744f298a5e11c42a24f27883e10b2644cc8b19060bf46444f258d8a19e417b4f23994e32cc0f58cb49e4317a412246298ac2159c33c86250dd9189e314855f0c4d0d5e0aa8739100e1cb20b4c23d048205d42f585ed0a3d05860b484c102c10d461a880ab04850d561ab851d06a93c7e2c285cc9e3b05e40c84f1b911e22342b84f1989d20c943584f178a4e135c290853c9e2b05bc0c84f1393422dc418e8b4e9e23149c23084e30a813c3e27185389e1b01040de4f0b82220bd2784c1990359) (q (ReplayFast.packedGroup 6 0x1426284818ca1b3015411350d7878e19f47ed47fd879e1ff286ad0310935434e39a86d0901f14ac097869d0f12203c36e50d18876203436e50cf825a02fc0a790cd8e624292865c47d09e2151a864c3df017e43148524fbb9f76126a863c141032943163c683fea147139c33e84a9078e100485183faa187146421950c18d4a1bb285fc051012942f635c90b58d2e42d23f2c12d017e1f9285dc6c50dcd42e635c86dca16f12d435850b58c1e1b72859c4210ae142c621d90af8a0e1b72044c08907a610322a6c4eb0a9918662128619088d199e34b86b90f161e2440587ff0fe2199a856c6b921571a5c36e50a9a1323e9c82750a7807602527acc0a71eb1429639d87950fc9428e25986ab02a9428680786e4a13f17c4320509d8cfa415a827c325209d426e211842ea13304bc1928154a12f1a14844c5b51ff93bf6342868d1df93fce39c9088827b050c09e46678dba1ab4368860b0b5e17c433340c985ba041403b80830191170e29086851e2e170c24b40c9883e3f8c79b84310206060430080c91fe60f6a84ac499212717043dc853ca12305bc0c047998f321f8a817c3df205d423e09d8026a11b13040ca508b80c6053a809d017092d1a4620f84468d1b1a442ac868c9f7b1374342852509363ef42e084b52025422605c818ca10f15e478450858a421a1429d85c30935420e35286e69f773eec0a74f7583963dd27cccf990d5942063d58f431ee60f1c837c67d0951416e37f8faa9fe31a1478c4fa19f42055279dc0451e753e863988f549f3f3ed41754f9989620fe27b9c5b50d693d563dd82ea9e8f1edc1754f438f1a1eac2da83f909621aca571c5f10861201e214851e8e2b108c01347038e8e1c8405b4119805a046403687030e291ff61f1840a8fef00ec01f84a48feb050c3f6c05709a504f609e80268fd73d1c2ea47e58a5241ba3ebc52320b51c36273870c8ecf06743b346298cee18a20b4c1a502d11f2e2368ff0835b16040d647c7834a3e823e2c19b1f311f061408f9e8f6b177c7aa47b383ca3d0a3d8c1ed15c515060ce8f72846b067411a41c183360702175c5270a81067e0cf82ea838b066c0e241c9833607220e1c19b038508de0ce8236846706741194239833a08e21e4c3bf07910f361df83cc887b14a421e449b890e126a24bc487092d14fe293853e831b14b40c646dd8a561b72220c529088110ee294843a887f14a421f41af833206ba0d5c19903551e263e087888e4f1f0439347918f821e4238bc7e50e2d1eb63fb87ac8e071fdc38147818fee1e023c5c7ed0f151eae3f687ea8f0f1ff43d5475d8ffa1d72286c8070a191dc63b887868e471ed439147198f6a1c623b2c7d70ec9154e3fa855287c31fd41f047018fea1c022a9c7c50aa51ebe3e585528f5b1f1c2a9450d8f6214323d5c7b30a1912de3d684b68f171eac25b47898f5e12da1f0c78907c11c263c583e080131c24004507f8b36071e0cd81c68a73149c29c453b8a4e14ea83ec01d05ed3f962768fe4a0f705bc09a81909e331a6c78c4ff78a5e3fda04ec1a701393ebe2458fae9f13068c7c44f9d833a3e727cbc1a51f2d3dee0d18f7a93ef14d44fb470f834a1c3a83cc5a91e791b260d286c89e5714cc7954f25834e3c92790c1a51e410f6e1e083da8cf7123c33d4351834a0d420dcc1a1037107560d181d483af068c0eb423d834a08f22a5c52f0a95151e297854683a7068c0e941d1834607420e7c1a3039d12a624584a8894b122c25244498a6211222a6c52f0a990fa61e183e8848b0694122423f834a08fa121c1a5048509060d28240888f14c4223444b8a62112a376c5330dd91b9629986e48dd314cc37442f7834e0bda17ac1a705e90bc60d382f085e7069c1794f0b834e3c2a0cac5350329063e29a818e832314d40c841938a6a064a373c5330dcd1bae29986ea8f1f13c43c7420f8346083a7aec1a51eb93d961398f649e5313c47944133804e3f1c0998162a0ef026c2ea8cb481b303640c05075807e10ba839c36103093c5629a8f14a0e3045c0c0506f831a142421e506d802e04a2787c4e30a4e05547fa8f0ea0d7138c39b8f16a0d3107c21847378e6e1f0a7efc5331fbd417e2b085ce9ff7049c0c043fd8b760ff27e7c5d51dbd1f8629a8fce8f1f14bc23885468e6b1e9440147338a5e3fea251c60b0c790ff6245806b09d20cb482f84b50962055439987350fc21f043c787f107fa1ad41e3867d0945419e06380cb004d4136274832d00d616ec8265065826a3c7229ec5270a79418e2678412a0b7138482d506186221b5282fc48b09d20cb42dd905d0d6612cc3f787f10fc21f043c7873507fa05341e3811709494176274832d00d616ec0aa8fa70d65416e3fd86d4a0b31fa43565057822e129a3c6c7ed0f19415681c8154a09b41340aa50539f6a1aca828c323209f1a6c3594fa98a6a3ea224cc487093140ee81d83aaa09b12d43594ae18b6e16ec570504b87be0ffa824c7930e491c1e00487b50e0d2afe1c28abe9eb306947ac5047825a0542822c06502a93eae2998faaa0870804652433d82c2058c09c833c9fe30f8c7f85041881a133c0b14f5b8d66183c7ad87ee8f4b1f043d2477d8baa383a394c77d0e511e4e40387929edf167c3104157834a3dba0a6c157095e053281fc8050fb140f61c38abca077054481cc7310eed) (ReplayFast.packedGroup 6 0x376467780eb09022482629d17f172e2e4c291912906662d24097869b09c6149c18d853d0f6e1eec398815500ce0fbc1fb89210f5211ec629517fa252138c18d81d90a423c5c3dc87bb0b821eac8bf86850d62125c24d86b5096a1a6408d91b907e20fd478751b98aee16f48dac7d10f020f228bfcf170f761eac3db84872252138c293833306362d445d2869b025e413c3d491b9236a12fc260917f145a0e341cd8b63175a46de36286f10dcd46d61ee85af0a4246d45c083ed236d46e65d28521237211cc5c051b9889a46de1f78f0ea36b104c031906aa2ff3c747f6917f16c544a63af833906660c6c4d0899d133626444d191670d361a1489486b09e5b14e42308455132e23847968998a36705e40c951b18982133c20851afa2523c628c0c2d90771023e0479180a127148484951ad8e920f22240c481020946ae09d8f1ca3531ac418886d8a34f04ec78a47d382de060a38cc5bd00da1c643e951a58d8a132437350298cfa40a28d1c12f025a286a8a4c12f229146861cc8afea11f04fc847519d89b613944e24c1d8de6467259acc1d0c262cd28cec5491fdf12fc2608fee8f131e2435950318d0a40c28b7cba70b6a2e0a8b5c7ab0d6544e61cc8af88ebf0ce476a875f22de45ac8ce9139075e062289cd13906360e34794854b09b6121c34d8a2d12b22884342812f227611944fc8a230d6a14a41ef8788a06340c424b519da27240943468b630d0a46748cfc6f31c35467650e919b87362d928ccc4790a9545ae76a9139144a1d7c76a902522d5465e8129187a30a2d828b7ced50ebe40945b0913923091d7e76a913906661d7c5a4513982de060c1d791388ebf3b541998a1b204a2d043af86f322db0e545a9475f8ebe4652812c17506de060a76ad0251daa0ccc8b68a1b06660ce48b68b49022e0c6c5a589910ebe45ba8b6d1871daa0ccc8a881170636465c8b6869b0636450c1c68b62a32f28948c88a2ca32b1a3470d50259daa45441999025145a44fe5b1838d16a1409689f86f30672152c76a9187022e0ccc18d84790a921354794913b2049433e1ef90cea04b46542928685093617043f486b513f240944cb85b5133d46565a4899b16f22e4c88d8920a31f14943428fc19f82126a8c1c0db08de034276ac339227e45440b781931fda04ec09480412306461c08b83330636463476a8ac923222b0276ac3330672454489f918702de064c7f6813b025201048c19171047a463c8c6809d0d1a045c18d8145075e3b528c9cb9123231a6c8a14ed5a3222d045a486851daa0d3475751918d36450c5ad838b15f146365b1918d16a1463e1d69172a31b0e2c580518b847a05128c4cf5f0e3d461e1998b4f22a22d8489f8339022e0c6c4d08b95230a04bc26e8fed098245cc1d781510a921cc489b8b9ca30b0e345155183859a0dcc387c2850e1e0a3289fd151066644fc8a351818b961204207513f8666454489f918116c544fe08b8333063644fc8c1831b022e44fc34b9143071e2d228c1c31b022e1a5c8a1915116b546065a8917f871e2eb28bec685172145ee1c7839b143905160a2917d22f63a141348d0aa2fb092412f825d1a2145ee12882531a4105160a28e3b19e6095c7124145828a33c41318e2a828b09341258cf8821b04340a2506d801641b28bcc04122ef164c7b55175a2ea0e741c98a30a2eb281c1ca8b04a2e705bc0c25171801a0074094516f8a4240928b6cb49144a45ae1c68b5aa2cf13848b35169a0221aca867c067219d459e26d84e913a530a62d185a109a5275e4eb84e318514596231842ea2c70ae432051618a4243528afc12f02a145760888128a2b71a5c8a151598e6a3ec28abc7bf0a75455635891539f6a14ea8a8c36f229f05d40c2514d89d21eac39886b3096a0542364c3590d920d528a5c00d048145260968a36a28f2d845a7838f175545161d78548a287136c342852521a945060979028a27f2e6426d86850a4a435489ec69b16a544ee23b854aa273152426081908ebf2d3c3428b508eab1d543af510f99a231d40758d52820311d40804faf82ea443a1e9c3d3024e3eba89bc7bb1e2d44d634286b0a267003404a5131857218443214f878bc63e1a897c39d157941161969044a25b0f1428f512b883e1f2a7f8cff122533ed478b512787be02fc2205125817a2af2891c7c30e5203ca890c3df0182110288fc5210a75447630f8446a237019c2da90a8a2333fa437251178bda02b412051158d2e1ac2889c065065a3c3a3c2c7af0f0a0f22888c00d0fa9443e3628358a2130194884832d0fe244367d281548da31ae434b86d10d5a18bc36e510b9e2e1eec3d586b1096a41aa884c32d0b6e1ad2284c0bf0a1210fa883c0bf031944160dc800b03a51d263b88748a2070fa42695017a02e1ab2286c6bd0a1943ee3d5878d0f161acc1ff812b063643ea3c4c7890fe1436e86d818c9e3f161478f91018ac21a2a87fc423086543f6339868aa1f7018c0b350f98272059a87bc3e3088d43d603d90f3826e058a878c08d02c143be23d8430a1db146c21850eb883e048c7f184310c020f6a849d093093543a67f1841f21cf0f6c2c68430a1cb016c0eb50e38d5637aa793c4671e4d3ff603485bb1ff9438604581608fc304d43f089f71f8d437e176867aa12f1e343d59096a1bb13440b350db896610f2099c1370265))) (q (ReplayFast.packedGroup 6 0x10f423d80bf11c11a0609887bb0aa60e3425f83970dce1b14578410188ce0402200c397160501fe33f818b06b2020c004833906660c6c4c891a3080201fc5a2440186b2020c19c83331322062c8d1867f09c210043dd853d0a462d42200c339066626441ac808309c2002418d87310802055408b806300ce245c16c810509c2113423d90811699106e1ac80830cfe1384004833906660c6c20d868113221b345a286d188b616d417587bb0f563d0c8a68f73078e045c83746cd8666062c19c86811322468c1ac80830cfe002418d807f89da21bc43884e11f5a045c20087310f7601fc22682ea8d03106c1d78359010619fc004831b0d020e3436645538f561cc42a946cd8d361a1c341914f16ad1a763418b808d0f138422d8f9f200d1a0e2768fe51f5a19f408b84cc8d030ce41cb898088370d64041867f06720ccc20d8b4d0de22d4c1ce8aee8837106c4cf86f10736269220dc13109c20c6c3408ba50a4614f43dd8731071a100420d8b5e8d030c6c378868107362eb2340c13109c2148c29e87bb0e620e341cd840108362d9233fc333023b04745a746698a4614ea03fc3d309da0f3c7d6909b0242009c03f83e5081918a6226846108ba115c5d18b7f171618362e584ed0ff917ce0d381a506aa21ca2e2c73d0f2e1cec29680bf07be1e2c280843c880313a40a84359801213ac19c83330636152437986f508020d645d385c5073628a21acc31b06660ce400484eb0a921bcc37a840106b22eac4d284eb0be63fdc49545f389d2446c25bc78f17050d6618d83330672002427585490de61bd420083590b8a12dc57f45c589d645148b9435980123d5c18d833909d6152437986f506661004232835888db13a488d43599eae1134236878f06b1154e27485531e3111b634e90090fce1e4c402846d171a183c1ef90b088df141c21d446da17a0e6457b43598d3a13ac5c0899716ee04bc274860f217a0d64405867d0e6211b2200c991169e2d445a68b530d2e10042e28b46880313a42758f57089a11bc2358917168a019c2da90090e1a1fbc08b8f3f094a0f1c20045c58d2e42f440587ab0f1e40245a24553a13a0542266c69b228112de1cb8399145d12262c5868a8107020c57d446da0ae054221bc2f30cf219dc373441d8d16164425243598d720c0e35890110db902262768fac81070ccc5a5838b16ba0e645d086c5072e289c0bc85350106248c19c899d173a13a4445888900120c0c8d38f1d0992064c1d786f10982133c09f8fe706b20d6c7e58b9b014e18a488d8027088602245bd408386662d2c445888901060e5c1f08a268837045c81243ed87da1ea2041c08305b20ce44ce833316962e7420d8397144d106e07e80b9020a1a6c274831b019e2e1c226847b08ea2e6c5bd86130b6a0f7c220916b0f291066093818887c3469c1f04415887a1e5c25b43e1a0ce0f768d38195032604fc20a430387320e2c5d091a516b904660b98171010601dc01340098ebe00241998b4b0232289c1cb8afa82331d7c0048ed522522e745c8833316962e7c29286851e321fa47e187d3204a0d845ae804d8d7a1b52004c009009a2eac19991a1169d01361998009169e3b5402683af023104761cb8afe82331f4c8cb404d801201344938333169e3b548488a2b071a2d841b79180821311d408241018c3e107c33484470b8a17242669118809b14cc004804d08c2117422b8ba316fe44ac5c5404d80120ccc5a78ed5009a2bfc1cb810114560eb43e9410185723762026d12900122e541998b4f025e0c6c19c80dd0a423c3c7a68063111a223c5d182db0b96013430d8aff072e28ac7f6900d23620f447f4404d974611cc334402d88da187c3344009805a0c6c894800906662d44097869b112222542438c5309c6149c0ec91af1e2e41ac34086870f6e1eec03187930f521eac398804d209e401c0a885b11702046c084892900da046416c87130aa60f8420e860d08aa10fc05c8100821300b46298ed5020e28b43e983af06e62b4416083ad1bb1041e1998b5101770e5c580402d80121484629912909c60ccc18d8685235e3c5c2e1910b0f6e1ee43dd83c700c61ce43c988051f861eac7b986b10da21ad45a284b116a616bc20791b1089a3fb450d8475122e1f942318b46801344a42718b970a4614f48948333169204bc34d8b97110a220462984e30a4e3b5418d81d90f6e1eec3de87630f561cc43ef90071e32413c5bc867f0d0616c40aa8151005a02ec20b85010f520f740268009170a0f843848463088e1c4c3d6860b00da17cc57c846122c50026026802d025e2214440841908361eb438580090e9a042c18187b1071640945ad40bba252138c6298881110a2e5c1998b490d3604bc3db87b906361eec3d590071e3219fc341904f0b621cc476a815502a200b440287930a4618b429381d92372154c3d787ad0e261cac24487a9009a1c240368437217a11545cc85330176042435e8b5b023a041c1b78faf0c520bd2084cfc322fe1b5a05dc6cd0c5e1e1c21f810901761c1a244c02d091204728dcced5172e3f0c29186bb0be61b5c1b08188a2ff0d843c3816b0305314e89484e3066645fc5a491b90f761eac629904ea3732e5c29191292273138c29e4c53a2fe2e4c16d8b970a4644a41998b49025e138c18d8c5316f214f489c87bb17321cc4378815500c6) (q (ReplayFast.packedGroup 6 0x166c0e24d0d814e3c82255c53f05d613ec255843c99f7135c88f4cf580a2034a653c5a91ef506ae01981aa993f13cc2a4429185223a2c1508ed085230a4414b8eaa993b00bc784444980be016c2244c678bc609dc7cb4c658bba16a43248fea98a700cc7844b878ee21c6a5bbc4f31fed1876279816487cf18741f38446968f107c233860107aa10b226fc4df089e14ea087c10f014a009a575c4df0cd12b8626f82ea952f04940c04a819a4238ec1368ec0918338446ea86371c150c0e34b8302912b049425248918fbe1ef2442c2df077122061f585cc90e32a742da8a968b9317240f981e703fe32722e4c5c903f2078465347fd8ffa21c476145c98b92327a438ce4304d234a23fec7fd1cae097c69e47fd84ba098c68147e78fce394469b825f1d7d1f9e3f38d2304ba33f23f3c26904c638f23f2ca7f15c22a0457547d78076026239dc73b1c6a346c1348ea08e771cec12b82511a051cee39d8e568f5f1ebc72782531a691ebe12b825119f51eb674c8d1304d238b2395c7ad0e56344412a8cf88e57096c39547ad9a72394c1298e9c8f2f1e5c12b82691c611e5e68b825119fd1e1e46985b511811d8e00c801b201d1d7e5a78a910b6e2d3239ec32309f11cee69e82531d411cb666d825119ad1cae1368e2a8e1700241a0470980fe0d02383c2b115e114e61c685388d3b390c68182671cc51a061a68dc68cd708c46e34629a2a61aca306c5e9047d17260f68e1c89f313842db90530a79133610a81b487f70fec2668eb304923912266c24f04aa38da1fdce8f1d02098471343ed8b1e3c321acc35919ea092468e435984a6093471b410d9a1a3a0412f8e26819b163c0db408f8b524392041c4eb0a9101fe0668339011e01fc37884cd134901fe19c80cd133e01fc19c80cd12b20ccc4c889a10d360d64041800906360fec4d1408f80fe0ce4066895909f226941ac80831346148c4d0833313221a6c270882d1056002418d83fb133e0b6c1f685c9011e14ec3db87bb0f261eac358867d0c1a1634086460d8cca19ac305861f1332260423d847311c244844cb43fb8a4613841fd87bb0f561ac4804867d1fca265a27cc339019a13361998991073226021fdcf2d0a750fb61f683ef8dd21bac3518fe887db185c30d900f1fd21b9a086cfed09823f6a066c3590106138c03f800906660c6c06683c1021a21bc50d84cd122e183417587bb0e623c5409583ec821b03341e383c106b2020c271807f00120ccc18d810d145620fc1f788f505b213e43dd87ab0f1a413c1e78a2113f211ec06481051446018c1ef844f07f514e61c58a0489f301fc1e08359010600241e784f90a4628b227cca21107e14ec29c844d089e28a40648a22821b04bc00480cd07820d6404184e30636043444684cd124e18a417587bb0e620fb61f68150899b05bc7fd83e087db045c848410d8012105409783590106138c18d85530f7614f4848811702a20fb4291869c819b0d64041807f00120ccc18d80cd021a0fbe51586811435043600483590106033418d83ef021a10562608f1487df00241ac8083019a138c199831b0c1a0bac3dd87311e2a13040958fdd0949043609784e3094a3f6c08b867d02a2133439886291ea9033603f835901060024199831b07de3f6c33e80cd122e249c47a869b02de06141b0836f1252105448c40cd80120fbc7ed84a5024e0d64041807f06720ccc16c80cd025613e48b9810d00ee016407e46cd8aba1a1e2b7868a8a4f156c2b6868a89f319f408b831b06c20dbc27c86870a4e1a6c438886f07c11a1e447888d07c1149e271831b0d621fc43df8fa502a6018c082844d0a76148c8c640cd80120fbc7ed867d00fe0d640418333063603341b0836f1e2a13e65168a1d145604c420ac6bd0fad0336199800900fe1b3409782d907de3f6c33e84a5024e045c1ac808309c60c6c20a869b1e321fc43df8fa502a6018c78a8841107e3ffc066810914411056447888d145627dc7ff43ef80fe13041f78f1514550fbe199807f09821b341f78f1511e90fbe34d812f001213b426083590106138c03f852706360b643438f15108220fc38384191ffe061403b8175143a03343dd87ab071e3c648278a2f0cfa27e425486f1022e0fba066c52701fa041405c80cd089a288c29d83df09f213ec20a47078d36138c293831b06c20ebc1b78a2d143a148c35e87d70cfa12a408b83ef0f761ffc29d86d7089a17c421a43ef8d3604bc3d58731209e054c1fa83ef18ca1e2a366cf1514351a1e27684c11e2a28821f6c69b025e138c293872d0e621c443dd87f30a7a0bac82784f907d91836226846108ba115c5a68b450c1a2d1a340c67f0d06288233fc4e308ba019c1758ff52131100602084a8826328ac34d8a1a820f155c312410183ae1a8c2d486ec80ff01fc080839b0801040608083390262267c1ac8083020e148c33f807f0d361384004831b0a7a1a1c3dd89970f561ac420dc67d1fc904c620d800906b2020c33f84e100fe1a6c098831b020e148c29e87bb02020e342a984bf09da1b9c3628b5f0d0e2d5a080c3590106041c291867f00fe106c004833906360b6c27086cd011e1a0429e408f905620b40808999089e115c4cb88e1079e023a366c1310d361384293853b0f6e1eec3c987ab0d6219f47f28681105620b44cb810113320f7c3c5850118ce) (ReplayFast.packedGroup 6 0x193c91ec6a51fcd1e8e27287a2a4772e443428b9ea4731a6c8d4523786e2062291ac175152d3e6605e80bf13151e8e24b87a30b823cfc3f48f98a46716dc256523185920eaa917c6c70a3d48b639a84fca4570adc48745918b6a1642914c9290d0a2482183c30709a5489e58092258d0a2be2911c68d1bd9488627584a6a2a7454c5d24f8f87863e3a90fc36915a548761c28b02a4370c945a152198e4a03ca90bc0631f7548561ce8af2a1af0b041738dd28d6b1bbc7d543f98f561e3435a90d707f1422e08b908a96430e445904fa789d2019c2da81551f4e12b2909c61315e548460418f5709061be2907cb5507222bca52cca5902d148362c185cc8b5b066c02585aca4171a1436a52098d461bb2903cf21015a05cc28f46038aae180c1228286a20315548805205827a0f9278cc56d0ad20f1478c52038aba15942e652018ab6158c2e64c29985217328ffc2251f1208ba858c68517311fd60b9851702720c5485887f51f8d112e2b183c30ad20f1422551fd8aba15940d181a10b9a089a8fdc3231695435626d90d492e70c5c18786a105ed1206046848091d325cc03488e8a3f3002416683bca3ef035c6a951f580d233328f9c067193547c604d8c9aa3df0c945a845cf8aae157c2e751ed80823e02204c4090ba91b2e2ab85590d9547ae08882f6a04f13a481391e989d204b40a940ad815a09121f2c3e51f19479e7ae851ea3cb178c12151e38342069414240978de6025c2a451e18b6e2aca7d8cfb11001471e31691c6a3bf3c9428f51dd89d204b488451db89b6407a8ecc6bd0db1475e0ba91d58d8a0d6a8e9c9a5064a2d4a8e8c32d12ed473e2f18244a39b1bd416a83bca39712fc2608312a393155c2b3868a8ce719cc365855721f9471e2db8870a1071bcc84151c3a38637aa5e0c69b178147161968deea38736440a58c94a38304b488351bf8d7a1ae45f751bd8976147a8ddc58b0b1a12a28dcc5b522511436296850ca363136c2728c10805b1bc40164f6b8b1e3daa442c36f0de222128d7c2df0de20eea8d1c39d15e1164e2c98f80a343171c5ae4a138716284a8cec58b0d1100b630f802ca32f1cc482250a185be0ed220ec41d094d171e1c88afa884b1fcc35841ada04a2d5a016c1ad005a146421285c72141463e1cb838d1309436686c822ea31b0dcc0c4518186e60ed27f4c3731fd145fe3428b5aa2eb1a145a450d9a1b202525e0c697178145ae8018b4c812f12fc85d405580aa025a8b1cfbd184d455e29986c514b20d6a8a9c685172545160969044a13313bc84c5141933e0c945a65047a08e3fd489c512b82ea0dc40c25129862212b2890c32b132d446e0908127004d44661b2836315a11ace274832b0d65442e6f283491b7144160d29018a1cb2dcc3428b6aa1a705cc0c250b187861234269501389b6404a099c4c1026542a62ab855f0ba5427628e8180862b069c0d18314898b131424782f706293d6e1c486af86fa2872039c6971eb501c6038800100e512b635784ad0d69404e80986b48a1b05b428646d989b61b6284cc125094d4216352869f05e911ae278846b0a8d41be26085468e6b1cd424b5067897a151a39ec69b0e7941162749044a0af13a485449d7a2ce275a827d17b22e9170e26b85c28b2313a482744a18b221282266c03d09994046274919c8f97029c11e41ad8a661f2a0ccc1990359403633b85670ac2189433c86ec8f3f14ac3cf44a589d6129230ec335027218727d8c7df0c893e362458f8c8ff7113c1ef843a88071a5c3fd8fb087d3015c20183e8a00f05e40c74ffb878215b42ad8f4290bb0de41bb885c9fd70e8c1d28dca9fd30b4c1464ebf86e63afa429cf1b06e606248a788529fbb036c0814897910e1a1444b4fc18116174278dc5690ab63b5430483c1078a11ec217485390a6045c1e088950ad215b42b1855b10ea221c44b83670d7a149478d868509b63f027e5d15710053c3e26b918e90a7214c169837307823f8c8b98f0e9f5b0dbc7d74f9f89d63f6a7b9c3c10ada156c2778f438d163f6a796c479085d3c66365851e8db31a1436c4f0f802615a4010855b0036091406d828501fa022c7c04ed587820f142194ed18ab615b42b485631e35188e23a842e8897188c2254ec3842a06e2631c7b311b6185443347b38c26183c43647878f0e23422e4c5c918c61ecc71081f119551ebe8d88f348f5b1ebc3d64ebf85a60ef2759c1a90e5609ac3cb4eab9d423a4c1308e829d43092412a8eb898bb14cc24683c30d4a317244ac4ef112934b668f8d2d049e343a747c3c507864472631c5c9196a38f40ef8e6e98bb04e42694c599ed60b347c046d98a4a434c24d44a189420f6a369c2c1189113f636984fd0db131262fb864090d71384842486990d221ac2b84c438b4a080c2c49104988308f411f800d18b130fe0608a628f6331246208c3f04d6310a0cdc19b0f6131662ab81b8988f31741298c4698af00541204c49989209b41348c629893315c1378c588cdf02fc624419f8cde042c0cf4e818b520742722c05b039d38ee58d80bf122138de02a81ce93e327c44fe8397154d27c61ce839913e11d1e3a38721016134760258d1c9c5b155c1224e27841a0154708c5a903a5071e02581c69c17037406b46278a6214cc31342a98bb608da027c04f0552347269ac2d50ded34762ce81c49a27)))) (q (q (ReplayFast.packedGroup 6 0x1a14270844d0946045c5558b57089e116c5ac90eb16bd2aae893879d090e148c35e850d082e2aaa251c44d10a6148c2518fd108b621ea5a4c6850a46138418d833506722d24226847b0a7627343dd869b0f561d7c2564b4986720cd418d86850a46138480991c70946045c0ae9161020a1a6c16f875e894706040c487350a360d8435e84a316bd221e08c85130d0e148c2708b491106221c5bc8b5b0d7a3f5429d87b90f761ef47e1878d0fbe3f4480a8b930b6a41041da82ad05a640c4322504186c20dcc36b90318bee2b2280acb7905be11ec8758105170a018c045904b0b762a627e8cfd103013f565bc88871106113422d844f17262e1416f90eb020a060403a8f9a96930cd43438b5b071a2d227b9d0810fe13c3e27a852309c2450c81889cd022e0f1c22690408d0f225484c8f7320ce0f543434513823208447ea8175246a21dc43c8185030243945b58361022e047c43591271e1e11343d086b90ffe2dd427e85330be210d421885130842108c20f8fc7202a2da409b80ff089e01745b384f507a2403c2694fd58a460464108887710f22d5483386bd21ca2dac24391b9022e449c5558fd50f3946e629184e103121cd41b0847515d62d9a8d0c5e306a1128e23d90ef085e17c41e3922c823304640ba907504222db408c9151094642861088994a117200c840c7bf2485128e08c8175094641d61b781848947138408c821109461bfc83a8117179a486c7d5921516e941d60ba81808947148c89c87bb0e6204b427081750422060423d8117179a053c1968063152a0b7408241198232128a7cdc51b20ea3cda251c4a313252a2e28d818489470e444c043578be234b412d82671d05046608c91a0835b14940c4873506c211ec23a86d5173646e45bd416b825a0d5c0c641199f360464346852322721ee47e1816b065a2a2c1b08373035a1af47dc8391244906b65ad8a9315861a1416c84fd1bae099c676416b8a4644e43dd87310f6e1ce4274812d179a055408b806302d5046629191390f761cc43dc8fc30f6e1ce4274812d1f3606b4196811902da1af40c683910172128c8408117029e018c07e82d915054206291918d03120d8436b85f71579128e29184e92142018c0a781170302062428d83610dae17c48778afc823306b4192832d0636148c89c87bd0fbe1eec39887b91f8613a4096887310ea2a4c5a082d902322d7c1da836106e62b0c2fb84fd0dae19f435586b70d723f945b28b570d4a1bb422d84a2823311ec08c908b020905ae0c0818902d6063405c80fd075a0ec46f741ad89d22f3408b812d0a4644e43dd873102aa018c3db8739035a05b40c6839101724284840808915e948461b386d6a14303fc23d8afc835b13a4096873102aa018c0c0808902d606b40c6908101722d7c23d80fe9f3708449074ae380ba3e6a555c86b0db211345714a8b865a0c6c29191390f7217040c48117224e0ed416c8aab07222a2a575c6850a46138478786d5022e200c39a87bf089a2baa823d0a10dee0eda39ac18903020d8439a4bcd8a46411a39ac51b085e1b541e38734914f229c4548aa902322f3289ac4db226900fe23f921108f246640c086f90a3643bc21786010cb60f6c01f81049f633ec427e526388f60412873d0e7085d498623c8f569faf14943428fd6a4bf11ec21a525d8d0a37b208cc47b0231496e23d8102a4b3107c2348430a103116c840525788ee151a08cc2dd030204640825039a0720eaa92ac117228549461c48baca487138481a4211871208428edc117224f14948ed421184224872879c3cf1129437e83690a6a0e3151c23b86f8a0271a1429284ad20261fa41e385c1085e476c28d9070a0cf2a5c2778125112a05cc0b883d7004e40548794fd5882e14327c7c3cf09da3e3c03c840c8f1313942da83df090e1e227bac5251fad084610892488d6b11948338690842308441bd9250894f0adc15a8924887711942a343a589e6151a108c3a1070a0e0410883a515de19f436286a51f56270c7f390df0dfe2bec42c885b244a182c30f86471faa138481a8fe515ee0f543db8af5085a0f7c3c9844f082e10ea1d2c381070a2bbc108838507421a947d589c31fce1bfc57d860b0c3e1944270903515ee1edc3c983a5094e2bd21d2c44f0ff6373c28383a51f71129e7d586a51fce191c1c284a715f2170c1e38434894f0f3c21a421187020e1457782110cfa0e1436285330d4a1ad418d832910b2216c9128a8309163d5c2758f9f094e3dd4021842702f6147a35ac6a51fce182c35a82110cfa0e1457e92251eae13ac7f2844d08f2119457a83f9121e2bdc3ca9126a0e70f547cf421187020e145779255070a1a9435a907306360ca41958afd150626042da84f316ee04e40b3890f062e08341089242a0e70e1492a86b502ea2bf42da84ad0fd23f0c83984fd0bee44ac55e5255870a1e3c57a520587a6481488d523f86ea45563028430a06b148c29e49cd89c245524e1cfab247e1bfa3ccc6430f3211023f9d0350fe5239e377913a91cb239422c845f13852396472845111cd23ae4e389cd08a623aa929c6251fcd42de25790b6a4a30e14578524f8fbe20021fcc5b509ca1eac1fc84b1201149361c4921ca4970c7c1958990a4930e1458052478c3e48f2922c37b07022d02921c2c91ba147862da91e0a48316d43d1523f8df6) (q (ReplayFast.packedGroup 6 0x426c0908f8f223547c606e806723e149ae1b99172910f11e444381850312146c021842e910f49844435269824a4092340c6811bc5499e5508a9f153a2a8c3cf8a98a38f183c21f462989c218a2038c57707ea01c45c3cb87079108ce1198f71038545f6010801f002a45f289ecf83051206d2814c6972279376e6dc834d1bb521c68e388710b762df2799c80d088133e620f846722a91e068a8848b0a6a05bc4fb91730302446c1b980c708463ccc2f5851e8093012401580df00d91d362bb819b07921e043a64c598e1e01047c18f810512155c540c0a7048912ce5408cf8895f12bc25983fe8293139c259814907fd132e0b081670246131c265813720512ace0d08ab318b149960918188a4971384175443f8f26201421f52418de6020a91ac335204148be71c8e4903ce387a729c16f03252a067298a8104ba097c69c4a819ca634941348a809ca709ac13682611a4133e67298cf919e609bc5404cf984ca33e2729ce3f19fe098c72951038b56440a916c3a124963c4a2f5c5eb047d2dee3c9873916f5186622e8618a4370e8401f47098e120cfa83ac16f20e910fe220843f096242ba27fc3351011109622b853f0f6e13fc2124575805615d490bc3f5079148466f78dcb076237928dcc5e31f2d3eee37983b68287050c189453f8f261ce47dd44258a7e0bac27d842497fb02fc39c87930dd6182c5fe51b18a46404a385c70b067d17b627091b0815b17b405650fb89ca43ea2a9c3250aa5442627491089ffb13947fe509789b2425a341c3250d05171622985c4a2fb10647ff40c9819210ba2f7c4210bdd45d606b8d88a2c302fc5c7512d817e02f45964425895e109227fc4ff0a7d109605f8425087d242615b82bf1211142605f84570a7e1edc37687390f26182c284511d8c0a10ca570c45d15c143de8068f0aa1e30a247c1828499f3099c67c50eb804a004c0944ab3802615c2483c90700ce2aca874c5891e191b5e35c86d6a1bb124424782f4a06711d481950db8f7e40d25e6c4e3179942862719034a13f486c4ca50898656269276dcedb07ea3b7a840c39517592ebe1c88baea0f319f484c90e4a0bb108c0575051891a44b2825c329246541065c680bf01862452818c46105d540ae08b9236a0533cdc28f501f9c6a398c12d8d028d1f156c2b6868ea037187c37f50178d7a148c81a8f319e621b5a80ad17516a1404e35e85f724213f5615e836907550f8e23383e307861a42205c5cb08152a367ea8a8c87cf0484093813d12e50f8e2458531083e119c1f383e2a00314c48154ff388ae02fc3c987390a16141c86d4fd5a32e1eea7e8c391071a2bba7d0c45d00ce3e825e5c0891fca045c81446d189c21b42284cbcb0a111f463c087d08a13115c2844fbb817e2ff2787c0672111302620f84630d8e10c4305909e97fb14245e5c4b308812f262fb82c10c892f1e303828d0b2a10ca5a3d01b0d591b1e20f846321ed186603380f287c72d1c91743d188ce107c1f3853107c61864363860107a23c9a363c5710d8e40025c8c6a50dd52dee05f90da9693107c233911c95d721dc43c8f36899f11442674ab1a02e126a555c12502c12aa625f90dc899f0acc267422ba40608aa454c995065a2a52443c47f110d229e6d281db1b6522263ce8dee910f11e40c2851b21cd128602184a090f709b46e9479d9bb20ea46fc479b8b2a0f6a3ccc74f05191d7e02081b48e7f11a4874473586520cac4b846d9993636940ef8db28d0f224432143a787460e9c6e64593834e06941aa41198082164a01fc21116e6046401f90a082332ddc08c46678d4a3f9c18c907906bd14b602d81d48a2716342c58fda8a1b1bec6f744cf87be030c20b40dba0da036a20bc6130f3100fe01f8416884b1e6c39f818c862b48342c184a281931634304403f823208440648685007e04648cc86f91fee13ac25c84790f1e14bc108831516aa1b140ba851f0d1a107c7028b6f16ce11445b443158d0a1494274812d02da1af439a81171f76407c031879d1fe603fa064cff709d62daa01fc03f0422486c18a403f825a084408c80c9062a0cb434386b911ce120c7ab912b007e1a348728b6b152a2b1408b8ced05ba1b641338dd6862b0464473913b09063d5c09682110a261a5c27484cf0e22439421240c982323fdc26084bf11ce1e3c2418f570c5a13a409682110a5a143418d832d062a1a1c1ca88a917962f1c55484870a4a1a1416e80c90cce0f7c5e4468791ce120c7ab84e918122ac401f85250d0a0b7408b92170209143608c878f025a084428983950d2e2f2c5e3905d0a1a229a289cc09007e143608b8fbc899f11ec0a88155022e018c0c081050a36196c218441784222dca209cf97020506b65fe839d1631046608c8413099e1a1c8a881ad10a645f44448b5d17223f4435e84870a4a045c36c91270be21e742868417086243bc219844d08ea2e6c1e3924116f506b68be915106360cd45c884db16ba2d2c35e869b24aa06b2267c21108262db2251c55f0c11104e289915102321a1c27084a309ea023423a810905b221ec3af90f11012045c2678139224e2aac20985c115262d042d787e920a11d7e342808d02120b6416f847506360cd478790130d361d7a43dcb5b07222be2251c1190a261a1c4438b4910a6128c435811703123f441b0887b10e61af457544a39692) (ReplayFast.packedGroup 6 0x96c7048dfd1cbe36c42cd91b50b7d39b66e18dc11b7a369c2ba83f50b3649ca72fce0907ea37f2720c2471c82010478685890b1e06d41098e129c830104123825b1b8a3c342c481b51b82084c3558db89c27384c8718e089b9337246e182571bed3726137825b1b75363e70d8d459c1e1aac6f747d18fa2336c1248cd68fa3097c1268d948a9f1f442a74d2787d6025265cccb904ce096c6da4cb99b8609346e94c5d99ba33a41278cda895f12bc0424553825e154a3a4c74903312fde8538180880301142004bb79fa614748604bb5a11e134a356c3350d592e5e16c808b01f92c561ef845308812c1e9138afe95d714842918b96948f065400d802101a928c67e48b4e89bf137c30a87b70f26201485787fa93fb1a14849414f88ca10ba0a4d0a3022e05340a786ab029127ce01e8160925b1eac89a47e1993e017c37c416382c642623e2c13302cd1c560b787e1030115f654584328a4f149c1c8839313f9149e4f9839d155d13160d381a3061d123e2bb921687af05e48ea43018b3a176c14e900a85d31f343a98f530aa21f12106c1d11d024822039cf5d0bc602ac121407188b201ca02fcb7700be08340388c9f0de61bbc83d8a2b091e02d61bd8b6080bf0f5c02f816f02c6426451f80b482c713cc3468527024a058c2b7841c816b13cc10683d7193e0e9437786f300e22ddc238848f00be05bc0ac851d016a05fc18089f91c1902d60c48123016a175490084c482b328b41b28a1c816b27e4777405f89e6327c1d286ef0de601c41068b7708e211942478181023e02d428a85190dbe3c9483d8181024a048c93c82e901ae06143e082751daa10cc05783db02b215747978fc700be0c6450340b589e6327c1d286ef0de601c45bb8181024a1a341eb8471091e02d483d8a3e816b0604091853320a20ba42629279030a09d43e0827d03b2091c2be80b48d5b1a9418b457da0f627e2262d2030442088c0b384cb084604ca05acea51a8a397c77f80a10afa00cc78491890169123e89582e682b7069c0d2835e82b3048c0ad8159045604ca20bc69b24a90f5e108820c866f123c17b420d80e20e9464f86f3041a03e419b813503290cde19e8b70841b1e3c10643018baa08841118160841b327c379820d16e1058e2798162841b13cc64f86ef0de60e94232887700e20c045b78877089a14cc1eb81390d4a317493c82e922560cdc0b3816500f6083408f87f51f8e13142118cb887af41e415683d7125a2ed45db85b507be2c1c1f4c0c1082d0f5e156869b16ce2da42da86ad0fde1f7c9098642860313cc26d84e5116a2fdc0b1c895024a0fa41eb8b1502c501c65bb830100e2327c37986ef16de246c15c8af2867b00fc50f430180e22ddc18082c924550c060388c9f0dde129c57e408790820844575407180e20fa43468a3100e20fa43468dd7193e1bbc1808071067a1c5408f809102ba47f4043807b1e6e056427983e9148e313c65cc5330a3e3cbc792902c948f14cc52390dd23bd291e6e58dc905f640545a7430189e6327c377833d00e20fa43468091010e01ec379818102e605d452390191e9644142ae81a323fa0f6c19b8e6d06023ac424a888286033ad474583011ce1291e0ba816f010e01ec62e8aeb248a210251fcb11145928c66eb8703912e223a038d07b074a11c464f86ef00e21c0c78f90988e071c0c3468dd68e070e942328b770e062f3a038c33d074a11c42328b7703b2051c5188123024a01c4381ca0923ed01c63468bcf1a4e3b2465c802b00e23b1421583db1d9a1654720826d0e0642f2518cc9f067a0e942328b770de613cc87a81811d0e354c504891b147e23d2504ccdd01be321a503d2450f0628c41bc8a068f070ddc1bf8a088ce31e0c05a433d993e1bbc3c785d509e619c4379833d024a1a346eb8b051ba217544388a9f16fe16e46e84a3f8422249a338cc9f0de619c408b818102ea05bc1f4868d1bae2c5c51f8a468ce3363c1f4c3a509e6049484c841d220219c423283e89b1f363c64f868d1bae1bbc582878f074a10240ae8dd11b961aac54f91538b722dfa758cb171b1e05740bf83a69d0f02940b780d29cdb3a1c75883011cd943968728d969c4b096c71244a38aaa128a872cdb504a633725e7d229124d2c5e8728b7087d313cc44a8ffb083a1fdc1f4856f1e8a2c5609b901896231a145124b05a2a62e8a523ca47244a2c541bd8a14948f2c5c1bd8a16947f2c141c28379148e29143428a3e960b43945268391179d0d365888a0b071a2c1a180c34d05320c045824715823e048c0ae809100f647f438a52798cc60b9a77ac12503113bc677a86ab1de149de10b8f66a4eb1a947d98f250dcd49ce3e885be9f2700bc0e38f931e1149c613e84cca17b15f41368c529e67183c79990bca1b70cd48024feba1b6200a2a2c6f50a89379637a913a938b017c0e9407d826e01f479a4945825e0c940a84907a2e241b406a46018c0215c23c2c3bf0f090e9e7f583a71bc923a6474890700d601944a248e991d22712937c58324db091c304515f868e0d346dd509b96ca3d6c5aa4fa38c0a10d23cbc3af1bb11cae32b8fa28e47038c66e40c58e561e5c137825919e1028e0518f9d018a1c8c3ad41af8af206ba805c1c5000a08da087c31d22bd0216273900a80f3041408181850312021403c810e9f1f11d41e98089079e))) (q (q (ReplayFast.packedGroup 6 0x441c5bd86a51ab204ac25a84fb107212147c68b470d0a20ca417c45524961edc39c8cdb148d206e1c6882f19b6206a414d24b0f7a1f7c3118ed50be220a432282ad0c4648041a2856d004a21241d78df505ee0d1c6ef4849a3023c6a414c5b510f91b5601b888a88fb1b5440c848d031621fc01085630ab6006c42480d31ac6383c05f85cd072a0e34414847d1035212631192011c1d1b5601b8819091a062c41e887f0ad200842ad801b1096213c2db86d5109a36bc31180bf01a63b5430482cd1aee0ae443246d590fe20f42468819006e212c42784550b6e492c3db87b90e723f0c1c686d5109220bc4518cdb2362206c03f8ebf10a91b5643f848d103200dc425884f0ad2158c23e86210da911f61e0856d0ab61a94373851d03021a2c23e90ea909f234446c88350a460e541c6913911b62d343db86230d4a36545fe8822909720f442585af0ada156c3458d8e909701fc3d9c7b30b6a16ec42747b3918616dc4254037907a123467b88190ada156c34487b3006e1bcc1ca88cf0d0a2372474c8cb0d0a236201bccf70ada156c34483c10026006c6ff8f292402363c70780370132326c8cc88e907ea36e634288c48f6720f4246887f0ad2158c70d86f30c42385c1ca87b311b5206641e8853091a062c43f80210036034c1e088950d1e1c0c40c80bf1ac1217619a9274891b21046dc883d0042006c6d3848d05be2172246c16f0a6a0d142468f1920063fb437884c107763fec3854db9908220f476a85690ab649ac3044daf8c4620826d3d07b1081365622b845510451b563d98e18881711fc205447d89da3f6a206c6850da9102e1e080130786006c278840b08fa10326c9c3c1078a3cb243cce631a92094c754485d81aa394a41ec87906f20df4436837b10ba20f26c8c24d19dd363623d8fa2881b024c206416b89d20cb40b54d1f89da3fea252c4a522f23e7a67bc4eb1ff51b5636a8fc320b1338e1e083c52239102e1e083c309e211f42054cdb82da4702523c3911029188e1e083c50c450d2e6fc8dc70696378a09ac135148d33661e083c5085921767ef885c99ab14bc665c17520a132e689a86850fd23f0c7ba4ca78a6a05e482849fd89c227f262ec06b19951d6605e8c74818b3acc062453f825a14fa11cc39f0eb208e25c3cf771fc12b1e79a84f520c52a262ee86090aaa16347f1862492fb0384635496f9a3e33dc1248d0e920f241c0c047f186e647323cdc79b12de019c544479b80ca01a44c446038f36180c1ed46c98d9209042b382f48fdf075c7a447cf863a0c7c4be446f87be1144307846f21551ebe03385b508be40243f787f11e7e3e94257478b86562b3a3bfc1dd1d6d1d8689182ea8e9b120c7ab4711866a43e2380c4bf0a911a9e26d8685247117163c78ac68b7b019465945058b8a1e2c28291068b33139c7fc4575817e114c1ef812d219a02122b9c453219114fe2738067219113667be9102860b149418244959b5e07dc6c9448f8ac21a9c17b831288830b7c1dd43cb8062123a1dfc06707be030422980f3209211020f9ce7503e639aa182c4d909350a8623a8430853f145c0c241538e22054a0cfc0bf0a7e48620b5c06502da05aa037d119158500de0418008805301bc014825b19ae00dc014825b0802338a0cdc5990b7a1f3c3e6829d033500de014825b00de335c01b802904b6339c014825b0be2091c93b8c5c829713bc7ed40378052096c1278cdd029600dc014830504b6091c0cf81b524e206dc0058c6b0aaa074c0858cd8833f096c14c82a1053e33646758ca719a1052e014825b049e33740a5802904b6067c182c06f0052096c66b419f840633620a5c19f021600a412d824f00de31ac0a58cdc833f0a64014414b842a335a085c3f500621d3201bc5f11b9100a60a58db90ae636f4085806f1b2a17c41238029006e084c0e340379b8a15ec1f581b5036e002c020803d0aaa16246c68c851b82125401b877f0ec237141df81ed1b4e075417c8305033e36da1dfcfe51531052e2b9810b00de3654123831b077e06d40db8041007a16246c68c850f5e3704100814b12e10efe0378d950be200a40378d95077e36ec1328db5042e37046e286cf0d562ea21dfc1d90ae636f42bd806f1b2a17c412383bf005249dc93882031b8a370464286ab1cda336a01bc037079515ce0378d950803091c79d410b80de3654123810b1e7636f2085c06f1b2a042c1df84010426085c6e08c8507ea0f1c2ba857319b510061df806f1b2a091c20092771b8110060378d95048e1d7c0858c8500de36541238f611b7a0fd46c681b51ef2371424a840116f115d66c68c851b7205840a58996877f17c40e3410b8be2042c0e3ccb918b906f601e81b4821701bc6ca8247099901be12a826d19b500a61238f7922f245dc0ec8029008a00f45c38cb91d0e49dc10182130aea370c6c88dfd1cbe38248e18db1033a02841df859b009601bc38987cd0e02071c08582f9037a37822bac25b1b1a36f46e08db91b4e0fd42ba814b00961dc438d806e970f07641238cd518ba33a46718c6b24ee080c109857b19ce336466f83f50096052c5c3806e9b9337246708cdb04b233a2743cc9504b63212738c03d1d8539068f58f4f030116fe2df8d9504d236ea2dfc25704a6366a2b9c24722f23c342b9858f048e49dc01580411c8206d40ec82031cda) (ReplayFast.packedGroup 6 0xd1e1a38875150a2a1c1c78a8e868f10dc6f1834715250d2e1668341059a210443f83ad076621f429386a50dce147436186c121a6060c12291eb06962a4a43ec87d15460e744f7487f859a2a0a43ecfab068121d643a839307162a9a43acaa507322aba420c2cd20060d023a1c9f110822a12153c2cd15060ecc1d68247074237e46d98299054e0a946e38e191ac609dc1398d0d1c2a369467783450e8642f2436c08102c121a637c854a90cf0b7c931463da17240fc31e4865902a38fc74482531a491f3e29286b906561a5c342906122690d461a891e6869b281c1a687cf07160e5c51e47cf975e28ca3b2c7650f9e2b62243c23f090e09020aad03902a9218e2bd8035079121866e78c9101d6339242fc85f070e0e24506485f964e0e1452e45798dda1944373429d8af207e478442378bb60a7411b485d83da0a742d6c02b0b59179e2f3843090ab00a46748dc304a63682141c58f05063c32429c9d722ce135c26e89de909f14e47e88a1a909b457c6ee416b817a05aa425c15d0b91161e1c88afe822304445c845858b0e16147ed4111866a1ab442e8fb307760444713816089ff04e427f484986f22602253c38506f22872248c4a7121e0b2457e433789220cda13dc27b0f8d2106547839b13d91d9619587cf12f11d463b28750907b089c0ed8a7e85530a4c154483b843606ea41ac3eb013520ce5678685159120c632585dd0c4920be32a920c905312e48de424b849634e212dc82904b6342c12c8d2084b709bc12d8e849053349474482571d810d5e1ab8d2d049a3a4a411c3571d71205640a825f04ce09347184815902a33fc1248d16902b093c1308cf0864f0c9c54f48118916147a407ce7f1e0607b4667402180360084068480d8f561cc482647f5a4762e7211ac1c11ee208d23e8c5db053a028468e8f71046d1ea64b787a91c72093471447a984be094c74147958fa24392151c2a31176218415c881c85470a8c43382b510450a8e15b82c91029028e15180a2869b281c1a6477f89ce3e820ccc03903311cd62748944806f139c01b46ad82721ab2311c6231f1d11f6010847c879b16041e646dd84f23e1a225c44b00491b5613d91a08d6f3a3c012468f856a0ac4562455f9ef6157c7cb466f89ca3c3a0e6c4c50399199e28887f48c5717a490344fb89b62ac226fc6c50ccd132647288ea890f05f48ab447d803e4442227c73511510f3601c83cc83f71b744068b14833316048d6819883e709841338cd683df267c4d289a31342265c4cc83df1e65078e0f181ef1e4607f40fd8caa83df078c6548e6b03fe39d20f1c1e303de07940f38cbc83df078c65981ed1d6d078e0f181eb03d232d20edc1ef03b648bc0f181eb1c7907be22781f303de07dc737444f9c3e38740fe8e2083b7076c0f0877e888314d428f84c703210f760d2800d0042029c1ee41938f96064a205c8c1081618c431a8e088817374c3178dd08327064c0bb823c86db05044b943038ab2417a148cf1d09a23f9a06ac47d11a9009601291510da900de22990ce804b1b54012818b111e21fc2b680210ab6006c06a8037117a22e466a8cf70d8a1a2445b8685007e034c40e80bf1b161be423b83a51b0e102c22988b481ab00dc44780250a6e1b540c5887f0042006c01f80d3103a02fc6b184fb0df500de0128211111d0096012887501aa00dc44540d590823f2442081791b4e223c43f80d509820a442a48cd51ff6151c35b86c5089a1be40c990250172045c18188391146237446c88cd09d2183c243880f07be1e3c462430386da1104181883b0f3e20ca220c8a50f3e2282181c4e90d360c948a188cf0c1e3ccc18183df0f1e20ba1b6cbc1169a23a44658835064a149486a429181aa130492b40d59082008400d90070cde035209ac795101611ba01bc841105200dc4298135006f223c012887f10220a4441888ab06da400c44f869b064a217c22788b10a4618a426f85b5116600dc457436d90fe204401282911156113c1ef8831111e138429488ad090e33ec3db883d0d3604bc3d442918042006c8d980d509923f2429b888f0ad200842b188490d1e1c2c44b844110960b7c37883b50c560db4120829110b5110643f85690ac642ec220862b18c63c1a425c5690ac6494c37b48499e3a13047fd4811911e204468f88969023347c36a888f10fe0dbc4248833107219bc3e98811022e115c43548498daa400c447887f10922284466869b064a148c42589cc90931b54447836f09c2424c08b87d2907b400c44f48299082009443a8829082a3fea414c5690ada158c2ad8849105220f41c38868907b20f41c388629097115c3378920907b329c35b884a9053223c424856d0ab61a2429b88290df622dc45e8685107a2182425c88f0d0a148c34b84e10a7a3ee43dd83a312592126414889c907b21fc2b485630c2a18ac783482f9b7222fa414c6c5194d206e92786d6903300a46e946d5804a21d2337d12b1e3513ee3628533199500960128ed0891b0cb48a6447d8d0a232201bc3c10ada156c3788fef1e8500962468037107a11f41a285690ada0094010824505ee1a0223ec6f1072a0e444364037891a00dc1c88866806f21fc36a8455091a138423e8037103205b40c5883d0786008400d924b0f6e1ee43dd8739072a3f0c3d5882901a6206c4178811107602fc33784251fe6)) (q (ReplayFast.packedGroup 6 0x254a60dcc95190209b46354c01805232525e0ca4b14a2185450544038a4a1a1426d840283a7178c13b81d30c110cbe3a8832e87e70fcc5e04093866a024a089c11305e12f067748cc507ea3b925dbc03d1f012ed600a9132975f46340c2803b02512e467288d3704a63a6a5bdc5bf19c1244e1368d3c8c9b2dec64641d38aaa155c62b81d28a9f193448943cb87ea153c1e549138b3e244a5bdcce101be355a3f6c0530fd92d1e00081c491f3012c59541b5836e06d42ab914a8f37453c3cd48dfa2561e6e8698f2087ef1e6c47c88de87e70fcc77383f719850fce1f883f3198d2cce5998eea9673394465082011c8d2cd63af81888dd33cac2f586e8942f410450b4b339d320954727447da1fa204205bc47d246e0912059c5351769000e0598003016d1d4e06987531efd2cae015806c965303bc648412982e204a2593cc9f1e52026a3a9c05901a50c063a983008faf03740684769a31232723a3c7472312314a3a3c0330ed10a760ae87d6805f00bc3a3829c8ce3163c13f8e70879300d433883c8962b091c7b54ab182ba0622557c2ff20fd297e4f68a2a835b06b4524493fa2422dfa489c4431e792416482861114bd24166108613167123e6489806b1209149e0328526818723e471d80bd018624fa47cc8f914960304505494192822fe42ba8c00954f094c69e40ad8bc602b40558244822b045428f4a818d0a44a22b3c5590ace1822206c6970d7210323f9cdc51bae0934676428785ae36343c7860511ba1fcc7b4828708422a02552c0291bed097e12f8d9a8b5737dc2d58d9a951f091c1734a878a262512542c26719bd297e3078b2a948f06f40da804102c128f672a8d3b04a63a7a519c39516c528467c0828c916f34d41db47f385ae496a295c28111d513963d784b51f4d0ffe83990b2826b0ecc6fc40e58b6a139422f8697116e04d41ef846f0f1a03941ff430d8d2e183c29583df061914ae34b852b0b6a04d41ef90fa801b00343ec43f988be0fe228ac67d0a29140e307850288df16d4237432989b61a1424d42c5858a0ca23ecc42321cd1e8e22c85b507d110b634285b508be1e8c1e3842d0be23ec2194c3290fe6412a358c7f30d61190e47b8fd7120111be30786430fb21e4c402846e941b077c7c94a09947e28aa0afc15d02bd281e1d083268e33068438c4797875a1e5a1afc6c506bd0a76017829c88fb005423e461b8c36185c30f80250ae127d607c901c829313940a443e7898a0f9a353c3eb23e119be22f866e8ccf1494353419b83da066a0afc15f0ccd14fe229853e93e30de4487497da21e2824072897c93db0cac4ac49df8b0a30a2252cf3b0949275e8968a15018229824e2c065191525e61c38a1092df0e1c48a45e5822a17924a2cf770c1110f622b843c869f0e1c1c48a1486270d3c18945ab84da3382269c4d30b562712496c28b086610c42388f688937456424d47338dde1cca475c46520d10d7e0bc835e91d336a46e881ed190d23967e290348ac315842b3862491bb11dc8aa40f380ce114c07948db9e3a13047fb48d588be04d43c684e900ce40ba1f4c3df07d111160a086a50a6611c47e98bb7032a145c28e84451f52150c26948cf88a2297a464c4b1218904de09b8166918b0cd47d948c18c6e380245fc8c1117e306c3088b2891832cd461648bf8c2a183c59945658aca15ac312463d8b6a18f245ec4b522250a5e14b90ac85570a541558640916f183c0fd43e985720fa2459c08d1f8122c611888648c0303ac6e545fd8bfa1802456c09b1981214630a90ac8a07115421f430d8a060c323a4c2c9206d140630a81fa887b030421e44d989b21404728826f19f91406135826d1a6d13666a18e5d04d23bb2186c50121a10c2e186830b09b10f363a483cc8e3306940a2828510a1078e0ed81e3007a3e0a33dcb7515e60e645a14531997e07b473b4327889e26841938b70888f0094298905083e33b4c73381f1199d0d6619c90e0821b0d64086425b9c8a38dc07e41ff8096166c38c41e787860f14223802483cb07fc0f381e518e107fe63681ff1a11093e6378d0503da348a125c25b049e19ec126824a8cf7093c74e82631a2d093e1328267049e3442177c56f0d42009c177867a914f229c6ec48a1836a00f407e4875914221d2455c0291bd521d643a8e3890f706d43af886c90cb00a46e141f390ca07cc6d0825f19d121966cb887b19b9205640a8864915308fc11e85571ed9208e7b5835786ae208a124c24904be346a44fc89f1c8522968c38b4e90cb2194452826d1c49229667982551a15228e4518af1071e2bba451c39307322d02450ceab1c52093c725489f9d1a094c694489d9d9e09b469448979a06390c1268e349117155c2ac907d048521fe1048f6690fb155c11f48759d423a0a426c07f045d0986156869d04c2097c6a4484195a20b0449447439c2a0ec46e946c1841a0ed224ac6c1092a36aa360c6c11bd207746cf46c183c207ac6cc452780ce27d228acfe50ba9050e18785a90285123e28a90c0886f020c64f8128841b44ac10642a786aa3e541ad414383a2074c3528142841b083416682a686db01048f585591f010d2e8af884d069236da153ca9315060e2c1c88a91054e27ba1a3c4611f950a9e8d38141032a0db42478f7a841b0ecc1d682cd06960cd46fc834720ca1d0c362820d054d) (ReplayFast.packedGroup 6 0x26dc18bc6bf139d09f613e896713ce0e744c6427d84ea110209dc13b2282268c13ac997134a23844cc820b8d72039209dc9e9136a0e3c4d540e78f1e04ec80189a1134611f4073899a82b714bc21d86b5097212fc26091cb062e17943b7413b934245044cd89a301cf039c4cb845f11c1039e4cb89a511c225dc2da85bc81a31e3c29784f3074a41ec55581611552059c21d817f0246131c01280d11eba10a421187c50ea606844be88151025034628f86cb07b62514219409da13e3c4a047c08f24c2161402f815b027e02747ef833f0f110276047858500be056c35d8479020a036c07f408f82b604fc48d80d1027e056c2c2805f1fbe0cfc35d808f06ea1e242758ffb02764884300809d04ea376c5aa40d182b604fc35d8b6f027e056c48d813f02b6082c1b88ac50d76161402f817504fa17dc29780d109d6101486b40d1841605d40c0813f02b60dc456286bb0b0a017c13e85f706c22c5c8b8906d09fa20043ef80d10d162a0419f923d0c161b4c07380e318d509f652789bf0f1e19cc65f87848417161402f815b027e082c6058a4f128626fc3c7867317f63d5c58b84e4841704fc0ad891b0f1e04fc0ad858500be2654426833f05f20d0c1ba824714e61f0413e8221041614ac06b80c30b6229345248a4b0f46282a2d8c9411aba353c63a8d5b1aa217d42d88a0c95032c5c3468d6094e725f453984eb0876035a539cb170d1a326467680eb1bad213609f815b1236056c1ba86010d1614ac06b481b9502314a35fc6bf01c91c4628b8ae28d17322c66f80df1aa919ce3c7846508f22fec601857512851806645860119bd16f62fb852510362f222c2c15b194110162458a8682b71aec1b783b1075e1bcc1b9815b0b0a101425281930f522b322c2c6bb07620ebc379815b06de11f65d38a29072a2d7a202c68d160a37b21abcc3317d60e54539435197462e9c5d284031725056e388926108fa0dcc1b7835102b6400c8a390292122129408b81930f52242c2e2870d12ed056e1b085bd02b50d461b984a51eae13ac245836f0a5e213420285851f3e1a2c8e486731e3e159c1a883eb06ae17120adc92b02b626922dec36117ae16f40ad8395123116f647a89ff13de0b042de4bd793262d6e1ca8958888311044b4471188fa0dbc3888b5b08f2318a5adc68d132227e492e8a5796c62eb41ca8a2c93f32e644f8ca25072a2d6a4c8cbab10832d841ca8a2a8e230dcc1b0868d0e22210492e892102b6266a420c92702b62682388c841242111f61b784f320f61c4423e8b4d14520e341cd8bee88fb1e3c279871106de41ec452902902ce04ac0b08125022e0e942268991087611f24c8cb8316f21e7c5c0447d91b6450c23e8b8c91b72e641868b84907b26543c7806716cd1e2658b922282b748440ad8c8a8e1b117c2da80670e1a402231dcf59236511f62948788880b08bc11284050b4a3d42223c4471bcd056e160815a888f18e431d8deb062a37a2220c9e9072a26d2216c5250859109e1bc8a18879b29741bd8bd682b7019c2e2413f87421aec09f86f90fc211e407f810518c6036e930847901b63fda09fc13f07421aec3f0836102b60f340b78fd30f1e060408b842713260ddc4c84427884e27c448c442787420cfc91692310eee322c3988f4d00ce1cd45a243cd85ce1e3c1e680b5816a28aa1e6c211065623d451089f908be32aa162c0371715056e1d086bb0fc21be40ba815b1fa648b4047415b87421aec37c86c506e205d409f87e10a5e0d84173878f197e056c61c851f08460604162868d20da32640698a09179e31d4108912c858b124c7ab84a5084e10a46408f9f191e306c33e83cd058a2b3a173c959042226820adcf4d042223d40338a20827f0e8435d86f907421f844cf8ba306560844514816f1fa6023c5a6837716bd04ee7ab816f03021e3c29786cd094204ec303842908f904ee0b78181024e43fc8478f14811f05bc7e9833f06e21b141488f1d088e056c220878f11b604fc09d91b30846023c17380270302010411285d51079036e52b83750f8214ac8768f8501b5295e0ba86c51986036e0c08a5701b5330e0ba8cbf883e119421d86b510d21b844144cb38c1e1164369496f848e0dd2348c96f12a9130e261869099570b240338c8b1922324c64382210bad19163ee864499530b9c6e544af865616d4033845f095d1dd63ba890091b71b140ba88db1fbe318c729844105220cfc2148f5905ce0d5a653c9b706f625aa650c6f90d771aec37786f516ea180c65086bb0dea287a650c6bb0dea485264ec39d130d1e164df894317f6300c033845319211aee35d87850dde2eaa3c2c6bb0f0931b623b8f568f0b0e1c57f46bb8d76180e23b8c6281530dc491f8605015210d40c080430c051dd61bd893c8d7731b43778699842228ba34ac4770749046e26d86850a4a126a042c32b1faa1ddc39887ab0eea3f0c2e084e90d0a14947de913518a642dc27e849702361a6434a86bb010a17e43c24c7186563ef408d85250d0a13a41d581550d621dd43bb86990d2a17047e187ab092e314c256857707ea1aec3c24c6f92020e244aa48eb91d6035a636c389070e2812631d06f1e29315e1c488f498a714949054c0d963a30341ce8a4c985b485450f4c29873a293a611d08d0a8d30861a78baa82ab13a4195812d02a9254e60b8c2308a6))))) (q (q (q (ReplayFast.packedGroup 6 0x23c6c9827d00761f640bf80d110d23fdc25c8147010a14bc8368a1f0132308c16e80a902d22b141ba8fc9013a0cfc072405381ce051c04280d1011e018c29786f90236036427587f71ff61e3c04a90bf0032015c0298f410d261b7c35286a30d3e027420e8941022e05fc81388110cfa0ffa06cc08501a2246c04280d116e2023c03180d1010a0224073811b16de2c5c1b080d90f1e2d545b58b670d7a117c09f8c5281b3022404280d1011e018c1b0837119862b142fb82c109fa200c39380d916d1046e0478147050e02140688a1e81cf023c0a380e70dde02140688c2d16e902260688b73010b022404280d10fc2055417340b589be0dd41678fdc8113034408d80850df205540a68147011211fc0478ff708f2364c93084c109aa09f43468117007605fc8ae873f06a20d5c1b880b486af051c1b0837509be452419f922d088e40ea1a8c47f007e0cac51f8fbd1c0a233c52a427d83020d5c28d800b21cd05561a88088829b02145d1808f010a02240688429007e28a208dcba9011e0344044803f085228b2044c11b00be0224470814d0112249a0a6c089029a05540cfc37b1231055613e808911e905361b0808f00c609f4204808906e223d44848154811309f408d805f05ce1024164827d02360214068808f00c60d842638089016a28ac6618b8b08b2067c1c0860b247a2d3a044c2c90656055491887770f561e3439884af0e96053451090b7022e022458844c7975205545164409810a1024492448384222e8a204c08504fa046c02f808f00c60d845148ba3133e05541bd82bd16be0dc4566427d811e046c02f82868237034437c808582361bbc5d5811b0dde0844517907b01a2021413e808f01ce1bbc08d921d145d039e865840c810b1bbc08d80d101ce0214517803f1755021663680e706e21024377811b011e018c1b0808513b629b44908ae9090630ba042c361113226944958ad3010a2eaa241c2bd02a9102608d86ef17590d3e06886f882370d3c08d43578302146c7cd801121cd0d3e1a783518852023a1a7c6db01a21be434a811b011e0a1e3c7840c82370d3c08d84f30db60344838411b81a20a1c01f811b0db60d8437c89ed09063d5c516840312f10a1e143811b04221aba143c6db01a21be463680d10db61be4865808f02ea437c0c0405380a6015c7a2427d8e9a0a1c1ba411ba0f6034436d86f901cf432c04784290819039641187a881b713a41958fd71972200c25a910c81b311647db40d18dea03445d280d106de1bd43798361237e039406d9261160a2e8c23f926120222e4c62988030f4a036206dc0e501a21bcc37a836f06e60ebc1d8808f06c2039c08d852f01b5046e23e900322820d42073c6f51745039606886f30dea2e9c0b186f501a241ec1b7836101ca039c5ef839514d1039e08d81170c3a45ec5a640e58dea034483d836f0de60d5a068c6f301a22eb406883730de60d84072827d01ce11fc930901121622b4c2fb84fd10061e945cc80d988f214948938497022e0f1c06c40e784fa0dcc37a83af0762023c29780db04fa0394068837306de1bcc047806306c2039c85885f709fa1ffc3d588030f221e3c4d2892b0cde2e0a073c5c5121a117c073427d81ca03441b9836f0dea1bcc047806306c20e94226816321621a3407384c70bee11fc04584fd04fa10248f08e0c898f0e9422680e501a20dcc1b786f3011e018c1b090b101ce17dc27e878f10021f7c13e8921182616d45e4427d8ffe425c5c140e78b8a2b7c57490970d7a1ffc62940e581a21bcc5d540db89d612943c7827c81a30dbc04780d10852039c1b0836f01a24984047842901ca11fc37986f5075e27e406d815b209d039607280d08853394c07b8c6281cb0dbc23c8c63108103461b7808f01a203942144493a3de268a214c78f081a039e5198a2c81cb03941d2844d01a213cc3c7843b171a0c345c040e5975203461b9836f0dea1bcc1d783b1011e0d8406884c701ca1e3c297840d085227c2072c6b90926100c62987f9100a42b43c780e70c16103435a80e4898f1bcc068836f011e1e3c2068840885313ac252827c881b05bc78a805317ed03461b7836101a20e94226907b09e61e3c21d816301b6236c5bc40d186e60dbc1b083a5089a41ec068816317c20e5453540d189e610ec2928acf0bee034436b893b148a2f643fc80bf238d034680988010fbe0e5406888fe84fb1fdc245809b012a436402989de81b7149406d413fa12e1ffa06dc6b909b6314c20687f90b6a201485a8a53072a2f42068ccb314c1023e21480d1011e04fc35d847916ee09f443480ff01b63f7c04e44298f1e0344047813f0d7610a43f086f9013a2dbc7ef899509d2287c48d8b67107a04b422f85b5192215cc2328b688853034409f8b7081a30ec4068827d88f2041209dc4f321f103461b986f307620dbc047831b0d761e3c09d80d12006056c13e847d01ca24ac5c18a2f171e45bc29f40e581ca2e345c088d51251039634b80e51216247c48e85f70c1e114431e40e58d7210a41ca8a2101ca288a214cb5701ca2d6213ec36f0de60344801899081a31aec047836f07621bcc1b9813b063603443c7827d22820c948f78ac1122e2d1416085f700ce16d465b8315196909f61b786f3228d04ee18d80d10f1e0d8407384eb087604ec801844104fa279447789eb1392) (q (ReplayFast.packedGroup 6 0x2a4c5a0873d16bd0576169918d02ba110229ecbe917ce2ec45ee91910a57045c0c445298a5228d41c88b0a8a530e34509451f92e20cd45484505895e324a273c4e10b6e414c818449788c2273211dc461092d05f60be801d0475137e5c7892b17562c0c5d387a3170513762308b4f09c240542db853b095b3ed425641f183e2162440744db80ca126a18fc31f1c1d131e7b99114889730dc1ce8b3c8043008422544b9827214cc35284d30d5912be4388a9f22a62e8a24dc4e3025a1cdc89c42ab85562bc224bc6870a7911be4ae8957072625b2016c843108a117422b8a5b005a298a22ccb41072e2bc2223c9b90722263a222c61121710f363cb83cc85fb37bc6f182fd1b65110662c80fc885b326c6ec80eb19dd10a61c98af2882b24942c88683123910265b0867f16ad0a9e5e58b7c847708ec1534403891640021ffc45b0b6a18a21f4c6c9054d0f7e6a38d310d5635321ebcef11db10f3609a8dcc877f0a4431d83d681b3148c06c409da45a02721bac05303110d5e53f82db15890d46029892c83ff07b40ff434f828e1a9a177c45f07d1093e2b682ee83cb079412741e383b2078a1a3c1ed0b590cfe2768552863f0ecc6e84317848e1e548f281f2862b0ec43ca4311848e09243e3828784c2227434e4249913e092444b427586fa3e420c7cd1b04da38d20aacfbf2361054e29188e4809b148c026414d99f62244624404d9fd6013209fc0670291046e9218fcd1fa903ce29183472361039e033845d029103966e383b11b69036e1d88e1a81b33cc492140d18bba430205ac45f00ce1eac3c68731029219ba054d08b2361023e30686e881130784656405380a6327c029919900a63ca40548de5011e014c1b9836f01e602244938083179e1a34492891d121616d42fb8f03062a3c12044c901011224f2047c0530152152c2328de51e52023c05a899f1342265c4cc87a3130102d660e80530106152425f8373016a034406d8a2b16fe2b3c06c8b8a81b71a3470d8a090d0a20cc5c28b7901b30b0407340d1983a2ea45168b81010a2e3205acc1d174628a45c4808516f9023e02980a90a9611942a484c106de379479480b501a23c542208275011d03464f389b30726263205ac0530152152c2328de51e52014c2a484c101060dcc1b780d11e2a014c041868d1c36282405a8833058217dc3cb8743094648346c78b6107220e5459f40b5816a0e540728c18816b2f545f8808517b502a605a80a9123502d605488e1027e02d405480531e520d8406c87750236248449384dd033e1a14195852511f623dc32186bd01b6200c40d87a507ea125a06cc0a900a63eac08d80d8827f014c2a484eb0a9602d422280a901b31a345e7813e816b02a405a8c6f06c2046c49089270f9e24aa05ac05301521524275892109aa05bc1b086910a4a2f3c4958181022e126a054c0a9016a2652054c0b51342014c79480b501b2053407980a9132e16d40a98ca702aa063c1bd89ae831f1e8c1bd898482ab03cc4ae8155023625920aac6bd06c2297c40d415380a63eac08d868d245a0cfc7718a09070240520a6c0d9059202d40298f2906c203cc0a9814d02aa02a40c7415592d225ac4b18465083e1534216896482a70b2422c80531e5205340a9896d08de25a20a9c389134905364e5838912c103ce029814c81b303cc05a899f06c2014c06c80a91e52054c143847702aa0e144c54287870a26220a9c0531e5225ac4b4896112ce258c23b84530a9a3bf44b240d98a96152422291a508ee13ac5a689e513c626cc4ea869b063e0362079c0a9016a054c079818f87122742079c0b501e6114c0a980bf00a605340c7847722e9063e1c489e682ab114c05f805322e9054e1b08053029a25a44b5896d12ce11dc2a6896514be100a0a6c4150a9103ce0298f292276271a05ac14d016a014c79480f300ce02a408d868d162e333c5da8cf50186362a079c05301e50536029854909d60a1c05a814d00ce1a3458b8cce829b014c05a80f39e522d9a06cc6850a4a44d4188804c816b03cc0a680d900a60d8402b81550152054c53080b51429054e02b812d06f6054c7898fab16c105561b080571841054e03384e720aa48c202bc06709ce0cac02b411b80a6020a079c0531e520534079837114420dec5ab40f380a63ca406c893f01e60b2431683751f560cfc65440f3829a014c7948a2102360dc4079411b87120f32079c0531e522e041b0808301e6046a0a6c0530a9213040b7818f09d6152c2328906827f0cfc9168ee281cf02fc2298bfd01cd046e5728a5d1826305c46382bd18e103ce49f8b7f08060e2452a40e78e4a03ca072ca7d186e021461240d980a6152c23b854909d603465829194816b0ae430983be8153014c232854a811f27ac4db89e5062e2722044c391122902161ef84530a5213a409680bf0aea14fc85286a90a09015e22f92310f5e16d4464877680a7014c04280d100ae2ddc4ca405780a60344042805700be265202bc34f00a60214068808f0dde11dc1d289c1193a0a1c4af405380ae1bbc029847f0112051c04280d1011e018c7fb926108f2364c26084d504fa045c01d817f22ba1cfc3ec80a9031600fc0968bf9180e2c5c8368305013202d43d3809d02a502a604280d1143e023c214805280af014c04280d100ae025601f8b7080af014c23c847f24c2) (ReplayFast.packedGroup 6 0x146c3c780710fe2490437983d30a96152418191f9164e119425f83210baa1b94740879b06a220c48808bcf09710c8e016912b06e6062408b83230813413c495432386e6017c92086f311da24841918302868301c4360433f83b20c8403288ac860701c410683bc805b49ac016411d89b6061a016c11d24d600b41b982d580e2106209bc2d5076900b60168b4b005a289c0168137133a0c9403883030de2248c57d80bd1af633e406b4303826e0c0c016899d025e0c9434d833f12460e345f28bcb0f5e2f4a19fc17508823eb2016c02d143600b419f8341161e44ac1c88bb28683138481a87bb0e6204b41b98071122e4114360433f805a04dc1b9895b13060e448a789a6805b0c0c25a8409067e138448083410cfe29d452d82d509da00b42a98f54867f23d4270867f206a1eec19f8a2088130c0c19280711bde1bc4204912b227d102619284e1071a40d45e687bb022e1eac2a99025082a13b420444b5826e256409b84b489b7181487644b5a256463a220d0dd0d8a48dc80090f686070dcc0388303116e0c0c09b837300e20ef437b81850c0a338c0c491e30afa41b40218f36860749ac18184b5060612dc16682d508810c0e25b82cd026e0dcc0c4906d039e083416a80711f5a0c0c8eb44b98a623b7208ec11d145504de09b82cd096f01c48c04137896e083416a912b06e649ac0c48117024a110409b8b9f1696464c5ce444195d6213c22044b786e644ac163818521a643c428d82450bc62f1c508430384e63c2c1818494826f47ec5ce407b80f604da25ac529148214a458983971761123e7308edf03ea333223fc611226240fc85c446b91fe23f44798697065a13a42db861108d511f60298fba87ef026c1fb85d5197911ae8b490ac883322dc1da43fd872a0e44581423b89c2148c11d43e58d5a01f427a8e11091e12e21e9c053076905ee362817b06b50c8e1919190863f2d941cd8b40858f0dcc932407180fe01c214ec6f5010501c603882d506e618143cc857c82bb290c26d893880f326dc4b5839513d501c6038907b20061c22038c07122562d842c38a2a80e30a74163815d06662a84038918d05a60dcc0ae829f066644ac18f8079053b01c48c682d302ba0ccc19a829c858f0b1c8c6811702ba0ccc18d83d313de2f3454d43d380e24634169837302ba0a7c199912b00f20c7e20c917d030a43c4288851d063e0ccc71691ec863f02b47f4407980e2057419a918d20da43ac169837323c60a7c1998185175e01e42888f37020a13dc2ea804108d20c2e18585c8853b498423f917120da0a7407e918302090b1e0ae8333066a25c4038918d022e0b4c1b9815d06660cd489582c7083243c44ac8993030a1474288829f072a269431590c0858f0cd418d899f13361a1426e912680e305741e983e5066644ac18f924100e227ec5568395157501c61e9831f01060ecc920815d07ca0ff42748333066a44ac18d892900ca2d8c8408a7514fa16dc163807114c611ac83b431f82ba0f94199831f154111b63868a5a87fb0ccc19a897511de279416385b70f1e272404d85d500d214e21f2c3e507a60574199912b063611b49208f5708fa0ff44f7839515450ff627484b507fa28a451785b7058e01c42328a2287fb13ac1ca83fd096d12d647a84ad872a24aa24bc5b70b761e3c4a3447d952613ac1fe878f16ad11b61f283d302ba0ccc895868d08da0c7c4f7839515322a8c342919e863f44ac0ae833307ca1a341e9833506e6125c18f8b051c361bcc23e431f82ba0b1c2db83330a7a0c7a24bc68d179e24943c785b70312437c2ea8c5d123911b650e8b5f152604b48bf910912310f960ae833507ca256220ec39513490f961e9815d066a44ac4c9833506e606141ca851d210626921e9c41d095a11b40ae833306e644ac18d83d3129a29c46188ab9025a14521e9c3d3120229d44fd8f1109ce1eec25a919687a704b48698497072a0f4c4a788d711b230d43bf85330d4a3054902818887a704b41ca86d107a63c441c88a8c87a7209c412894912aa0f4c29986a5027a48141f287d4892f24f4556849717d91076256846d02ba0ccc19a8373225623bc4ba89b7106e25ac4f28839072a16dc16389eb063e434c29986a5083912b6236815d09f20c6c1b98333095a289c18d8373066612b40968a9b12462e6c28ac5b7058e0c7c28a9108895b148c25688f513de28a42738461117913e60ae8335133a0c6c895815d066a0ccc4c9852308da0dcc8698971105620b4470899f16b616dc16384f9134a0c7c3498533083b0c0c2ea84ed240a1072236c15d06660cd418d846d134614fc4a6923b14e230c48ee8ab88a7f28b4096853f20d62a8403289288a7f248455b8c2b092f41147fa8f1088db0574199831b06e611b424b923b144e04b454d892322122e6a24bc4ad147e23d44f78a29092e12d488444ad8a562f32236c333066a0c6c2368335133911b64cf8971133616dc34284ad1e2d0d06788846d0f760cfc52d415d80fe05741a0407988ea01e229ccccd076632d226ec5c10fd248ca0aec3731dea057489584dd16962d0450d805f22d913760ae837322560c6c29c84dc8a7b1e3c2ea44dd8a7a287402f919a82bb0ce41b9912b02ba2bac18d853f122e2d3426e8a908a7f2bac220918515d6110418d869b071a125e57588f5147e125c514444196c2))) (q (ReplayFast.packedGroup 6 0x82c4bd409b84222b14034829d24822bb41cd8b4c80d3084456285c507d612947ab829d09d6152406e852f091648d421d812114fe026c2eb87e5027601a465e83b3061504861088ac5066648d42e283eb053a13ac7fd80dd00a60dd40908127229e06140b9813d0032429c115413d8666009c09e81cb12e50b1e02983be852b031c1f4426d8ee61de43c987bf095509760298886849f33340ef8e7c847731cc68181f91a8d08366238c5a83df07bc135826919d107be66b826f1b4107966788d0f03ee34520e3c421086105ae6c88dc682cf06f40668f67049603f42af88e903ca098c1338df682bf03340e3415d99ba338412e8cd682b7128c2c188b282873cec92f40d18a661014289851d01a2182209dd1d1159d04de18a8b7a817b16fc3968b7a80f3369470a826d19dd01c635c815280430dcc010406b89c619a202ac3c11fc60092010c02100e20b4c1da402d825a142c14a818c80430084016900300d628b2010c055028e01ac038802d004211f41b987f120061e3c1da82cd041a197c2ea809b00f2149c649407988d6240a02ac06b00e200b4010847d200644ac25b805508dd01ae01084b7041a0b3403c814700e21fc401683730f1e44ac0c285d501361474841806b00ca1412035c927028e026c2ea8497065a12b465e806b126d01e625b8079005a0dcc03880210fe21e3c89581850a3a420c02a815b0992260405e81ee80ab0dcc010818502e244ac3c782cd005a01c402a4079896e0b340388021005a0dcc3c7912b030a05c44708055858e04e409d805512e50086010802d200628ac010912b15fe0e445b04021804200b41b98071200644ac03c813714ea2cec1c88bec80f30dcc16a83730312045c0c2851d0a3644ac010802d00e2400c3529023076a0d0437682cd0286237c7b1836d051617c403c815f02ba2cdc5f2894b14de05ac4ee415d82ba26cc4c6839112cd0576196815c82bf0b1c91a90e7089a057c5f291d9184d057e4358b9280f3408c1f28fe500f20cb48b1815d8a46442c0ae4079936647644ea402186e60b5403c8021225618b4016837300e2400c1da8341059a16dc0af8147065a026c4e283f712020e4449e415f86e601c401683b5055a061428e86a50dda182c1a085b703120b34895814306da145c288862b051617c431f87e30f7e01e40af902113c223bc270903082bf0dcc038802d076a0ab40c2851d0d4a1bb430583410b6e0624166912b02860db428b85110c560a2c2f8863f0fc61efc7b1862d0042175403c851b0bda0c3416390e7089a0bac91d8e0c80f300841b9862d00e201e437b83bd06060b342db877c80f30dcc0c48117030a14742888517225600b403886a5076a0d0437682ad059a16dc30581430c560db414585f10c7e1f7424683730312045c038802d076a0ab40c2851d0d4a1bb430583410b6e0b34895814306da145c288862b051617c431f87db0b82449c3ee87ab0fc61e443df8f630c5a0084262851b21a601e481081271e9e15b4127900d07ce04f422484d3089a1354334899c80f316dc2f6892104760b1c873844d0cd248ec7fe8c10804344ac316802d06e601c4801816702be1bdc01083030642471403c432186e6434c0c4807100fa224c7e3415f82ce0dcc0c48117030a14742888517225600b403886a502be0ed41a086ed055a0b342db860b028618ac1b68f6305163f942f888530c7e1f8c3ee87bf091a0c364f088ef13b2118488f416786e6061428890d30c5a00b40389003061a1bdc0108303064247140b3432183123f941e786cd0afa4814350848882cf01c4016837303120c34316900300421bdc1818117030a44ac0b3879f064225941ca89b086430dcc0c490d300e201f44418fc682cf16dc0b38be307fa29b20b3c1170a4a1a1427d869302be111c237415f827213d40af8166861b0dcc0c48117030a14742888517225600b403890030d4a0ed41a086ed055a0b342db860b028618ac1f2836d1ec60a2c7f285f10c7e1f6c3f185c10f7e3e94893892104763c44196806523d2299a11dc23b13a500b6935830d005a0c841918933146e0cfc5e1839d16190cfe1b992410de63ca48fc834f17710c8e1868071005a1fc41908b4d06460cfc5e28a39072a44ac5d9433f805a0c84186833f00e21fc45a6832306e644ac0c48117209e28ec49a8bbb025a02142cc8bbd0e5e11942e08f57224e2efa19fc78f00590c8e03887f106e649043798f29060647e419685b71f9d0c36895904f005a0c8403887f1169a0c3419183d313590c8e03887f1169a0dcc02f92410de626ac794830323f22c9c4d485b70baa47d2186c93311c613cc02f83a50f1e119449a844d125e0c344984321a4d60c8c01683510642254453c833f0de6112a190c351064601c401687f106e60c8419f86f30f1e0c9434d912b0312045c204846d14e910261cd838d17e90c861a8832322560c8449e838f12a90c8e016832308120d4219fc14706e601c4794833e88130dcc895878f08121bcc20a8419073628aa20cca7b071a2fca20ad12b209e0dcc0c48117064a1a6c3c784090de644ac03887f1082a0e345b2441594ee1c3452e4409828e01c419fc33f06050d460168351081244ac82789a4881300b4895904f07a713cc21d80710fe21e3c26f435180be26041cb8958864744ac191840906430dcc01681850a3a) (q (ReplayFast.packedGroup 6 0x92c5148199124a2e8c02f8f290a96267c5be808508ca2e22125c09b03ce2e6a117c09b1736014c0f38151229e28a428e8b5f072a0e345d39083169907ce02987d28333026c12e8b9a832f075c514819915f9026e57e809b1452065c1c88b5e81372bf404d8b6f03330dfc8b541078aaa041a097c457058601943b0409b833204bc01081d71452400c0b7809b03ae28a457e916b07162d7a097cba503ae28a48b58925133e2e8c09783251fe21a6c33f82a71725075e0cb8b5f07222bf20ccc02100ae41ec514819716be06645a6923517262c145d284d701a9066683d8a29032e0e345af4197890645445b74183819a053a0b1c01309ea02343e240bb84d238ba045c01300a605440c481231e6d006e00d8b7320f628b490d8ba880ab0dc402b401b80360cd45a8907b017628b200dcb0100362d4483d83971459006e009889309fe408405a80550036058202ac055154213fc5c08ba50b724084580907b145a008402b81231702133c39f8b8c810f004c01080b509450156010805705b20d640458025010e08bc02a85a521b613fc0828b970f9620bc40a40878116008416c8359004a3c342ac85551602021c0eb90db16c647ac46283931759021e1ac802105b2022c012805b172d015604582d923fe2e5a012c22d21d2089200dc013112601d404090188027004c0f98055078200947f1827d05463762009c24b1daa09f4447801300360a040c2816f010d015602a8cf704fa00941e186ff16921bea09dc02100ae065c1d8807881ab0d9c02640558276015442d827d004a0f047f18cf900ae035415882af10390356012805508ce3364381816280ab15a42ad8ed50c1200941e08013078a3f8c0c190e7089a1c0c447856d0ab61a242b185cd04fa1bfc7818d4d00aa035427087b30a7607643dc85c11f86066445d88d91196230c7eb8305205622ba0ccc3c11dee15dc12385b5116a207c1e48199059202847338ed304e63aba06ac5210a46233202aced504fa015441088b90512234416488d301aa15b42ad86890dfe3b4c2b485630c1209dc14081830fd61e1c781428984fa234c06a88b9004a0f0467c8f2700ae216c157816384fa15b42ad86890512058c76942898df6196435b427d8042092e0f985690ab6182476a41f3804a0f041e28467085d079e0b7815083971b9c352834c832f00840f98056830700941e083c522c9058e32e864b03cd05460298184829f092c1448056827700941e083c5029d03ce26b80f2824f0a2c062805682430dec213409b86de46ac14a91b280af048402b8ac1013641ec4ff8381158a0dbc14e405795a2048404d907b06c2015c09d8acf158a13841b79235158620cc026409b82a225dc5618acf024e2b04801809b13fd049e0938ad3071a0b4a0a8c15100ae0484568836f158a0d844bb84e30f1640d43e1877b02c60eaa0a8c12702a22b4c090836f158a072c560837f15790546090836f007e2afc562412182a241ec090415184fa14cc0cb81750d8a054491e91d70bd22b3c1818ad103062a2c0c48241045720448b841838306015a0a8c9ff02a22b020cbc22b13fd060e0c49235022e27f456441118de204420a8c397157904864bb812715a60b540908175068a054491e818323ae3d642f481970616122c243430b95a21a344198d61224a27fa181c13b15890b56567812102a2049c16a8303007e3f2450182d5060600fc0e5815086070b54562812102a2049c409890d032e084447842d5a2a20486090822b81362b0a090c12102a1072e7ef89fe82a305445604183834e069442b86c506b905461158ac5063a04bc02b84e305aa05bc0c181170396054216ac9ff04560e0456242cd8a56043a0e5c7310f76072a115c12715a608ac1668ad501360b52166c2cd05ab2b3c56082d393fe015c2718fed09822b4481a8ff10f76154c56442cd84560a761c68ac284fb049c569422b95a22b3c02b84e3206a1eec3989025022e1cd4560420b85b640120e5d03515a1058e485868f157904f644a83c120cd049e897812115820e6455e4121a00627fa05ac47b10ce003403a8fc704f9015e565805315a2048456285c5159e015c3428525024e045c05a86970f3e456c27d831b0b760ed41ab8abd073a0e648b58a00824f0dd4565412182422b3a05ac0b515a5048605a8127065640f409e8adf024205d45658057016a2b440298a031f92060c20b8ada827b40f45658057016a2b44029837b1fae280c401816f0f4a476c0c1412792ee084483d89fe816b2b2c05a8ac5024e04ee567821113fd049e02f8053058e05bc7ef81830eca045c0938add06ee2b62093cad100ae449c8c887a115aa1ffc7eb4121870a2af205acacb15a24904379868d1066386a04dc391157901be80d86fa80d3115c271843f1e8d015e56480571eae11e4485405782c6171404d924112ee2b142758ad1065601a42da845f00ae0b2427283f90d9e1912034c4eb158a019c04d83eb00d203740378733140101be029840d058e01bc646409b87d601a406e8ad100a6026c4bb8067016a2bb4501829d158a103490f8c8c816b026c566829d207a2b1204dcad10b6a117c04d897f0d2e11fc55e409b95a213ac21d809b15ce1a5c05a880b088a2af204dc5b505de2af2034c4eb15a2084456292410b8a01a40b1843b013616d40908067010a415c56b412192fe) (ReplayFast.packedGroup 6 0x1d7c42a402381f601d400a810122a2008402b80fd047a016c012875f102a008401180570f8e1e5207dc01301f6040400f8fc7024a108c08480b5890202d2084c101024604948a8802100ae002c15084331ed20f6c43e881481f7004c080801f1f8e05fc0918125023e008416f805f0212108c150882921ce03ec2654101802621b400f816100ea4062030c01324ca419c0108057030a4544545851d02e63cdc8c584cb02c604cc25e90e701f20182040c10d0102052c09a814b027604340ec8021148e055459c81011dae07d4663410183b204040b5414b82aa052c09d810d010204040ec802100ae059c0ad83b302d712bc09d8475158d059e0ec815f80422cd20adc1d9047607bc0ef8269194a38d40f681d31c45055608081d90baa173c040802124ee04ec086805702aa03147cb847501fd055601081011fc1052e09d810d010204040ec802100ae05541d98a4709b2052c12b82691c5e328c72481d303d238820aac02100ae351c13782691e020334730413b821a2ac40098081021a03ec09d81550ce201d424a81a31f3606120aac13b020200840ad414b83b234dc67e8d2b04a207740f281d31a1104ee0108057021a075c0408021099904de009817a822b123c08a81f703f2330208ad0431c99043604083ad0202017c0408021075a0764523813a8213004c00f85190a3a3e1486180f90086009c05783530bd50206010808103b204540668101066a04341d7810900ae09242f186d50c120dbc0c0816b10950456040810d075e008402b82870202020419a810d00420ebc08481d900ae3d847bc88a1037a06dc0a585550a5a07c458282bb197639cc0f68eca82130764084410d8202076408681098baa0234084410d821a076401081b5021a02040ec8021156217242af80fc821b0764010818302a902061da8013003e0764010887b0202014c02b83bb001604340ed915120ce20547ae855f08660a8407e808107b605ac44588c50ded0436080800b07760764010887b0042015c8a888151eba10c415085d68203043408a813702020b7c0108155828a015a09bc10105be0764010815f00ad040616f81d90042015c08a8167022a0b7c010805702020ee208ac36f05be008402b8115026e0ebc0aa831082d715542ab8243002a07520aac02105be076402b8c4102bd04de16f81d9004204dc6208182826f0b7c0108057026e1f1c0a24137804212cc02b4115822a076416f825a822b00840ec8a4705be076c240802103b2291c00f90a9047e04542c185d322024264043411585be008440a8056821b004c00f84ff246a02d2080c4b30bc6196420940db87d61742049c27516422942005c36f0042002c7f085e30126015c1b080db050604da06dc0210ace024c720800b1fc2178c02b8361030205bc09b887f01a30c3c4278459143901ae4518b528017036c010805700160c54049400b81a200842b3836f00be3cec7b580cd0b1e0a0c0118227001600f41168609030242742ee85e102de10bc226802100ae17c404d8aeb0202295c08688030f7e01ac67d899a821b0d8436b91b116c90406860810081a300842b380d11e760a0c113811481a300842b3836f1c82036c02f805700a61ea408682fb02aa2d2c8e580d1022905561b7805316ba2e841ca838f144e400c5a541158042159c8ce805701b6017c3f980530fe903968d38fc905ea0d7a06dc36f04f5024e1b780210126017c18880568127017c36e802100ae05ac6ec405f8042128c2b38191233a017c066858f050649dc1018ab30f6a17841b78093030204540b7830f049500e62c0803903ee0fc48d681ae80bf064402f80210ace46741d8805700a603942f18fe101b635145ca8b9d175205541b78b60832300842b381912376089c3048f3b0bc603920c8c48b076200842b38057050608c410684bb0982127c5c3819106de47ac8e5824b8762036c6a288a4841b144c20286090bc60832118c2830daa03961d882ad0042015c6778da504a60392115cd471cc2094c7534227891212a208ac337022906b642f81ac83e738cc1348d1883df07bc1288aa683df395c12b8d0283bf077c72b8d0304de398a0efc1df12263bca0efc26b03bd078e6d282511b8d077e1348d4883af07bc2d541cd9be609bc67241a7950a372a0c9c36f0042064a049c5110301008e14189f31ed5007e00f8877004621cc049837d1135024e0118873039a20fc049837710dd008e0d38022839b084444641a7834a069c1af889b07063f2443741bfa256015a0ccc7492061024e35281a3034e050418c4023911a084441f401f8ad6024c0cc83af0aba0ec401081a10346007c3048653044e078c423401f802615ac011809303320ebc008801f0aba15bc0e683b10042015c0d281a1034e21d41fd82fb10dd0666009856b0046024c0df83ad0022007c2ae856f039a066443741bf8342068c0df88a7108d06fe03f83ba8333068c0d382fc8127024c01080570ad606940d0855d0c120312049c02100ae06940d0889301260b7c0a240938be6205c010805710b20ac40d281a10022068c00c8367046239a47158e8505b6211c0df81dd03be21bc7488093195d065e7ae85eb045608f204dc1d7049628a202fcb9301362e6c0eb8a29032e267c02f8ba7174a07cc8b58ba3022e0c948ad419783ae41ec514405f81362e6c0cb8b6f0de6)))) (q (q (ReplayFast.packedGroup 6 0x1384038413180aa28b450e86bd021a014c5138361145605fc7dc410d81e6014c0868a2681e7014c51380f3145e04c40128a2a826303cc5178a2d01aa014c513836f143a1af42918361246a0cd409c801b144a23d426b8a2b18a60ca440181170f7e059433484f508ba2882079c0d500a6289c1b78a1d004228b409892350222006c512809b01e623d2098c053144e2564271836f143a00845168361202e17dc04d86f1140a023c33540d580a6289c06a8131021b04345154131945a03544ac8a1b00a6289c5158131034e026c0bb88f50cfe3fc451086831449069e50d80d512b20c940298a270a46138c0d383610bee0ffc33391a91442106c51240d59436035450f837f140903560d38a2d00a6289c0e78a2509ae0dbc50e8a0901a9073e0e7836f1439073e5168053144e0d8435e9099145619f47dc41a79436008450f80550f0505fe33e9099141105de16f8a1b06de287435e801b12b2014c5138361004228ac3848325034e0362086c10d16e6050e9248a2c821b04341738994821b0094086852300a6050c50f803f1236483c3628af302a70e5c5a18fab0d4a48f4284806f16d1050e10892430f861dec1b0832b0756050c02a82af1409050e1088115894e2812086c69916e90096270805306c21b6c34b80250df630b407b86b9206a03643db87bb0f860e242f888050f561dec4ac8a5f21721acc1d5860b0b5e18d41568665013500961b780210db613840868959145a287492180d50f7619f4504878d0e62009447a8fe501ce2882086c36f14660dbc36d84e106c21ae4921839502a61eec4c9867d22fe1e3439880251fca24640738b5681ef494451640cd80aa0dbc0668b7115e6092c48d8fc90679033602a82af15fe3f241088a0481970acc15f8af2801f003c010915104c9003e00781150286032c01080cd02de043480191730302002400581d3080210d42aa903301ee1fba066c02103a205dc066843282ef008428d82490301050e01082d901f2074421a842f0b1e108493641158342050c0ca811f00824242007c115001e11ec0bf8102822b045416e81d1001e11ec21a867101fd050e0bb905c822b11ec081800f822a003c3a78240801f04540a1800f039e11ec0e88434839f163c0d7816c8287045406380cb08f6068401380450482048e0668434822b04540a181b10342031c08f8f14822b05b416e847b162a00f408240fb8aee0fd40ff40af82de27dc00f853508f6060407d810d0202031c21180af10220d4c91f40fb82de060400f847b022a041401d80fa822b007c091816f030245c44fb80dd0c5a0b7c0bf82dd049209fc12381570cae192c4b78fc90676073c115803b00860452115c01f01f504561158115089e3b846988e791d2e330476d885c822b08ac08a8281079631cc652825319610a067518d3f04a63962123c17f05ba091a13fc17f05ba196c123d0ef044e05bc0c0824910a9055612381548277091c09d4197848e065a13ec2471f150186123806084f7091c8c54143848e050a08ec247058d015e08e805684f31c3c02b417d82fa015a13bc247148d00860108056811f091c0474275848e128a139c8df00ad02de05b805682af091c0ab426b91ba015a132c2471151096e123848680e7091c03940c9848e0322126c24723c9092e123868e8493091c3af4243848e46e2120cd8d00ad08fe1239276847b091c7ec423b848e49e2118c2470bd508be67c8056845b316402b4227848e445a106d23700ad07de1238a5883eb091c1f641f1848e1f1a0f7c247188507a6123860c83cb091c7ac40cd848e03320edc2470f950756123917883a7091c78641d1848e3d820dec5ff00ad06e613f8056836306c402b41b784f2015a0dac27300ad06ce13b8056835f091c0dc41a3848e0b820c8c24705c5063e12382e48307091c11e417f85ae015a0bdc2d100ad05b6302805682d7091c1214169851a015a0b3c60700ad058e0d9805682c30a1402b415b859e015a072c56101c9055692c8469083e05542ef80c882ab496423490011512130a0a5ccdd04ca33a20a3c7cd060104ee0da8182826b008479586170481043600f810c8027004c1f740b3802602ca099c0130bf9048e0098714823f004c847410d80261e02084c01307a10406009911a81f7004c1f040b580263f1a043c013201d02060098f3680fb004c2b840278026009a011c023004a454480188a280eb21e480f8255031d017e010829f030a14440b9806102d2097402f904680c306241f68f3b0af9017e0108057028a0ecc39d4025a2a2008c0128a1d07262812012d15100460e548d14023975a09745d0802300362692011c0230a4644e43dc8fc30f6e1ce409691510042015c5b2816d236208bc0c682df0172496a011c01322a2006c0108057003e28bc29a878102de400c8b9868d0e1642c40c091d3032e3b8c6978e950762093475d401b80360ce4011401b8036020454f401b804a02040a3802100ae008c18d801f0a3e006c54e813d0bee2a64333919106c214aa012c01f00260b7c83380b48047004c0808123003e008c7ff8023004a0054080812322a2008411e814f0042015c7b5918a804b0404092807500fa0054011801f023e045c8a8808100420b6416f823d148e049c043856700c20bdc0e888c524cd008e08091510042015c07d801500460b6416f805f047a) (q (ReplayFast.packedGroup 6 0x85464840c3870e283a04ec0dd01862f040fd8a4a810b0fac06e80d7010a0e2406180cd073a0272042c3eb22c203640428453019a0da46bf40d9980a0e1459840cfa2761bd447390cb0359015e23b83a5001a44ec37a80dd01ae239c02989d700ae026403a80cf0b96038406c8369181903663168d711b0235d4328865b1b0a360c2fc82551ad2085410180d9033635aa070c2bd04962c7206ccc7f04b231e206ac14f03ea051202bcc0d01aa0da402b811713420b1451540d587d6275c06e80d71afe254c22983871659033e5fc8b23070e305a066c9c1130e26f44dd86b90d2e140204ec09d1415032e06580cd18f635cc6b6821904a23592066c0cd1ade31f412882151acd0336109821f18ee094463c40cb9aea31fc10f8d78818f410461f40af9e723e644ab409d963624440428b18811f05b421a400da4ae13c412e84eb1bca11dc02980990346453c006808f04f502660298a8b04d5023e0e8812280eb089c23b843102ae495c27884eb0019003e007807519a203bc6a9407581d21c8a037c06f02ba098c12f406f82ba37341348d9680d709340db40559be633941348d9c805b0fac04c40258cee47aa007cdcf19ca03846ac400b8016014c5ce800b00a6003c5b680250422289a012c00b00a6003c5b6900316960dfc57d401b96ba0de457d400f8016014c1b78b5d001e171c513400f8016014c1b78b5d20062bec1c58b4a8017006c04e8b71013a006c0078b750016007c1b08b7324861ae43db80d91f72201458b90ad0c160094066817900aa17dc579809b10a20f8c5b44025803602745b98361001e2dd435c8fb9031641e4012400f813a006c007891b0016014c3628af3005a03345b9852302a5018e2848b68805b027400d8af3013a006c007891b001601541258053005a42ec7f386ff00de193c3288b6908ae373a016c4d11e29003e00d809d005a003c04e801b00163f2433d400f813a006c007802d812a0332007c0af0016015400780cd019e0a42007c01b013a002c5b9852302ea003c89c8f17132a2a5c5b5400f8136006c005809d00aa2dcc0658af3047a05d43de87df072e2d0c91e860b001e31245b5845508062da200dc36f0015003e04d8b73029a11540aa8b68801701ac5b0806316c6003c92187bb0e62006c066900320f63fb43848b411326064c0958325001601d448c401b80c600840358b6316c2490c3de87df0f761cc43dc8fc30f6e1ce4007801f06c2006c4c9812d00162464016809b0bee036427e850b22fe06343118b5708b60aaa016c06300d62d8400786f100422d8c92187bb0e62006c4c9812d0016246416f8dd90f6e1ce41b08af1005a03642f8802904ca0982005c02116c641140058a930de20b6c3838dd88037018c0358b63001e006c48c800b02221162005c02106c2002a035c06300d6023c2c380f28017026c16085f7079a002c3a1408f80d6018c0108ba906c241ec4d0819309c6023a03ac021235e002c455406b801e018c03a80cd200641ec7f687090326044c03584931bb5023e014901680eb01ac1c88b0080d7018c270800f00420d8480b85f70052026c378808e801f018c1b0800f01e601ac03a80c717562eb427080231256490c02687bb0cfa42c43c687311fca48d45c180e70839031e03a8063001e0e54079407580d6018c007836116c22d8c5b280250d7248d48bf8fb880d7018c00780f3063e018c00780e501e5003e031802100a614d4801816f20f61c2403580af0dee002c0078181032e01d2035d003228e018c010836100d62d8c5b286b901aa0362035c06320f6400c384802106c201ac8e9892b24220ac4581406ba0060e3c0354063813a2d5408480cd12de0274031842916e9018e04e8b7116e641ec4ca84e106c2490c02687bb162e1e34398810d16ce203454a806308b6117404d80af1235018e83d899502de007c0a4813f00c6246c0ad89f7030203f40638100821b41ec4ca84ed0aa63f7c5a14109813a483a072c38d22d9027604e80e5019a0e1457f40e5813a039457f8fdf06fe2d3a072c0e5013a2d841be8baa81cb03947e48b5306fe2c0a072c09d070628c204ec10d026204e4072809d06c2046c85087c30ef60eac15a816f02122bc209cc0e5013a0d8408d813121421f0c3bd83ab056a0ddc8018aee826305bc0848b6306f22c02084c11b06c2027427080e50332026c00f8055057a0eac3bc87bf21422b849258b8108ae04245c6411b81ca0274086907b0262264c02a811b134504c6086907b109103961d0813101ca033401f819e81cb039483d809d20061c246f783a100a602bc37f40e581ca24ac09c8fdf122d04e60988377123104c610880cd20f6015404e83a100a63f24384850d1bde0a4437f86471ca6079445540e5813a0e8402986db01ca0844066907b1f921c2428640e587060e241be80cd20062d0204ec32b021a41ec04e80e51349027608683a120f63f7c04e410d84220332072c387130103560c98028819f46cc0f280cf01c903360b284b101e6014c06a813112de0d845138a2d143e28ac086817f00e228bc7d5923d00de288c0668a050c1604e49218fb90f6e1f0c28387930ef61fec21e83ab144223d418d880882cb03cc02980d5026225bc1b08a27145a287c515810d02fe01c45178fab247a033437f86470ca21a9427081390d620c6c189881880e3) (ReplayFast.packedGroup 6 0x35e1eb83df04d2393473386ab1cc1033651e81f304ae0944680407180e200a41db40858016008a014c02100520ec406680bc8053008406680d7042a036460083b10766033406b80d901c2080c10a821703b2008407280e704b222ac6d8804b00420e84014808481cf036401083b1019a2a92072c0cd01b2219401040e1842e00844328021154a008412c8e08810b0bfc197808481b30ec40628b15004100a606c81d500420e840148deb180236c44328e091c260bfc025859b05320cc43a881c881b300a48e140d78762057a066c3b100be0082065cf1d07ba047a062c0410311030e0c481850076020205dc58f008206ba05cc7010dd500e65c8803904ae094467e40ab81020612039c227046202ac0c140698a3a02f403981d6807302ec68a401b8036008403480b9001600e205cc01b004202e40fa80c18016062205fc1f5031102e6034801b0042002c6e440a98016075a04ac00b00dd01c600583b480d3006c01080638016017e8a7826503e2075a01cc0c50b7e057432d873a8037006c02f801b00e22d0c0318a1f1fbe006c0388b4300c6287c83d89950282005401c8b75032a02e404a806916d1025600d807116862dc40318a1f02822dd40ca80b920f6265400a803916e6490c3db87c3100a1ca414b90ad0c32182c3638b6680d318540344063802a006c031839d16e9018e00d801500721a945b9852307222d54362924700c501c600d801500e20e5c50f407180362dc483d801b0072265433f8b670d062dac7f88b7280bf00345b640398036017c0678a1f012a00e202fc03905be0084005805f077a01fc09d87fc80bf002c378805e807300e4032c0cf11e900e600d891b001600e44958065002a0e4448c40658de205d43628fad236e0d6c842801d026900e61ce8014803700e400d8065015224aa032c0c1003630840618065017e006c0608211145e28b40bf83a300e1030e03280c1017e006c61084e1042228bc516817f098d019605f853700360e8437d80c1001603dc6fc8369018614341a1817b00ca3762061ca0702f61e72060c01b20f6030406180a91755030e00d80a92111030605f80c1002a006c1c38bad1756490c3e1877b1faa08ba060c01b002a03041c38b8e8183005415a907b017e006c1c38457018209b44d280c30756138c17587c30e52186400d8b83074202fc29b86fb175a0da40bd84731d8d030e4d28b8f1546138c09740bf801a006c5d080a9870e005201cc039009b05d401fc00b030900e601c803f0036033c090403f86fa00e61d080cf143a00fc5b0401b801602fc00d80391f921c240264039801a00e4054401b8072003400d40bf801a00e483d80a9944e08445ce408f86d20d8c5b14065856a0052026c6c51e3a0e9c26885788073033c29b80c2802b02a457d801504ba243a00ac01500422bcc0328af100720ddc577403980ca2bc400a802115e600e44c0907b06f6281201cc08f15ea2c0400a802115e600e457d90a10f761cc43c6806515e2138c1b2804d08ba2bfc09f8b06811f00e457d801501ba023a032c0bf15de01947e48a04817f00e457d80bf002a008457984e300162c0485087bb0e620b32032c03900ca2bea01cc00b229e00540108af303ce00e4502408b801602f200ac0150016018405e402381aa062200ac0dd0016089c00a8afb0046022c0f882650862015c11d81de8117005457d80cd01950056005914f030605cc00a826503e21ec400f808b032e061a066c0a915f63f2408e907515de2c0c1c18af2817f03344c040a980ca033c502408f81522be41e790f3011d02a606691370046002c0c481171302138c57987310f42043c577808f078e0f3c57c85210931023e0548473011d02a60118981121e2bcc04d849108c23c443db87bd0fbe302457b80bf0a062c0c0548fdf140902fe48780b9017e431c50240cf801645ca066d07b0197019450240a98046032c57940658046033201cc37b15e1008e005802322e62812011c02315fe00e48a88af08073008404d80a91601008e0118b030de200840058b011bf20d9c5788f2b110a182c30f890f084a2bda011c39b15de2bfc36d80390046243a01cc039072a2bc201cc0cf150600e418d83351302019424d8523160100e657f80cf150600840059005076e19843318b0124861eec3989145130249a413b868d244a2be46d18ded1c1a381401c85c2819f0ccc10540cd95e603341c08aee819b4934065c5370316030c1d0821106f6416c5b040c381860e141088afe8187030c51540c7801637e2061c14324861ee42e0801f00160e8408a8a05018648f44e18faf05da186c0638a250a56449a063d1d70d8a05d4299848b03ee0f5404740c386fe286a057c2530e8d027689e8074813300c407d408583d62aba03ac14502c1015e2598168801b379402b800d04ba246a02bc25d00ae00343018c5680af0034473892a801b079c006913b08ee41a432386b4801b01d4006805701ba035c23b8099010a2c7c59786f50a8a36242298b248133239c23b8c0f184a1bd42a28d8908a63062042c075001a3794614407591ce003407b405781ba031c50b400d8132015c23b83a5001a44ec37a80dd01ae239c0298075019e021404e896d14a2299450c806706560af406080ca813b021406e80d70d721a5c04e82bd06d2030c2298d7f1d7a02bc32d80671666))) (q (q (ReplayFast.packedGroup 6 0x2b66ea8c9701d633aa055c309060d02a6643886101da337204cc0dd02a1024e207818a81170444039407989ea05fa039c0730126067a039cf5b0242067a037c521212901b60d080c50155013e0af842e809343b401f4031851e0052010c2b706d5002e0248021009e022c018800b018e11e403640318042013c2f1803124dd01b62f1808b08ea05fc08a814901f9008607380210281013e01080a8809304ec018c021024600c4024866300f1012601080310246022c005866100f100c6045803102450086045812300920084018c65d0cae002a010c08b024604ec010823f001500862268123055a06a402485f1004209c43ae87db017e052c09a804b011604bc01880dd01f201cc037813301320fd40f6806d0e261f3402786408043048c05f8049015a00840458123001602f409d80f9021102f60bf847502f902b605f808b01be0194056800b017a038e23a817e817b022c09240ad809201be0108122809302fc0a5808b015a048c037800b00360494024812f024e04a40be80dd01f20d1c152812c809305f406e80f90216218c3b8871b009202f407181ed11f1012643187710e3601240ec8178821701cc0998135054a042a056c123015a05ac091414b82463d940a581230406022c0bc81ef0cba002a0b5c21702f1054600d817c8117022c20080a881170544200808a80d316d403441518036048c0be81230856319c07f413b82fa048a098c41102fd048e08e813b0109045608a812307ea04c209dc243017504ae239817e824b02fc03483f50255026609780990265042605e83f5025902b633080c6813b006c04e80c1015a06440b78109024a1a340cc8e1a821302740d38dee801f040c0078064813b02740b5818c81fb19640c3409d8176030404e804d03b604ea04ec09d018a01d205dc0fd02e102b60a88517017605d4297851d021202b20b8c97d00c9017e3b1805e8213030406281191f02031400485951f3e014a05dc17502e6030418b80c5017606bc0848144811f021c0b8400b881e002c0bf4029811e00a2002c39f0eda1c140e181c10aa2001411c418b87ea05fa032c9270316084403241cb803606420e4c125018106ee7e48708835b13c40bf416d84ba079c475405f82da01fa010c02100bd00a601080288223008408841a780420c9a049c0210125068e01081ca833f008484d419b804221a20ccc021162d065e0108b68832b008458d419380422ffa0c8c0210dfd063e0108b54831b00841a1418b8042246a0c4c0211329061e01086fc830b008450f40f781ee33ba046c08d02fd0246048817e83031e3c0bf40af8b6602ba0bfc17f019e28820bfc181070a05fc1c08b0882ff06140bf8b82830b06045bf82111fbe28820bfc17f0301060e08b820c830300845b3417f870e2bd20bec021151d05ee06281ba82f300840c841778a3a00fa0b8c01b0ded028e03180a280430134010400b80160fca08ec00b0239014e0058052819b002c066416f80162222056c00b015902ae00580aa8073002c01c40c38016030a02ac00b00a905ae0058ab081ab002c06a40c580160312086c00b021905a600590d2826f002c09b4165801607320b0c00b0e31057e0058a8a82bb002c8eb4157801609e20aac00b02f9054e0058272829f002c3cd414d8016193205bc00b016d052e0058aa48293002c12d409d801602720a2c00b029d050e005834a8283002c2df413f801615f209dc00b0459015e00580568273002c2c941358016341a099c00b1a6d04c60058c60825f002c699412d801635f2095c00b1be104a60058ee6824f002c73d41238016317a08fc00b024d04560058c3a821f002c628410180160d6a073c00b19c1038e0058d6a817f002c64640bd80163602039c00b19a5008e00583548043008c039800b0042044c2fb8e151bf202fc0f881e280e7008c005829f18aa2d8c0108073002a22c400580bf0179035e1378efa8137241404d40b9801637ca03ac00b00e9028e005873a812f0d2417f81148107166c7af8705168e421a03fc0230df100067ce875b0e42027c21c80e301620004051407187d61282037c00b1bed01ae00587ac80d3002c6fa406184322eda020c0411075017e07381b8801300240874053831204a40c2400980a60a7c00480210a5e06240c2914f03a601a2004c0530012018401040098aae025c00f85550ab20024099858b0b06008c2a584650c420084794809b04ba014c02f80d700fe12bc0c787e680bf00845d58b8b0c1e017c05c4009804601ac041868d0b2e006c004406b87b20402004c02301063ca402985d5001201c2014cb5506ce2dca011c0290042002c011800b004200a408e806f030a453c0b9806a823b04746fb8dd304c633a208ec11d04de052a08ecdcd04ce338208dcd5b1abe18bc6ae40978de6025a01ac0350af617ea08ac2990469044e00d809a8203014c0808188822343041a640ad82c202b402b410f80361f82086d265015504262ab816a81f7358c0718cee81e7398471181ed194902e67328ead04a6352a04bc0f301f6008402980b90106152404b81e9001212fc09386e703a2430a079c00d0042014c2a48097097e03cc2c786eb03d202f2080c43702e2054207dc05300e103de12b8dc681e749b413e86c30dc903a628b87ed0101039e10b819081cb07f416540e18a2e00fa06cc2210e55) (ReplayFast.packedGroup 6 0x861a28026800f004c0038000802f00a42888517008601c40849099093a007c040801701fe00940164015837a071a003c0070027004c05e8015002603ca00ac01301fa033c01183c7002a14cc2878627011606440198c68802b008c00a80130856033c0028021023e00fc28e81750c56022a010c0f901fa064470580208047004c095401581c6004e00d8015085606fc06780128043311461e80df1895004e0398005023e05a40c88012802b10ac00a81228027069479082450aae004a00ac0050042079c23285af022600541778197070a288a010c11f03ce119408981bf029e05b408d805100d2275a002c0050181005e02d802915c6023c00b8680800b01b42ca804500461d3c070906d093a01340678177004210ac0028121028a054c0454005807e14440bb80cf009a068402a8005036a015c028814c80b306440884057805227d4571816d0bde0096012808f0d01015606781a1040e0184074802501a10086011806d007e41b407981130e9e43b40dc805508be008202ac07700c900d601a802880a300a400a8391004f05640c240238046165402280270e9e06840e48109021a024403d82130009008e3a780450b2a068406281210212008a023c08700fd00ce0c18032808300ec0744039819a00e4319806a806b06241b289a2806722fc037809a800f001c027402f803600060c88000804f01e42778108801f151c007845f0359008e04680e300c900760ca8365165d001e00480c11eae010c0294005800a00340234005804e0274002802f022600d400e80ad0082001c05d81610046051408e840b014e058c0d88033189e14bc35a80bd1102168c2d080b300972b8c069403381d618c467440238226163c36e802301d60b24019842b0096440444080bc809733b47cf8198804702140968022806b00bc01a80478036009a01ac5430859009e0c8842c804736d46d487d119b900760208007013a00bc05d8161008e163c324827d036206dc2168051085600740d68190803b19242ee8443003a189c0258f6f0c42169c098401d804600a400e810f0692313200ec443002e009c00e8034804f0cdc17b80270cf202944034017866e005c02e805905e202ac4b94051817619242c7827d0bba110c085852f0a8601b4070805f15c5012e37086e3022a1c440804047805e02ec2218007013a051408e8d0d0362032c70540418176016c0368006806703ac31a8ce6800f02ec04a8157012a06fa002c005006602ec04e800500ea029c02b8c87017e31ac131802f18ca016c05681570fae3f247c48c930c6a044a002cc87017e31ac131802f017606c402381b7190a02840028c930082320c6328205015a1804149863505521d54072400598d6321c05f8263008e06dc64280a1033a00bc096821b0412180464183a9051e0014056859d0bb608dc3ab8705038a070c00382f9191210ac647804b0cda19d43e4857f1931012e05f82f3068a1d9a002c6550176110c2ee8f6f0db60d2417f8004808f32540a28c87005e02ec023854f025e02b2023cc95190e04a464940419926321c05f8c6b04c600bc09681b7190a0a3c050859b04c602ec0b081130c6a02b4221834900521504119875705f21c140aa8d13008e009c01ad1a701a500ce04e8c83190e02fc6358263005e02ec0968075045232042a78113015a0ae42ce81ab0e821f340e28047013a089464380bb00ea029c06080bf18d6098c0b080b50fae06ec0ab402f801e04cc05480f100c9000600780011bb200bc0778cee805f0004015c16100ca040c02880c2800300d400d80011936012467780ff0056319c6e380f7014204840dc80b11b4a1c7c38e802f0e2e383c2c1820f1b661b640a3804b165638642cf80da800300d4007815f086233bc07a8d63013e19c46d280a3006606cc0588dc70e3e1c740008e191c4e36cc14d808305d2383c0ee859f01b237ba01ac00f019e33bc07d816901da326c02887d68063220413a8120801f381c00d800f1b7e02e4018819b030d00c61a4815d005100860078dbf0172008412b8ce4804300840188215001e36fc0dc8e030bb2339405080b90182046470286cf006a1d3c6fd4031804206e4701800f1b7e02e464880411bce0154700803104021d3c1018dad0096025a02ac021042e05ea020c0550062010406040558042084c3a740319c0232440498dfa804304dc6e7809d001e36fc10380311b59003e6728113026a367402a8049036604b46e7800f02ae06ac3a2876b068a02e40108014826b18b409c81b5036e373c09b8e03013a087409a413982ca1b74701413790c2019209ac639118104ce6358c8716520192097c631022502a60548064805b1fb4016412d83b20272094c6370225008e0a180230053063c0678b6104222872005c0290015049e0918f570a8e10c421781ad02ce010c08440dd81ba349a085c0dd0215034e06e80d2820b037441a4065820a019207fc0ff00c9040e081806481c7038c032408d811a0192092c47b00c9048e23c80648243056c032407780ee019207ac0f500c9001614c8004812f096404b40e98a2203a207bc0f7018d01be26b806e8107078404140cb834a032a08ac139026d04460d1807282170fac242410987d60f6a07ec46302fd03e6203817e81e70f3c0bf40e786d2002a062c13d00c90226079824f03f2022205ec47102fd)) (q (ReplayFast.packedGroup 4 0x6c08281d90226003400b82150446005400540178036005c00e8007001213ac029401d800e00342a44017800600ec01e8016801b006c003800d0a86011c01f80410181006e003800903ce119405e800d0a5e000c0098001003e006c2a1813f009a03040b480e102ce06f40148117008e012c0a68021006a00dc03387590039006e02680070012079c23280bd0002382c0a691f30069005e05b8074802b000c009813f009a05a48e7400b9c1e36946e380af19dd001e0e58005809a05dc06781108007000404c80c100c60352000c00102ee0134067812502460162000c049005600040028003003600c4015801b02f2006c0af8007085d00060af8001003610bc026800b000d0006000802b0036044c338803f02be01340b9842f239e00e400340058b1a013a001c181005d000600d800303020002001c02b0036000c20f9069085e17742c680c9000a04840d9803f0182013400b40038056006c2b281070ac20014001859f1062179c03e4005803600fc060815f21da09f409340038396013c00d81070aca000c01f80c1009a030c0b990ed1e4201dc2ee80168007013c00d81070226031c00a8cc91df235042d985b9000609f406b4003800a000c3b48e5a802b013c015801b0226114422d8c1f0326039c00a8121000a189455a85a90111) (ReplayFast.packedGroup 1 0x1408981cb0002003c00180130002001c05e800900360034008800b037a108421940118006004c0b3813e801b006400880dc8017000400380bd0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24541 : (runProg 6 (evenMask 217) (s24541,get4 s24541 0) p24541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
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
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h31 h64 h70 h78 h80 h87 h90 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u95 := (R u31 Z1572 31)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24541 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3877,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1009,Z5218,Z1009,Z1009⟩,⟨Z1863,(R Z5771 u124 124),Z1863,Z1863⟩,⟨(R u102 Z2772 102),(R (R Z7383 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z178,(R (R Z4445 u26 26) u90 90),Z178,Z178⟩,⟨Z1136,(R Z5324 u124 124),Z1136,Z1136⟩,⟨Z2094,(R (R Z6764 u16 16) u80 80),Z2094,Z2094⟩,⟨Z2949,Z7567,Z2949,Z2949⟩⟩,⟨⟨(R Z402 u70 70),(R Z4782 u126 126),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u31 Z1371 31),(R (R (R (R Z5519 u26 26) u87 87) u90 90) u126 126),(R u31 Z1371 31),(R u31 Z1371 31)⟩,⟨(R u45 Z2306 45),(R Z6943 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3317,(R Z7845 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R (R (R Z4966 u26 26) u87 87) u90 90),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨(R u31 Z1578 31),(R (R (R Z5623 u26 26) u90 90) u126 126),(R u31 Z1578 31),(R u31 Z1578 31)⟩,⟨(R u49 Z2532 49),Z7140,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4032,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1033,(R (R Z5238 u26 26) u90 90),Z1033,Z1033⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5846,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2834,Z7406,Z2834,Z2834⟩⟩,⟨⟨(R u1 Z200 1),Z4492,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u31 Z1163 31),(R (R (R Z5350 u26 26) u90 90) u126 126),(R u31 Z1163 31),(R u31 Z1163 31)⟩,⟨Z2201,Z6784,Z2201,Z2201⟩,⟨(R u107 Z3041 107),(R Z7604 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4832 u26 26) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1421,(R Z5550 u87 87),Z1421,Z1421⟩,⟨(R u45 Z2330 45),(R Z6973 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3378⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4988 u26 26) u90 90) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1625,(R (R Z5646 u26 26) u90 90),Z1625,Z1625⟩,⟨(R u113 Z2603 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4204 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1091 u87 87),Z5263,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2021,(R Z6068 u70 70),Z2021,Z2021⟩,⟨(R Z2864 u64 64),Z7432,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z310,Z4604,Z310,Z310⟩,⟨Z1217,(R (R Z5431 u26 26) u90 90),Z1217,Z1217⟩,⟨(R u107 Z2230 107),(R Z6847 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3143 109),Z7656,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4865 u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z5587 u26 26) u90 90),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7026 u64 64) u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3488⟩,⟨⟨Z957,Z5020,Z957,Z957⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5704,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2653,(R (R Z7327 u16 16) u80 80),Z2653,Z2653⟩,Z3763⟩⟩,⟨⟨⟨Z139,(R Z4384 u87 87),Z139,Z139⟩,⟨Z1108,(R Z5295 u124 124),Z1108,Z1108⟩,⟨Z2069,Z6582,Z2069,Z2069⟩,⟨Z2884,(R Z7482 u64 64),Z2884,Z2884⟩⟩,⟨⟨Z356,(R (R Z4738 u26 26) u90 90),Z356,Z356⟩,⟨(R Z1248 u87 87),Z5477,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u43 Z2248 43),(R (R (R Z6923 u16 16) u70 70) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3239,(R Z7767 u64 64),Z3239,Z3239⟩⟩,⟨⟨(R Z612 u80 80),Z4928,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1519,(R (R (R Z5605 u26 26) u90 90) u124 124),Z1519,Z1519⟩,⟨(R u113 Z2512 113),(R (R Z7066 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3553⟩,⟨⟨Z993,(R Z5049 u126 126),Z993,Z993⟩,⟨Z1807,(R Z5740 u124 124),Z1807,Z1807⟩,⟨(R u113 Z2713 113),(R (R Z7349 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1019,(R Z5224 u87 87),Z1019,Z1019⟩,⟨Z1882,Z5778,Z1882,Z1882⟩,⟨(R Z2782 u126 126),(R (R Z7388 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z183,(R (R Z4450 u26 26) u90 90),Z183,Z183⟩,⟨(R Z1145 u70 70),(R Z5331 u87 87),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6768 u16 16) u80 80),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7574,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4799 u87 87),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1390,(R Z5523 u87 87),Z1390,Z1390⟩,⟨(R u45 Z2310 45),(R Z6954 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3327⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(R Z4970 u87 87),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110)⟩,⟨(R u31 Z1582 31),(R (R Z5634 u26 26) u90 90),(R u31 Z1582 31),(R u31 Z1582 31)⟩,⟨(R u113 Z2552 113),(R Z7162 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3642⟩⟩,⟨⟨⟨Z35,Z4048,Z35,Z35⟩,⟨Z1038,(R (R Z5243 u26 26) u90 90),Z1038,Z1038⟩,⟨(R u102 Z1972 102),(R Z5854 u124 124),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2838 u87 87),Z7413,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u65 Z233 65),Z4516,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1167,Z5363,Z1167,Z1167⟩,⟨(R Z2206 u110 110),Z6796,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3061,(R Z7629 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R Z509 u90 90),(R (R (R Z4836 u26 26) u90 90) u126 126),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1431,(R Z5566 u87 87),Z1431,Z1431⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6981 u64 64) u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3399⟩,⟨⟨Z883,Z4993,Z883,Z883⟩,⟨Z1636,(R (R (R (R Z5650 u26 26) u90 90) u124 124) u126 126),Z1636,Z1636⟩,⟨(R u113 Z2614 113),(R (R Z7308 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4268,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1096,Z5268,Z1096,Z1096⟩,⟨Z2044,(R (R Z6108 u16 16) u80 80),Z2044,Z2044⟩,⟨Z2869,Z7448,Z2869,Z2869⟩⟩,⟨⟨Z330,Z4676,Z330,Z330⟩,⟨Z1221,(R (R Z5437 u26 26) u90 90),Z1221,Z1221⟩,⟨(R u107 Z2236 107),(R Z6873 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3151 109),Z7680,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z573,(R Z4874 u126 126),Z573,Z573⟩,⟨(R u31 Z1468 31),(R (R Z5592 u26 26) u90 90),(R u31 Z1468 31),(R u31 Z1468 31)⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R Z7033 u64 64) u70 70),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3496⟩,⟨⟨Z962,(R Z5027 u126 126),Z962,Z962⟩,⟨(R Z1754 u38 38),Z5710,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2667,(R (R Z7332 u16 16) u80 80),Z2667,Z2667⟩,Z3769⟩⟩,⟨⟨⟨Z160,(R (R Z4414 u87 87) u126 126),Z160,Z160⟩,⟨Z1112,Z5299,Z1112,Z1112⟩,⟨(R u102 Z2079 102),(R Z6708 u64 64),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2891,Z7492,Z2891,Z2891⟩⟩,⟨⟨Z363,Z4745,Z363,Z363⟩,⟨(R Z1252 u87 87),Z5498,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u43 Z2252 43),(R (R (R Z6928 u16 16) u70 70) u80 80),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3261 u95 95),Z7782,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4934 u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1534,(R (R Z5610 u26 26) u90 90),Z1534,Z1534⟩,⟨(R u113 Z2516 113),Z7073,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3601⟩,⟨⟨Z997,(R Z5055 u124 124),Z997,Z997⟩,⟨Z1833,(R Z5745 u126 126),Z1833,Z1833⟩,⟨(R u113 Z2720 113),(R (R Z7357 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3976,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1025,(R Z5229 u87 87),Z1025,Z1025⟩,⟨Z1887,Z5802,Z1887,Z1887⟩,⟨Z2796,(R (R Z7392 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z187,(R (R (R Z4461 u26 26) u90 90) u126 126),Z187,Z187⟩,⟨(R u31 Z1150 31),(R (R Z5340 u26 26) u90 90),(R u31 Z1150 31),(R u31 Z1150 31)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6773 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7588,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4816 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1408 u95 95),(R Z5532 u87 87),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u109 Z2321 109),(R Z6962 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3339⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R (R Z4979 u26 26) u90 90),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨(R u31 Z1586 31),(R (R Z5638 u26 26) u90 90),(R u31 Z1586 31),(R u31 Z1586 31)⟩,⟨(R u113 Z2556 113),(R (R Z7184 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4080,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1044,Z5247,Z1044,Z1044⟩,⟨(R (R u102 (R Z1993 u70 70) 102) u110 110),(R Z5864 u126 126),(R (R u102 (R Z1993 u70 70) 102) u110 110),(R (R u102 (R Z1993 u70 70) 102) u110 110)⟩,⟨Z2844,Z7419,Z2844,Z2844⟩⟩,⟨⟨(R Z268 u14 14),(R Z4548 u126 126),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1204,Z5381,Z1204,Z1204⟩,⟨(R u43 Z2222 43),(R Z6817 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3075 u64 64),Z7636,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u43 Z531 43),Z4842,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1435 u26 26),(R Z5571 u87 87),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7000 u64 64) u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3434⟩,⟨⟨Z921,Z5006,Z921,Z921⟩,⟨Z1666,Z5658,Z1666,Z1666⟩,⟨Z2633,(R (R Z7316 u16 16) u80 80),Z2633,Z2633⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4318 u26 26) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1100,Z5276,Z1100,Z1100⟩,⟨Z2055,(R (R Z6260 u16 16) u80 80),Z2055,Z2055⟩,⟨Z2875,Z7456,Z2875,Z2875⟩⟩,⟨⟨(R Z347 u87 87),Z4696,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1240,(R (R (R Z5441 u26 26) u90 90) u126 126),Z1240,Z1240⟩,⟨(R u107 Z2240 107),(R (R (R Z6885 u16 16) u70 70) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3179 u64 64),Z7685,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4901 u124 124) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1500,(R (R (R Z5596 u26 26) u90 90) u126 126),Z1500,Z1500⟩,⟨(R u49 Z2495 49),(R (R Z7054 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3503⟩,⟨⟨(R Z984 u87 87),Z5041,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u102 Z1769 102),Z5718,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨Z2677,(R (R Z7338 u16 16) u80 80),Z2677,Z2677⟩,Z3794⟩⟩,⟨⟨⟨Z166,(R (R Z4424 u26 26) u90 90),Z166,Z166⟩,⟨Z1121,(R Z5305 u126 126),Z1121,Z1121⟩,⟨(R u102 Z2086 102),(R Z6726 u70 70),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u113 Z2921 113),Z7510,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z372,Z4769,Z372,Z372⟩,⟨(R Z1301 u90 90),(R (R (R Z5510 u26 26) u87 87) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2273 107),(R Z6933 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3299,(R Z7790 u64 64),Z3299,Z3299⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4939 u26 26) u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u78 Z1553 78),(R (R (R Z5614 u26 26) u90 90) u124 124),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u113 Z2521 113),Z7098,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3613⟩,⟨⟨Z1001,Z5196,Z1001,Z1001⟩,⟨Z1849,(R (R Z5750 u124 124) u126 126),Z1849,Z1849⟩,⟨Z2734,(R (R Z7363 u16 16) u80 80),Z2734,Z2734⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4000 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1029,(R Z5234 u87 87),Z1029,Z1029⟩,⟨(R u45 Z1904 45),(R Z5816 u126 126),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2816,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2816,Z2816⟩⟩,⟨⟨Z191,(R (R Z4465 u26 26) u90 90),Z191,Z191⟩,⟨(R u31 Z1159 31),(R (R Z5346 u26 26) u90 90),(R u31 Z1159 31),(R u31 Z1159 31)⟩,⟨Z2177,(R (R Z6777 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u43 Z3007 43),Z7599,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z463,(R (R Z4827 u26 26) u90 90),Z463,Z463⟩,⟨(R Z1412 u95 95),(R Z5542 u87 87),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u109 Z2325 109),(R Z6968 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3357⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4984 u26 26) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u31 Z1590 31),(R (R Z5642 u26 26) u90 90),(R u31 Z1590 31),(R u31 Z1590 31)⟩,⟨(R u49 Z2576 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4116 u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1068,(R Z5256 u126 126),Z1068,Z1068⟩,⟨Z2006,(R (R Z5966 u16 16) u80 80),Z2006,Z2006⟩,⟨Z2856,Z7424,Z2856,Z2856⟩⟩,⟨⟨Z300,Z4572,Z300,Z300⟩,⟨Z1211,(R Z5410 u126 126),Z1211,Z1211⟩,⟨(R u107 Z2226 107),Z6827,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u45 Z3108 45),Z7648,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u107 Z548 107),Z4855,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1456,(R Z5580 u87 87),Z1456,Z1456⟩,⟨(R Z2456 u64 64),(R Z7005 u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3460⟩,⟨⟨Z932,Z5011,Z932,Z932⟩,⟨(R (R Z1675 u80 80) u95 95),(R Z5677 u124 124),(R (R Z1675 u80 80) u95 95),(R (R Z1675 u80 80) u95 95)⟩,⟨Z2647,(R (R Z7322 u16 16) u80 80),Z2647,Z2647⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4370 u26 26) u87 87) u90 90),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1104,(R Z5282 u124 124),Z1104,Z1104⟩,⟨Z2059,Z6336,Z2059,Z2059⟩,⟨Z2880,(R Z7473 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R Z351 u87 87),(R Z4716 u126 126),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1244,(R Z5451 u124 124),Z1244,Z1244⟩,⟨(R u43 Z2244 43),(R (R (R Z6918 u16 16) u70 70) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3184 u64 64),(R Z7740 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z593,(R (R Z4924 u26 26) u90 90),Z593,Z593⟩,⟨(R Z1515 u95 95),(R (R Z5601 u26 26) u90 90),(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨(R u113 Z2508 113),(R (R Z7062 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3522⟩,⟨⟨Z989,(R Z5045 u126 126),Z989,Z989⟩,⟨(R u102 Z1776 102),(R Z5735 u124 124),(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u49 Z2688 49),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3826⟩⟩,⟨⟨⟨Z174,(R (R Z4432 u26 26) u90 90),Z174,Z174⟩,⟨Z1128,(R (R Z5310 u124 124) u126 126),Z1128,Z1128⟩,⟨(R u102 Z2090 102),Z6735,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R u113 Z2937 113),(R Z7530 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z389,Z4774,Z389,Z389⟩,⟨Z1360,(R (R (R Z5515 u26 26) u87 87) u90 90),Z1360,Z1360⟩,⟨(R u45 Z2298 45),(R Z6937 u70 70),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7836 u64 64),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R u109 Z660 109),Z4954,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u31 Z1574 31),(R (R Z5619 u26 26) u90 90),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u49 Z2526 49),Z7128,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3618⟩,⟨⟨Z1005,(R Z5205 u124 124),Z1005,Z1005⟩,⟨Z1858,(R Z5758 u124 124),Z1858,Z1858⟩,⟨Z2752,(R (R (R Z7369 u16 16) u64 64) u80 80),Z2752,Z2752⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1016,Z5221,Z1016,Z1016⟩,⟨Z1867,(R Z5772 u126 126),Z1867,Z1867⟩,⟨Z2773,(R (R Z7384 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z179,(R (R Z4446 u26 26) u90 90),Z179,Z179⟩,⟨Z1139,(R (R (R Z5327 u26 26) u87 87) u90 90),Z1139,Z1139⟩,⟨Z2095,(R (R Z6765 u16 16) u80 80),Z2095,Z2095⟩,⟨Z2957,Z7568,Z2957,Z2957⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z4783,(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1384,(R (R (R Z5520 u26 26) u87 87) u90 90),Z1384,Z1384⟩,⟨(R u45 Z2307 45),(R (R Z6945 u64 64) u70 70),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3319,(R Z7848 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R Z4967 u87 87),(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R u31 Z1579 31),(R (R Z5624 u26 26) u90 90),(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨(R u113 Z2549 113),Z7141,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1034,(R (R Z5240 u26 26) u90 90),Z1034,Z1034⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z5851 u124 124),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R Z2835 u87 87),(R Z7410 u64 64),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4508 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1164,(R (R Z5351 u26 26) u90 90),Z1164,Z1164⟩,⟨(R Z2202 u110 110),Z6788,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u107 Z3042 107),(R Z7617 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4833 u26 26) u90 90),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1422,(R (R Z5556 u87 87) u124 124),Z1422,Z1422⟩,⟨(R u45 Z2332 45),(R Z6977 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3388⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4989 u26 26) u90 90) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u31 Z1626 31),(R (R (R Z5647 u26 26) u90 90) u124 124),(R u31 Z1626 31),(R u31 Z1626 31)⟩,⟨(R u113 Z2604 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4246 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1093,Z5264,Z1093,Z1093⟩,⟨Z2032,(R Z6088 u70 70),Z2032,Z2032⟩,⟨(R Z2865 u64 64),(R Z7433 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z320,Z4608,Z320,Z320⟩,⟨Z1218,(R (R Z5432 u26 26) u90 90),Z1218,Z1218⟩,⟨(R u107 Z2232 107),Z6849,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3145 109),(R Z7659 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4866 u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z5588 u26 26) u90 90),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨Z2478,(R Z7027 u70 70),Z2478,Z2478⟩,Z3491⟩,⟨⟨Z958,Z5022,Z958,Z958⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5706 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2654,(R (R Z7328 u16 16) u80 80),Z2654,Z2654⟩,Z3764⟩⟩,⟨⟨⟨Z141,(R Z4400 u87 87),Z141,Z141⟩,⟨Z1109,(R Z5296 u126 126),Z1109,Z1109⟩,⟨(R u102 Z2076 102),Z6588,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2886,(R Z7485 u64 64),Z2886,Z2886⟩⟩,⟨⟨Z357,Z4739,Z357,Z357⟩,⟨(R Z1249 u87 87),(R Z5478 u124 124),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u43 Z2249 43),(R (R (R Z6925 u16 16) u70 70) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3242,(R Z7768 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R Z613 u80 80),Z4930,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1521,(R (R (R Z5606 u26 26) u90 90) u126 126),Z1521,Z1521⟩,⟨(R u113 Z2513 113),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3572⟩,⟨⟨Z994,(R Z5051 u124 124),Z994,Z994⟩,⟨(R u107 Z1815 107),Z5742,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2714 113),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1020,(R Z5225 u87 87),Z1020,Z1020⟩,⟨Z1884,(R (R Z5786 u124 124) u126 126),Z1884,Z1884⟩,⟨Z2787,(R (R Z7389 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z184,(R (R Z4452 u26 26) u90 90),Z184,Z184⟩,⟨(R Z1146 u70 70),(R Z5334 u87 87),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6769 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7576,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4800 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1394,(R Z5527 u87 87),Z1394,Z1394⟩,⟨(R u45 Z2311 45),(R Z6959 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3328⟩,⟨⟨Z724,(R Z4972 u87 87),Z724,Z724⟩,⟨(R u31 Z1583 31),(R (R (R Z5635 u26 26) u90 90) u124 124),(R u31 Z1583 31),(R u31 Z1583 31)⟩,⟨(R u113 Z2553 113),(R Z7172 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4070 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1039,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1039,Z1039⟩,⟨(R u102 Z1981 102),(R Z5858 u126 126),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R Z2839 u87 87),Z7414,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z237 65),Z4520,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u31 Z1168 31),Z5367,(R u31 Z1168 31),(R u31 Z1168 31)⟩,⟨(R u43 Z2212 43),Z6801,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3067,Z7630,Z3067,Z3067⟩⟩,⟨⟨Z512,(R (R Z4837 u26 26) u90 90),Z512,Z512⟩,⟨Z1432,(R Z5567 u87 87),Z1432,Z1432⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6996 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3412⟩,⟨⟨(R Z904 u26 26),(R Z4999 u124 124),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R (R Z5651 u26 26) u90 90) u124 124),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2616 113),(R (R Z7310 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4280,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1097,Z5270,Z1097,Z1097⟩,⟨Z2048,(R Z6166 u64 64),Z2048,Z2048⟩,⟨Z2870,Z7449,Z2870,Z2870⟩⟩,⟨⟨Z331,Z4680,Z331,Z331⟩,⟨Z1223,(R (R Z5438 u26 26) u90 90),Z1223,Z1223⟩,⟨(R u107 Z2237 107),Z6876,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3153 u126 126),(R Z7681 u64 64),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z579,Z4894,Z579,Z579⟩,⟨Z1471,(R (R Z5593 u26 26) u90 90),Z1471,Z1471⟩,⟨(R (R Z2485 u80 80) u110 110),(R (R Z7035 u64 64) u70 70),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3498⟩,⟨⟨Z970,Z5028,Z970,Z970⟩,⟨Z1755,Z5711,Z1755,Z1755⟩,⟨Z2673,(R (R Z7333 u16 16) u80 80),Z2673,Z2673⟩,Z3773⟩⟩,⟨⟨⟨Z161,(R (R Z4416 u87 87) u126 126),Z161,Z161⟩,⟨Z1113,(R Z5300 u124 124),Z1113,Z1113⟩,⟨Z2080,(R (R (R Z6715 u16 16) u70 70) u80 80),Z2080,Z2080⟩,⟨Z2892,Z7502,Z2892,Z2892⟩⟩,⟨⟨Z365,Z4747,Z365,Z365⟩,⟨(R Z1278 u26 26),(R Z5503 u124 124),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2269 107),(R (R (R Z6929 u16 16) u70 70) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3262 u95 95),Z7783,(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩,⟨⟨Z618,(R Z4935 u126 126),Z618,Z618⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R Z5611 u26 26) u90 90),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u113 Z2517 113),Z7086,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3602⟩,⟨⟨Z998,(R Z5056 u126 126),Z998,Z998⟩,⟨Z1837,(R Z5747 u124 124),Z1837,Z1837⟩,⟨(R u113 Z2725 113),(R (R Z7358 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3990,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1026,(R Z5230 u87 87),Z1026,Z1026⟩,⟨Z1888,Z5806,Z1888,Z1888⟩,⟨Z2797,(R (R Z7393 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨Z188,(R (R (R Z4462 u26 26) u90 90) u126 126),Z188,Z188⟩,⟨Z1152,(R (R Z5341 u26 26) u90 90),Z1152,Z1152⟩,⟨Z2155,(R (R Z6774 u16 16) u80 80),Z2155,Z2155⟩,⟨Z2999,Z7593,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z446 65),(R Z4817 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1409 u95 95),(R Z5537 u87 87),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u109 Z2322 109),(R Z6965 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3351⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R (R Z4980 u26 26) u90 90),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨(R u31 Z1587 31),(R (R Z5639 u26 26) u90 90),(R u31 Z1587 31),(R u31 Z1587 31)⟩,⟨(R u113 Z2557 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4100,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1063,Z5248,Z1063,Z1063⟩,⟨(R (R u102 (R Z1994 u70 70) 102) u110 110),(R Z5870 u124 124),(R (R u102 (R Z1994 u70 70) 102) u110 110),(R (R u102 (R Z1994 u70 70) 102) u110 110)⟩,⟨Z2846,Z7420,Z2846,Z2846⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z4552,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1205,Z5384,Z1205,Z1205⟩,⟨(R u43 Z2223 43),Z6819,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3077 u64 64),Z7639,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4846 u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1444,(R Z5573 u87 87),Z1444,Z1444⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7002 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3436⟩,⟨⟨Z922,Z5008,Z922,Z922⟩,⟨Z1669,(R Z5661 u126 126),Z1669,Z1669⟩,⟨Z2640,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2640,Z2640⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4320 u26 26) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1101,Z5278,Z1101,Z1101⟩,⟨Z2056,(R (R Z6269 u16 16) u80 80),Z2056,Z2056⟩,⟨Z2877,Z7457,Z2877,Z2877⟩⟩,⟨⟨Z348,(R Z4700 u124 124),Z348,Z348⟩,⟨Z1241,(R (R Z5442 u26 26) u90 90),Z1241,Z1241⟩,⟨(R u107 Z2241 107),(R Z6892 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3180 u64 64),(R Z7687 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z589,(R Z4902 u124 124),Z589,Z589⟩,⟨Z1501,(R (R Z5597 u26 26) u90 90),Z1501,Z1501⟩,⟨(R u49 Z2505 49),(R (R Z7056 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3517⟩,⟨⟨(R Z985 u87 87),Z5042,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1772,Z5720,Z1772,Z1772⟩,⟨(R Z2678 u124 124),(R (R Z7339 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3799⟩⟩,⟨⟨⟨Z167,(R (R Z4426 u26 26) u90 90),Z167,Z167⟩,⟨Z1122,(R Z5307 u124 124),Z1122,Z1122⟩,⟨(R u102 Z2087 102),(R (R Z6730 u64 64) u70 70),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R u113 Z2924 113),(R Z7511 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4770 u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1302 u90 90),(R (R (R Z5511 u26 26) u87 87) u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2275 107),(R Z6934 u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3300,(R Z7793 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4946,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u78 Z1559 78),(R (R (R Z5615 u26 26) u90 90) u126 126),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨Z2522,Z7108,Z2522,Z2522⟩,Z3614⟩,⟨⟨Z1002,Z5197,Z1002,Z1002⟩,⟨Z1850,(R Z5751 u124 124),Z1850,Z1850⟩,⟨Z2736,(R (R Z7364 u16 16) u80 80),Z2736,Z2736⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4004,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1030,(R (R Z5235 u26 26) u90 90),Z1030,Z1030⟩,⟨(R u45 Z1905 45),Z5839,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2818,(R (R (R Z7397 u16 16) u64 64) u80 80),Z2818,Z2818⟩⟩,⟨⟨Z192,(R (R Z4466 u26 26) u90 90),Z192,Z192⟩,⟨Z1160,(R (R Z5347 u26 26) u90 90),Z1160,Z1160⟩,⟨Z2178,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2178,Z2178⟩,⟨(R u43 Z3009 43),Z7600,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z474,(R (R Z4828 u26 26) u90 90),Z474,Z474⟩,⟨Z1413,(R Z5544 u87 87),Z1413,Z1413⟩,⟨(R u109 Z2326 109),(R (R Z6970 u64 64) u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3359⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4985 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u31 Z1591 31),(R (R Z5643 u26 26) u90 90),(R u31 Z1591 31),(R u31 Z1591 31)⟩,⟨(R u49 Z2579 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4120,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,Z5257,Z1076,Z1076⟩,⟨Z2017,Z5994,Z2017,Z2017⟩,⟨Z2859,Z7425,Z2859,Z2859⟩⟩,⟨⟨Z304,Z4576,Z304,Z304⟩,⟨Z1214,(R Z5417 u126 126),Z1214,Z1214⟩,⟨(R u107 Z2227 107),(R Z6828 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u45 Z3113 45),Z7650,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4856 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1460 u90 90),(R (R Z5582 u87 87) u126 126),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R Z2457 u16 16),(R Z7006 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3463⟩,⟨⟨(R Z933 u90 90),Z5012,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R Z1676 u80 80) u95 95),Z5679,(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨Z2648,(R (R Z7323 u16 16) u80 80),Z2648,Z2648⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4372 u26 26) u87 87) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1105,(R Z5283 u126 126),Z1105,Z1105⟩,⟨Z2066,(R Z6348 u64 64),Z2066,Z2066⟩,⟨Z2881,(R Z7478 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R Z352 u87 87),Z4720,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1245,Z5453,Z1245,Z1245⟩,⟨(R u43 Z2245 43),(R (R (R Z6919 u16 16) u70 70) u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3211,(R Z7753 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z594,Z4925,Z594,Z594⟩,⟨(R Z1516 u95 95),(R (R Z5602 u26 26) u90 90),(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R u113 Z2509 113),(R (R Z7063 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3524⟩,⟨⟨Z990,Z5046,Z990,Z990⟩,⟨Z1781,(R Z5736 u126 126),Z1781,Z1781⟩,⟨(R u49 Z2694 49),(R (R Z7343 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3827⟩⟩,⟨⟨⟨Z175,(R (R Z4434 u26 26) u90 90),Z175,Z175⟩,⟨Z1130,(R Z5311 u124 124),Z1130,Z1130⟩,⟨(R u102 Z2091 102),Z6736,(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2942,Z7532,Z2942,Z2942⟩⟩,⟨⟨Z398,Z4775,Z398,Z398⟩,⟨(R u31 Z1361 31),(R (R (R Z5516 u26 26) u87 87) u90 90),(R u31 Z1361 31),(R u31 Z1361 31)⟩,⟨(R u45 Z2299 45),(R Z6940 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7839 u64 64),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u109 Z663 109),Z4959,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u31 Z1575 31),(R (R Z5620 u26 26) u90 90),(R u31 Z1575 31),(R u31 Z1575 31)⟩,⟨(R u49 Z2528 49),(R Z7136 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3619⟩,⟨⟨Z1006,(R Z5206 u126 126),Z1006,Z1006⟩,⟨Z1859,(R Z5759 u126 126),Z1859,Z1859⟩,⟨(R Z2759 u38 38),(R (R Z7377 u16 16) u80 80),(R Z2759 u38 38),(R Z2759 u38 38)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3880,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1017,(R (R (R Z5222 u26 26) u87 87) u90 90),Z1017,Z1017⟩,⟨Z1875,Z5773,Z1875,Z1875⟩,⟨(R u102 Z2776 102),(R (R Z7386 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z180,(R (R Z4447 u26 26) u90 90),Z180,Z180⟩,⟨(R Z1142 u70 70),(R Z5328 u87 87),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z2100,(R (R Z6766 u16 16) u80 80),Z2100,Z2100⟩,⟨Z2958,Z7569,Z2958,Z2958⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R Z4785 u87 87),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1388,(R Z5521 u87 87),Z1388,Z1388⟩,⟨(R u45 Z2308 45),(R Z6947 u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3322,(R Z7851 u64 64),Z3322,Z3322⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R Z4968 u87 87),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110)⟩,⟨(R u31 Z1580 31),(R (R Z5632 u26 26) u90 90),(R u31 Z1580 31),(R u31 Z1580 31)⟩,⟨(R u113 Z2550 113),Z7142,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4042 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1036,(R (R Z5241 u26 26) u90 90),Z1036,Z1036⟩,⟨(R u109 Z1930 109),(R Z5852 u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2836 u87 87),Z7411,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z231 65),Z4512,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u31 Z1165 31),Z5352,(R u31 Z1165 31),(R u31 Z1165 31)⟩,⟨(R Z2203 u110 110),(R Z6792 u64 64),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u107 Z3044 107),Z7625,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4834 u26 26) u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1423,(R (R Z5557 u87 87) u126 126),Z1423,Z1423⟩,⟨(R u45 Z2335 45),(R Z6978 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3392⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4990 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u31 Z1627 31),(R (R (R Z5648 u26 26) u90 90) u126 126),(R u31 Z1627 31),(R u31 Z1627 31)⟩,⟨(R u113 Z2605 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4248 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1094 u87 87),(R Z5265 u124 124),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2041,(R (R Z6098 u64 64) u70 70),Z2041,Z2041⟩,⟨(R Z2866 u64 64),Z7440,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z323,(R Z4616 u126 126),Z323,Z323⟩,⟨Z1219,(R (R Z5433 u26 26) u90 90),Z1219,Z1219⟩,⟨(R u107 Z2233 107),Z6850,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3147 109),Z7671,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z559,Z4870,Z559,Z559⟩,⟨Z1466,(R (R Z5589 u26 26) u90 90),Z1466,Z1466⟩,⟨(R Z2482 u110 110),(R Z7029 u70 70),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3493⟩,⟨⟨Z959,Z5023,Z959,Z959⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5707 u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2661,(R (R Z7330 u16 16) u80 80),Z2661,Z2661⟩,Z3765⟩⟩,⟨⟨⟨Z158,(R Z4404 u87 87),Z158,Z158⟩,⟨Z1110,Z5297,Z1110,Z1110⟩,⟨(R u102 Z2077 102),(R Z6649 u64 64),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2888,(R Z7487 u64 64),Z2888,Z2888⟩⟩,⟨⟨Z359,Z4742,Z359,Z359⟩,⟨(R Z1250 u87 87),Z5480,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u43 Z2250 43),(R (R (R Z6926 u16 16) u70 70) u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3258,Z7776,Z3258,Z3258⟩⟩,⟨⟨(R Z614 u80 80),Z4931,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1523,(R (R Z5607 u26 26) u90 90),Z1523,Z1523⟩,⟨(R u113 Z2514 113),Z7070,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3585⟩,⟨⟨Z995,(R Z5052 u126 126),Z995,Z995⟩,⟨(R u107 Z1819 107),Z5743,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2718 113),(R (R Z7353 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1021,(R Z5226 u87 87),Z1021,Z1021⟩,⟨Z1885,(R Z5787 u124 124),Z1885,Z1885⟩,⟨Z2790,(R (R Z7390 u16 16) u80 80),Z2790,Z2790⟩⟩,⟨⟨Z185,(R (R (R Z4458 u26 26) u90 90) u124 124),Z185,Z185⟩,⟨(R Z1147 u70 70),(R (R Z5338 u87 87) u126 126),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6770 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7577 u64 64),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4812,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,(R (R Z5529 u87 87) u124 124),Z1395,Z1395⟩,⟨(R u45 Z2312 45),(R Z6960 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3335⟩,⟨⟨(R Z746 u16 16),(R Z4975 u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u31 Z1584 31),(R (R (R Z5636 u26 26) u90 90) u126 126),(R u31 Z1584 31),(R u31 Z1584 31)⟩,⟨(R u113 Z2554 113),(R (R Z7175 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4072 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1040,(R (R (R Z5245 u26 26) u90 90) u126 126),Z1040,Z1040⟩,⟨(R (R u102 Z1990 102) u110 110),Z5859,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2840,Z7417,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z239 65),Z4532,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1201,(R Z5371 u126 126),Z1201,Z1201⟩,⟨(R u43 Z2213 43),(R Z6805 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3073 u64 64),(R Z7631 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u43 Z519 43),Z4839,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1433,(R (R Z5569 u87 87) u124 124),Z1433,Z1433⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6997 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3432⟩,⟨⟨Z906,Z5001,Z906,Z906⟩,⟨Z1662,(R (R (R Z5652 u26 26) u90 90) u126 126),Z1662,Z1662⟩,⟨(R u113 Z2617 113),(R (R Z7314 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4296,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1098,(R Z5274 u124 124),Z1098,Z1098⟩,⟨Z2049,(R (R Z6244 u16 16) u80 80),Z2049,Z2049⟩,⟨Z2872,(R Z7452 u64 64),Z2872,Z2872⟩⟩,⟨⟨Z333,(R Z4688 u126 126),Z333,Z333⟩,⟨Z1238,(R (R Z5439 u26 26) u90 90),Z1238,Z1238⟩,⟨(R u107 Z2238 107),(R Z6877 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3163,Z7683,Z3163,Z3163⟩⟩,⟨⟨(R Z586 u16 16),(R Z4896 u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u31 Z1477 31),(R (R Z5594 u26 26) u90 90),(R u31 Z1477 31),(R u31 Z1477 31)⟩,⟨(R Z2486 u80 80),(R (R Z7036 u64 64) u70 70),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3500⟩,⟨⟨Z982,Z5038,Z982,Z982⟩,⟨(R Z1756 u38 38),Z5713,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R Z2675 u124 124),(R (R Z7334 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3774⟩⟩,⟨⟨⟨Z164,(R Z4420 u87 87),Z164,Z164⟩,⟨Z1114,Z5302,Z1114,Z1114⟩,⟨Z2081,(R Z6717 u70 70),Z2081,Z2081⟩,⟨Z2893,Z7505,Z2893,Z2893⟩⟩,⟨⟨Z366,(R Z4748 u124 124),Z366,Z366⟩,⟨Z1293,Z5505,Z1293,Z1293⟩,⟨(R u107 Z2270 107),(R (R (R Z6930 u16 16) u70 70) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3263 u95 95),Z7787,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u45 Z634 45),Z4936,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1547,(R (R Z5612 u26 26) u90 90),Z1547,Z1547⟩,⟨(R u113 Z2518 113),Z7095,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3609⟩,⟨⟨Z999,(R Z5194 u87 87),Z999,Z999⟩,⟨Z1843,(R Z5748 u126 126),Z1843,Z1843⟩,⟨(R u113 Z2726 113),(R (R Z7360 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3996 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1027,(R (R Z5232 u87 87) u124 124),Z1027,Z1027⟩,⟨Z1889,(R Z5812 u126 126),Z1889,Z1889⟩,⟨Z2807,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2807,Z2807⟩⟩,⟨⟨Z189,(R (R (R Z4463 u26 26) u90 90) u126 126),Z189,Z189⟩,⟨(R u31 Z1156 31),(R (R Z5342 u26 26) u90 90),(R u31 Z1156 31),(R u31 Z1156 31)⟩,⟨Z2175,(R (R Z6775 u16 16) u80 80),Z2175,Z2175⟩,⟨(R u43 Z3002 43),Z7595,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4824 u87 87) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1410,(R (R Z5539 u87 87) u124 124),Z1410,Z1410⟩,⟨(R u109 Z2323 109),(R Z6966 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3352⟩,⟨⟨(R (R Z775 u80 80) u95 95),(R (R Z4981 u26 26) u90 90),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨(R u31 Z1588 31),(R (R (R Z5640 u26 26) u90 90) u124 124),(R u31 Z1588 31),(R u31 Z1588 31)⟩,⟨(R u113 Z2558 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4108,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1064,Z5253,Z1064,Z1064⟩,⟨(R (R u102 (R Z1995 u70 70) 102) u110 110),(R Z5871 u126 126),(R (R u102 (R Z1995 u70 70) 102) u110 110),(R (R u102 (R Z1995 u70 70) 102) u110 110)⟩,⟨Z2847,(R Z7422 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z4556,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1209,Z5398,Z1209,Z1209⟩,⟨(R u43 Z2224 43),Z6824,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3078 u64 64),Z7641,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4848,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1445,(R Z5576 u87 87),Z1445,Z1445⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7003 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3437⟩,⟨⟨(R Z930 u90 90),(R Z5009 u124 124),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R Z1672 u80 80) u95 95),Z5663,(R (R Z1672 u80 80) u95 95),(R (R Z1672 u80 80) u95 95)⟩,⟨Z2645,(R (R Z7320 u16 16) u80 80),Z2645,Z2645⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4324,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1102,Z5279,Z1102,Z1102⟩,⟨Z2057,(R (R (R Z6292 u16 16) u64 64) u80 80),Z2057,Z2057⟩,⟨Z2878,Z7458,Z2878,Z2878⟩⟩,⟨⟨(R Z349 u87 87),(R Z4704 u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1242,Z5443,Z1242,Z1242⟩,⟨Z2242,(R (R (R Z6901 u16 16) u70 70) u80 80),Z2242,Z2242⟩,⟨(R Z3181 u64 64),(R Z7732 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4903 u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1513 u95 95),(R (R Z5598 u26 26) u90 90),(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R u113 Z2506 113),(R (R Z7058 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3519⟩,⟨⟨Z986,Z5043,Z986,Z986⟩,⟨(R u102 Z1774 102),(R Z5723 u126 126),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R Z2679 u124 124),(R (R Z7340 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3816⟩⟩,⟨⟨⟨Z172,(R (R Z4428 u26 26) u90 90),Z172,Z172⟩,⟨Z1123,(R Z5308 u126 126),Z1123,Z1123⟩,⟨(R u102 Z2088 102),(R (R Z6732 u16 16) u80 80),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R u113 Z2928 113),Z7526,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z385,(R (R Z4771 u26 26) u90 90),Z385,Z385⟩,⟨(R Z1304 u90 90),(R (R (R Z5512 u26 26) u87 87) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2277 107),(R Z6935 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3310,(R Z7796 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4950 u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z5616 u26 26) u90 90),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u49 Z2523 49),Z7109,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3615⟩,⟨⟨Z1003,Z5199,Z1003,Z1003⟩,⟨Z1853,(R Z5752 u126 126),Z1853,Z1853⟩,⟨Z2745,(R (R Z7365 u16 16) u80 80),Z2745,Z2745⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4012,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1031,(R (R Z5236 u26 26) u90 90),Z1031,Z1031⟩,⟨(R u45 Z1910 45),Z5842,(R u45 Z1910 45),(R u45 Z1910 45)⟩,⟨Z2819,Z7399,Z2819,Z2819⟩⟩,⟨⟨Z193,(R (R Z4468 u26 26) u90 90),Z193,Z193⟩,⟨Z1161,(R (R Z5348 u26 26) u90 90),Z1161,Z1161⟩,⟨Z2196,Z6779,Z2196,Z2196⟩,⟨(R u43 Z3018 43),Z7601,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4829 u26 26) u90 90),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1419,(R (R Z5548 u87 87) u124 124),Z1419,Z1419⟩,⟨(R u109 Z2327 109),(R Z6971 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3372⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4986 u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u31 Z1592 31),(R (R (R Z5644 u26 26) u90 90) u124 124),(R u31 Z1592 31),(R u31 Z1592 31)⟩,⟨(R u49 Z2588 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4200 u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1089 u87 87),Z5258,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2018,(R Z6026 u64 64),Z2018,Z2018⟩,⟨(R Z2861 u64 64),Z7429,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z308,(R Z4584 u126 126),Z308,Z308⟩,⟨Z1215,(R (R (R Z5418 u26 26) u87 87) u90 90),Z1215,Z1215⟩,⟨(R u107 Z2228 107),Z6843,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u45 Z3115 45),Z7654,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4857 u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R (R Z5584 u87 87) u124 124) u126 126),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7008 u64 64) u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3464⟩,⟨⟨(R Z934 u90 90),Z5014,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1677 u80 80),Z5692,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨Z2651,(R (R Z7325 u16 16) u80 80),Z2651,Z2651⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4376 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1106,Z5284,Z1106,Z1106⟩,⟨Z2067,(R Z6448 u64 64),Z2067,Z2067⟩,⟨Z2882,Z7479,Z2882,Z2882⟩⟩,⟨⟨Z353,(R Z4732 u126 126),Z353,Z353⟩,⟨Z1246,(R Z5461 u124 124),Z1246,Z1246⟩,⟨(R u43 Z2246 43),(R (R (R Z6920 u16 16) u70 70) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3232 u64 64),Z7761,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z605,Z4926,Z605,Z605⟩,⟨Z1517,(R (R Z5603 u26 26) u90 90),Z1517,Z1517⟩,⟨(R u113 Z2510 113),(R (R Z7064 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3528⟩,⟨⟨Z991,Z5047,Z991,Z991⟩,⟨Z1784,Z5738,Z1784,Z1784⟩,⟨(R u113 Z2708 113),(R (R Z7344 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3828⟩⟩,⟨⟨⟨Z176,(R (R Z4436 u26 26) u90 90),Z176,Z176⟩,⟨Z1132,(R Z5312 u126 126),Z1132,Z1132⟩,⟨Z2092,Z6738,Z2092,Z2092⟩,⟨Z2946,(R Z7560 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4780,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1362,(R (R (R Z5517 u26 26) u87 87) u90 90),Z1362,Z1362⟩,⟨(R u45 Z2300 45),(R Z6941 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3315 u124 124),(R Z7842 u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4963 u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u31 Z1576 31),(R (R Z5621 u26 26) u90 90),(R u31 Z1576 31),(R u31 Z1576 31)⟩,⟨(R u49 Z2529 49),Z7138,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3620⟩,⟨⟨Z1007,Z5207,Z1007,Z1007⟩,⟨Z1861,Z5760,Z1861,Z1861⟩,⟨(R u102 Z2763 102),(R (R Z7379 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3881,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1018,(R Z5223 u87 87),Z1018,Z1018⟩,⟨Z1876,(R Z5776 u124 124),Z1876,Z1876⟩,⟨(R u102 Z2779 102),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z181,(R (R Z4448 u26 26) u90 90),Z181,Z181⟩,⟨(R Z1144 u70 70),(R Z5329 u87 87),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6767 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2960,Z7571,Z2960,Z2960⟩⟩,⟨⟨Z406,Z4793,Z406,Z406⟩,⟨Z1389,(R Z5522 u87 87),Z1389,Z1389⟩,⟨(R u45 Z2309 45),(R Z6950 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3325,(R Z7852 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),(R Z4969 u87 87),(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨(R u31 Z1581 31),(R (R Z5633 u26 26) u90 90),(R u31 Z1581 31),(R u31 Z1581 31)⟩,⟨(R u113 Z2551 113),Z7161,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4044 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1037,(R (R Z5242 u26 26) u90 90),Z1037,Z1037⟩,⟨(R u102 Z1970 102),Z5853,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2837 u87 87),Z7412,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u65 Z232 65),Z4514,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u31 Z1166 31),Z5362,(R u31 Z1166 31),(R u31 Z1166 31)⟩,⟨(R Z2204 u110 110),Z6794,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u107 Z3045 107),(R Z7626 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u78 Z503 78),(R (R (R Z4835 u26 26) u90 90) u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1430,(R Z5558 u87 87),Z1430,Z1430⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6980 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3397⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4991,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u31 Z1630 31),(R (R Z5649 u26 26) u90 90),(R u31 Z1630 31),(R u31 Z1630 31)⟩,⟨(R u113 Z2613 113),(R (R Z7307 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3715⟩⟩,⟨⟨⟨Z88,(R (R Z4262 u26 26) u90 90),Z88,Z88⟩,⟨Z1095,(R Z5266 u126 126),Z1095,Z1095⟩,⟨Z2043,(R (R Z6100 u64 64) u70 70),Z2043,Z2043⟩,⟨Z2868,Z7444,Z2868,Z2868⟩⟩,⟨⟨Z328,Z4617,Z328,Z328⟩,⟨Z1220,(R (R Z5434 u26 26) u90 90),Z1220,Z1220⟩,⟨(R u107 Z2234 107),Z6851,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3150 109),(R Z7677 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z565,Z4872,Z565,Z565⟩,⟨(R u31 Z1467 31),(R (R Z5591 u26 26) u90 90),(R u31 Z1467 31),(R u31 Z1467 31)⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R Z7030 u64 64) u70 70),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3495⟩,⟨⟨Z960,Z5025,Z960,Z960⟩,⟨Z1731,Z5708,Z1731,Z1731⟩,⟨Z2666,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2666,Z2666⟩,Z3767⟩⟩,⟨⟨⟨Z159,(R Z4408 u87 87),Z159,Z159⟩,⟨Z1111,Z5298,Z1111,Z1111⟩,⟨(R u102 Z2078 102),(R Z6669 u64 64),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2889,(R Z7488 u64 64),Z2889,Z2889⟩⟩,⟨⟨Z360,Z4744,Z360,Z360⟩,⟨(R Z1251 u87 87),Z5493,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u43 Z2251 43),(R (R (R Z6927 u16 16) u70 70) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3260 u95 95),Z7777,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R Z616 u80 80),Z4933,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1528,(R (R Z5608 u26 26) u90 90),Z1528,Z1528⟩,⟨(R u113 Z2515 113),Z7072,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3598⟩,⟨⟨Z996,Z5053,Z996,Z996⟩,⟨(R u107 Z1827 107),(R Z5744 u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2719 113),(R (R Z7356 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1022,(R Z5228 u87 87),Z1022,Z1022⟩,⟨Z1886,(R Z5788 u126 126),Z1886,Z1886⟩,⟨Z2795,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2795,Z2795⟩⟩,⟨⟨Z186,(R (R (R Z4460 u26 26) u90 90) u124 124),Z186,Z186⟩,⟨Z1149,(R Z5339 u87 87),Z1149,Z1149⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6772 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7584,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4813 u26 26) u87 87) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1407 u95 95),(R (R Z5530 u87 87) u126 126),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u109 Z2320 109),(R Z6961 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3337⟩,⟨⟨(R Z772 u80 80),(R Z4978 u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u31 Z1585 31),(R (R Z5637 u26 26) u90 90),(R u31 Z1585 31),(R u31 Z1585 31)⟩,⟨(R u113 Z2555 113),(R (R Z7176 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4076,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1041,(R (R Z5246 u26 26) u90 90),Z1041,Z1041⟩,⟨(R (R u102 (R Z1991 u70 70) 102) u110 110),(R Z5861 u124 124),(R (R u102 (R Z1991 u70 70) 102) u110 110),(R (R u102 (R Z1991 u70 70) 102) u110 110)⟩,⟨Z2841,Z7418,Z2841,Z2841⟩⟩,⟨⟨(R Z244 u70 70),Z4540,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1203,Z5372,Z1203,Z1203⟩,⟨(R u43 Z2214 43),Z6809,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3074 u64 64),(R Z7632 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u43 Z522 43),Z4840,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1434 u26 26),(R (R Z5570 u87 87) u126 126),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6999 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3433⟩,⟨⟨(R Z907 u26 26),Z5005,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1664,Z5653,Z1664,Z1664⟩,⟨Z2628,(R (R Z7315 u16 16) u80 80),Z2628,Z2628⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4300,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1099,(R Z5275 u126 126),Z1099,Z1099⟩,⟨Z2054,(R (R Z6246 u16 16) u80 80),Z2054,Z2054⟩,⟨Z2874,Z7455,Z2874,Z2874⟩⟩,⟨⟨Z335,Z4692,Z335,Z335⟩,⟨Z1239,(R (R (R Z5440 u26 26) u90 90) u124 124),Z1239,Z1239⟩,⟨(R u107 Z2239 107),(R Z6883 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3176,(R Z7684 u64 64),Z3176,Z3176⟩⟩,⟨⟨(R Z587 u16 16),(R Z4899 u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1497,(R (R (R Z5595 u26 26) u90 90) u124 124),Z1497,Z1497⟩,⟨(R u49 Z2490 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3501⟩,⟨⟨(R Z983 u87 87),(R Z5040 u126 126),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u102 Z1768 102),(R Z5714 u124 124),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R Z2676 u124 124),(R (R Z7337 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3793⟩⟩,⟨⟨⟨Z165,(R (R Z4422 u26 26) u90 90),Z165,Z165⟩,⟨Z1115,Z5303,Z1115,Z1115⟩,⟨Z2084,(R Z6719 u70 70),Z2084,Z2084⟩,⟨(R u49 Z2902 49),Z7507,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z369,(R Z4749 u126 126),Z369,Z369⟩,⟨Z1296,(R (R (R Z5509 u26 26) u87 87) u90 90),Z1296,Z1296⟩,⟨(R u107 Z2272 107),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3298,Z7789,Z3298,Z3298⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4938 u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u78 Z1548 78),(R (R Z5613 u26 26) u90 90),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u113 Z2519 113),Z7097,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3610⟩,⟨⟨Z1000,(R (R Z5195 u26 26) u90 90),Z1000,Z1000⟩,⟨Z1847,Z5749,Z1847,Z1847⟩,⟨Z2731,(R (R (R Z7361 u16 16) u64 64) u80 80),Z2731,Z2731⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3998 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1028,(R (R Z5233 u87 87) u126 126),Z1028,Z1028⟩,⟨Z1890,(R Z5815 u124 124),Z1890,Z1890⟩,⟨Z2815,(R (R Z7395 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨Z190,(R (R (R Z4464 u26 26) u90 90) u126 126),Z190,Z190⟩,⟨(R u31 Z1157 31),(R (R Z5343 u26 26) u90 90),(R u31 Z1157 31),(R u31 Z1157 31)⟩,⟨Z2176,(R (R Z6776 u16 16) u80 80),Z2176,Z2176⟩,⟨(R u43 Z3005 43),(R Z7596 u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z459,(R (R Z4826 u26 26) u90 90),Z459,Z459⟩,⟨(R Z1411 u95 95),(R (R Z5540 u87 87) u126 126),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u109 Z2324 109),(R Z6967 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3353⟩,⟨⟨(R Z776 u95 95),(R (R Z4982 u26 26) u90 90),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u31 Z1589 31),(R (R (R Z5641 u26 26) u90 90) u126 126),(R u31 Z1589 31),(R u31 Z1589 31)⟩,⟨Z2574,(R (R Z7295 u16 16) u80 80),Z2574,Z2574⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4114 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1065,(R Z5255 u124 124),Z1065,Z1065⟩,⟨Z1996,(R (R Z5872 u124 124) u126 126),Z1996,Z1996⟩,⟨Z2853,Z7423,Z2853,Z2853⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),Z4568,(R (R Z273 u14 14) u38 38),(R (R Z273 u14 14) u38 38)⟩,⟨Z1210,(R Z5406 u126 126),Z1210,Z1210⟩,⟨(R u43 Z2225 43),Z6825,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3105,Z7647,Z3105,Z3105⟩⟩,⟨⟨(R u107 Z547 107),Z4850,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1447,(R Z5577 u87 87),Z1447,Z1447⟩,⟨Z2435,(R Z7004 u70 70),Z2435,Z2435⟩,Z3439⟩,⟨⟨(R Z931 u90 90),(R Z5010 u126 126),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R Z1674 u80 80) u95 95),Z5665,(R (R Z1674 u80 80) u95 95),(R (R Z1674 u80 80) u95 95)⟩,⟨Z2646,(R (R Z7321 u16 16) u80 80),Z2646,Z2646⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4326,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1103,Z5281,Z1103,Z1103⟩,⟨Z2058,Z6316,Z2058,Z2058⟩,⟨Z2879,(R Z7460 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R Z350 u87 87),(R Z4714 u126 126),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1243,Z5447,Z1243,Z1243⟩,⟨(R u43 Z2243 43),(R (R (R Z6917 u16 16) u70 70) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3182 u64 64),Z7736,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4923 u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1514 u95 95),(R (R Z5599 u26 26) u90 90),(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R u113 Z2507 113),(R (R Z7059 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3521⟩,⟨⟨(R Z988 u87 87),(R Z5044 u124 124),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u102 Z1775 102),Z5724,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R Z2680 u124 124),(R (R Z7341 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3823⟩⟩,⟨⟨⟨Z173,(R (R Z4430 u26 26) u90 90),Z173,Z173⟩,⟨Z1125,Z5309,Z1125,Z1125⟩,⟨(R u102 Z2089 102),Z6733,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R u113 Z2934 113),Z7529,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z386,Z4773,Z386,Z386⟩,⟨(R Z1305 u90 90),(R (R (R Z5514 u26 26) u87 87) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2294 u124 124),(R Z6936 u70 70),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7832 u64 64),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4953 u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u31 Z1573 31),(R (R Z5618 u26 26) u90 90),(R u31 Z1573 31),(R u31 Z1573 31)⟩,⟨(R u49 Z2525 49),(R Z7117 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3616⟩,⟨⟨Z1004,Z5204,Z1004,Z1004⟩,⟨Z1856,Z5755,Z1856,Z1856⟩,⟨Z2749,(R (R Z7366 u16 16) u80 80),Z2749,Z2749⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4016,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,(R (R Z5237 u26 26) u90 90),Z1032,Z1032⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z5845 u126 126),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2821,Z7401,Z2821,Z2821⟩⟩,⟨⟨(R u1 Z195 1),Z4472,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u31 Z1162 31),(R (R (R Z5349 u26 26) u90 90) u124 124),(R u31 Z1162 31),(R u31 Z1162 31)⟩,⟨Z2197,Z6781,Z2197,Z2197⟩,⟨(R u107 Z3037 107),Z7602,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4831 u26 26) u90 90),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1420,(R (R Z5549 u87 87) u126 126),Z1420,Z1420⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6972 u70 70),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3375⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4987 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u31 Z1594 31),(R (R (R Z5645 u26 26) u90 90) u126 126),(R u31 Z1594 31),(R u31 Z1594 31)⟩,⟨(R u113 Z2602 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4202 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1090 u87 87),Z5262,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2020,(R Z6044 u70 70),Z2020,Z2020⟩,⟨(R Z2862 u64 64),Z7430,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z309,Z4600,Z309,Z309⟩,⟨Z1216,(R (R Z5428 u87 87) u124 124),Z1216,Z1216⟩,⟨(R u107 Z2229 107),Z6846,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u45 Z3121 45),Z7655,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u107 Z556 107),Z4861,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z5585 u87 87) u124 124),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7021 u64 64) u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3467⟩,⟨⟨Z941,(R Z5019 u126 126),Z941,Z941⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5697,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2652,(R (R Z7326 u16 16) u80 80),Z2652,Z2652⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4380 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1107,Z5292,Z1107,Z1107⟩,⟨Z2068,Z6574,Z2068,Z2068⟩,⟨Z2883,Z7481,Z2883,Z2883⟩⟩,⟨⟨Z354,(R Z4737 u87 87),Z354,Z354⟩,⟨Z1247,Z5463,Z1247,Z1247⟩,⟨(R u43 Z2247 43),(R (R (R Z6922 u16 16) u70 70) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3238,(R Z7762 u64 64),Z3238,Z3238⟩⟩,⟨⟨Z606,Z4927,Z606,Z606⟩,⟨(R Z1518 u95 95),(R (R Z5604 u26 26) u90 90),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u113 Z2511 113),(R (R Z7065 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3546⟩,⟨⟨Z992,(R Z5048 u124 124),Z992,Z992⟩,⟨(R u43 Z1789 43),Z5739,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2712 113),(R (R Z7348 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3829⟩⟩,⟨⟨⟨Z177,(R (R Z4444 u26 26) u90 90),Z177,Z177⟩,⟨Z1134,(R (R Z5314 u26 26) u90 90),Z1134,Z1134⟩,⟨Z2093,Z6739,Z2093,Z2093⟩,⟨Z2947,(R Z7566 u64 64),Z2947,Z2947⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z4781 u124 124),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u31 Z1365 31),(R (R (R (R Z5518 u26 26) u87 87) u90 90) u124 124),(R u31 Z1365 31),(R u31 Z1365 31)⟩,⟨(R u45 Z2301 45),(R Z6942 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7844,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z703 78),Z4965,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u31 Z1577 31),(R (R (R Z5622 u26 26) u90 90) u124 124),(R u31 Z1577 31),(R u31 Z1577 31)⟩,⟨(R u49 Z2530 49),Z7139,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3632⟩,⟨⟨Z1008,(R (R Z5209 u26 26) u90 90),Z1008,Z1008⟩,⟨Z1862,Z5769,Z1862,Z1862⟩,⟨(R u102 Z2770 102),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24541 ok24541)
