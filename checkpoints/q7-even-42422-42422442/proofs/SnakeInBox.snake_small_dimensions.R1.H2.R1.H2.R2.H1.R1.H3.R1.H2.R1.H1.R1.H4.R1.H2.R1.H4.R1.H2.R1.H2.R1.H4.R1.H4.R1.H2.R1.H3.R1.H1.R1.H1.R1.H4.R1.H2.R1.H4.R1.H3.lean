import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s37014 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342661) (lf 90117) (lf 90117)) (node (lf 123705863954585) (lf 102266795671606) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362559533) (lf 1004393987374891044) (lf 4362559533) (lf 4362559533)) (node (lf 6241820749) (lf 87970863218708) (lf 6241820749) (lf 6241820749))) (node (node (lf 79791760605869319544422404) (lf 3506559) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11342766217) (lf 7379562407478526738462) (lf 11342766217) (lf 11342766217)) (node (lf 46734143692805) (lf 7231754255613330292744) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047274535) (lf 10738270288) (lf 7047274535) (lf 7047274535))) (node (node (lf 711647915559436422) (lf 9297843639466133225488) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 133603213615283) (lf 7527136373262611120182) (lf 133603213615283) (lf 133603213615283)) (node (lf 44535388872717) (lf 7231979435594699227144) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114783987) (lf 882798990822244394) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671546503) (lf 7379535382582227583000) (lf 10671546503) (lf 10671546503)) (node (lf 100617327796375) (lf 116009215295500) (lf 100617327796375) (lf 100617327796375)) (node (lf 581655) (lf 828739304229896204) (lf 581655) (lf 581655)) (lf 3350935))) (node (node (node (lf 1597579) (lf 3424599) (lf 1597579) (lf 1597579)) (node (lf 417827) (lf 139650460008506) (lf 417827) (lf 417827)) (node (lf 35738356244511) (lf 122606687453222) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826975) (lf 1098959680724140052) (lf 1826975) (lf 1826975))) (node (node (lf 7379454317793297612932) (lf 13087637548) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1053944578863022218) (lf 7084387486198430908456) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8412634141899923931268) (lf 9002650693891923230728) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68726792429645) (lf 7010528450110397169700) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 88520417992845) (lf 6641584550441164013584) (lf 88520417992845) (lf 88520417992845)) (node (lf 29140480991253) (lf 9298113878533520130106) (lf 29140480991253) (lf 29140480991253)) (node (lf 61028197523471) (lf 1098953083654602760) (lf 61028197523471) (lf 61028197523471)) (node (lf 8523833459) (lf 855785091518414904) (lf 8523833459) (lf 8523833459))) (node (node (lf 101715631349911) (lf 9371900836136794882072) (lf 101715631349911) (lf 101715631349911)) (node (lf 35737953558553) (lf 116007872626700) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023575) (lf 1098955282677874700) (lf 2023575) (lf 2023575)) (lf 3293461))) (node (node (node (lf 10000343173) (lf 3228009) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 123158993305676) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823216672799) (lf 122607492726834) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925349) (lf 91270203179046) (lf 1925349) (lf 1925349))) (node (node (lf 1155085) (lf 14228414548) (lf 1155085) (lf 1155085)) (node (lf 95119165653132) (lf 9297969755648862617644) (lf 95119165653132) (lf 95119165653132)) (node (lf 40136939708425) (lf 7010501413119470108680) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846332147) (lf 882795692287361060) (lf 16846332147) (lf 16846332147))) (node (node (lf 7748434236364146507923) (lf 9298077826646756917264) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573477) (lf 9298113881832055013440) (lf 134702322573477) (lf 134702322573477)) (node (lf 44535523123217) (lf 747685508469276684) (lf 44535523123217) (lf 44535523123217)) (node (lf 14020088513050675347548) (lf 107759388131396) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7969822190145161576584) (lf 98967321215016) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101717107974297) (lf 950360685974847502) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272217) (lf 7010501416418004992014) (lf 15101272217) (lf 15101272217)) (lf 3260709))) (node (node (node (lf 10134560903) (lf 3375481) (lf 10134560903) (lf 10134560903)) (node (lf 1384489) (lf 7084306415907579953182) (lf 1384489) (lf 1384489)) (node (lf 1581121) (lf 116011630723140) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 97867273175090) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828891648401546) (lf 837768497676632116) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1417361) (lf 7822239241346715402292) (lf 1417361) (lf 1417361)) (node (lf 972888033719779464) (lf 7010528434717234380808) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 134706483601589) (lf 828753598283710502) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 954846693886673028) (lf 6641584554839210524696) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730989123407855654) (lf 1004393985495842824) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632900) (lf 738667311950757900) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2089185)) (node (node (lf 10551960982613777367054) (lf 112161729380396) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 3959775259) (lf 116009483894820) (lf 3959775259) (lf 3959775259)) (node (lf 2056413) (lf 828740402130911246) (lf 2056413) (lf 2056413)) (lf 3424567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677861009) (lf 113261912113206) (lf 106113677861009) (lf 106113677861009)) (node (lf 8389091373) (lf 1004403882979688484) (lf 8389091373) (lf 8389091373)) (node (lf 15101305037) (lf 6789140490831622602772) (lf 15101305037) (lf 15101305037))) (node (node (lf 110511187370119) (lf 810737552788455440) (lf 110511187370119) (lf 110511187370119)) (node (lf 12416524425) (lf 9298023791147809767454) (lf 12416524425) (lf 12416524425)) (node (lf 97926681115943859833552900) (lf 5460875831733246869512) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 135255433986214) (lf 10738303080) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 927828394321764486) (lf 98965710602256) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 6863008549520194945170) (lf 9298059833138968330294) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 100344827939109294114947084) (lf 855758703373565960) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781943) (lf 93465736773674) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759301653) (lf 7379562404179991855128) (lf 31337759301653) (lf 31337759301653)) (node (lf 7010591510958326464662) (lf 950350790235832332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827033) (lf 855760901994168332) (lf 1827033) (lf 1827033)) (lf 3293449))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 116561118134336) (lf 1466531) (lf 1466531)) (node (lf 69823350956087) (lf 950363986388828202) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401457348696) (lf 828752502127525924) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 2885787659) (lf 12215148598) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964965) (lf 7379562412976084877352) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302198343) (lf 747685508200841224) (lf 5302198343) (lf 5302198343)) (node (lf 13429720636300764741676) (lf 765702103988781092) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10805715087) (lf 8264898028930557345808) (lf 10805715087) (lf 10805715087)) (node (lf 3825639445) (lf 7822320312737077985344) (lf 3825639445) (lf 3825639445)) (node (lf 100949364644900102929432590) (lf 6051171644292049518604) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980599027) (lf 101162318168120) (lf 16980599027) (lf 16980599027))) (node (node (lf 119307817394325) (lf 98966650126366) (lf 119307817394325) (lf 119307817394325)) (node (lf 3825655833) (lf 116007872856076) (lf 3825655833) (lf 3825655833)) (node (lf 729173) (lf 747685508603494414) (lf 729173) (lf 729173)) (lf 3424537))) (node (node (node (lf 11074117765) (lf 3195245) (lf 11074117765) (lf 11074117765)) (node (lf 8412526037914533249156) (lf 123159127523406) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691372703) (lf 950367285863284792) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925351) (lf 801734202898137130) (lf 1925351) (lf 1925351))) (node (node (lf 9887797121270128132100) (lf 15033172035) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4228210703) (lf 7084387488397454164012) (lf 4228210703) (lf 4228210703)) (node (lf 57729259970569) (lf 738665112927502344) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224480056519836713138) (lf 1098968476817162276) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182836929063844724740) (lf 94568200896536) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702591025301) (lf 9298113886230101524552) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750395921) (lf 882793497290637324) (lf 53331750395921) (lf 53331750395921)) (node (lf 2089087) (lf 134148204101712) (lf 2089087) (lf 2089087))) (node (node (lf 2080595979) (lf 109962437656616) (lf 2080595979) (lf 2080595979)) (node (lf 101716973658265) (lf 116008007041038) (lf 101716973658265) (lf 101716973658265)) (node (lf 1007709) (lf 738668411596603406) (lf 1007709) (lf 1007709)) (lf 3211559))) (node (node (node (lf 11208351879) (lf 3473785) (lf 11208351879) (lf 11208351879)) (node (lf 31338833174537) (lf 9371702681051725103134) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953575585) (lf 14160855120) (lf 12953575585) (lf 12953575585)) (node (lf 7315693637) (lf 101165807829048) (lf 7315693637) (lf 7315693637))) (node (node (lf 1140973579) (lf 1135006073083625524) (lf 1140973579) (lf 1140973579)) (node (lf 1581201) (lf 7822284277342989189172) (lf 1581201) (lf 1581201)) (node (lf 5302231115) (lf 765686710691774472) (lf 5302231115) (lf 5302231115)) (node (lf 134705544077493) (lf 9002893904764476096550) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 954862087250813060) (lf 7379454317788934766616) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015777091763) (lf 1004407179635572744) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311307415701) (lf 747674509326467084) (lf 119311307415701) (lf 119311307415701)) (lf 2072769)) (node (node (lf 105014166282395) (lf 138550008840236) (lf 105014166282395) (lf 105014166282395)) (node (lf 138001528610995) (lf 122606956314666) (lf 138001528610995) (lf 138001528610995)) (node (lf 1826971) (lf 882783599270068238) (lf 1826971) (lf 1826971)) (lf 3244349)))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 1335429) (lf 1335429)) (node (lf 1008894837821472912) (lf 139650191573046) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8389042221) (lf 122606553235492) (lf 8389042221) (lf 8389042221)) (node (lf 16980353229) (lf 6789149498030877360148) (lf 16980353229) (lf 16980353229))) (node (node (lf 110511187370117) (lf 1134990677303123992) (lf 110511187370117) (lf 110511187370117)) (node (lf 102815948431499) (lf 7527046293573482151976) (lf 102815948431499) (lf 102815948431499)) (node (lf 125908377215173) (lf 6272532570977943535624) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282128667113555558440) (lf 6272640672762163413028) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44531361898509) (lf 109960827043856) (lf 44531361898509) (lf 44531361898509)) (node (lf 8929061901273685835922) (lf 9371954895824997842998) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 990904631520952460) (lf 74773770665992) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1693418338862825528) (lf 1098971775352274986) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10330573011789929414664) (lf 8265006119719660945432) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653869361651826838) (lf 950357387305697292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728711) (lf 882782499758440460) (lf 1728711) (lf 1728711)) (lf 3293453))) (node (node (node (lf 4630585349) (lf 3473761) (lf 4630585349) (lf 4630585349)) (node (lf 88255274414894044227608610) (lf 112163608428616) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228341815) (lf 116009886089258) (lf 4228341815) (lf 4228341815)) (node (lf 15101272225) (lf 90170691747876) (lf 15101272225) (lf 15101272225))) (node (node (lf 11476770955) (lf 12885426211) (lf 11476770955) (lf 11476770955)) (node (lf 3020201997) (lf 9371810772940340330536) (lf 3020201997) (lf 3020201997)) (node (lf 13490512007) (lf 87970057682952) (lf 13490512007) (lf 13490512007)) (node (lf 8523735147) (lf 7010591500505180471332) (lf 8523735147) (lf 8523735147))) (node (node (lf 720655664502898824) (lf 7084387473004291375120) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3557072917) (lf 7600977398250670227520) (lf 3557072917) (lf 3557072917)) (node (lf 999912930287337614) (lf 7010402336126691033100) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17114816747) (lf 1098979471933636664) (lf 17114816747) (lf 17114816747))) (node (node (lf 101715631349897) (lf 109961766567966) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825639465) (lf 1099000914021089292) (lf 3825639465) (lf 3825639465)) (node (lf 6510288921) (lf 87970460336142) (lf 6510288921) (lf 6510288921)) (lf 3359007))) (node (node (node (lf 13221798021) (lf 3342701) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 138552693194836) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551866551) (lf 122607895412792) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990891) (lf 93469226434602) (lf 1990891) (lf 1990891))) (node (node (lf 112711552835723) (lf 17046986878) (lf 112711552835723) (lf 112711552835723)) (node (lf 7449403407) (lf 7527172396562072010796) (lf 7449403407) (lf 7449403407)) (node (lf 99135754527523827993837576) (lf 6567788562548890320904) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 8389566549) (lf 1098968476817391652) (lf 8389566549) (lf 8389566549))) (node (node (lf 99516071190675) (lf 105563317338136) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098979476296319124) (lf 9298167936022699835476) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12396644407632368042000) (lf 87970326364172) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 14093884494345342271550) (lf 134148204118124) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12550660251) (lf 123156577386536) (lf 12550660251) (lf 12550660251)) (node (lf 864792845495894168) (lf 116008007090190) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 679963) (lf 747675610448707598) (lf 679963) (lf 679963)) (lf 3244331))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999397) (lf 8264916051025648255006) (lf 57728185999397) (lf 57728185999397)) (node (lf 1581217) (lf 14966177896) (lf 1581217) (lf 1581217)) (node (lf 6778560549) (lf 1098979474886524984) (lf 6778560549) (lf 6778560549))) (node (node (lf 5301854223) (lf 927847087293972544) (lf 5301854223) (lf 5301854223)) (node (lf 92487031319406406334308386) (lf 8265096207105371308084) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 15772278987) (lf 801715507442368520) (lf 15772278987) (lf 15772278987)) (node (lf 1103514964915290292) (lf 91266713714726) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 2080563219) (lf 6715389545532692463640) (lf 2080563219) (lf 2080563219)) (node (lf 105015777091751) (lf 74773166686216) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406036) (lf 765688907835981836) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3187075)) (node (node (lf 105014031999119) (lf 105565196386356) (lf 105014031999119) (lf 105014031999119)) (node (lf 138001260109995) (lf 10738098256) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056395) (lf 78072708431886) (lf 2056395) (lf 2056395)) (lf 3375425)))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (node (lf 1008911880453030032) (lf 113262180548666) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1423205656265392172) (lf 1004407181648838694) (lf 1423205656265392172) (lf 1423205656265392172)) (node (lf 778271) (lf 828743700665794580) (lf 778271) (lf 778271))) (node (node (lf 110512261243017) (lf 11275624488) (lf 110512261243017) (lf 110512261243017)) (node (lf 837764100167843978) (lf 7084369471799921393704) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 125907840311429) (lf 639585919246123016) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449960491) (lf 747687705076613156) (lf 7449960491) (lf 7449960491))) (node (node (lf 1225023080250851340) (lf 123154966773776) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 31339638579221) (lf 9371810782835944980538) (lf 31339638579221) (lf 31339638579221)) (node (lf 120960037978252) (lf 74774039298056) (lf 120960037978252) (lf 120960037978252)) (node (lf 1693417238545760312) (lf 97863783284786) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10330573028832560971784) (lf 9298059816646293913624) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339772813353) (lf 950363984375562252) (lf 31339772813353) (lf 31339772813353)) (node (lf 2023647) (lf 76973062553612) (lf 2023647) (lf 2023647)) (lf 3457297))) (node (node (node (lf 2483200005) (lf 3162467) (lf 2483200005) (lf 2483200005)) (node (lf 99517413531813) (lf 138551887888456) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341883) (lf 122606955905066) (lf 8523341883) (lf 8523341883)) (node (lf 942187) (lf 765703206855852070) (lf 942187) (lf 942187))) (node (node (lf 13624270987) (lf 13423370312) (lf 13624270987) (lf 13624270987)) (node (lf 11611234469) (lf 9298077839840896450600) (lf 11611234469) (lf 11611234469)) (node (lf 8486430125394151096454) (lf 6125057697579801018376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990771) (lf 828752498772082724) (lf 1990771) (lf 1990771))) (node (node (lf 3422740499) (lf 9298023783451228373008) (lf 3422740499) (lf 3422740499)) (node (lf 101716973740197) (lf 9371864829330008408128) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535523156041) (lf 720657313635139596) (lf 44535523156041) (lf 44535523156041)) (node (lf 9372081034555501134010) (lf 882809987549134910) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 6789122479188201341064) (lf 123155906297886) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362543129) (lf 1004392886386851854) (lf 4362543129) (lf 4362543129)) (node (lf 15101272277) (lf 1098966279539032078) (lf 15101272277) (lf 15101272277)) (lf 3490079))) (node (node (node (lf 2617319431) (lf 3178869) (lf 2617319431) (lf 2617319431)) (node (lf 819747502366670982) (lf 139654889193596) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1144019871287689398) (lf 122608297836606) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1990819) (lf 828760198708920370) (lf 1990819) (lf 1990819))) (node (node (lf 112711552835717) (lf 864783498371137576) (lf 112711552835717) (lf 112711552835717)) (node (lf 11611218065) (lf 8265060173910305767468) (lf 11611218065) (lf 11611218065)) (node (lf 119310502109321) (lf 747672311913824264) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727329169461) (lf 7010591501604692099110) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108257235077) (lf 116558433779736) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638441930803) (lf 950337595827666952) (lf 34638441930803) (lf 34638441930803)) (node (lf 1990867) (lf 6789140486433576091660) (lf 1990867) (lf 1990867)) (lf 1148555360443547838)) (node (node (lf 34636696870935) (lf 100067101294636) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341803) (lf 950360686377500692) (lf 4228341803) (lf 4228341803)) (node (lf 104576584825608356753915930) (lf 765690008958222350) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3227955))) (node (node (node (lf 40133852274697) (lf 3383707) (lf 40133852274697) (lf 40133852274697)) (node (lf 10920940896786378424328) (lf 9371765731446508404766) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1630403) (lf 720652915320127496) (lf 1630403) (lf 1630403)) (node (lf 134155788124324) (lf 1098982773421408318) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 113809185431687) (lf 927851487487967304) (lf 113809185431687) (lf 113809185431687)) (node (lf 102816619602099) (lf 7084387493895012302902) (lf 102816619602099) (lf 102816619602099)) (node (lf 1679437) (lf 828737105206640648) (lf 1679437) (lf 1679437)) (node (lf 974963) (lf 828755795293700138) (lf 974963) (lf 974963))) (node (node (lf 10268893319) (lf 7084369463003828371480) (lf 10268893319) (lf 10268893319)) (node (lf 135802102669479) (lf 1098994316682887176) (lf 135802102669479) (lf 135802102669479)) (node (lf 974937) (lf 801717706465624076) (lf 974937) (lf 974937)) (lf 3252619)) (node (node (lf 8191210140627843072142) (lf 116560312827956) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1126004372998013082) (lf 14161281132) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810525) (lf 801728704534691860) (lf 1810525) (lf 1810525)) (lf 3547567))))) (node (node (node (node (node (lf 548869) (lf 3293511) (lf 548869) (lf 548869)) (node (lf 106113677910161) (lf 105565330604086) (lf 106113677910161) (lf 106113677910161)) (node (lf 8389140539) (lf 950352990869733412) (lf 8389140539) (lf 8389140539)) (node (lf 8389369941) (lf 1098966279941685268) (lf 8389369941) (lf 8389369941))) (node (node (lf 84122371432583) (lf 3539327) (lf 84122371432583) (lf 84122371432583)) (node (lf 101716168335497) (lf 7527136360068471586846) (lf 101716168335497) (lf 101716168335497)) (node (lf 46734412128261) (lf 630578719991365640) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927719) (lf 10738303056) (lf 7449927719) (lf 7449927719))) (node (node (lf 7600770206283894702214) (lf 86871082516496) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 133602810945683) (lf 7822284278442500816950) (lf 133602810945683) (lf 133602810945683)) (node (lf 59928820162573) (lf 855758701360300040) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577880247) (lf 882798992432857130) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282224791) (lf 7527109335172172431384) (lf 12282224791) (lf 12282224791)) (node (lf 135801968418983) (lf 122606285062156) (lf 135801968418983) (lf 135801968418983)) (node (lf 974871) (lf 828739304498331660) (lf 974871) (lf 974871)) (lf 3547567))) (node (node (node (lf 1335443) (lf 3490135) (lf 1335443) (lf 1335443)) (node (lf 1351843) (lf 109964048269376) (lf 1351843) (lf 1351843)) (node (lf 69823350956091) (lf 122606687469606) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 747687708834709540) (lf 1843297) (lf 1843297))) (node (node (lf 7379454317793767399558) (lf 12080930868) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1417261) (lf 7600896320263237877800) (lf 1417261) (lf 1417261)) (node (lf 8412670170696942895236) (lf 6789068426640514777096) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 68726792429613) (lf 765702101975515172) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9731956877) (lf 7084306408210998558736) (lf 9731956877) (lf 9731956877)) (node (lf 64324987412517) (lf 9371954898024021098554) (lf 64324987412517) (lf 64324987412517)) (node (lf 100949364644900102929465414) (lf 1098953083654619144) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523833451) (lf 882806687403638840) (lf 8523833451) (lf 8523833451))) (node (node (lf 101715094462601) (lf 9298167903037351002136) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543159) (lf 122604942393356) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002143725928598) (lf 666610817155891214) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3326229))) (node (node (node (lf 11074084997) (lf 3309929) (lf 11074084997) (lf 11074084997)) (node (lf 6641602578041397330052) (lf 138552156323916) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341855) (lf 116010422992946) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 91270203375654) (lf 1990885) (lf 1990885))) (node (node (lf 42334217707533) (lf 14228676692) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228210727) (lf 7084369473998944649260) (lf 4228210727) (lf 4228210727)) (node (lf 57729259986953) (lf 7231862342004387381256) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443662515) (lf 882795693897973796) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 9298113855443775946768) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 9371900858127027437632) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750412305) (lf 765699906978791436) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980599029) (lf 1098986069003452484) (lf 16980599029) (lf 16980599029))) (node (node (lf 7969822190145161560200) (lf 100066832859176) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115288719513) (lf 1004403881503293454) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564270233) (lf 738668409583337486) (lf 14564270233) (lf 14564270233)) (lf 3309861))) (node (node (node (lf 11208302727) (lf 3408249) (lf 11208302727) (lf 11208302727)) (node (lf 31338833174565) (lf 7379454321087469649950) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362592313) (lf 116011630919748) (lf 4362592313) (lf 4362592313)) (node (lf 7047258181) (lf 1098976176351641650) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828891447050372) (lf 864790095440904244) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953395345) (lf 7379562419573154644020) (lf 12953395345) (lf 12953395345)) (node (lf 118760746303624) (lf 7231889363602151653384) (lf 118760746303624) (lf 118760746303624)) (node (lf 139104664461525) (lf 855775195645329446) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 954862087250813074) (lf 6715371531134182948888) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 93696104730989123407855638) (lf 950352988990685192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762089264516544363790356) (lf 9002749775282748817420) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2089153)) (node (node (lf 86441664369572064459407374) (lf 113261241024556) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8254873643) (lf 122606553661476) (lf 8254873643) (lf 8254873643)) (node (lf 1810587) (lf 828740403741523982) (lf 1810587) (lf 1810587)) (lf 3506487)))) (node (node (node (node (lf 1106053) (lf 3359055) (lf 1106053) (lf 1106053)) (node (lf 123705863905425) (lf 116560447045686) (lf 123705863905425) (lf 123705863905425)) (node (lf 4362510381) (lf 1004407181514620964) (lf 4362510381) (lf 4362510381)) (node (lf 16980386013) (lf 738671708118220820) (lf 16980386013) (lf 16980386013))) (node (node (lf 110512261111943) (lf 10939990040) (lf 110512261111943) (lf 110512261111943)) (node (lf 828755251310133384) (lf 9371810767442782191646) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 117111747322053) (lf 720654014831771656) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274569) (lf 10738319464) (lf 7047274569) (lf 7047274569))) (node (node (lf 927828394254614662) (lf 100065222246416) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8929061901273753084066) (lf 9298077847537477845046) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 112713566560397) (lf 882780299124572168) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144050111280365750) (lf 1098971775352045610) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 31337759301641) (lf 7527136356769936703512) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925158) (lf 1004393985764278284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777863) (lf 855760902262603788) (lf 1777863) (lf 1777863)) (lf 3326217))) (node (node (node (lf 872488965) (lf 3375457) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 123158187999296) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 1004407181917274154) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348688) (lf 855774099891798052) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 2885804043) (lf 13087719478) (lf 2885804043) (lf 2885804043)) (node (lf 3020251149) (lf 7527136365566029725736) (lf 3020251149) (lf 3020251149)) (node (lf 98531217785703672605851654) (lf 765699906710355976) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788191944845393964) (lf 6789203550022498926628) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 9731940489) (lf 6715425569931664982032) (lf 9731940489) (lf 9731940489)) (node (lf 7852204085) (lf 8265042170506912530496) (lf 7852204085) (lf 7852204085)) (node (lf 100949364644899552838074382) (lf 6272532573176966791180) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980599019) (lf 101162452385848) (lf 16980599019) (lf 16980599019))) (node (node (lf 101715094446217) (lf 100066161770526) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953542185) (lf 122604942622732) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973385241) (lf 765699907113009166) (lf 5973385241) (lf 5973385241)) (lf 3473689))) (node (node (node (lf 13221601413) (lf 3244397) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 138552290541646) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200686117047) (lf 116010825613368) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990887) (lf 828755800662409258) (lf 1990887) (lf 1990887))) (node (node (lf 9887797121270329483268) (lf 15033983072) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7449600043) (lf 9371783753541599313964) (lf 7449600043) (lf 7449600043)) (node (lf 57729796874249) (lf 738665113061720072) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007157) (lf 90167202086948) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840614172431630340) (lf 98966247473176) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 9298167929425630068808) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750363153) (lf 87970326118412) (lf 53331750363153) (lf 53331750363153)) (node (lf 14093884496544902529118) (lf 134148204118096) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3959676955) (lf 112161460944936) (lf 3959676955) (lf 3959676955)) (node (lf 864792845495992488) (lf 122605076807694) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 761883) (lf 6272640660667535507470) (lf 761883) (lf 761883)) (lf 3309863))) (node (node (node (lf 13355835527) (lf 3506553) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999399) (lf 6715389548831227346974) (lf 57728185999399) (lf 57728185999399)) (node (lf 1581247) (lf 134154579509328) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 101165808025656) (lf 7315693605) (lf 7315693605))) (node (node (lf 2080514063) (lf 954865381221548067) (lf 2080514063) (lf 2080514063)) (node (lf 105564660367504) (lf 9298023803242437673012) (lf 105564660367504) (lf 105564660367504)) (node (lf 13893214411) (lf 765686710825992200) (lf 13893214411) (lf 13893214411)) (node (lf 1135041812513980628) (lf 91266445082662) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1237015) (lf 7600815246673852039192) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 950367282642059272) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 747674510937079820) (lf 134704470204565) (lf 134704470204565)) (lf 1843393)) (node (node (lf 88521357582479) (lf 139649520484396) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015911211163) (lf 122607895838776) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728715) (lf 1098956382189256718) (lf 1728715) (lf 1728715)) (lf 3277117)))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 1597573) (lf 1597573)) (node (lf 1008911880453079192) (lf 105565599039546) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1423172670513905708) (lf 122606553251876) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 794719) (lf 6789203541226405904404) (lf 794719) (lf 794719))) (node (node (lf 92919001391241) (lf 10940039198) (lf 92919001391241) (lf 92919001391241)) (node (lf 129205167038635) (lf 7084360464600666636328) (lf 129205167038635) (lf 129205167038635)) (node (lf 117111478853765) (lf 6567680476157833232392) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925227) (lf 6789149506826970382372) (lf 1925227) (lf 1925227))) (node (node (lf 44531361898505) (lf 112159850332176) (lf 44531361898505) (lf 44531361898505)) (node (lf 1482805) (lf 9372080996614564446262) (lf 1482805) (lf 1482805)) (node (lf 112713499443340) (lf 74774039101448) (lf 112713499443340) (lf 112713499443340)) (node (lf 1693418338862694456) (lf 1098971775352291370) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10330573028832560988180) (lf 9298023787849274884120) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076653868811560468630) (lf 1004400582834143244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023635) (lf 76972793921548) (lf 2023635) (lf 2023635)) (lf 3326221))) (node (node (node (lf 1409392645) (lf 3490145) (lf 1409392645) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 113263120072776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638576148511) (lf 116009886122026) (lf 34638576148511) (lf 34638576148511)) (node (lf 1013431976714764448) (lf 90170691780644) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 13624254603) (lf 12886237248) (lf 13624254603) (lf 13624254603)) (node (lf 7315234853) (lf 7600959370658021179432) (lf 7315234853) (lf 7315234853)) (node (lf 15503843527) (lf 87970057879560) (lf 15503843527) (lf 15503843527)) (node (lf 7449927759) (lf 828752496758816804) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 7379562399781945344016) (lf 1204243) (lf 1204243)) (node (lf 7852171301) (lf 7822338327135587500096) (lf 7852171301) (lf 7852171301)) (node (lf 122059683872910) (lf 639588119879991308) (lf 122059683872910) (lf 122059683872910)) (node (lf 17114816699) (lf 101162452615224) (lf 17114816699) (lf 17114816699))) (node (node (lf 119307817394313) (lf 112160789856286) (lf 119307817394313) (lf 119307817394313)) (node (lf 3825639449) (lf 116009215311886) (lf 3825639449) (lf 3825639449)) (node (lf 729161) (lf 87970460532750) (lf 729161) (lf 729161)) (lf 3408159))) (node (node (node (lf 7231862348606289805445) (lf 3162479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100616656707719) (lf 139652204838996) (lf 100616656707719) (lf 100616656707719)) (node (lf 140200551866527) (lf 122607895429176) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925315) (lf 93469226631210) (lf 1925315) (lf 1925315))) (node (node (lf 95117487743109) (lf 17047249022) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449600015) (lf 7600959372857044434988) (lf 7449600015) (lf 7449600015)) (node (lf 99135754527527676485877768) (lf 6789149491433807593480) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8389566517) (lf 6789167522324991524902) (lf 8389566517) (lf 8389566517))) (node (node (lf 117108257235091) (lf 109961363914776) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098977826827436180) (lf 9372081013107238862932) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 696403) (lf 1098966279404814348) (lf 696403) (lf 696403)) (lf 115457101795695841518534718)) (node (node (lf 12550627475) (lf 138549740404776) (lf 12550627475) (lf 12550627475)) (node (lf 864792845361676440) (lf 122605076856846) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1007691) (lf 747675610717143054) (lf 1007691) (lf 1007691)) (lf 3457327))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 9371720695450234617886) (lf 57727112224777) (lf 57727112224777)) (node (lf 565315) (lf 14966177900) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 104464342908990) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365067) (lf 1008911880586788928) (lf 87420906365067) (lf 87420906365067)) (node (lf 92487031301390908245950482) (lf 9371900851529957670964) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 13893197963) (lf 9002812823478508863496) (lf 13893197963) (lf 13893197963)) (node (lf 9298262528114529304756) (lf 91266847932454) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3691241495) (lf 6715425574329711493144) (lf 3691241495) (lf 3691241495)) (node (lf 105015777091735) (lf 122604673957896) (lf 105015777091735) (lf 105015777091735)) (node (lf 9002984002601856041108) (lf 765688909446594572) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195139)) (node (node (lf 8191075032088930599054) (lf 109963242962996) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 855786745484361882) (lf 14161281104) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1663131) (lf 738678309751390228) (lf 1663131) (lf 1663131)) (lf 3440961)))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 116560715481146) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 950367284655325222) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 828743702276407316) (lf 1843423) (lf 1843423))) (node (node (lf 6198790635083801870468) (lf 11274838056) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1053944578930204834) (lf 8264961092519480180776) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 125908377182341) (lf 639585920856735752) (lf 125908377182341) (lf 125908377182341)) (node (lf 16846250155) (lf 747687705345048612) (lf 16846250155) (lf 16846250155))) (node (node (lf 1225023080250851336) (lf 138548129792016) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 3557187621) (lf 7527172404258653405242) (lf 3557187621) (lf 3557187621)) (node (lf 1695823) (lf 74774173515784) (lf 1695823) (lf 1695823)) (node (lf 2056315) (lf 7231979461982978293816) (lf 2056315) (lf 2056315))) (node (node (lf 88520954929301) (lf 9371864807339775852568) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339772813337) (lf 1004407179904008204) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826967) (lf 76973196771340) (lf 1826967) (lf 1826967)) (lf 3522833))) (node (node (node (lf 4630683653) (lf 3260771) (lf 4630683653) (lf 4630683653)) (node (lf 99517145063557) (lf 139651399532616) (lf 99517145063557) (lf 99517145063557)) (node (lf 69823216705567) (lf 1098994318964588586) (lf 69823216705567) (lf 69823216705567)) (node (lf 942147) (lf 801732003874881574) (lf 942147) (lf 942147))) (node (node (lf 11476885643) (lf 13691805772) (lf 11476885643) (lf 11476885643)) (node (lf 11611234445) (lf 9371873823335123632168) (lf 11611234445) (lf 11611234445)) (node (lf 1646665) (lf 6272631650169745866760) (lf 1646665) (lf 1646665)) (node (lf 7852679219) (lf 9002839860469435924516) (lf 7852679219) (lf 7852679219))) (node (node (lf 10134659219) (lf 9371810759746200797200) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 7822347334334842257472) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750412365) (lf 666609717644263436) (lf 53331750412365) (lf 53331750412365)) (node (lf 2072701) (lf 104460584615998) (lf 2072701) (lf 2072701))) (node (node (lf 7969714099905612644488) (lf 138549069316126) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3825541145) (lf 1004393985898496014) (lf 3825541145) (lf 3825541145)) (node (lf 14564368585) (lf 6125057700878335901710) (lf 14564368585) (lf 14564368585)) (lf 3522847))) (node (node (node (lf 2617368583) (lf 3277173) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981128999074) (lf 6641584558137745408030) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 9371810785588751548574) (lf 122608298033214) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 8929278100447367282850) (lf 855781796473192498) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 774698310208405636) (lf 918828887084204067) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1417385) (lf 9371864818334892130348) (lf 1417385) (lf 1417385)) (node (lf 118760746303684) (lf 747672312182259720) (lf 118760746303684) (lf 118760746303684)) (node (lf 112434676543674628493180980) (lf 828753596270444582) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 117110136316053) (lf 123155503644696) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772796967) (lf 1004380791356112904) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728659) (lf 7010501415318493364236) (lf 1728659) (lf 1728659)) (lf 2089213)) (node (node (lf 10551960965571011592206) (lf 102266124582956) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 3959840811) (lf 950367283447365652) (lf 3959840811) (lf 3959840811)) (node (lf 1827037) (lf 765690009226657806) (lf 1827037) (lf 1827037)) (lf 3277107))) (node (node (node (lf 40134926016521) (lf 3408255) (lf 40134926016521) (lf 40134926016521)) (node (lf 11342766245) (lf 7084387480700872769566) (lf 11342766245) (lf 11342766245)) (node (lf 1663171) (lf 6051162634893771505672) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 107762877595716) (lf 1892455) (lf 1892455))) (node (node (lf 113810124972175) (lf 927853686511222860) (lf 113810124972175) (lf 113810124972175)) (node (lf 100617462112403) (lf 9297996782744185028662) (lf 100617462112403) (lf 100617462112403)) (node (lf 59928551710789) (lf 828737105475076104) (lf 59928551710789) (lf 59928551710789)) (node (lf 1040503) (lf 828755796904312874) (lf 1040503) (lf 1040503))) (node (node (lf 12282175639) (lf 7822239225953552613400) (lf 12282175639) (lf 12282175639)) (node (lf 105015642841255) (lf 1004380791624548364) (lf 105015642841255) (lf 105015642841255)) (node (lf 729111) (lf 7010591487311040937996) (lf 729111) (lf 729111)) (lf 3260675)) (node (node (lf 8191210140077751713934) (lf 123157382692916) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1126002723126591642) (lf 14966587500) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510321749) (lf 828750302298963988) (lf 6510321749) (lf 6510321749)) (lf 3195205))))) (node (node (node (node (node (lf 90119) (lf 3424585) (lf 90119) (lf 90119)) (node (lf 123705863954577) (lf 109963377180726) (lf 123705863954577) (lf 123705863954577)) (node (lf 3959857197) (lf 1004396186398179364) (lf 3959857197) (lf 3959857197)) (node (lf 8389369933) (lf 6272631656766815633428) (lf 8389369933) (lf 8389369933))) (node (node (lf 92918464454791) (lf 10939924496) (lf 92918464454791) (lf 92918464454791)) (node (lf 12416524453) (lf 7600923336363444011038) (lf 12416524453) (lf 12416524453)) (node (lf 97926681079912863791333380) (lf 630578721601978376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 10738319440) (lf 16577781927) (lf 16577781927))) (node (node (lf 927820697673220230) (lf 92368640737296) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 102816619585683) (lf 8265006136212335362102) (lf 102816619585683) (lf 102816619585683)) (node (lf 59928551661581) (lf 855758702970912776) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114783975) (lf 9002893906963499352106) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282159239) (lf 7822257240352062128152) (lf 12282159239) (lf 12282159239)) (node (lf 105015642742935) (lf 950349690724188172) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038938879508502) (lf 828739304632549388) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3383707))) (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 1368227) (lf 112163071557696) (lf 1368227) (lf 1368227)) (node (lf 4362592311) (lf 950357389318963242) (lf 4362592311) (lf 4362592311)) (node (lf 12986944728738600517712) (lf 765702107344224292) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379454317793767399556) (lf 13087703092) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3020251173) (lf 9297996775047603634216) (lf 3020251173) (lf 3020251173)) (node (lf 8412670172895966150788) (lf 666607517010395144) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 68726792233005) (lf 765702103586127908) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 88520417992841) (lf 7527028265980833103888) (lf 88520417992841) (lf 88520417992841)) (node (lf 64324987412501) (lf 7527172407557188288576) (lf 64324987412501) (lf 64324987412501)) (node (lf 100948774286038799349235726) (lf 5460875833932270125068) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523833403) (lf 882806689014251576) (lf 8523833403) (lf 8523833403))) (node (node (lf 88520954912905) (lf 92369580261406) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339772715033) (lf 116007872823308) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288981) (lf 9002677718788222386190) (lf 6510288981) (lf 6510288981)) (lf 3375385))) (node (node (node (lf 13221568645) (lf 3342697) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113757855906) (lf 139651667968076) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691405495) (lf 1098994319501459506) (lf 106115691405495) (lf 106115691405495)) (node (lf 1876163) (lf 91270203408422) (lf 1876163) (lf 1876163))) (node (node (lf 9887652990688889487364) (lf 15033172003) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 2886000655) (lf 7527091331768779194412) (lf 2886000655) (lf 2886000655)) (node (lf 57729796874309) (lf 738665111048454152) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577880243) (lf 90166933454884) (lf 16577880243) (lf 16577880243))) (node (node (lf 46730922074117) (lf 86871619387416) (lf 46730922074117) (lf 46730922074117)) (node (lf 101716973625493) (lf 9372081002112122585152) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395977) (lf 801728703997820940) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980549853) (lf 7248609360) (lf 16980549853) (lf 16980549853))) (node (node (lf 1269787) (lf 102265856147496) (lf 1269787) (lf 1269787)) (node (lf 101717107875993) (lf 1004407180038225934) (lf 101717107875993) (lf 101717107875993)) (node (lf 1008925627771322520) (lf 738668411193950222) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3326245))) (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (node (lf 22542605918217) (lf 7600815249972386922526) (lf 22542605918217) (lf 22542605918217)) (node (lf 175926223028280) (lf 116011630952516) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047258149) (lf 855785095008075832) (lf 7047258149) (lf 7047258149))) (node (node (lf 918828891648401540) (lf 878307492533633076) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1581225) (lf 7527136372163099492404) (lf 1581225) (lf 1581225)) (node (lf 118760746287240) (lf 765686708812726280) (lf 118760746287240) (lf 118760746287240)) (node (lf 139104664461493) (lf 855775195913764902) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7822230218758660702340) (lf 6862945483724127797272) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104703966975552176150) (lf 950360685572194312) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726248130400632852) (lf 6789149493632830849036) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114603713)) (node (node (lf 88521357615255) (lf 116559775957036) (lf 88521357615255) (lf 88521357615255)) (node (lf 105015911276715) (lf 122606687879206) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827019) (lf 828740404009959438) (lf 1827019) (lf 1827019)) (lf 3522871)))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 1138821) (lf 1138821)) (node (lf 123708011454617) (lf 123157516910646) (lf 123708011454617) (lf 123708011454617)) (node (lf 8389140533) (lf 122606553202724) (lf 8389140533) (lf 8389140533)) (node (lf 14832804045) (lf 738671709997269012) (lf 14832804045) (lf 14832804045))) (node (node (lf 84122371432581) (lf 13087473688) (lf 84122371432581) (lf 84122371432581)) (node (lf 1400875) (lf 9298086841542593069086) (lf 1400875) (lf 1400875)) (node (lf 125907840344261) (lf 6051171642093026263048) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258185) (lf 10738319468) (lf 7047258185) (lf 7047258185))) (node (node (lf 1187857) (lf 102264245534736) (lf 1187857) (lf 1187857)) (node (lf 8929043885775664726162) (lf 9298086854736732602422) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121509793800333) (lf 882780300735184904) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852597305) (lf 93465736970282) (lf 7852597305) (lf 7852597305))) (node (node (lf 31337759285257) (lf 7600923333064909127704) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 950352989259120652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023641) (lf 855760902396821516) (lf 2023641) (lf 2023641)) (lf 3178765))) (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (node (lf 29140078370853) (lf 138551351017536) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523358271) (lf 950367284923760682) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457315920) (lf 882795697656070180) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9597722763) (lf 12483584058) (lf 9597722763) (lf 9597722763)) (node (lf 7315234859) (lf 7600923341861002149928) (lf 7315234859) (lf 7315234859)) (node (lf 13893181639) (lf 801728703729385480) (lf 13893181639) (lf 13893181639)) (node (lf 110016824868412175078228012) (lf 801730898994544676) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10805715085) (lf 7084360451406527102992) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 9298059838636526469184) (lf 31339638464533) (lf 31339638464533)) (node (lf 113813078204559) (lf 6567680478356856487948) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980598971) (lf 1098979471933440056) (lf 16980598971) (lf 16980598971))) (node (node (lf 119307280490633) (lf 102265185058846) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953542169) (lf 122604942639116) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288969) (lf 828750301896310798) (lf 6510288969) (lf 6510288969)) (lf 3490073))) (node (node (node (lf 11074183301) (lf 3260781) (lf 11074183301) (lf 11074183301)) (node (lf 3691323431) (lf 139651802185806) (lf 3691323431) (lf 3691323431)) (node (lf 140200686117023) (lf 122607895380024) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892547) (lf 855777398426681386) (lf 1892547) (lf 1892547))) (node (node (lf 95117487743115) (lf 16912769148) (lf 95117487743115) (lf 95117487743115)) (node (lf 7449436175) (lf 7527136367765052981292) (lf 7449436175) (lf 7449436175)) (node (lf 99135754527527676485877828) (lf 9002749773083725561864) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8389566579) (lf 90167336304676) (lf 8389566579) (lf 8389566579))) (node (node (lf 10182981059645083369476) (lf 100065759117336) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 828761849185206420) (lf 9371954905720602493000) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12396644407632502292552) (lf 87970326315020) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 14093884496544902398014) (lf 7382859880) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671579283) (lf 113260972589096) (lf 10671579283) (lf 10671579283)) (node (lf 864792845495992472) (lf 116008007073806) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 680011) (lf 6789149494732342476814) (lf 680011) (lf 680011)) (lf 3457321))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241161) (lf 6862963501421172195358) (lf 57727112241161) (lf 57727112241161)) (node (lf 1581241) (lf 14160855144) (lf 1581241) (lf 1581241)) (node (lf 7852564549) (lf 101165808058424) (lf 7852564549) (lf 7852564549))) (node (node (lf 43432789811215) (lf 1135009371618508858) (lf 43432789811215) (lf 43432789811215)) (node (lf 1466419) (lf 9371810779537410097204) (lf 1466419) (lf 1466419)) (node (lf 15772262603) (lf 9002776794681489833992) (lf 15772262603) (lf 15772262603)) (node (lf 1135041812513980596) (lf 91266713518118) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 2080579607) (lf 9297915701458217795608) (lf 2080579607) (lf 2080579607)) (node (lf 101717107957911) (lf 74772361379848) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834406084) (lf 9002758782482003574796) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139654889996480)) (node (node (lf 105014166282383) (lf 100067638165556) (lf 105014166282383) (lf 105014166282383)) (node (lf 138001528610987) (lf 116011228725310) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056403) (lf 78072574181390) (lf 2056403) (lf 2056403)) (lf 3326269)))) (node (node (node (node (lf 1138823) (lf 3293521) (lf 1138823) (lf 1138823)) (node (lf 1008911880453079184) (lf 109963645616186) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 11658900736126495391788) (lf 950352991003951142) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 778319) (lf 801722102901522452) (lf 778319) (lf 778319))) (node (node (lf 110511187435657) (lf 13087522846) (lf 110511187435657) (lf 110511187435657)) (node (lf 129204227498123) (lf 9297969753449839362088) (lf 129204227498123) (lf 129204227498123)) (node (lf 125908377247941) (lf 6789041405042750504968) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449976939) (lf 7010510435711887654948) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361882121) (lf 113259361976336) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825639475) (lf 7379562422871689527354) (lf 3825639475) (lf 3825639475)) (node (lf 120960038027404) (lf 74774173319176) (lf 120960038027404) (lf 120960038027404)) (node (lf 13872483031964266987576) (lf 828760193340211250) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 84628054252196339615170568) (lf 7822320290746845429784) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1515577) (lf 950360685840629772) (lf 1515577) (lf 1515577)) (node (lf 1728663) (lf 76973062357004) (lf 1728663) (lf 1728663)) (lf 3375377))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 116561655005256) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216705591) (lf 122606955888682) (lf 69823216705591) (lf 69823216705591)) (node (lf 876645) (lf 90170691797028) (lf 876645) (lf 876645))) (node (node (lf 10403045515) (lf 13087801408) (lf 10403045515) (lf 10403045515)) (node (lf 59926403915789) (lf 8265042157312772997160) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893165191) (lf 87970057912328) (lf 13893165191) (lf 13893165191)) (node (lf 8523735119) (lf 828752498369429540) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812111379) (lf 7600923328666862616592) (lf 1812111379) (lf 1812111379)) (node (lf 7852171285) (lf 8265060184905422045248) (lf 7852171285) (lf 7852171285)) (node (lf 122059683840142) (lf 639588120148426764) (lf 122059683840142) (lf 122059683840142)) (node (lf 16846315707) (lf 1098979471933669432) (lf 16846315707) (lf 16846315707))) (node (node (lf 119309428072601) (lf 113260301500446) (lf 119309428072601) (lf 119309428072601)) (node (lf 35737953443865) (lf 122606285078542) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973286937) (lf 87970460565518) (lf 5973286937) (lf 5973286937)) (lf 3440927))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 127005875314855) (lf 138553498501216) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200551833759) (lf 1098994319904112696) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925283) (lf 93469226663978) (lf 1925283) (lf 1925283))) (node (node (lf 112709673787525) (lf 810737553727979550) (lf 112709673787525) (lf 112709673787525)) (node (lf 1360121175145234446) (lf 8265042159511796252716) (lf 1360121175145234446) (lf 1360121175145234446)) (node (lf 99135754527527676485861384) (lf 7010510420318724866056) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852564565) (lf 765703203097755686) (lf 7852564565) (lf 7852564565))) (node (node (lf 117110136283283) (lf 112160387203096) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098979476296204436) (lf 950336496316022792) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1745107) (lf 6125057699778824273932) (lf 1745107) (lf 1745107)) (lf 17114816703)) (node (node (lf 12550627467) (lf 139649252048936) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 116009215361044) (lf 1531963) (lf 1531963)) (node (lf 614427) (lf 747675610851360782) (lf 614427) (lf 614427)) (lf 3162419))) (node (node (node (lf 13745036271623) (lf 3441021) (lf 13745036271623) (lf 13745036271623)) (node (lf 57728185999369) (lf 6863008537417445982238) (lf 57728185999369) (lf 57728185999369)) (node (lf 581699) (lf 134154579509356) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 104464342941758) (lf 16443547813) (lf 16443547813))) (node (node (lf 113809185431691) (lf 1008913531800387648) (lf 113809185431691) (lf 113809185431691)) (node (lf 92487031319405306755432466) (lf 9298167918430513791028) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15772246155) (lf 7010591485112017682440) (lf 15772246155) (lf 15772246155)) (node (lf 1135041811574325428) (lf 91266847965222) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10268893331) (lf 7084360455804573614104) (lf 10268893331) (lf 10268893331)) (node (lf 135802505339063) (lf 122604674154504) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002017000365523092) (lf 765688909715030028) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3219847)) (node (node (lf 8191210140627843104918) (lf 112162266251316) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1126004372998078634) (lf 14966587472) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056347) (lf 747685509006147604) (lf 2056347) (lf 2056347)) (lf 3506497)))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 123157785346106) (lf 319523) (lf 319523)) (node (lf 35738356244535) (lf 122606687420454) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827023) (lf 9002839851673342902292) (lf 1827023) (lf 1827023))) (node (node (lf 7379382255801213173892) (lf 13087604776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053936882281627786) (lf 9297978760649094119464) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8412670172896167502018) (lf 639585921125171208) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772246187) (lf 747687705479266340) (lf 15772246187) (lf 15772246187))) (node (node (lf 1225023080250834952) (lf 139647641436176) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 3557187605) (lf 9298059835337991585850) (lf 3557187605) (lf 3557187605)) (node (lf 61028331806791) (lf 1098953083654569992) (lf 61028331806791) (lf 61028331806791)) (node (lf 8523849851) (lf 855785089639366712) (lf 8523849851) (lf 8523849851))) (node (node (lf 84122774184073) (lf 9298086838244058185752) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825655861) (lf 950367282910494732) (lf 3825655861) (lf 3825655861)) (node (lf 2023623) (lf 1098955282677825548) (lf 2023623) (lf 2023623)) (lf 3178773))) (node (node (node (lf 4630814725) (lf 3342691) (lf 4630814725) (lf 4630814725)) (node (lf 125906229469349) (lf 113263388508236) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228309023) (lf 950360688390766642) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 828753601639153702) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624500363) (lf 13825761358) (lf 13624500363) (lf 13624500363)) (node (lf 95119232770189) (lf 9371954888128416448552) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120453701) (lf 6567779555349635563528) (lf 44535120453701) (lf 44535120453701)) (node (lf 8255332403) (lf 855774096133701668) (lf 8255332403) (lf 8255332403))) (node (node (lf 10403094675) (lf 7527172381168909221904) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025331) (lf 8265069192104676802624) (lf 134702591025331) (lf 134702591025331)) (node (lf 44535523155985) (lf 9002677717688710758412) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389566573) (lf 104460853051454) (lf 8389566573) (lf 8389566573))) (node (node (lf 7969822190145161576596) (lf 139648580960286) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115288719541) (lf 950352989393338382) (lf 106115288719541) (lf 106115288719541)) (node (lf 14564368537) (lf 6272631653468280750094) (lf 14564368537) (lf 14564368537)) (lf 3178789))) (node (node (node (lf 4764852231) (lf 3309941) (lf 4764852231) (lf 4764852231)) (node (lf 1035920284480454790) (lf 6715371534432717832222) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1144019871287689374) (lf 122608298065982) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1876069) (lf 97867272945714) (lf 1876069) (lf 1876069))) (node (node (lf 918813498284261508) (lf 918828892922937388) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12953428113) (lf 8265069181109560524844) (lf 12953428113) (lf 12953428113)) (node (lf 972888033719779464) (lf 747672312316477448) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104664576213) (lf 828753597881057318) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117110136283269) (lf 138548666662936) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638441930791) (lf 122606285029384) (lf 34638441930791) (lf 34638441930791)) (node (lf 1744981) (lf 738667310071709708) (lf 1744981) (lf 1744981)) (lf 17114833121)) (node (node (lf 10551960982613777399830) (lf 105564659515436) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 3959840795) (lf 116008409726996) (lf 3959840795) (lf 3959840795)) (node (lf 1810643) (lf 765690009360875534) (lf 1810643) (lf 1810643)) (lf 3326259))) (node (node (node (lf 40134926082057) (lf 3441023) (lf 40134926082057) (lf 40134926082057)) (node (lf 92919941079177) (lf 8264979101420431556638) (lf 92919941079177) (lf 92919941079177)) (node (lf 1613893) (lf 6272523563778688778248) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 107762877792324) (lf 7449944167) (lf 7449944167))) (node (node (lf 113810124955787) (lf 83572547584016) (lf 113810124955787) (lf 113810124955787)) (node (lf 133602945179827) (lf 9371783759039157452854) (lf 133602945179827) (lf 133602945179827)) (node (lf 59928551710733) (lf 828737105609293832) (lf 59928551710733) (lf 59928551710733)) (node (lf 974903) (lf 828755797172748330) (lf 974903) (lf 974903))) (node (node (lf 10671546515) (lf 8264961083723387158552) (lf 10671546515) (lf 10671546515)) (node (lf 105015642841239) (lf 950340894631034892) (lf 105015642841239) (lf 105015642841239)) (node (lf 778263) (lf 7231952416195958210572) (lf 778263) (lf 778263)) (lf 3285391)) (node (node (lf 88521357598865) (lf 138550545711156) (lf 88521357598865) (lf 88521357598865)) (node (lf 9224227823600260169882) (lf 14966587502) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321741) (lf 855771900063236116) (lf 6510321741) (lf 6510321741)) (lf 3227973))))) (node (node (node (node (node (lf 155659) (lf 3457353) (lf 155659) (lf 155659)) (node (lf 123708011454623) (lf 112162400469046) (lf 123708011454623) (lf 123708011454623)) (node (lf 8389091381) (lf 1004400584444756004) (lf 8389091381) (lf 8389091381)) (node (lf 15101305045) (lf 6567779561946705330196) (lf 15101305045) (lf 15101305045))) (node (node (lf 92919001325703) (lf 13087408144) (lf 92919001325703) (lf 92919001325703)) (node (lf 11342749833) (lf 7822284265248361283614) (lf 11342749833) (lf 11342749833)) (node (lf 97926681115941660810297348) (lf 9002641686692668473352) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 134151156957264) (lf 15503777959) (lf 15503777959))) (node (node (lf 927828394321764490) (lf 94567664025616) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 133603213631667) (lf 9371810780636921724982) (lf 133603213631667) (lf 133603213631667)) (node (lf 59929625468941) (lf 855758703239348232) (lf 59929625468941) (lf 59929625468941)) (node (lf 17114783927) (lf 93465468338218) (lf 17114783927) (lf 17114783927))) (node (node (lf 1253401) (lf 9297996766251510611992) (lf 1253401) (lf 1253401)) (node (lf 135802505322663) (lf 1004392886252634124) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777875) (lf 9002839847275296391180) (lf 1777875) (lf 1777875)) (lf 3178761))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 113262583201856) (lf 1400995) (lf 1400995)) (node (lf 35738356211743) (lf 950360687853895722) (lf 35738356211743) (lf 35738356211743)) (node (lf 12986944728738600517712) (lf 801730904363253796) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1138699) (lf 12214255651) (lf 1138699) (lf 1138699)) (node (lf 24741897609229) (lf 9371783751342576058408) (lf 24741897609229) (lf 24741897609229)) (node (lf 1630279) (lf 738678308946083848) (lf 1630279) (lf 1630279)) (node (lf 13429788191944845590572) (lf 765702103854563364) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9731956873) (lf 7600815242275805528080) (lf 9731956873) (lf 9731956873)) (node (lf 3825639461) (lf 7600959383852160712768) (lf 3825639461) (lf 3825639461)) (node (lf 100949364644900102929465358) (lf 720654015100207116) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114833147) (lf 101162049732664) (lf 17114833147) (lf 17114833147))) (node (node (lf 101715631349909) (lf 94568603549726) (lf 101715631349909) (lf 101715631349909)) (node (lf 3825655849) (lf 122604942589964) (lf 3825655849) (lf 3825655849)) (node (lf 5973385289) (lf 738678309348737038) (lf 5973385289) (lf 5973385289)) (lf 3408153))) (node (node (node (lf 10000375941) (lf 3178861) (lf 10000375941) (lf 10000375941)) (node (lf 8412490009117514285188) (lf 116562057658446) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691405471) (lf 1004407182856798264) (lf 106115691405471) (lf 106115691405471)) (node (lf 1876131) (lf 91270203424806) (lf 1876131) (lf 1876131))) (node (node (lf 9887797121270329483274) (lf 15033720928) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 7449436199) (lf 9371765739143089799212) (lf 7449436199) (lf 7449436199)) (node (lf 44535120437257) (lf 738665112659066888) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846315699) (lf 90167201890340) (lf 16846315699) (lf 16846315699))) (node (node (lf 46732801155093) (lf 92369177608216) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025317) (lf 9298077857433082495048) (lf 134702591025317) (lf 134702591025317)) (node (lf 44535388905489) (lf 828750301762093068) (lf 44535388905489) (lf 44535388905489)) (node (lf 139105000128732) (lf 7382827088) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 2080595987) (lf 105564391079976) (lf 2080595987) (lf 2080595987)) (node (lf 106115288703129) (lf 122605076611086) (lf 106115288703129) (lf 106115288703129)) (node (lf 761931) (lf 738668411462385678) (lf 761931) (lf 761931)) (lf 3162407))) (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (node (lf 57727112241189) (lf 8264898036627138740254) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953575609) (lf 1098994320709419076) (lf 12953575609) (lf 12953575609)) (node (lf 7852630117) (lf 882806692772347960) (lf 7852630117) (lf 7852630117))) (node (node (lf 1171471) (lf 954862082686615587) (lf 1171471) (lf 1171471)) (node (lf 1384593) (lf 7600923348458071916596) (lf 1384593) (lf 1384593)) (node (lf 1663051) (lf 765686710423339016) (lf 1663051) (lf 1663051)) (node (lf 139104664330421) (lf 882796791798988838) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954862087049461892) (lf 7084306412609045069848) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730989123407757334) (lf 1004403881100640264) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771141) (lf 7010510422517748121612) (lf 134704738771141) (lf 134704738771141)) (lf 2072801)) (node (node (lf 88521357615247) (lf 123156845821996) (lf 88521357615247) (lf 88521357615247)) (node (lf 105015911276699) (lf 116009886548010) (lf 105015911276699) (lf 105015911276699)) (node (lf 2056415) (lf 855762001774231566) (lf 2056415) (lf 2056415)) (lf 3178813)))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 1204357) (lf 1204357)) (node (lf 864779649745617040) (lf 138550679928886) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8389140525) (lf 116009483468836) (lf 8389140525) (lf 8389140525)) (node (lf 16980353237) (lf 9002749779680795328532) (lf 16980353237) (lf 16980353237))) (node (node (lf 92919001325701) (lf 1134990677302861848) (lf 92919001325701) (lf 92919001325701)) (node (lf 90068884532266470469812234) (lf 9371954882630858309662) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 112713432342661) (lf 6124958618387998687240) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047028777) (lf 134151156957292) (lf 7047028777) (lf 7047028777))) (node (node (lf 9346855575561) (lf 105562780467216) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929061900174174208146) (lf 9298113876334496874550) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 120960038027460) (lf 882780301003620360) (lf 120960038027460) (lf 120960038027460)) (node (lf 1693418338862825560) (lf 93465871220778) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10330428896601853558792) (lf 7822284261949826400280) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076626847213796245654) (lf 1004396184787566604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777815) (lf 882782498147827724) (lf 1777815) (lf 1777815)) (lf 3244301))) (node (node (node (lf 2483101701) (lf 3440993) (lf 2483101701) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 139650862661696) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823350956063) (lf 116009885892650) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101304993) (lf 90170691551268) (lf 15101304993) (lf 15101304993))) (node (node (lf 10403029131) (lf 13087752250) (lf 10403029131) (lf 10403029131)) (node (lf 59926403964941) (lf 7822284270745919422504) (lf 59926403964941) (lf 59926403964941)) (node (lf 15503794375) (lf 828750301493657608) (lf 15503794375) (lf 15503794375)) (node (lf 13429788191944442740780) (lf 9002812838871671652388) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10805715081) (lf 7084369458605781860368) (lf 10805715081) (lf 10805715081)) (node (lf 64325255864357) (lf 9371846814931498893376) (lf 64325255864357) (lf 64325255864357)) (node (lf 122059683872966) (lf 6789041407241773760524) (lf 122059683872966) (lf 122059683872966)) (node (lf 17114816755) (lf 101162318364728) (lf 17114816755) (lf 17114816755))) (node (node (lf 119309428007061) (lf 105563719991326) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362543157) (lf 1098994316951322636) (lf 4362543157) (lf 4362543157)) (node (lf 794713) (lf 855771899660582926) (lf 794713) (lf 794713)) (lf 3522841))) (node (node (node (lf 13221666949) (lf 3309933) (lf 13221666949) (lf 13221666949)) (node (lf 6912663591) (lf 123159530176596) (lf 6912663591) (lf 6912663591)) (node (lf 105015911309471) (lf 116010825646136) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892515) (lf 882798996190953514) (lf 1892515) (lf 1892515))) (node (node (lf 112709673787531) (lf 16913031292) (lf 112709673787531) (lf 112709673787531)) (node (lf 7449600039) (lf 9371810775139363586092) (lf 7449600039) (lf 7449600039)) (node (lf 99135164195684672269221896) (lf 6272640657369000624136) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8389566565) (lf 90167336337444) (lf 8389566565) (lf 8389566565))) (node (node (lf 10182981059645284720644) (lf 102264782405656) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1098979476296319140) (lf 9298167931624653324364) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12396576851988690042896) (lf 87970326347788) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 14093884496544365527102) (lf 134148204101736) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10671579275) (lf 116559507521576) (lf 10671579275) (lf 10671579275)) (node (lf 833265998702641304) (lf 122605076840462) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1007699) (lf 7231871352502177021966) (lf 1007699) (lf 1007699)) (lf 3162411))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 31338833158153) (lf 7527046288075924013086) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953526433) (lf 14966161512) (lf 12953526433) (lf 12953526433)) (node (lf 7852564517) (lf 101165808074808) (lf 7852564517) (lf 7852564517))) (node (node (lf 5301739535) (lf 1144016570873266234) (lf 5301739535) (lf 5301739535)) (node (lf 92484965266054652776169490) (lf 7527172400960118521908) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 13758980235) (lf 801715505831755784) (lf 13758980235) (lf 13758980235)) (node (lf 1135041812513849524) (lf 1098969576328790054) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 3691192343) (lf 6641602569237720039448) (lf 3691192343) (lf 3691192343)) (node (lf 135802102669491) (lf 116007604191240) (lf 135802102669491) (lf 135802102669491)) (node (lf 8117540287063797563540) (lf 6789167508031340363788) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3162371)) (node (node (lf 105014032031887) (lf 102266661453876) (lf 105014032031887) (lf 105014032031887)) (node (lf 102816351084699) (lf 122608298491966) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728667) (lf 78072708399118) (lf 1728667) (lf 1728667)) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 8265006124671624741008) (lf 112162668904506) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1423205655862738988) (lf 1004403883113906214) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 1040479) (lf 9002812830075578630164) (lf 1040479) (lf 1040479))) (node (node (lf 110512261177481) (lf 11274616867) (lf 110512261177481) (lf 110512261177481)) (node (lf 129205167022219) (lf 6863008542915004121128) (lf 129205167022219) (lf 129205167022219)) (node (lf 117111747289221) (lf 7010402333927667777544) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315742763) (lf 747687703466000420) (lf 7315742763) (lf 7315742763))) (node (node (lf 1224988445433233416) (lf 116557896908816) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339638579237) (lf 7600923351756606799930) (lf 31339638579237) (lf 31339638579237)) (node (lf 990904631520952460) (lf 1098953083654373384) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1693418338057388088) (lf 9002839868166017318962) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10330573028832560988168) (lf 8265042148516679974936) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953558581) (lf 1004403881369075724) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827015) (lf 1098955282677628940) (lf 1827015) (lf 1827015)) (lf 3440913))) (node (node (node (lf 4630618117) (lf 3539297) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 123158724870216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228341791) (lf 116009886138410) (lf 4228341791) (lf 4228341791)) (node (lf 942183) (lf 1098968479770247204) (lf 942183) (lf 942183))) (node (node (lf 11476787339) (lf 13423108168) (lf 11476787339) (lf 11476787339)) (node (lf 7315234829) (lf 9371846801737359360040) (lf 7315234829) (lf 7315234829)) (node (lf 15503777927) (lf 1098966279136378888) (lf 15503777927) (lf 15503777927)) (node (lf 13503584176538450182222) (lf 828752498637864996) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 3422724115) (lf 8265006115321614434320) (lf 3422724115) (lf 3422724115)) (node (lf 64324987297813) (lf 9298077853035035983936) (lf 64324987297813) (lf 64324987297813)) (node (lf 999912930287337614) (lf 9002650696090946486284) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846250171) (lf 882809985938522174) (lf 16846250171) (lf 16846250171))) (node (node (lf 119309428007049) (lf 116558836432926) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362543145) (lf 950349690858405902) (lf 4362543145) (lf 4362543145)) (node (lf 729113) (lf 87970460581902) (lf 729113) (lf 729113)) (lf 3473695))) (node (node (node (lf 1006706695) (lf 3482023) (lf 1006706695) (lf 1006706695)) (node (lf 127005875298439) (lf 139653010145376) (lf 127005875298439) (lf 127005875298439)) (node (lf 864796144299327646) (lf 104459175329854) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1990851) (lf 1098971778305130538) (lf 1990851) (lf 1990851))) (node (node (lf 112711552868493) (lf 810740302842593320) (lf 112711552868493) (lf 112711552868493)) (node (lf 12953428137) (lf 7600977387255553949740) (lf 12953428137) (lf 12953428137)) (node (lf 110514274869385) (lf 747672310303211528) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852433461) (lf 801732000116785190) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516071190661) (lf 113259898847256) (lf 99516071190661) (lf 99516071190661)) (node (lf 1499191) (lf 1004379691844468744) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 6272631652368769122316) (lf 1728707) (lf 1728707)) (lf 17114783935)) (node (node (lf 1302559) (lf 98967589650476) (lf 1302559) (lf 1302559)) (node (lf 4228341811) (lf 950352989795991572) (lf 4228341811) (lf 4228341811)) (node (lf 1007643) (lf 765690007347609614) (lf 1007643) (lf 1007643)) (lf 3195187))) (node (node (node (lf 22541666230281) (lf 3359103) (lf 22541666230281) (lf 22541666230281)) (node (lf 10920940896786378440712) (lf 7084369466302363254814) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1614019) (lf 5239505895649074839560) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 104464342958142) (lf 15369543845) (lf 15369543845))) (node (node (lf 87420906365063) (lf 918844288233209928) (lf 87420906365063) (lf 87420906365063)) (node (lf 92487031319406406267060242) (lf 9372080995515052818484) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8634004080183119200394) (lf 828737103596027912) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023543) (lf 1098969576329019430) (lf 2023543) (lf 2023543))) (node (node (lf 10671562903) (lf 7822230218754297856024) (lf 10671562903) (lf 10671562903)) (node (lf 101717107859607) (lf 116007604420616) (lf 101717107859607) (lf 101717107859607)) (node (lf 729159) (lf 9002776796880513089548) (lf 729159) (lf 729159)) (lf 3227907)) (node (node (lf 8191210140627843104910) (lf 113261777895476) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1126004372998078618) (lf 14966587496) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956932425629850) (lf 765699907515662356) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3522881)))) (node (node (node (node (lf 1335435) (lf 3408215) (lf 1335435) (lf 1335435)) (node (lf 352291) (lf 138550948364346) (lf 352291) (lf 352291)) (node (lf 4362592315) (lf 116009617686566) (lf 4362592315) (lf 4362592315)) (node (lf 2089183) (lf 81371108868116) (lf 2089183) (lf 2089183))) (node (node (lf 7379454313395251101828) (lf 11544059948) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8633913990596238000266) (lf 9371765736944066543656) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7822338331541218279556) (lf 639585921259388936) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 137454725709994) (lf 6789167521225479897124) (lf 137454725709994) (lf 137454725709994))) (node (node (lf 79724190736521) (lf 7084261372214724771856) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852171315) (lf 9298077849736501100602) (lf 7852171315) (lf 7852171315)) (node (lf 61028331806735) (lf 74774173548552) (lf 61028331806735) (lf 61028331806735)) (node (lf 8389615675) (lf 855785091249979448) (lf 8389615675) (lf 8389615675))) (node (node (lf 88520954929289) (lf 8265096191712208519192) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737953558569) (lf 1004410478438940684) (lf 35737953558569) (lf 35737953558569)) (node (lf 1630359) (lf 1098955282677858316) (lf 1630359) (lf 1630359)) (lf 3277077))) (node (node (node (lf 9463472261) (lf 3211625) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 116561923440716) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341879) (lf 950367285460631602) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 882796797167697958) (lf 1892581) (lf 1892581))) (node (node (lf 7453250302387237781643) (lf 13826023502) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611185293) (lf 7084360466799689891884) (lf 11611185293) (lf 11611185293)) (node (lf 57729259987013) (lf 6789140484234552836104) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577896691) (lf 855774096402137124) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 9298059812248247402512) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 9371873836529263165504) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750412361) (lf 738678309214519308) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389501021) (lf 107759387934788) (lf 8389501021) (lf 8389501021))) (node (node (lf 7969822186296669536392) (lf 94569274638376) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107974313) (lf 1004396184921784334) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101272265) (lf 6789140487533087719438) (lf 15101272265) (lf 15101272265)) (lf 3227941))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981061849222) (lf 6862945487022662680606) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1144019871287656606) (lf 122608298082366) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7315726437) (lf 97867273142322) (lf 7315726437) (lf 7315726437))) (node (node (lf 7527046280383705464964) (lf 819754099167117364) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1581229) (lf 7084369478396991160372) (lf 1581229) (lf 1581229)) (node (lf 110514207752328) (lf 6789167505832317108232) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104664576181) (lf 828753598149492774) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 810731505810817156) (lf 139648178307096) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93694038668630720082395158) (lf 1004392885984198664) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 738667311682322444) (lf 64327135043605) (lf 64327135043605)) (lf 17114833089)) (node (node (lf 10551960982613777399822) (lf 109962706092076) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8254873651) (lf 1098994317488193556) (lf 8254873651) (lf 8254873651)) (node (lf 1810635) (lf 7010591488410552565774) (lf 1810635) (lf 1810635)) (lf 3359031))) (node (node (node (lf 79791760605864921497911300) (lf 3473791) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12416524455) (lf 9371783745845017919518) (lf 12416524455) (lf 12416524455)) (node (lf 46734412161093) (lf 6789032397843495747592) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274567) (lf 107762877825092) (lf 7047274567) (lf 7047274567))) (node (node (lf 113810124955783) (lf 7084234350616960499728) (lf 113810124955783) (lf 113810124955783)) (node (lf 102816485367955) (lf 7379562420672666271798) (lf 102816485367955) (lf 102816485367955)) (node (lf 59928820162629) (lf 9002839845076273135624) (lf 59928820162629) (lf 59928820162629)) (node (lf 8523800631) (lf 855777394937020458) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282159251) (lf 9297978751853001097240) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322675) (lf 1004384090159480844) (lf 135802505322675) (lf 135802505322675)) (node (lf 974919) (lf 828739302619283468) (lf 974919) (lf 974919)) (lf 3318163)) (node (node (lf 106113677910169) (lf 139650057355316) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362559541) (lf 134154579869812) (lf 4362559541) (lf 4362559541)) (node (lf 8389402717) (lf 87970862989332) (lf 8389402717) (lf 8389402717)) (lf 3260741))))))
set_option maxRecDepth 524288 in
private def p37014 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9ec46d814f0446087c1108ce519de2b34123863f0c82096c17c829a959b002c006825d0c920a7246dc14f1522342c1118245159a090a3b8c14f0ee22db468b477180b609ec3c88ca5029e216467b82230cea091c12280490682320c677813707ae0d6423182ef0faa1dc43f384130fb70adc68947d7826e0bba02dccd700b61dd23bec77d0fb51dd66818773859e3452272cfc50fcd016e02d8a6f19c9016e5b88d170cea335c10e8791194a053c42c8cf70446236c123824b04c20d046888cef026e0d6c5b780a7016e02c464c8c8300b600cc27287c90eea1dcc3eb80090c760bca5b7cca519de04dc10e8b6f16e60a7414c86530d3a0f541f58d1505de1f5c3ba87c909ca0b4402a8c99004e05042cf81f10a5e042a46dcd13044600340248051053a320c68583e10a0a0adc46d8d149f9f11dc028867709411e8623b80510cee128a3bfc77f0f413f1643687ce8f2301340a7885904463f1412586750f22345a7e2c34b1f83345c5b8c14f16db21643c8ccf70e1a344228cc25d002a0a72289c58f07210f8628c85df0a25053e11182a3057e0ae46898c8319ca1a5c0548fc51f82342c33b814f049209ec14282d905ae335c67b8d1107c232943c881670ad61c3468b4791843e04cc09f8cef07b60d6c14787d110be0c543ec82ee8f0b13bc28a44198b86138a1f0cd110cbe33dc23b8c830546050c019832907c213e425084a50b76138c2cf8f8f058a0b0c6588c991a060f8e0f6820e87c302a434b821f01921e343c887710efe1f3c427828f0d5a100c4f8414f9f82342c33b8d13057e320c15c8ce51f8a02a434b82a306263f3c6528fd119de0ce41a08d170cce345c39e8cf7194a00cc0548697043e0a8c5b88b6d16de053c3b887cf051e0f8c1f084190d5a0324283c84f09fb20a43c8441988ee13e428384fd094212942ec85bb104a15c43c2860f0c0e20ac3158a54829f00cc23b878d0f3a1f9c064841909f212942ae83b9029d3f4601984770152087c1ed8137051e1f3c3b8878d0f3a03240a684f90aba12927e7c3130d2e087c1a2833f069633dc6778d1707b61cf435d828f0f9e1f443b887790fce1f6420a83a305e13f0615f8c83057233940548d130d2e087c15186690a0a00dc7e08fcf19de0f6c14787cf0ee21e340644fcf806e11cc19f8341194a345c2af80c909121e3c7e6c85f0ff93f0615f8c83006e344c282866908e60ae46728fc501521a5c10f82a304463f3412486430cea345c39e86ad108e212c3b887790f9e1ff4147848907aa0f6c2af8cef1f8232927e6c2b919ca09ec537ca6f19ad3f2e42386a89f8b02a434b821f0546088c007802900a208fc0268d0b194a11cc334850501921e343c787710ef21f3c3fe828f09120f541ed855f19de345c56dc6c3061d216614282231522342c42c800d005201346528acd048a0c4c19c834719de345c11081370d76157c0a6879d0ee21f5417a83d507b60a646724acd809a32940248c830052003423982230c82197433a8d131a2e14142af84890ffa1de43c7829d19ca2b1605482af019121661428a911a16088c121824706260d1419c83470c8219746528cef1a2e344c09b855f04421aec39e86db10b21dc43ea82f507aa0f6c14d8ce49523088c0288677048d29be1638d1491bb11a465848db91ba0b1c1688ce51932236c05b829891b73454689869d0d262dcc14b8a6f159a335c1678d0307ca33bc46d8ac508a23f1456d806b0d6a14bc56b48db91b60d6c1268cf715220a14662866b06361aa41188fc990963f1e42f87be959b1a7453782971a2a344c349864911ba01a412f825d1f8e340c13d8cc51a2219ac33e86a9108e0b9c1728771020a2b34429851b085a1ada7e3c0691f8b113c0808129196129be68a8b73193214cc1698ad71a061ad40788adb08a629ba7e1c66b007208da7e0c13f061d3efe1628c989f7b1aa47ddc7cf10da211a7dcc6070b7218ca7dbc795021321e43d84107820e00540844fb586821bc27d9c33d06d20f327d8ccc51a130cc46524963876e0e8c1dc896299d70e9c1dd8978968f2d1c3698aee99c302f42fb4c97992e338464f82c919d5338616982cb1921325e6708c97059a34227d7c6fb0e2e3eb6232886510ce1fca7d5c8691f53215c4034fa78c3616fc3194fa58036002c33984a29f47186c2aa85b90b453df630e8f7c9f4302c415d80da97332e645cd85a29f3f0f94188865105413e7634d829c9f370fec7ccc7370e6a196a7cbcf6903f63e560e7802689cb1a0412844df89ca162c26f4f9388ee15ac33984a49f231d5c22f4f8f8b8606fa7c6c5c303813e2e4168f8990e620627c3c1cf017d3e1610689ae9f070f240ad81be8afb160c2be874c9f03187425684eb0a613dfe30d8f7d895a14d27bdc4ad0c3614c27bcc72d0e8d3dde275850e9eeb18642db816d077207840cb8f738f6221e43d24f718e0e11727b7c61903961c940ef8f6d8e9a20463dc883511011546384865a83871a742fb41b98386163c0dc43f5898e12142a887fb10de20421f9c3f50bea0fca7b5c6970d4d3da60be81cd03f53d9e50e840113cd3d960e881f49ec716742c6809909c13d862db83a90e253d7e2138f589ebb06ec0de809307953d6e30985a50bf618a27acc17303b918962d886249eaf02bc05985f69eab04fc1864233843608ca7a9c04701b9) (ReplayFast.packedGroup 6 0xcbc652878f1a2d001602d8cc507c63394689866b1a2a086c15183cf19ee0c9c15d8c83006a08dc3df885f109600147fa8d16800b1b0c02d8cc504360a8c1e78cf7064e0f8c6728d130cd60aec6418035046e1f0442a879f0706061c1148fd50826118c68183e500093f56361805b198a086c15183cf19ee0c9c1f18ce51a2619ac15d8c83006a08dc3e088550f3e0e0c0c3822907aa00163c78ca5000a052409983108f1f08a43c74413879e33dc1f18ce500b6331410d82a3064e344c33582bb190600d411b87bf10be1fa42094a6f8ce61bb21f1ca6f05b60f8a7dfc2711a210f8e7ea80691a150e0e1f18cd71f7e01a41c18ce505b63f56114825906f63fc27dfc38319ca342e64c88dd859a34523bac05b198a086c46e43e3870633943ba83e31f7d2376118866b1a250f8e46e83e31961216e05c852d02021fae03385a28f8f21543f5478f827e0d0c56d477384520dec12d43e382520f8a252c6070ae10e0e15183cf19ee08a402d8cc504360aec6898c83064e19ac01a82370f7e1f0442f885510961e7c7fd8fdf194a0e0c002831106160074007802502660d54150814d0c821a4c2ae84a50d5a1cec37544a589f214147ea438380b6331410d866b006a0f3c67b8327046e1f0442a885b0f7e217c3c782290c86194432b86b90d860a8468b800d014e1cf436d8fd70191001615d8c8300b6331410d82a31a2619ac01a83cf19ee0c9c11b87bf10be1e3c1148005001a008405382950ef203241aa84f90a0a342c33984a50942196c2b38fb0800b0aec64183cf19ee016c662821b0546344c3358035064e08dc3de886d0f8e1efc42f878f04522dcc15086410c921a4c34d8d1520321cec39e8d17000a340c3b98cd707020e0c3ac822919621bac238876d05b63e8c062c06f04b900161ab805b198a00d41e78cf704360dec66b82630d0609441688055000a3264062810d1fb5406602d8cc5043619ac01a83cf19ee0c9c11b900b8f7e217c42586a69fbf0f3c67b805b198a086c1518d130cd60aec6418035064e08dc7fd87bf10be212c114900b0686345c39e90191fbd3e7e114837b06223e7c325801504bd3f7e39e813f00b6331410d866b006a0f3c67b8327046e1f0442a885b0f7e217c42581610aba3f7c36d501980b63314335800d009e342c28286ad0d260a82805c13f0546344c15d8c831ff6016c662821b0cd600d41e78cf7064e08dc3e0885510b608a41878adb0ca21ae468b873d0db615740b2800d05413fee02d8cc5043619ac01a83cf19ee0c9c11b87bf10be1fa41ea83e51a06118c2094fdd816e0a723bac2c31a050f3e3ba83ce9583013c0b343cf80b6331468982b300b633145608c83006a344c1e790131a2e19bc7fd83d504363f7439e82371fef1efc42f87e9082d2b06689805b198a0f3c8098d170cde3fec1ea822904362b0415d8ce51fba1cf434b8ff7046e1ef43df886d10be1f3c425828f0d5a402c05380ab09f2340c64c812301ba405e0058fdb9fb604027fbcd1315820aec6728697079e404c68b873d1fba016c662866f1ff60f5410d800100720a3c65287d10f9e0cec42f886d0f7e1f9c118841504c211841e54ac19a260f3c8098d170452016c6628ff7005200f401c8d0b194a11dc19d8f550c861b1c7ee873d15821d1c308860f09493fde1e78fdd00b633141e790131a2e19bc10d8ff6a02b002c080501384520cf4361830ca0170b24161900b193201a466b4fdd8452016c662831306663f74186500f96de1ef21e7d003079e344a7d8c4af09c50f3e09f805b1f6232947fd82ff0266403c0c383cd079e119c13f90119a061dcc66b500f80b6331410d8fc30f8221543cf8039029140361338cd6a0170b0c66b827f04b13fee2368ffb0eeb0dac66b83690ee9402609f9007808e057a802c50b0bed3fee8018ffb0452016c662821b06160c243618133027e345c652866f00720cdc11b87c110aa1e7c0a481870799400e02d900319893fee02d8cc51ff6400e1598d12a00302c414c4fff8d2e1ab27fec2bb053d3fee189833b194a0cf468b805b198a086c33780391fef08dc3df885f10963fda7fcc4b1004d3fde68a8d131feb1cf47f6448788e6157c2434ff384521924328825f002e0c427f8cd150596340a7f7c229002a007412f864b06213fb634a86a69fd716ec2d14fe9809e15ac0b34fe78d2e19ac3534f93809e3e4a420c85f10813f960ea81d3004d3f8e034825e8edf1dbc0044fe183a60fda7efc6390d4d3f763618d169fb707b46584fd98d3617da3eac85f10951ebe43687d48f07065c3c187ae90bb17c428a477f8db605343bf885c9faf13e42ae855f1fab12946854fd388ee12927e0c06f0b45122623984890db61ffc5b8c85510b52146034825c8f031e044284b6f90da1f1a5b6c0a90a0a3ef414748db8446014433b8248907b18f43c0883c90b3196c01382570cb6009c384818507211e4625b80268ef30074148830e8ee3088c33a86c30496003c186414f8d861bb202dc14f10b233dc3c88ca50652053c111805b04f6146467287711a062db4123800b04b20dec67783db029e016c28c8ce504f61dc4681822316da091c0058d150d3209641bd8cef0092320c054835711b61e4465287d70fb21de415587d1051d1dc602d88db0ee12db633a8fc08a3309ec1118acd048e18fc320851891b7)) (q (ReplayFast.packedGroup 6 0x2dcc38b50efa07e063a876c7250c2e10d437f874c9a17342c875c57b0af23db2874c55b0b45439e0e68f94a13f185c39286fb0e2e427c430479780f61e5a872c5af0e4a10ec68545318c4212b429850e3874e438637e8716a0af16f482b50978e4a185c84b50df81aa009a2b1c5530ac5437636b87a6a0ff186483f47b18c3211943f887f310f2219c3d8886503ba436e2c187168f2f42f408d880510ce1e5a86cc4a909a5435e4058794a14f088c1a7508b885e1bec1db861902da429c84550bb88a242ea823c619208d415e3739056a1ab05b40c945718aaa183c2b850d383aa13bc2fb50d1906620d43fa83b72165433e03b8196a19b0be41a74f598c3211047ac50cb8aa6050c2b250c9a0fa1c4a863c1b9037605ec1e54cdd895a14ba3fcc59f03751e6e3fc879a92df0ed41d5896e9997346c665826719b9202e43c880aa18b1cb480d50c3807e036a0ccc44f2035063e0cc857b031d430621f90a8a17f15ec2bc8366a05f155481747cf8aaa1f3a85ec68f0b6601ec254854109a542ee17c8ac2a17312442b644998932014a85bc707206942d641988350fea42ce2168464a16341bc41550578aaa183c82b50af82ee18840fe81f3038206f4079815120ed42b641988350fea42ae1db84648fbf0d8c3ef90a790f2429a854c24d06cd429e3f884648fa7215c3e950a58c221d1a561c3c1158521c62aa905687170e2c43850a388763db630b8f6ca11316dc84450a1a0f21c4a84fc87910ee425a84ed09b06a21b84374865aa13705740aa8026a13318840c181d103f5425e21c874ca12b167c2ce838ca127183c3a3509189d617da847c153004d42362d78f5b0dae329282ec6130bfe1c7482e508b8f6221dc0ee85d70e9942260c983e30e250e2e439886287130e242d0838aa0a341443874f6d9eda0772843c17b210b16f40de50838bc2178c1fb50818aa61b442b24fdb8c423f6a83fc1dd159f2b3c232507d8d961d1a801c5e30bb6400a83dc0951f1941e67c48862a0ef02340418026a0eb1b5c3895073878607040de8041209941c62a9847f0ac141be43c87dea0db218c389506b9fea218240ec879103a1612834c7010e0a196a833c5d71fbd15c62de8570a0cb0c6c71447f78ff21fda831c87f101b215c4065061878e06e282fc6130dfa1c9421a905d8e9a3fec314505b906620d43fa8464a0b318842298f64a0af056c2b850558ab217da829cf57004d41462bf84d2a09f1c747ef50438c2e1bfc82150498c424122826c6210892413402f81f8a09b188422490170fb60734013504b8b5a152c3135049888e3d9280fc7f10fea21e441a87b11066407c0ee44a58aaa1292823cfd702da20dc0ee87bb8ff21eea822c6090c65410e21f874c8fc3219c3f05041905e40fe43387a8a05b1c9481688111fbd40f63f887f510f220d43d8883303ba172c3144ac9959221da80cd0190f61409e2d886130396409c0ee503b8e621cbc32d50398ab21cbc36450378c26151431350358c3e1ccc22987588a6303ec29850338aaa18342b850318aaa15c2817c48b0ad940b60b98fb8a05715542b65029906a20ca813cf73032540960b68fb8814b060425885a28147028c00580a4a0470e8423250218c3203ac0f0501f8af618a280ec2f907e5406e17c83f69a17185c685501990f220aa80bc6210892400e0c181f49a1718a441588790f6221dc6855001839e03cc0f947a78b56154c3d347e58ff21f927bdc833106a1fd240ccf7b10313fee4158ff590f221da7f8c2f907193f9e30b86ff08521d327f1c82b1eb53f7e30b86ff08821d327edc44f03063d927ebc5b10c513f5625684e29f7f21cc4384fb98c3210840e581dc9037219c40d4f9f8aa616942b28f8b1eb53dee439887a8f4f15940c9881910e61e9a685c1dd0b061d3266bc17b03791ee641a87b8994b1c4c5b9c833106a21aa567c7b1159321e43f84ac382f61c1c1c64abf82ee3d9227ac4f50bed237630d8fb88fb7073c0fa47cf8c1a122c2b747bf877216dc0cb477589e63dea32ac6870d0a168a062c22507960de42d186870189104e32a864900c609721f1c86b106a1eb21e7c7af0f790d76339856b0de9039609180da800b0f3c67b805b198a0c9c02d8cc506ba320c01a83e301ca086c00283d507ca1f6c672822f01521ef443687cf051e1a5c6894005800a104c672400581ca00141148299003a02dc7cf8699993234541688cd68827039423583e320061dd43df885f10961ef443687cf06ba320c002805b198a086c05484131a2a1a64147840313b9104e02d8cc51fce344a1c1c0bb0bed0d768018229000a0d748008ce51a260e0c0568d0a870700141c180e511ba104a1c1c69700b6331433583e306ba0e0c3ba87bf10be212c55f435d87c6039400283cf19ee016c662821b07aa0f946728327054a1dd43de87bf10da217c3e7884b1a2619ac34b828f014e02ac64c835d157f13e4354441386ba32621f1c3cf19ee016c7df8cc486bb048c80b80de81cb400c1ae40e181c20034072435d95920d747f88ce486bb0f8c6818005079e33dc114805b198a2dcc1f8832708c62afc17c8ac306ba335c21f8acf1a2a1d64169868508250f8e1f18ac988e232c2209cfe319310f8e80183cf19ee340c231800515920f646728d03000a08a414c80b719320b4c68a4383879e33dc02d8cc5065a) (q (ReplayFast.packedGroup 6 0x3fd48c851938e060bf436451918a46463e2e9874aa31b175c3a6518b9eae037a833c1091fea3d668338f58a313196c8c3c4f10a5d46160e882f921320fdc1f987371f3920fe33e88278d2a197c34886a9104e20fa8c1c80d0a4d460638e86fb0e9545fe1f885f6a2fb03ac22181e110221d323bdc55309c6137c253847d0ef63e242b0517b83a207ea8bcc01d02bd452e32586ea82ff05fc8a55165a2da0f8c7b047fd8ffa15827efc44122ca3f7a8bbc5810e1a065a8bac72522e71bec3a651038d96440a870c3a921c145c623f915ca2df13bc288516d82de0ea40cb516b8df641728b4c4a90a49459e022849e9f0b13b42fb4185830a3e128b2c88122c71ee40f05161821220ac314515f8e3a1d028aec5fb0da23d6c7c5cf8b0ac1456e7fd8628a2b33e244168628a2af14a4831874ea2ab158c7c4882d0c4d454e0be8026a2a31bec8a7c71d0e9945360f981d108b1452e17d8140a29319cc2505147800a0c5c662506da0f2158237ac4eb0a5d1bbe37a86430ddd1e9e2d586d10c0615943d38f890b0641b28a2c72508663db2260c6fd0b56154c36886031ec22184431881d1f1213042b0514389d214928a0c5d50a4944fe0be814087bf0f7c2ec44c38986207289ec5bb206144ee3998758a2531dbc3ce51278da23d8288fc0510cee092a872c109218320ac316504d8b6e18b2825c4e90a4540f617c8388a03f03ec7fec4eb0a6d3dbe25480f11edd3fb625684da9fa30e948934fc3808201142b74f9f80ca168a7cbc6cb028615ca7c8c04d0ae53e160bf80269f070c747e84f6f8c2a44a2419c5bd10652db63348b6c87eb11cc1fa47978a821e5a675c18320992b36309903c90f3184c80f44898cda1222439c6211f2d21be2e1911e90db072c87248678dfe4302432c5fb1f3d217e2358f9090af10ec7b748558c26412a052c6210149214e32f8fec9093089c7fe4845876e33aa3bcc01f0ef11f5e11087d69077089c566483984363f0a41ac5bd1f0520a61008f8483bf18640ef462d8c2618b217bc22105ed0bce11082f285e3088417842f584420bd2177c22105dd0a3e10f828e890b11cc2424231843608c211bc21b046d149630a85248acb154c2b245618aa61582315c6130c551d3630b874c83c718640f141db8c32076a0f0c61903c11d3e30b874e8e97185c3a547538c2e1d4a295c6150a5514a630a85288a47185429145278c2a149a11ac21b046908be10d822e900720d4401477790be1dda3fdc86f0ff5209e43788488f33215c3cc47cd90ae1f322c2c8670b0920964338864903f21cc40f480990e620222ecc8790bb11fbe3f7884490031fbc40044ab905212aa40ac82910291e2641487888f3f21543cf482190da20823b7c86d0edd208e43688528c7b20ec31e4821907218f22ecc8250bb1207e41385d88b0b20842c24803904616123bdc81f0b0912ae40184aa80131dec00447778eee002289cc6fb21471c940e590a2a26f1a04128c21d04a144d60b981dd8c320772313c6130c4d44ce1f2829b0ca20a6400e830ea05f16ec306902ea1ef05dc0fa47518c2e1d427b0c6fd1ec13d7e30c8f5ea173183c85c4fdd8b8643da3edc6210fb52afe3108abe9f3b089c7ee4851844a214256dc22915b51dc61a0877099df089c7ce424b8446092a124c2230491127623b849c894711dc25146c98ab21b220a0c55b028109161118244848f088c12342438446090a12fc22504bd0a6611382988c67186c319425d844a097212dc22504b5096611282588aeb15542ba456f8aaa15ba2b9c5550ae513de23d84f6893f11dc24f44a188ee128225cc47909710a8611382a08537089c14d429f844e0a7a14ec227053914ce30e85328a5f187429745358c3a14d229bc61d0a6d1d6630f8758998b016c6624005800a33ba187c229061d0c461148310861b08a4186430984520c22185c22906153d561148f5483f318840fc41f38c4207ca7b2c6211ec907d631081f483ef18840fb51318b7e1eb284cc44f213140e638090388a330ae428c4f698c423da2897c175037544b6022809a83f718840fd512b895e168a894c1db0baa1492893c16f0c4b16c4309819720821892892c4eb0a291e0e3c18836a04f05b48135119a0d61c4a86ec03f0135436e0b78366a173155437190b8a08b051c86e456d8d1e15b2800c61d095a168a7ebc43f20b920ce0de81c102a641da403c62120011ff623e84dc8fab113c0c1838c8f5b186c82247ab8faa1ff23d4c6131fae20cc417883510ce21ac3d490da8adb155403e85b7077644642c1857f032e1eac3d68857106a201c43584d10e3211f4365856c81e703cc07b8026a2470be484150db8b6e0eec03e868f21b544860bb90588c53184c314511f812a06ec88ec59f09c5446e1d386fd0e2544662aa85b707761a3c88b87170b0221a44358857106a201c3d684d1031e11f40a1856ea22f16dc1dd807d0d1e065c1f18716a22b08040de51138ce61baa888c2011fb5443e1e0910d85f20d32885c61b04022afa884c3c102b6421a883c61902da0772882cac908c9440e0a19030a203050c0de50ff8e561ca432d50fda16a3d6a87dc5e30bea1d1a402c867100943e6820818e9eeb03c47ba50dba1b6065a87bc17703fa02540dd50f5884a119256cc53915b143ce38b886110ef21e430b88770e991f6642f87d8a1e3) (ReplayFast.packedGroup 6 0x189a991c13d016a009a990c5ad0c5946462d684a90a7e1ad4316919110554b7e03492dea63f15dc2c086272032077298ec1830892080c0fc47158dfa1a3c38a531b90fe220440690290a4615dc31353198b7a02340ac81baa62f0af402480e2a62b093421f8ed8a6271a3c4df4e99a6263ad474c8269198d4c4e989826304de3362989ccf904ca3b72988c0ed0f2d4c3e30786111fa54056008801f01b53b5e80a80dc99e332cc72182651c613346678827304ce3342678ced704ca33c272fc041014138ee7138e3b04ce397a986c2ab054a3572753cd7105623a8a6bac355027e0c426b0cd6105560ac47534d619aea0a946b0530b801a00740b053098016005c0b053078bee4c160f380b502014c0e11e86e5069d4c060d2809aa5ff1e6c41b52fd83fe07d297dc67504894be60248242a5ef021c01352f5850e090a979cf57257e036a978c04702cd4bbe2d78628a5db149c2e38626a5d717f431350378bfa40da974c0ff01fa009a973c04b25cb02b406e48438d9640ba255c5b10a9601e4316904122d911d623a867f0956210c34852e3809a15d2970c04d00a215ba878d0f10c4d4b7e12f87050eb149963c5925f8fde1a42920c48b012d11060b986fd0b5e11049329129a48218a2881c43d0ba300b488381e10ba207240e380570b0a053423a91288f9f209481f9102844316ec81787cf0d96050c92f421d843a08841b252dd8bfe189a96dc229044e0fcc47052d98b6e064a881c5b71ec2440c0c952d58b72181c96986c31eaa4b5292fc6fd24bd4b5e2dc860725a340ac9689030a5ab1bb4339856ea5a740c4815813f25a3013c0af52cf8bc2178c1fc52cd8dda15d2965d0ff23e54b2632a825ea58f12d429b52c589e6009a961c5350a66167c2f981faa58316ec3e752bf808e012c2b740f3a55603cc7cad2ab03f207dc0c08f94a57b02b408252bb8b6218a295cc6910fde1f1295bc72525014ad62f8850ea56707440fb52b1896a03e429b52af8ce6138204bc09709bd49fe37d927ea52f4abc18e9296a55f37e41988e26a55b1bfc82e52ab839a05f40fa51598bf6456289fc1cd227d4aa66528628a54f1a4403f878910854a9601f80dca54714ec950c4e90a4d4a7e363830ca2a706048a9529d8dfa1bec508529b8b7e138a94cc6d1214342842b05297863637ca94ac6fd24c14a4e398875896271bf437d8b1295e31b4c3688af0a523192c378528f809a4a3633a824aa5174a24221843914e94a2621e8431087e29fa4cfc5af133d4a1e0278fd2a50b1724314499f8b5216dc4cf52838c021592934d26724d14a0692d8626a4cf0c7c933527f8bf646c293ec16f032549a69348e62a4f71bec93052798dae18048d8527788fe158a93ac6d324e71c7488c874ca4e31c4c5b9862696231bec37e8b10a42716dc909526f8d8a3d52936c3f719de0fca935c00d053949a618d8e36a4cf0ccc713521581624852932c5cb0b923db2931c2930cb51f963f28882a4c316a436886032361497e0b79088a0d73d8483590eca4bb02641e2817b1f19484e2ff86d3242618a291dd23b09b5448e2229122a04305cc810525b90ee20aa92cc3bb00ee063a0b4c6110a1d058e0b4800f02c5495e3688712a4ab11c44ee5253801a0272928c0eb10ad493e40b8562a49b012406d524b816e009a924c4492309491e3838758a48b0ecc84650cf8776433a921c0b105394906833882aa47f41bc3d2523d80c6437291dc0451fa548e623d85f6a36b1b4c8da52378cea1baa91ad12724672dcc7ad523180f6046a917c5fb0c4d48b680c8f5aa4571d944f552298e3a1bec8be522781d6046a7ebc6ff1fad48960848432a0871c7482152238b4207ea810c43d204148862fb83f9243f1a7405e829c9fe3163c2c684451fe1487621b81de9eb31f8c3f087b910fa3d6290dc1d121894866024824aa42f1bec38952158c820a72909cb731ec1484617c920f8e660fda8dfc0ed237e149a906c1cb086e441a905c43d13b13f4603b8fd0a413073c07e81f2897312e42d1514582e64512903c0991fa9447688e8f8ca40b158483cd0790e1d480e2e087aca3cb0e548f2520180be04128ffcd7f065e35728fec0eb03bd47ee32586eca3f302642e084e309be3e4c8e3449d8ce612728fbc86b23eb40a431451f38d821bb28f8c179013d47be0768db0a3db02b406d51eb873a1c4a8f4c8250e25479e2ce84e2a3cb01cc0e051e382f607028f0c7270e8d477e256852ea3bb021c0bc81baa3b7012c24f51d98b4206f28ebc5f30a29475602591d38ce6128a8aac5fb0b4a151423f9154a2b345642b251d18e1a39b28e7c68f21c5473607785249f9720847e5505180f61a3c82851cb812606e28e4c3070d91471e2c5859f037d471633b8fd2a387170c88e51c19d0239041338e2e90632034418513582ee0702219c433039644d28dfc5d503b546f623e8562a37711f4365902aa37301cc26f51b788aa07d28dac3b30e2546ce2f88746a36342842b25183a30621fa8d7c4ad0de946b629190630e9546ae05680dea2ef3e242b246d98c06051c36c8564899f16d4365857508fa13548bb84cea3531c1c22a8758a28b072c8a251a7813a469600b815ea34720343db51a1a1fe17da865c6cb2195467e1d98193233b160c389519b808a00fc1f051998a1e465e02584a2a32b011c06d51919016)))) (q (q (ReplayFast.packedGroup 6 0x89c310861f08ba0a441ea8357124a0b741518313069a301c6098c111832193412b9377181a01044298027108e04cc3d782ee9833098412e806326ed0f3e20a859b0b32308c16f87e90d7a4db41c782270c42187c22e829107aa0d5c16e826105460c4c1158271069a0aec9bb806300820974326802718de2e9c62081330cd600d417783cf046d1fa620a8c2305be0b7480d9369167e311c605827118b5105661182df124a0b7415183130bd2179c30f862108be4da460c8b3f07aa0fe415d902d082a2a2c3f48fc726de30246288b970cd600d411b536fa6de2ee49a4933916be09a4600536f84c2098c138826f26de2eec9a48b60a05b118c8168bea983309846238c0b04c609c41378c18a6d30b7c2f485e705720fe459f936898470b7c6114c5f967e2fba611c61d0c420b84083938117a6308c5458c5e98474e0463882dd0c3e188422f86bd06e20ae4611826718254e06310861d05c2041c16e82610bce165c2cc861f0c36176c9c1822705724d8c9c0845f08ba0dc41e082930eda1a243a386e50dbe196c00d801301362f945f1826516b94e069b186210c3a4e029c2c2d317694e0e2f485e70d7a0fe459f8c2b059a2f1259fc61f0c424d149a58b3ea703041c5da82d317dd2fa62348be8a6ff2f0c5dc8271179524a62cc859b12514dee0348258967f4d1430f862114f62c662218b18924b2494310861d05c2041c16f9363176924964928b3f26f64df661582cd18bd4dee15183130b2e16642cd858905720aec6058c5d173219ac01a82370f8a316462f87810a064de634a86a8967f249416f8a8b8c422a2c2168439088610fc53d901b14ed2a2e30f8621167e2a2c9a28425203629e259fc61d0c3e10ac0788b3e98334dbc60c501b8bd2179c80d492588d624929bbd37704ea09bc606537796ea09c45af53758082027a9b9c27117ed249639d8924a6e3018c12e536f84b2018c5ba4c3980c6096252eca5d14d210f454f4a5d888610fc52e4bbf8c3e2efc2218437154d2efe30f862114d210e452f4a6581de03ac53242dd85be0b72164c2c9177e0b4c61c42c985960b245e951458dfe45129b6c61f0c420f9422e536b88c62faa9b4c2e126cd0b7616e902d85c24d8a16ed02d05ba0a8c5f18bfd26c32fec34a9360a6cf4d8c5f743dfa6361d3a1eec82b07ba0f7a9b2c5ff10d94d8e30d862104294d86998850317e94d7e30f862108bd4d763a3876ca6af17a42f385990c3e166c31083f7071e117a816c5e70bb640b49ab535b84ba006c32d53598bce176c9abc747124940b681685e90bce0d0415c83faa6ab009c9a8c257071d40b611c89c7047216642cd862126a240b49a389a526aa0d1419f838ca6ab186c30f858913a2275443685ff0bfa17ec4e989cb139e1b9c81953538bf621b2816d3510472187c31089a513aa40b44e15351847227129a7c45d07194d3632082a0a69710dc21c8a8aa69318743108127020d4d1e30f862108b94d1630f8621085a10ac20f8a7ea67b01641284b9f89961a425c7d25b08bd2e2e086810685bb2e3c16e82a30626165c2cc861f0b3618842c49345267a1f143c0934705762eac5cc866b26922e2c5d6869508d6117c1bd8371069a0d3c5d585e50bb61aa45d1851509fe3e4c5cf534985764d245bd82d117594d2630e862105c2041a9a3d3450c3a18845c98b9b1856317c166928b17892e4e23586bd8c3e18845c9845e82731af409c81c71ed94d162f485e708364d1c1fb82f90c3e4d149a4844308562a7c16b8b06a6934d1430f862114ba29e416b842d14ed4d1630f8621087e10f4212934514d14d1e30f934726924d2c553842b05ae2c629a5c44326934d1c30f862114fe297c21682d714f54d1e21c861f086e1884534841f268b0b5c545533d854608c4332866b18dd4a2e0918106a4b70f041094bb1878207025c9d25b08b92e3e16e8b87171e11c45f14b8f8c3618845f18b7f825a0852552c61f0c424a2a16ec2b905b924a61de8390924b187c30d876c85bb2a9499e861b0c422dfc49282dd0421249611c933d057e2a945bf820917462dfc5c7861d0bd2179c2f286210bb611a428a810717360fe44928b7b07b224a25bfc61b0c4204bc10a4aa5857e2e3c99e82390bd2179c30d859b0c4216245d58b7f07f62e4c1ed9345154a1cf45d8834706960b840df8210a68b179c30d859b0c42176c2c48747068e0d2c2389343837e084a5bfcbab16ae179c2cd85db0b120cfc1a0833916fe1d1c5d881bf172e1cf49a153418c5618b42e39340a68706344b6525b8bd2179c92d53418aee149242bc6fb10ad4cfe2d7862ca45f1694917525b85f20fea551c5ff0e3a496c31549298c3a188452f80ed1545249630e861b1252249c29d8924a67b0afc5c1533b806a08ba99cc61d0c4202dc034810a86c30d84138826f1a0929b621c844314d90d8675e827519810d7e1b0858306bd4cde1a7856b06994cd60178232a66701bc0348536a66319ac995932f9f921aa2996c67d0cca4ae4995c0350465384e9958e1306623aaa995c31d06363822994c5c104161eb2872c0ed0a8643940ef52e58d6a1d3a196c4a90a7e1492190c6c306190c5e18b8e191d660c8478a4319807e047c9724317862e38541968eac862f0c5c18c8e0aa64f12cc2974f878c1a13ac24a850e81fb03f47c351a18c224682992c5ad0a7e) (ReplayFast.packedGroup 6 0x2efc35e88510c7e091c5b347e98c3e18845528a79251210dc57e46bd8c3a1884005800d0215119e5308a7314da29842338ab30d7a11a456387e917692b1e56382ab17052b1e16e861d0c422ed45f59349020e2d7417189bf04ea2fda559c61d0c422aca233ca6d0c3a18842338ab3978a041c0948bee88cf298423386bc94e730ac5f486bc94db29849be8a61172529ae5d682b118252986530847115660b745f78bfb14d62dd415b8b830162012414e8fa10c820b8c1234a6b85ba187c3108ac714e629ac80d8a6c958f0b7430f8443086e10f4565901b158d29e630f862125122a9453c4b69867e0fda535c61f0c4229cc21f8a6a94c32acc5308b690fd22fbc9c28bfc96d32acc2f485e716d20fdc16e841513ba2dec1a0935896d30b7420a89dd167e31745cd4a61a6c610545598b690c3a187c310812905ce2ab45308ab101e2110c5e24b6985ba10544ee8ab30bd2179c13082eb025a04bc5bd8b8707ee0ce419f8b68970f0a6414d800d18a12ace30f861b0c422acc234845d08be4db45c3925b26ad2e1e559846905ba10544ee851926c604b45bd4ab3882a0b74559851908d62dd44ee4a8d81d603bc5464b7b97462e1c1598baa9567105416e861f0c4211ac4ee845d26da4d5c9ac834716e91fa630e86212515105630f862108c210545bd87e9180e2acc5dd8c4105ce117c35e82f9069a011c7d04bbb88c24d6455987e904f62dec230834126ad2ace20a846105ba4d645f184610fd20b7420a8bbb15662d9a5ddcc07082a118416e935917762f8e0248c5a977726fc5bacbfb05662f8a5b0c229044e0fea5afc2a5056630d2531c69f0cb51fa6230861b0bce187c2ed876d0e8e187c53184610c420efc5bd85e90bce0cf43f44a63882a118416e8a63025a0baa531c41508c20b745318ab382560baa531d0c5082a118416e82eb021a048c6268b5f16c2298c6008bb905a2304a531c5970b12138c189866b17ea2d7401782350f861e2453184cb183a2f2c1688c7094c718743108a63156601fc078805917752d866108c7305a22f3a5afcb61180230341368b5e96c348545b0826716e948561328273183943165bd846105ba17a42f3861f0c42431422f825b04b2192400a829d07f143165bd84610bd2187c30d8371218a1db2816c12b247931be324829c98bf17a42f3861f0c422f941fb4c4d96f6105416e85e90bce012419c8247242a0fea60bc46515921d425bdc4610c3e188422e8b7a9813302460b8c0d04c6307260bc26b04e23002604cc17189a099c6044b7b88c22cfc5bd841498b719d41234c518c82091a620d36b17dd301e20a84610c3618845bf4bc381620a625d3c049048d2dee2cc812d17dd16662309366882b301c5d38599082a11849b1812916f62f0c23182b1178a31045dc4ba78b3210545d38bb517d60b7430e8621020e4d245ae8bf704ea308a5d3c46126c62e9c2cc841505ba04a40978bc517862d6c6208bb904de308e17389be974f166420a846118462e9c9b14c238b324daa5d3c12908c62f0a2ccc415174e16646288bc517722dec5da8c5b18be0b743108c2298bf0ad45e74c5b88c2186c310925a98a311845d38c510782316c80d934498b7186c3108bef0252085a628c599174e0b743108c5117062f8c5f782b118453146230812926c516665d3846105ba17a42f3833907ee16642308ba70bce17a419c83f70c3618841e0821318bd2e9e5d3834708c24d625d3c4150c3a18845d38be31772311e0948106974f118420a82dd0c3e18845d38b7b176a311c5ad82b118a226fc1328bbb17cb0dc422f4ba788c20b7430e861f0c424d2422f810706e20efc0948b8317ca2d741328ba6971f1aec17a441588c2187c30d84150ed91fa622f83f6882b10546038461171e0b742f485e70c3618842ed8213078216641fb833d0e8d16662cb85990b3616243f48b9918b6317615b8c5c98b7187c31089db134e27ac8a289d8971f187c30d8621171d314e00a829c98a318841df861f08bd311e30d8621036204bc10b4c418bd2179c9b1812f16d20cfc9a383fb0a324d5a60cc1cb220d105620a8c0696d3186c2cd86210b124d0a545c043048d1056545846105ba17a42f38b6926c604bc20a934707f64d5c28c82e716ce2e9e4df8ba3856230625cbc2f908bd2d9e9bb8b6718112da630e85970b122e5c5d18bad174e147c9b1812f05ce2d5c271827509962aca545ca8b17360b4c5d64a8b88c22a2c9b14b6796ce09cc6264a8b98a204bc0868313188208ac01a8a8b18b2311c5b48c5b26ee015c265933b00fe1e243e14a8b88c22a2a620cc5108c204bc16e935905ce26fc62093771811310630d859b0c4216246204c51825e118430d859b0c4216241589359183231061a5934298330adc6084c07980e2e0c15b8bfa980f301c23082dd0c4230649af8bef1847269c21389d898330b7430f8621077e0f044df8949134e422c4f54c079706118430f862117d6118c5f786bd26da11749ab851917c62ff49b993609503282c50d843514a52496481890b123a110448c4853950e11fc54047e98c3e18849448aa5268a2c1a20ad36d0d790b7649282a306260b7c61187e90d7a0b7462982b9057630246288b970cd61a5401a900b046d0b7616f87e90d7a0ae416e43cf8fb2212a16ec3cf05be1fa435e84150b361664611936d071e)) (q (ReplayFast.packedGroup 6 0xee42db86fb085e4f620e3c0e71efd002602e81c7039200243cf8148a7f71bf41d18712810b02140134b9787f62e5c1fc53f9888645423d2d03f0fe611922e8c3b902da16dc30c86fb085e1c743a6936710fa220443087a50f721c4c3df81930da217429fbc4b70d114d9e0848ff526cd4fd63718746810b0614129808501f212d403853f395b60e4a8fdc63f23f54fc61988ebaa7df17bc2d153498c9a195c3859348a7db193412e4af38da22bca9f5cf2f1b02141479251b18b5246c29f4c0ad27c54f9e2e1809ea7cb0a1c9dd53e380be0402686c07b1a19471602891c4a7c311fc4c253df8df61c9421d90f2a7bb0d149edc04d04914f66389886102123fd48c69106a7af039c7be4d759aea0d3a39cc6410c861ce29eac13f061d4f4e61a8fcf17c54f4612c825b00da19529e7c5b9094a452449453cd817a0a829e5cff522e5494637d9250a79316342c7838ea78f16a484053c58b1a163c1c6539f8b1e16341c79317273d42260b69088a787190432886eca78303b429253bf80be026a5f4c71d17d14ede9db8e6ca77b190432886eaa77719d415f8ba6a7733cbc75b827319f54ede700818d19690df61bf837d0b452fa65f491508b1316242fb53b58d864e5a9d9d31720ed4ec6274853b0d6a4c6c3a852a18d6a03bc95053af8962138a9d6c53b25d54eae05880dea71f1bec221938ea7530a441fc53a78cea0922591c443086e2c8a93ac6fb24e94e2637d9388a74b18742568c0ca36f0ecc8db53a38d1e180423f906ca7431c748a886a517d14e7e1298026994b1b4c652539d87621c4a7c5c5af0bfa1b5c7c54ca58df632929cdc4392501144e2c68512a73303ac08c515f8da21a948af45098d4a030c284519f8b5e18a44178825207e467a8f5c6fd23d5207e031809e89f73efc7c486050b521b442b084fb103d3e2e2a2847f1f16189a954c6fb25514e5e33a86eca3e73fd48a850458766411227dc4fb0e810c1e8f986ed060e0fda84bcff5212d4e562a492eaa727088c1a653918dfa0e74846538f88ce1d329c6c5fd25754ade21d92b6a7173f0c0dd538982da428a9c3c42d270b44148a85045a36e160c8225383801600340805381877216dc3df819300e6050c1a6837b05154df62df8fd4959f03ac2158acf03c13ebe21788770af63eba9bbd1a30a494dae0b686fb26d64da60848ff526d14dce0b683b910ed4dbe0e5842120fd41163009044a6db1c242598fa2a6d70ee42db88610f4a1c4c19a8a7290ef1bec217846520fe1fc42eb8876a6d310bc9b3d1730bae441a9b0c423220a30827b9c42102da30647b987bea6bf04247fa81df0bae45ca9adc5b707721c5a5a0ce6507b2392a1c5c70f07161d02583c6fd0df62c1a575caeb0da61b445744aeb95d61b5c5a053599b8e0a946ed53579dfa1c34788534988f2155c2d1512f8b7a054c89753458a721514524506d8b5241b29a1c2ff267705d40a053318b0e16540de51d98b1a476298bc229044a0e3a986c5930ab20c3c1c74beb82f62fac0e047f98b161fe2980c4b100e14bf602f803f013d4bd62e181bb037a02641e550758b5241d240fc5530c02207a962c8c11186009a454c8ab1152009a947c15b24b51ff62d486d724f21c4c0a1886303763e242cf87fc976305ec5d847118e2215e438c528b8ea24a2683192a0a0db41b438c527f82f6024c1e281c0a4b70f248e5524586aa0d343618310a47b05e404481baa14316cc300847f0dae428290dc099079206e290ac7070e020c32908c60508fe4a628dbc5b7028e49e20fbc1f903ee163c2f18632a2e3108c20e8a10a2db162c31951658c2e3fd440e85cf8b9e45ca8aec6330b16163c29b85f303e543863009276a19f08949ad42b5856a4cc238ac3a70e2943162d7927ea17316dc867502d8b6e45927f8c5ad22e13f7e0b98fde9fd701049804fe78b4a4572779c45124213a9e2db90e09d3b16dc8b6485f870e217a3f4c6730fd1342e38e8fe699bb0a048164ccb82ee4bf207ec4f301f931ce058931698e3010c97a4c5d816e0a6262dc3bd1fe131360c191b68db3113c90d45ab8b561b62620c61f19b9304e0bb8c12925316e44944c3586964a3a615c5bb21713086392842322e5307638e842f1a1529c629a8533096a4b1211ec2f9047a08ec5384c1383fe4122606c5551fd5148e29f84a90a45301e0bd809910690b8e171835498030744310872d0c2217da5fec1d103e52fee0fe81770382201c83b4bf789d20cb25f5c58d071d2fa643d8fbf0e812f8e2dc860720552eae5d58ccb04da09cc74e4bbf88ee195c32285bd0ade40ac0ad86ec97771c742ff85af0df64a025d6c287048d2eae68d8ef304ca3b325d1c31b19a12e4e9868ea6970710ec5b3c74d16bb160c0ee4ab384560acc6b043eb87d617da47dc61f0aae11e447cc707156523de47b853b0a8a23e247bc8fb0a7e23da57ec47708f605a2565c47708f202542e184dc958f11ec23c852e956705ec2d14aa583060e4253cc24b05ae0922424c0b1109129ce1dc92d894e30e2412982551fca3e641fb4a6d84720d3a530c6fb248924de07a84f30a6d24a6303856e8fd315ac25146bd8c3a186c3108a7101e22b72233c5c90bae411a171c34d0d861baa16ec937166a151c59542c988ce17a42f38a6108360fe416e8b3f0fd20ef449482c90c3a18849a4810705c6) (q (ReplayFast.packedGroup 6 0x44245d88cd7147e055c0a8840f13ca18cc73c8f5f8806286a73cc5e30bc2177c46088c303ae0be41fd829120ee4b1448b93e300ca507429b8a46843b0874475c403093b1d84510421d8ba217040c38451062623ac004849d0f5a087224ec7611421087636886030b8242ec5d88cd702864f1c7c48863043a497404a89d5123a0edc8ce8ace843b335c0ab8a450aba127451d849f076e11fc4ea8e7b24fe151c48e40098da2180c2d485530c321bf41d1842702e64fec94c926110c211cc01d810920de20747af81e1043a002266bc3c119ad23ae46e940c8ba311441898e790ba2443446e88eaa21b1744453c403129d174673c941510fa1f8481f86fb08a20c4c88683b902da07242e8908b25b21b2c10e8143112e4ffc453510d88a239e488688dd12b14436a0a887d104a21ec7c486fb0b52180c36893c70e264fec0a18395076e103c4a6910d28e7252411c894687c70ee403e868f07c519c633882369cf31d844af83b902da39e4567891c9cf30b8420789ea893b294c3688a3b1cf211fc9d189d5077e39c424e8e66a8c701a40805369a57e0372029c4931f864afc97080529edb16bc21786fb02da4da42338af19056518c7b64451a8e627f4578846108a21db2473c5af28b91146a3d947308a2239c2e087ad13e951f60a189778c064f1a473d47311ba239c36881c91295239e47385d112ed51ee57889ff28e72bc423094730ed951e63478710a8eb122c04a84dea8e751cc304946515e21034a3a54778b6649d2a3ac95d26d62962a39c40d08a2290aa38c5910bed51be06b83e0a8db122c26f5457959a1192578d45715e227f2a35c40313dd515e2018af128ae27ba8b6c60922da1bd2a2bcaf10ec250cc4fd85af28ae5172a34c54b244d51962e08632969f3f942fb4b4b892a2f8a578d445081a1d841d7845128d250cc57885b314aa10ac18f8a0f161f1bf40b98b4a95e31b5c36583af15e216bc58786fd084e05cc18f8b4b86c61f8c81487b928c92c3e5858b0f205e2c22578c6cb169e2d2c8178af0a8d310343b083af28d21bdc3838a550b5e1c4c430886b021240a431485cb1ebe283aa34c40d0ec250c452a85af141e519e9fd886110d6042481494659ebe518e2e58628a8c317c42f0945f8916143aa2ec5ff0c51516e2ff92718b5e49c2a2cc6d70e2151460a387a6a33b15ec8ce4451a8a227f4201945108a227baa28c451288b10345704a6f8ade29bc8184451a88a118422888dd0ed95116a28876113f65114a1986050b5e18a4a2bc8370fee27b4a24c3a328915146206944593fa514431184610eda51442fe85af0c5220ac837882f104a5114a2ad433141d51161d785af0dfa5112a28ca5511ba114283fc7f728091146228907f0806513e20689eea0ff11444fe8ae187fe287a228c4510b5e17f431488370fee41fca2a944f28a21034a248ae0a8ab294483fc4510dde511c83f544ba8661db283fc9fd08a21bbc1d786d7211a1bf4a258a0e88a3114483f9429881a27e2a06c76114a541fe2288a509cf316a4508940d1475114673c86d108a210344f989fb08fe50f440b8ff5282a2fa273cc451147227f452a83af21421bec93c445188a227e42288af7881a2942228c45115ee1b44206894b13f607245f4c76113fd2bde4fe904512b9114622889f9081a114452847fd82864bd2228c7fd0dde39e422889fb0da21d8474386d10c0216a44ff89ed0df610bc5f483a315ed114636884510ec210ac92e86d1138227fc1db94289cf310343fe4af789fe4a62228c46108a11ff637787fd0dae27f257ac3a3152b109c0b9907e8ffb2a544fe86010b8611841d78e71141e0f2c37e80990ff92a5692e8e7915ea2a54a2a876115ed51561db94409cf3295473c92798ec2296273cc3af1ce216a437d842f24f239e418e83691cc5514e1e68e70a8a30e8c1d78ae0a89f17f42d7862910563fd4a0a86ef289650cc579497387460ebc1dc8972a89b0e8c1dc897ea897118431184518eda11442158e78a893109c23251438a76450aa23c6d11fce3a1c27f8e8ea88b109c0b98363063e1c4aa21c47f287951062179428a87f2bfc1d38aa8a81f13a4a07543d8b5218042b0543b8d1e3ebaa14c6fb10ee15ec7d64af1a8522bc457a543982e621da895c70922552a6e1db83a315354eae15e93aaa86f03ac221935ea55f170c04c83c90472471c17192af06a950d67e181bea8671c1ca18c451227550be36893a2a85b05ec1e281bea85705ec04c83c51f1d472e1e291caa8530c4c57886d716a1509e37286df0cb550962d9860108fe158438684cca40b16a490254238df610ec39293df22e621f4412942186561c3a0e3c1c726bd2406a0f8900a3d320448b950a38df63084851887d0af647a2a0fc42f01d611949af87f09f5b3eb4389541d81da13a4217941510fe220440687b9281e16040f0541b8d3a13daa0ccf990bed505e1d18173159d50562179150a8270be453654118da22fa2a07c53d0a49503637e921086db0db42d144a58b721292a05c5bf095a1372a04c23907a1501e26d8ff988f23fe29ffc2f927fd5016215846495e71b4c579540387660ea456f54018f2a046a9ffc3bf06a14ff62dc92bf279d48ee2219366a37712b42df923b26f91c6641288050e3246ec26653d988fe2c821f1c71907c61efa475c4030ba2072436888ea8393) (ReplayFast.packedGroup 6 0x17dc9588fe492db16f430685552582122c04a946102a613742cb8ff91eae13bc4b64b3b8886077a3bdc0090ef6289258ec6191675266683790a88ef726644588605163a00243b08bff14521b442d4877b144611fc2b088171fea413e501904f145d1dee2e08605012a16a43688b070c32280c0b9877a955f0b9c5574bff933222c42e087610c0a2c74004817b24fe2ffc90190811445480e04a907b03760e540a18a2924c21bec51750819452271c517847f0d1e411e37d920497ff2c7400486d114512c7646e89999832411c00488b1133228942ff85af0c3228a458e8a030da202542e18b3b82e61bf43bd49999162411c0048a2502f617fc2d7800924061bbc575945d17fe20b43b68f890e0e266404a85c31d0e06ec800853b0286420459d4999a88e26647435203801205ec1e0907b163922c6458800912a1473e8978026a15305cc21e90a8a24f1b4c8f550479162002460c89510b5e517441788250b7a16bc43789f10da6101c8f58a13140649fc4e38e67273921be947910902b6271c50181c710de288a407c04702c11eee40787bb03b522c6458800914593ede1f080d713b90e2e38e86fb071522c60049047116230643b088dd0b6e002451786fb14521b44389923b10c130660048a2a9163002451691cf0b6e51744158ff5001222c41d48fb7140522c62db945d105e40fc412882b02120024458816d0c32064c0cb92031406484c8938c18a407188ca2591cf8b6e51744158109001248345095103894e138a823c3bb204f0b9c4e34fb7a71e50cc5174e678dee1beca188a2e98331bf48814b1d94523fc45114987930e21aa4d1c5530da617fc2d7861913452c3643e88250e1d2a761d8947893471bf41ce817323d649c494c8861097a20724cec3c102f606e48ec93b2933315145944977a2a220644bb4987a052239a4bfc4970a2125b624585108fd701ac3f549438dc2464a4a0c5ff208d24062d49256897f0edc1d189c288a316cc90841c78b66473a0b8c5a90da24fea004c45108c2075c00484bf0e9210bc0b881c712020f2460c894092035134480494188be3992480c87702da05cc4bf41c782e212fc217800908a2071c884925d204e170466b927f0286480c48d8a3914a2290c49f80eb0b6618049af924e838f071c1dc800912b9071e0b884bf0012071c43b816d05ce24020e3c461097e1d240b88451077e1db400491090b822d2492e927f0f5a127c733941f038d24fe5288a3908fe290a448cb1d27b22c7a0e3c943127e11fc4a04171801205c47db8171097e00240e394391539071e8138171097e10bc37d800908ca21dc7d787f102e61a3c7fa8b090ea2071c35a8b0c911f4a148b9477d83a64d0a0b8c00902e218f61db89d282e312fc21786fb0e920024228846108ca4d8443b94411f5e1fc43fa857b02da05c43308ff526be40a48b9875101ce172439187210c5218f41e0876d0b8218cc73485df0a3e14cc525463d8cfa039c1ab8313134625b44c3888f11221a3c17c863d13321df47bf82ef1cba147c4ce510d8c6617841fd5027897e1d24230876c82730bbc09c82f09f6f0edc1d18a9c9693023c0ab81b8897f12fc0049278897f002452a84bf001210ac5a48c198746283a5a4c5af0012283c0b994568f6b012405882bd18a20a7225fc461097e1db422883c102f61c1c98b91090b5e002460c83b70f6a072c2108b490286055c0a888cf14a2274c2fd8f5b24ba20ac4168a3902123e2493b81df1486039c07880eb1496246c0428093019e04c25a4c451001230641db87b50842072c1e0910919ae06e42e1807313a6496c5a48f5b105604240ef80eb12352d2621081cb1692250c075854b03be3edc08d4c1988a2442400487b5039610845288acf8bf621e423247b5a176287a25fc009097e1746a198a58897f12fc00485d108422574528922d183117460048a1e897f002425f814312ba287c1dc8421204d12fe00484bf0012174450f840112ba11441df84211cca00240b68c190f6a40fc9c0823913d117460048a1f084225744e98c191ee6042403e882b14724e349608a42897f0ee44ae4009897e17440048a0d074600242e884bf081e279c5068173159e0b8448c44bf801211843b684bf08a242ec2e8910ca0ff100c50e45d1897e174483f53c78a0e1aa283fc451243616bca2e882d1f1217fc83f814302b64f1c505521b8b5e517441b87f7289141fe2d7945d106e1e6c228907f072a0edc0dc80731386486c92d8a0528d2242a83fc5af20fd174625f800908a211842e890bb0ed9174625f845108060f0488485af28ba20dc3cd882d1f1217fc2e883b7143627149e3925d028628540dc925b00e651a448653ff8a9604722e8c451080644242d7945d105e20944168f890bfe174450d86d1278e1c440a18cd70b86285434782db13891746201840f13b512fe00484bf12b60ee40b68acf1232103c17089e6897f4ffc2d7945d106e1fdc25f9449129912fe2e884bf27ff16dc1dc907fa8ba41fc41b44bf897e44362018009143939e637086c88ba3229c25fc00908c2512a10ec665046d002622883130c3217440c385c1043a1beca0a887b10fa3e2441287ad1cf2154c2d486030da24f1c2b080090e1e1c4c0a18395076e335c0de816b0b0a270c25f921b140939e6a0a88830fee10bc73c88dd14160e8c2324e798b82))))) (q (q (q (ReplayFast.packedGroup 6 0x40bc0a186cb21113dce7b98967076225d27b9c3b307762a4a54dc9970ef61d9c09c895114562a6c517816d0b6e1bec89c8a130e5a306451286110e8e1b2c3738713246628a260cc13916231dec3b38a2b271a2c3e4158ff5271d2a761d48a98953725441dd89c692fb01340b3489b8cd608c244bc3a3077225f23f4c04f0fd1223e1d783b9129521361d183b9129920f623f8a0690071b2c3e3c6111ef1173e37d87e30fc2200c43e85ce8f631d6c22f47238e261c86430888f10d51a36307907c8d171f1c426413985ce04e21d5c55b0bed07762b79149206104e63bd87b10ece04e44e889c308822a6a09cc77b03ba0eac3d8842b0ece16cc1ab8a9d07aa2a6c37d89d1161e0ebc5889321105620b44178ff51f12209440291730bae17243918721263e226c44b89c120ae0be44e79425139618447bc8e5d0d9604e438787dd0d1a1a2c41e4b118e5a12ec29f8545138227344e5905709d6184428a850f0e8e03548e94b0f953610ac3b38e6713a12a761d5877b0ece1ec44cb8a9d075e27544e889c5138221b482b85fb139d2a763b389d10856399c4ea4a9b8eb627523d8c77b132e07743b383b70d1e1ec47d78a568f6310ac1db868f0b661ec460c846493071bec4b087170b9247da4b0c6fb21e50f8e30880d722490eae3bd87670756265c1f1895b1f6e257a1f1c99703ba1dec1f189d11eda27521f1d08b00fa3dcc5108a570b6605b41f186cb0f5217e47bc4877a7c2260a3bec3af076e0ee44b043ab876e0ee44a341dd8ef61d9c43b83ab03ba265c173877c92d7009c7f28f570bee02e4098477d8efa0b844b5477d8b8602543bd905717622a6c04a85c317622c4430c8a5713a2293c50685530b5205cc43387e32206200a213c1510ef907761d58877132e077454e8427161e110454a89ed163b0ebc2324b0f93fe2c3c5084427884e10bc5084a9d83ba170c04a817b20f606ec1ca8143163a2a747dbc42f1ccf42cc54ac5af15292a762d78a9d13fe294c41685fb0dae45da58ec17b20f60e5421584650b5e1fc43f987f5159a3fd441290290b061c4c31486cb0b9217f48179173148907762e180950ef6415c5d88b1d072a0e8c83d8a11141605ac2178f5b105604247fa81dc963b02542e18bb10ef6415c57a8a1121fa282a57ac5af02e6109c5669448959f0e8c1d789ec9087170c0ac8052875728dc4cb88771086024c3bd83ab146a28ec4e490d11eb50eae82b85af147627244f9842f075642cc54ac7f10fea223e7fa9029111d210e4cb8843140a110451d4843932e2a544218a3513e628ec1d786fb2119210e43b817b132e210c3bd860f0b7a07041ca85af0e5a28ec37d842f216a18a42e4917310fa20948644a9590ee05ec4cb88430ef6415c5d883c105f2162c2c6838d083628d451d8f5b10564d7c07380f10a6a28ca421c877163a210c50e85c3012a2a545d883ff13f52a560e58af51419210e43b8b1d0ef6265c7338fb70b5e424c2fd85fd152a415c56783af10852a5654a83a31415424e314886d105648945084fb78b8602540bd8bb120f60e547db85fb0bfa210e1ff89ff13f227d442190a29f6f21b41ff89fe9ccf399c51084411401399e92e8e67075e28844e286fb211a286c7db85fd28ea285a7dbc42f0b5e42b43144acf8b5e2b3c2fd85fd13f227b44fa884328cd2b3e314882b021210cc4f64a9583962a5421081cb159e282a733c0950b862ec44f74c198fea172c8fa4b1d969a21dc3bd9057142a28dc4cb8b1c969b28541ff89f2963b28ec9a98a3490ef1dec3b3887691631b2c25248779162256c45883b902da265c43b8a5693371b748e4496b93f6102c4f348b191622c744b589970856266c23283af1295266e3f8899b1832039c0788f8112ad266e2d787f10fea3fd481486290b9217f48b9899a92d72c74458877b169a20ac41b87f7132e10ac60c9405076e039c1738f7d12d530669af895e961f0ebc2d7842728ce0c7c587496b81e225aa5a6c5af1eb618a44ac85fd0dce40bc4aa41dda2e6175c0ee4b1d8b5e05b41dc842b28ad2ad6114822707e52a767ad8a529347183c89e49998dce424a4cbc75b0ef522c6173877b1162265c55a908b0eb62d32458c77b12a63db43ad8a3a90df1bf44cc81c68ef700243bd8a2c8f67050c0dc477b8ef622c49948c1910de002454e8a231f6e27c44d18a03209e16a436887b31426399c58e4fb78da2180c30c8fb7140605cc37e904f210316a42a9870f240a2184435881d205212f43134fb78b521b4482787b3142642ec51786fb163b48cc38747b38b521b443018b1d0f66218c416870f264a289c2758fb6a09f1a3c8134fb78b0614cc0e580e7086e078a58ec6031f12158423e84091f6d2a763bd88b126523064004886f0da202542e18a9d140605ec5d8907b037627c41ca8143218a28bc203943314252a762e185a90da2180c58e496d872a1c5a437c009116228a43bd947512da18345df85552652002460c88b3140616bc2ff86fd144621bc4f886d3080e0e748f58a1324e2218429f8ff5144e413c30e84eb0e6617dc29986f503aa074c035859f2632009a437ca030dfa4a3c43789c7133321841d3899892db05ec98c85bd24fe44243bd860d177e15549948009183222cc4f889c70bfe1b4c4b68a23153a21ac8148407264a284c5138bff8c3a13ac7c393271f32) (ReplayFast.packedGroup 6 0x2140f18083011906b62778562811b4ca45154083835a020c04285510b9e12ec3bd81e3011a18442b183e10be2128c3398746810702142a880930106173c3bd81e30c2204e41d583cb0aca0c5c0ce8618862f04e404281e30ef618442e780830aa20eac04983cb0aca16f404681bd206615bc0ba93a7064211dc2b184eb09de0c5a2b2c719033a159238cc08d0126035c121811f019e16f40de90330ade167c0ba832108ee142c29b8317a0ee238c478853f062d0eae04285510126020c2e7877b03c604e40bd83ab0356159430cc56315fa13ac277883311c62364478868f076214fc7934565819e22d4459883287571dec09c808503c6173c2a880930b7a01cc3089087206615bc1ca86cb075606b42b1c6110a290eae23e83ab216a16cc3888fab09a10eae27684eb0bca11dc2aa84a7095223c41d541ad810a154404981ac8aa3078c0429329027228ac173877b03c6020c2e786110272075c0d6813107c2145446d84eb09de042c03489c70d1e33c225ecd111d8a099477543ab82f616f424a85a30e0615420d6c77b03c62bf404185cf0b66184409c80d7019e03543ad89f11166271c4ee8243145e1a3c116942314261cb40d68a270c3a13ac95880271fca0eaa0d6c53f1c5d020e04281ad01061dec0f185cf027218442b1851509de12f22b1c0cf097b2bf40498a031166239483b8861084e3fd450990ed0eb628ba0d6c139010a078c9948a2b0272020c3bd80850eb62c1c82b85cf0b6618645018a2902e606b40a184bd05ce239225ec5fb0aa62184431886b103a3e248148563097a48ba0d6c139010a1dec82b81e3145217ec0418a0302e61d6c5178b070b9e16cc308861924b606e44e383950d1e4f7c8408b111425020e3bd808503c64ca409c81d70aca1c6447a88f3078205ec30881ad0106033c2c690770eb62c0a0d6c51508f617cc277808320ee06b40bf4719827202143bd905703c628a42fd88b3116a15942e785b30c22020c2c581ad0eb628bc37d87190a2a17cc277817f13391c6645a80cf023e2674213817f142617cc95b85370a7e289a2b2c1390ef602140f193291456415c51485fb078206e40a185cf0b661844827875b145e1bec2b286cb1ef2284c21d92b70e4a14fc8b98a2710f63ddc7c491bc8acb41e42b245cf8e32078c042896b215a173c17385c3012a0f2c863907b0b3e05d426e848f02cd173e04290ad0b8602543bd896b027218648448a030b5205cc21e875b145e173c813496d87922d224b5c719010a078c99481390ef605ec85680950b8641ec5d881bb072a050c3ad90c51455020e5d88cd7011a020c0a88027126f13bc06785148e3304e404281e328ea288a0f1c1e302721dec3b38a2a89ab16540bc9052899b12cc2d141e382721c640f18937099a2c049c88b32899b24dc38c862312d604e47c58a2883c704e45128139010a188c0f1896b0e3213342d7877b0a8a17f47c58627105e20943ad8b430df62abc34783b10e2d13362d78ae515d215142fe915508fe189c0a1882f239620944028a930d1e13344b684d48e3304e45128719027217f44cb85af145e44a450149378272188c0f189f091cb43245014719827228942fe85af02720214311896b0ef6183c0bd85bd24fe078c3ad88e50e321bec2a292b7263224dc573c3b1138d24de2d78627105e209430784bb0e2e49c434786cb154240ac39690d08e3316bc2fe85450c4e20bc4128ab10d1e41f42bf871891cb16bc2fe85450c4e20bc412877b0c1e021409c8aed11c6239454986fb0d1e1c5c38c8395094e12a4419893715cd1c662d785450bfa189c41788050b7a1c648f284d292d704e45158997215a02140f1896b012a0b9c849496b92d6078c04280950b8605ec0dd814320f60e5409c90c5945228bc4f886d7218925ae4b581e305ce021404a90938b860f2c88e496b827228940f1877b010a183c421925d159605ec83d8095225e15542e18139145e22cc37d909314261cb422190f3144e18744b580c501f24c02879c5fd2761424e37d85fd0b5e424c95b50d1a7ea1282856c13914452c0e17d8427269d078e09c8a2b132e078c09c8a25010a1dec58181390b6617f42a28627105e2014049807320ae28a423f90b509a92c0e09c8a250b6602143bd9057027215142fe8627105e209458181c7138e42b492d4b038b6617f42a28627105e2094042877b20ae04e45819155028606e41ca83c1160e1c5c347925b15312c0e58183c1215a06e24b6c0730afe25b40dc50c9838e271a85ac68f138d42b60a18a2522aa28a22e7c3a710ce440c2e750a382ea05440dd41e38ef604e404290890b52265c5178a251456288c04a85c31762280c0b981e310564bac849c53b1faa289a0f1c4430df604247fa875122e61ad42eb8a2727ae078a844d057145141f6a10871697e310dc57c4b118d963de2587cf5701c52a6e3659216810b1dec5888611027225442db816d153618643b38a2b0eb628bc37d91390882284c501872d010a28a45878f5a810b22d4459924114460214513853f09524c845f88585105d02162aa861d09d63ddc28a85f7092e033c0e9808493471b2c4d14b118272265c5178a25162225427d7d0310aea16ec7e74c198bf6051c36b919e95372a6c09c8f73132e1dec4a889f1138e28bc0b687670df628ac88b908d144628a460c8a252582)) (q (ReplayFast.packedGroup 6 0x43e4314548b85f2111481e83f30a320d3aa44c019003e0412a43c1bb051206f2a42c559061d520e0bd8391038206f4a40c06326e951fe0bb81f2a8f702e408254798ca20c42a3ac6050a1129d62158425083e29d2a38d03b0eb123e630f88f8a8cf1d5c2d1546182f605dc22b44d582ea135283ac6fb20e9516e096812303e54c7607d931ca8af073c0f9544d81c218447ab53f1801e0c4270ece1d066a4fc2755c3331d55512e18f8ebaa89304fc7aa8445061d511e04480912753009c7f293a8a87307f48904c4783da311a807c02f267a403c11940c5818a4f42a18c17704022ff28c1c6b501de460c3a5542390163fd4825857f0e9550862d8905ca647110c8ad4af188862bc2854c2d710a10e661cc90a8a31b1634991477b83961dea8b5c167037d0f7e35a84e907bd456e2d7916a9f0b3e1432d406f80de097243cc5af22b630822bec7f10afa21e47fa8579231950760bc80891f1950660b783a9032543ae8758b831055488e9118758a81b3f0c0ee54038c0e3f0c9e753e181a2036401353df9a8e0adc7364a638aae15642f585ed14c52fbe27f84c70909153e28f854e97db2fbc5f685a2818b0ddc0624839856620e29edc3d707b639329ecc697051d4f5e39e89fca79b3f2411b514da29a117a9e0c2d11b694ece595854116793abe00a800d013d385e757833106660c6c70b4eafa7660c7419a8eaea767381c18f8e0e9ac30054006809a9aaf358415b82ad1aad1b1635f86c506a5052e09b814a846b199411a42f386b60bca9d8d2e7063213729d5c183248e17d40fd527d874249f29cec5c31ff2009c04484dca6ef017c95e41cd839a07ca98fc0f10856077c98f9376a72705e40fe80f703e545be04a85c30c1a122c960884309ba054c7fc80cf22dd47c60de91f103710aa61548ffea72304dc0a4538f86863d529c6c017003a04129c5c5fb0bfa28fa878c5af21e14e06369945aa0c3082404a9060a6df08147d353678a92030c9278637a5fe0462179cb6f0f5e4cf431b82f2a64707040de805f00824c8a9a9c55b0aaa059a9a7c5bd02b24e2a9a1c34b27b52e7e32f8681173d4bf614481b101354bce05b82a09e2f426c2524871801a0412269c07b0a8e016a0c5c5b50b02062c26942538b7a21c2029c5bb00a508f6222823d05f20fcc1c4834d069e0954129909b0dd21b8414b865a847b111411e4ebb9d763abc1938f169d770c5418d8ebaa5db4cfc963cffb18414ade85d820e8a4f202c7fa8526a51f16dc1dc87129163050c45852858a5e14cc25a8100a4ef0d1c9d352618caa12e292dc69b0535495e0bb81ff1f19493e2fe85490c5518662a58618a4831184041523d891e143a293c5290a4e15fc8c7515d81f6457410285df0bc614dc91dc59f03e546f61e1907a8a571d44831852a982f1ad42168c1691b320dc3fb83b9085211923ddc54311b220ac8de87ba8b0707840ef85810b0617542eb852b20c61d4a857c02b0cbe141426484849c3b38741998e0897f742bc0e68bfa886710cc80c88e697632ec41a852398382018c140825c99d707fc0bd83c31f1a02446755237885e4d7a875c1cb0e4a43ac31643ab83c2077c2bd83aa91b3202c08488d8862f1edc18b880d0aee14a23ddc62b0c5a171c3dd522d8a86468e862882b2345489623683cca2bb08148ae47158b661c52581c1d3160525ae2d2896aa3931c0c8e450e18b4e438290ec11f25f9484e2e1923c9fe71a749e64fef86f60f947f78ff305411f3e1d487ce847b088c11e52118aaa4bca828c5b320a113060b784c09f070aac7c14c1d8bfe3072110c3a904412db610f8b6c87eb00c41fa520d8bfe2152901c4ed0d3d47de1a086c30de547d6a1b882aa3cb0adc08e4b8383963fd408487251705468e076854322c218b42e585c70aee077c8d193c0a37f02dca3147bb8af61eea8dec5cb0c551eee07687bb0a4d467e8b0841b0eb145de0a18864a2c7152c99051618a8618ac862882aa28f12bc26d4b5da28e33da566c1091fea1d3c3a885d716b915f621787f10fea2b347fa9029250a15f28a0c82b0c5544f6026824aa20f110c88351398ab61564186511d873e1192883c71d25ca20c4440857b20525172418d2e5110203c48b1452590621492433c3a510cd440e27592c6a1a301dc86850fda0521ee495d85cb220d43461d28196a193110c97250c59016042407681e103be16048a050b58b625172856c61d09d651c437a4979a80625d41ce8978a12704240f147218b5e1c82578c46702da16bc37d936715e1424602493aaa113163c1c9508184720d3283ec42b215541e68b081e2a0ab4c7ca12505389de02fa827c51507c213b49e682c105b6236a7d5c7470dbe196c37287469f1f155c91c4f8b82da0ee49b748f591ea22025d8d23706992d264998b438a862c9a599c54b0a7e24d2588c5590de12c0e182933a95d308a49c94aaf81123e3a4cec3e10a2a15ac8d9499782da29ca4b5c5fb0ac123d6814862c8acb159423c86f491e713ac29945658aaa187427593270ac923c630e909091cb125c2b748e38b3a01c246cc0ed237e1604294477b886e25020f1c1cb03c51c6603d84d28c3301e408d45cf8dae510a2a8c61d264e15422b2cf872831154632d8f9920a90eae2e58626862f1edc084880d10564bb20f1c0eb243904e62758c40811b12cc29a40838272) (q (ReplayFast.packedGroup 6 0x2204814861125da3d6c4f28747205e17d44ef81f30a7e1f3e07d89e28f4b1da44ee86fb0a621b2c37389e50f4a2524919928e8f4b17ec36586fb0b5e1e941ca83c107920d24389927113b226fc7ee886310d209344ef8f890f9a1a3c2b084c704ed1e9644f88a117f641ec2c589df231e407c4f14531830627640bb894902d6163c308876913ba10a446c92ef1eb617244f291730f9e21f21efd0d50f4a279c4ec89eb13c216bc0c18fdb0df617f44ed872508720f7c94089e30a8a03ec4ef81f30be614c23d2d0d50dfa279c4f589e10f4a276c21f90f313c603ec5fe859f0a691e964f085fd0b5e1bf48768725086a21f494087e10a7615144f189df01f614c417385f3137e07cc1d3824d02d60d9a1d0c16f00f216d41d087a5032d537627184df091e3fe2a6dc4e722d1529e36f94a6a9b32044a4f50d58ece27a2458c5b721aa22c438949978286265aa69c5f30a1d53363b189dc898705bc37e8ea709863a72a65c6fd06c515ce0ad85729fc70f0c8f14acd959a3f8aa64c5c104021eb291cc2f9207a0e343849238a98b1dac4ee538f82de16c4316882b105e41bc81f8363063a49f2801c76b20064e3c4ee876700114e3e4ee938f28ca182c99e89e8a9171d844f5538f934e4484885911113d6106c4ec876713d223741d194a913c941d61d79074a67b100c4ed528d82ee11640fa500393be16fc3b589dd0ece1d8446e8633129227a44f583b90b6e27940049273134e106c214900313b149961de948aa4c316742974fc1a5c24a3277dcedd1bc60b1477d43fd9f8249820e1c1c307f947460569284a34f02e49f1518b89e614ca86bc6111eed4346361938ea0cb178434f4e439c8609c4711486782de219a802d0651cb1398602091a69caf02b47a94e5381260852294c079095203bc2a0811b21ae14a2727c04f093d2b660b790d095ab15247e84ad195a214fc56c4ad195aa14ec56840b583de02d471cd285020d2dc6025900523151ffe1ea83108f1716f481546db84da38f2243ce41058a36c2239c2ad29aa0a8c71286db09761e2c72784731c96350c0248285090e090c1a28df688e75354712847316e21ffa243ce530076121a5b8c2a30cea091c0248d4288e71e2c72786db0976535471282a304c20a1c13d8cab1c7200c402c87ff08e630d41a083131cc11ffea628e568f17535471282a30cee1e2c5d68caa8f171e2c72594d51c4a0144151867704960c4c54882610db612eca628e57186a0d046fb8e49005a063409b827b1c7201645b8478ba9aa3894151828515210bce09b82f28db7535471282a30f1632ac36d826104f60a147298e391c961ffc727867700a2092ca66831300a219dc251855d0fd20d046fb8e49005a063409b814b05e61e723ffd4d51c4a1b6c729827b1c721e2c6558059050a392c13082a3006213243ff83130e1a395c61a83411cc337dc724818d026e2dc604082f30f0d1ffea6a8e250db60a147298e4b08e6533236dce5329aa389415186db009a30d41218e57068a474236dc78b1956535471282a31522393c26480311bee350c243ca911c9e19a402493bb0486395c189855f090e1ffc5b8873d0db61c3435d8e4b067239226a4c68109921a423c5d4d51c4a0a8c02182871a8604ac3c54d3980c2068c04d4b8f802a036a3c5ceaf01b51dbe09b8b8e81cb02b4072447385464bec61a8675251a4864130802900a2010c69c94d304f60a143c58e551c0239fca658e89276e391410f80a908e61a0402c80810f0e2dbc3b7933d026e0d5c3b88e608f170abc6fb8e4f1ca6392c71c84c9215e063402c88010f16020269cc2611a72353c6a48c7904f60a143348d4d1a82351c264868100b2063493280809a8753246a182ad1a9d535e71282ad1c65535615982a51ca9534e65a82af19552eb60218baca9a31404a67c115127953363868e56a9973a242648e7ea3a31c347254e8f9d1e474474454c9856e0aac72a54c792121b4c48d54c58e1a394aa61c2a301c153062af803b0eff04dc35d83250efd12262af803b0d760c942444fbb851e19ac7dd82a8a97f082c04154bd952215caa5dc2051fb552e60ad84a4a96f05bc3e74acd885e2b32a5ac5bb014552ce1dc9360a5c701449714c4d989a17d48d454b1843208540bb917aa95f0f0c3838390a95b12a42a08528a2af1ad48ab450989d2142297fd2ff24610cb62d7853f0ba60cb4405880d105621fc31385c922e5174e2d786fb0ba6171c94054ab8746399aa54c5a924e71b4437d9272a94f1ca48c9518fa64a1ad4415880b1fea463c29140858426021284bd2ef212e20aa9e5d3cb105545663689158a097418c825517f87de45faa52c03f013a133e00a80dc832315048b4418f81de046a0c5c4cf0286063c0c8870d0315528e30785f6a94305dc0fe8bfc811f023c0df549f81d62ceaa4ec3f307f2074c190462b8c6e18aaa4dc47d0d9625aaa4cc16b233a0e540de51fd885647f2a4bc42d21e54ffe03c93fe9283072c4a04a698d1e32ca1efc5fd0a760f7a3a9c4390d6a1c943a94a5f94be10dc21c8a6894bf297c2218aa6a68719d49a15495845208941c4549383a21ccc22983f89d2f524c74b826d0979524e115827309793c0637d875099cb3c042648ce4a9230edc34786fb21e13b062648ec0a8bf1834a2f548f875e1bec36b91b0a91b0f2404c8f8ca1f3) (ReplayFast.packedGroup 6 0x4c012802100362efc0e288a5224e22a447d910711a507162f085af08ee448c0ad88ab20c2110488d888711a622747b1919e820711dc36586d30da222942b988c2812f22fc08588bb082a233c29d860502e211dc0c3816d0206071445c8097113a0eec8dc8624838b061c29d8f6e8207188c08588bb02e2075c45f80210036040c443821123dd042e0b881d7117e008400d88b111963aec0858103110e084447b410b882a233c45888cb02e23aec473882f207e22340b685af117e11dc085853f1172025c44e83bb2372065a085c415119e22c446581711d7622fc08586cb0da2230c8178f6f1171042e20a88cf1162232c0b88ebb11ce20bc412882b1fea0424446816d2962075c45f80130cae0094010864500363d84454810b01e24fe40ed8deb11a6071477986ec9edf233c473882b10160424446816d1edd3aee20a862729ea0ba445a4db9872a0f0c93886fd115522d620a8627119e006c010802500264b1436886570c8a1bac0b881d7117e040c44380ed08e236e2458c76b0c4f22d43138415296205c40098657004a0084322801b119e232c75d88a122c2234c37d9415081a21f445288b1072a0ee41d183b7111a22a444e94d505f208e48d6c6eb069d45863138761119522c64678825207e240446194d51162223275dc40f119d189e20a85af296205c400980250042006c46788b524365174454882b1fea5054a1988d2882b105431348f781da22562a18db08c4f1da445a44158ece52c43968171117e11ec2ab875b119616bc44a841511a61bec2178f6d0c4e07142e585d70bee4584940888d110e184447b4627917e05c43ad88d30df6189a44ac8cb11a610bc39086fb0b5e1cb444a8ebb0bf2508c3144ebb8df611ec2ab85f7038a189a44ac6fb0e5a176c3a386cb0e260ebc4524627a35a204498d44798a86189a0b8c171119611e43b588b488f311e43b088bf111a234c37d83b9182d11e644a862102ee52c423c8ebb0b8244449a44ebb82e2232a23cc8951d7652c20b8c89508f205c2880c395220111e623c92b3115d53de37e816f10394ace23892b2a9cf40ac1a5856ea9cb0cfc1a08574a567111c010801b25660ba408254b188f222ba0b8c89508f205c4457549790563fd437d931a97ef22e45fb88baa62710b48ad417182e2188c989876ca84720ac7fa931b8d6a10b43a85313916a11ec2ab8c0102e2234c45d86fb292e22fa7cbc6fb292d3e3ea5892b282e31d6c3998f8f0bf216bc23b8629105e209481f90b702e24c6c45a88cf11563e5c89393fb111a4c4c45241718e663e3c2fc85af0c5242dc41788250eb6004c0128021003622d446788ab02e24b127cbcf611f2e506298dc58d20693aee22981d10042006c0bb94391d75468e17c83bd1761450629391408c4f10ac8d145798bfa13a498d94230e9620ac2bc8626a63f1094811431781e21ad422183170b0546b60788b3aa1cb20ac99f4479a9ee232c98f84790bfe1da44674479917e4c7c8728479110e150c3b194ef11a511e623c86fb29c911e64468477235a22e404b889d077616bc23c876311a64e6c21c853b1176136c57e85bb119e49cc46154e58ec6234a8d6c4a90a7e1d8c46986fb0e4a4e6c35a85c72359439698f82e929ee232c45f888729ce439421b8894a1cb53942d790e51129539e44394e7263e07fc1ea88bf0ca60084326801b089203bc12f82a1020a36ae6d48dab058e36daa73d4e7263d47be29e91eea9ef1dac98fd31f116a53dca7e85bb00260094010801b258a17ec43c88d30eb653eaa7ec47708f2136aa7bd4f7119553ee20188cea0f707f40bb907aa9f31b9c0af531f916a4c7ca7bc4030ece233a98fc8b9119653dc45f88b529f217f4274853f29f6539498f8894a9f716b49d6882b1fea3084469880b17ee039c417882500260094010801b275622a40e382e7113953e646594f7117e16b49d6882b10162fdc0778886a9ef22d420188bb15fa233aa7ac60d177d473629c84e909524732a79c68f00f63442a78c55708f216f447c54ef8df64e6e39285af273553b610288dca9d724a461a8be2a9d3188c10953ab88aa4eaa75dc10503f5396e9ed8e5a9aaf0b1c6d44ab39566355a755cebb1d560cac75d54e78042006c0ff8177020a07e2a72c1cb1129538e38e94e1885a45caa6fc4292559535e2de856e9f1f18840e88f8ea2b316bc8ac54d58c0e2efa84bc6fb212d4c4e36585738b7a15ca936d4d529ad23de56588f6a46717b42f385a2a3ef1a5433586a71f924cd28e1c6370c4d463e307902a9f1b470c7c6509f8cea47da847c2b9175932ae65583db195921c60058870a08305bc1d492d920824bba842c3c71ff7056c8424f5d8e4a45cc7fd92ee983349b414e865106191e9602180a08a6327647ed843913b50f7e1ef90d513d2279c4f585310f4a275c7ae89490ed227748478c1913c9423e2aa83b30df618441ff89db0e5a3f6c0e88f6513b223c420d938f0442278c29f89de9ebb1e942d789eb0a62201c44f88a1231e27942de916f263220cc4ef80f3072a1da47ae89db08b2427c93f93129ebb4c642de88071fb607447ae9393211d463e3d289d713d618448c7876913b9463e36b85fb0df616bc1d7842d291e1c4c0a188611fba3fd44ef8c2122e6463c4ed871b13c6074485647a593d614c4308876913ba1e947bc89db1842)))) (q (q (ReplayFast.packedGroup 6 0x209e145892d13362b8c7d688270b662bba571c3b71381266e2068a43075e209a496c92d16722b9c413492d95ca2b8c549892d104e151c6b648279afa2bcc79185051e5102d634180210c3a4a1405a83eb003e154433a82c10eab27a44ee86cd881a275a341d383015a4a1427580dc865f11a409481ed042a1d9c033845f041e05ec623845d07aa0fd49b68c610c5e12945f18253034a069c19780ad25ce13ac942432fa24a11741ea845f270612847e7865d065e169e2d38d851afe31fc6ac8d810cfa00bc13984cb257208ca2d3c5a70d063acc65f8eb515e6132c5a345a799fe3cc479685a70996533a341c68319fa33ec67b8cf90a061a545a3868f05691a0e3418af3022a244a341cf291e563c9c33e8273201e4cac8fb8edb0f7a1b34369837b0f5e0bc478a432f88ba0f5422f893d0eaa1c341978827006a08dc3de8fc5133635b47a38f451a221a0c9ec8eeb237e3c1a4cdc32f006a08dc3e287810e1a266c08a94c69337346428193791a35209e197870d190a36646cd826f266a47dc34187bd0d9a35ac3d782f106f635e23aac82713361d546d08c871b3a19f4137933509964ae23aac5031ea234847a7826f0ea9266e6b68f4b1a2e365c7a4932b0d061ef47778fc528c64f6405b8f0a904f244c4138d6d1e96365c4cd8f48904f348c6d08c871b3a367c33e826f0996209a691c1151a42348c68e869504e20ad249ecdb90e1a33346b18ec91da204542658503127936e66af8ec5198e3b2c08a8503122535b613088511d2e12f41388cc495e7140c9dc8f3319f63cbc75b875589964cb22d3cd871e6a140c79643f583da11a4033845f08ba04a4623820f042a318431785c100424e0c20d80e71ada1d9c3d9839506e20dd41e083c50362216c94293270eaa007c05680b70e363e6428a865d093e36e431185a708ca1fc47fa917307ea2bcc52c45a795d6169c5174db9948a45cc44187f708ca2ce457247b382f636e417587b310b64c9c3aa885107d20e3a3d9c7b302f6008475593830b3a1c241bf91870a5e13cc9f18101037e00640b3865b04820d3a6dcc17b18c24e0c16d80e51b7216741bf91870a5e3e742f885f307f536e6010938310b64c5c99385150eaa3e6424f83e90cf209ec1c74d6d83da11a409482150ece07b40949383188e11a41078c6123a61b2c033845f0836039c6b686ef0782169c48e8a2f1476294c4f5854708fe0b6c79183b713a9169e2d3891713ca28d44db854705b636e403d89ce8b4f3ba48f986010fe2205c2d38a2313be42ac16d89c89dd313e449f89bb287a4d7c40b406788d204a40f682150c5e083c2e08c470eae216c0334d6d83da04a49c18c4708d2083c10a8c6123a618bc20d8d6d0ec23ddc5228a3f148628942d48f6e9adb311c0f68129270611a410a862f041e31846b691d305b63ddc4e54d6d81ca44944f04c618b86441a42dc61d0bd6216a3b7c50518c11d5629780b51f99019e09480b5188e1d547e6812903da14bc2f5806687eb3c4c3b783f51dee0b1c78843f587ea3c141638ee88edf35b41638d7687eb14143b78ced1e1604541fa4f139e863c4c6d0876f1ea1457e2818c64a0e304a40349463260a02e47e6852e8043006c01081008b4f169c83850e18286438288dc37306ea48ca80cd1f51eb5078e80c81e2a20f477c7ea84f327c543ae2ef852ea0c711fc4f95061898e53427e6c61d0b2214b42fb4fab8c3a0df42f5852e9ee702dc0804ac988ca2b243a74d7d9afe35f46c14f718626385c707836907953dbe1db927296732ce45558b37164a0ec4a3b4d7d89fe35f2755c017003a0402033c06709e6040270ed44b1d55019e033806b0c623dba707ce1d06520c9c1958e0e9edf1874a334f638f021ab2341c683201d266e34a82b487db3dc422b43eb87da0faa409d21f05d614cc8ef805f016e31740518c130201153e4cd84c71f9a204c2a74ebb827e05826f5c1d1241d36e6a1b80eb28012fde368944297df1324689457d885e15f20a6c03302992efe21090ea930716bc4c148b18c0622c25b6c5b728311056302841495ab075ca74466d8cda5302563c5fd15a92a1e0bd94ae933b16e4a01499b8cd22fba452c12f25f90aa633582a8913b156c452476f855e2272192c3250edd23ee08f93e890730cc441c48f789e2477a446c7351119239639d8008817b02f4a0d48d3958e0092465c8510c923e7245fc6111f552166a4a88589177183c4ce45658c1a159245cc60522bd22d637d9164916316a494c48ab8b6e46d2452c5952619227634b8b6c911b1c0c4cd477d8efa3dca443c60727f9215630793f48e971d2c418d0632959200697f88548f671cd48e44081831a0202064c0a910021e4c06446ed809a0d1412146578a8e1aa2329ceb504da3a4a322c60d11c9189e113800d004202dc7ca46259d06141473d45098cd64cd220ac53d0a11076e2e180910375071654486d1150d05c682c85a12069042e0a18fdc82070f1c3298657004219343228445207a448c17c8bbf07e61bac86782f914da0a7204bc4431061009631380250ed6232a012c5af117e042c45d93ad1056202c0b8802501e22fda012c627082a233c08588bb0c0a025c44688bf0a76040c6dc85af275a20b47c494b102e2004c01280210036071496288b52506082404a87b2838b170c46781030b5e4eb441788250c0a) (q (ReplayFast.packedGroup 6 0x9f49b84081824a4efa03fc5550ab616542c3916a80cf16442c384e280af015c60185590ab605345b18067057e2e34040827b050a0b5c16c8239182a309c03f830f113a30943de831506b61ecc495407f829a2d8c02b8c03010209ec60a80591862019c11c8261057e2e340158c330bde17b42ac85550ab60fe41fd87b3061a0d5c89b87c90f961fec3c490af00fe30b425d87a08103015c60185ef0bda15642ad808104620ce4187830d04a30da41fc42318102015c601806718660afc2f585550bba30941288345068e2f5c61d873d0cda08c2128c0571806019c612825118660afc5c688db185a14142ee85eb11b6145c4fa425180ae300c18e831f17ae4d0c61d408180ae300c0338c33057e2e342f685eb0bba020461d87470e7a094461785150a062ae2128cc27029a0d645b14081984e05345b180571806019c15185950b0e4d0c5eb81bf065206344a5835928e5019e0a68b6300ae300c2ca858707ae30d45eb806725f60d1c61381bf031a0d644a34067829a2d8c02b8c0307ae30d45eb802d04c209ec1428c15184e30c402c868100ce30b426480810f0e2dbc128835706b61dc4612406780b2015c6018c3517ae00b42aa87a1223e12ec18983410102019c61243d780ae300c61d83d70b120a142ab458980ae300c61d86ed0aaf169c61343d798622f5c02b8c030b4e309c1428a91185a157c0a68b630b22161c26484e10aaa28d21acc275186105362ab814d00be015c6018043050e049c04d8589266200846148c270bde17b42c9859507f2195c9d38341184a0e341ac83d71401195e2ab814d00be015c6018043050e049c04d8589266200846148c2708c630cc2f785ed07f2177461d87470e7a287c51681ff086e26ea2abc14d184e015c6018043050e088c2f785eb0aae156c2c985950cae0afc05f802700c6305433d93a706820e3c612835b0cba270a33dcc330bda177461d87470e7a274c32ec26b1861195e0a68c2700ae300c5d686750d05053602b8c0300860a1c93b8c3b029a2f5c32b8c7115220ce46168c33184a1cf4336465780ae300c0a68bd700860a1c93b8c3b0bda17ac2aa85dd057e30cc3a3873d14a2157c118cc2d0a2a47120a6c0430aaa156c1a281ab02c9015e02b865717ad015e5f380391862199402b8231184e06c4144812f014612ec32e8c1504ce1a0495c814c8cbb015c0978231184e06c414480a30b22161c413804509b5153e33282670a9d195e02b85898082162211ac4bb0145015e5b18c310cae30c4617805716c600bc139814d0f8a1fbc3328231184e044c5de8c33173e08d202bc231184e2d8c017866504e605343e187890f8a1fbc61784cb00fe015c02c8bbd046b305413f88510cf61a420a6c14d05461974119414d846a0534365885b8bda17743a348278aae156c1128063004e17bc2f58cdd0136049c05f432f86e230e211acc33029a1cf419789e8829b0cbc6198c3b0462309c2f785ed08da277411a8349067a2f5c1fd803910721f043cf814d0d634cf486a414d984e11b44ee831318760d2419e8c250bda17bc1fd814d17ae04dc358831302911ac60c38be7025a08620a6cbd7026e2e340a689db08060f5c86a8f6720b63d6a11ac231184e11b4619866b0ab215543788673186208d4616803d186208c461389bf04660a2413f87c516c630543f78d488a9f1a0434842358462309c130827307a62d8c0d88be6846330dc2a78c150bd6164435881d7127a08c44288c310cf609c42978107024e08d2118cc310b2217ac29b8bbd127a19f4617851f04621a5461946b1924e30c43588b6304de209a358c6b1127a0c9c2a78c15072a08ac2f6859300c630e4618827113361d648d4837b10b6296a4cdc22b157630bc197851f137e2ef417092bd058124f62a78c151862098414088278cfa08d61938b63005e08d43e287ef0cca209a358c6b1124f17ac2c8852e90b70d345f3812f1fd51ac6618867d04e21994193854f182a1ad4358823105022d8c01782350f8a1fbc413c6910caf132c617423184e219941938c2f065e30cc4df823105c21f1449387810fde195c34847bd9852118c1ca85930b2a30941c683d706b22be2341cc3b0b4f1c34618454f8b4e1a0c2a747b3821e2ef4341c02117cd19763358c328b1316245f345a798520b3c61b454f8a9e2ef22c4c5550ab606940b0454f85a230da1fac32f181e0ab4601432f85660a9461942f38aaa156c40740b98b0e162205ac11309fe153a033c2f30f0d00860f68129188e11a49c1820f042a17043178c6100ce117422f817b06ae008415182eb01ca1d9c1e29125016a1ecc37793bd05f23e7419781bf27c60a0405c9261071d0cbe1518c35156502d615180e50252085410793cf034a0cbc9e99463016e2aca010c1ed08d2019c22e83d50252083c22f817b188e0854630862f0b8200849c1841b07ea4db43b380b50d06029c0008007224a4f8ca318101250a4f3c00c806b09e2216c0d3815b1f561bdc381865b0cba0cbc49685a70d96452441345a7a7064f3c197845d07aa117c2d3893d064e08dc3de87af05de33444e0492d9f9e4d0c815432f85b64f4c14540b583da11a4033845f0252083c0bd8c47042a11741ea83f526da1554630862f0b824e0c20d8767065e1b2c341912522924f3c0d3815b278602d42f8885b20e21bdc35f9397034a) (ReplayFast.packedGroup 6 0x245c2a4939a906310cc51f931d148e10e487947538ea61ad407788309007527c40893f88e3f0f1c2228bf088671dac27c8a4f100610cc51488c3086628a4529842319d63084440888320521fdc38f891722c642ac9768a35139e150c2e180991faa291a38fc4330e3e28a2675c4331452294ca59895891871d6c2018a508e3f0b8420089e48867263c219871f136e396c46188c10ed229446758a350bfe1bec1748e3c8e3f263c3b4936514a110ce72d876914a21c7c2ff83d5141610cc4db85af0dfa101c4fc8763078e07fc0bb8a5315024a0417489170a86152c5238a352412170c92b941d037a01040a892c48867282c3b4843314a1396e4c7876914a2256437d84392841395602f91029c9303ec47948039006286c72a8a291cb6398c75589b71c9210b454a915b08ca29441d786d913f13aae51489170c46075c215821511ca29443ad8a53286e2a5441590ab22c6273c92e8a349cc7396c73189b71ce307f47ed4e639cb639545148e6314a642ec3ad8af795ee27e2731ce55145210ac54a90ab05ce273a72dce551452282c2128e5914a60e8c23287f50eb640a44738a509cb31094a554e5598261da44db8a510ec64c8c5294b7396e64fea6fcc4250e4216bc9fd497b884a09341cf911d0fe21fd48379029217e18a2401ca3f12f6286c4ac8df91452200c724d43314a5200e1dc85b1085a1c848ad9217100629426fcc9590b621da45288df928ba20bc412898f0df622ac4d089f89bf3263c547ca8f136d26861de8df892f725ec4ac89a11416294451485b128ba20dc3fb931e9c87033c86f49a19416256452885b11fae263e3b18a5292f728fc3b48e4312f52616212836292f725ec4c2898f0c22188c3ad8f79133e268436583a308522c8a721ca291436282c72186110dfe10a47bc86cb0e424a3a721c75b14a538f648b854b273537e6924844505f230bc80d8c5b207a060c84c865521512d1e04a8b469bef1ad43a5492d9b7224b26afcdf705660adc6af4df79b320ac47654df584ce334a6f5c0bd07d50e161c2838707f936e67e794e69b43110c0789156925b4b8449693a71f5d365e2e0820102ee06ea6c2c06b0b2217dc7e6947a9aff22b446684031165358e4b789f08eab0b9c3aa4d218c8e196437847559a42358c170875492df51ac4fe4755840603ec8ae896f11e614cc3ad92c30bbe487c20d8453025a35fc55987549aff1df497d824325c6267c3aa8d8508ca1fd48148d491ecd25be101812d01f6457447992c30a663df420d85df0be2487c4b78d7f13b91f0e3e189509b0b27c42088a2c92df25bc6bfcab325f64d726b6c545264125be4df896f08ca1fd4814894913ce27844ef85b1206d358e0fe8d209a934e2c3144d238b6243e2690c0fb0a6614d42f9923a99a3178c1fd4ccb8dfa43c21afc24d06bd32a62de81ab28191a0635f870a80b3016434092a6990f162c2c6868898eb1cb41fd4c6b85fe3f8256ec72d24b52b5e058829e95a749ac12346c58e5a0c0436f86c50d9121de43b898095a32b4456e8ad70a8a2b4a591c721242d2a3e578895894fb29f45918439151d318e2f8932721fd31862aa94a294fb2c8c53e4c338b7a30ca623c4731ca930ee14c8c5d017607ca61bc4eb264d30ce307911f1f82463a2bac60f0ae930c600e800f01b530be2ca8593071930b6021824286130c2c1848651003a0a7a614ce891cfe13147414c278c7e452a543c44b150d30966128e431c7930966128e6b04c638c2612c26704d638a260acca704ce32a2601cdf7058637d25f8cc5b02f648e25f3c05f020e04140e78ccb1ac12f5e32a9370977b1bfc38e817322f92e7e5de8315173e0c9c1958e272686398a5dece59200a0c7418f8dfb268639c25cfce59065237e25c6c3f3253e0fe255ecabd1c520cc46fd4abd864e0ca46f94aa7954e0ccc1958e28954f39c41938e3694cf299c2218abc953f396c9ed83d91c912a5e54b843908622a7a54bca97087e2a9a557c179155d2dbe077915696c7199c7e54b478b863f52288c5f30bc6035407d8511008a04c259cc82f104a20b47c485ad12d613243874af98eb6117253bc1bf037205dc10a47df884a1f7a53ac29d243e0a6c0ea85f6887b29d453b8431087a29ea53bcbf114ed023e1e4808e95e71bdc3ac4aef88a637aa573c341274d2b86334803709092a7605b810492c72a744b18966953b258c54e42338cca09cc1194abb82464af2181c3030d910a9e2398d4f1caa0a9c7194a6f8c1a23c252dc3730b4518963128d4a93371ba48184971a3da002c95e493d80164692495c2550721249e0069178913b05ec1fe8392904f19541c947c98f9238723fdc2230cee1e84895865a8f9716bc369898723d5078e0f188e68f93069c70b47c3828e28a2341c7c30d061ccc3b18a13080e27c23e1c7270d061d8c51647bd802e003c0de93e703711ece007809e8f1308240bd91bc8d071c9c34189fd0e661a0ca3547878b7229ba3bfc9a5040227423b8c5bd14dd1dbe03492c88d071034399872715c119ee016877e8cdf156ca42466d89d64664892465d86560ca44324237846e1dbc63446578cd64f3435445a7878206fa2c4c36906210d661ac8c6c8aaf2f7463a855f18c90f5e1dc83a312e10d6663a870d189d0b5e6318c670e1a312211bc50122bd08c6634873d18d505363378236824b))) (q (ReplayFast.packedGroup 6 0x1abe31f864118a60972355c00b171d0a76151829c8c6b1aac31a86ae91c7168447142bd81620af492652b3857e4862953c2bf24993e7e0308f9ea53f010c9d352998546036a945c5e329a54a2646d86e7238949ae12282430c8249aa42ec5e110b9475e2f191d6a5070934580528182ee07ea93fc21524d949f6095803f103d49ce25892bc861735d4185526f825a49b2125c67700a2092416d824a957701a455d52618c7e1bc2628cf9d27063142637c25904b60054637492d8b7224b292fc9d3049a283a92bc95f00f228ea0d9c1b3033e168a364c3390d9146d600a800d014137ae05e8deb236946968d28a2ca4870a8c14d4217834e085a91dd15303f51426335932f0a1148e625d84a09a73043408047ab807e04ac69c44fd80960392242c05f157646bc90e40cb8576490a063d379007a1eac24240018cbe08cc065884f000213f4063521183620862907c9e10a76278a903c069153947d648285491395141e1bc85a28197032c2839378a3e724144a38079139147268e4895881bf0a8c06f5171807e4efa21ac43522e228842148a00886b284c5178435140547be0778a2692cf259c5098431140546c68d88a85883e10b45104967883e1094500493591fe262403d8966923f247c07580f11269247e48f80ef15094746a5489d2a39f52a452151cb948a28ec29c8a4ca393257ca54895ca37b03ac0788914a373291423f8a3aa36b0e0c15051b1942610e451751a58da228a27eccff31fb1468e2398e8c9507020c544485390a62a0a88ac5c102ee44528cfca75156546666168243009a06e27a1d2fb1e86090a8cbc2031fb53f062de911f1f821e2a295c44301e214aa8c4c13f25e13f263228fc8a0e707fc0bb9072a2f31da44f450058aaa4012499d179124601f4499517980f201dc554516b8e120e4a68bccc51a2e0c8c00250a99f3242a28b2d4b710f9209e41393a4a2c31ad429e80ef251514ae35a852a92571c2449549858dfa05bc4c2515f8d0646a28abc2f914d9394e1e285bd1ca6421a789c61109d6435c8928f791e26465a8a5c09509c5450630890d7235e44948ea8746a26f054417d913ea20f073c0fd5103a632473a87cc0e10c1a4842879c68f00f609da878c1a51849437e3ad89e89c9f53648b94d97a2ce393c6cb50cf8dfa0e8c7d650cb89d623cc8e88f34a17f1b2c0a191b0a16721f498d50afa1fe2662854d26307f13986730899c8af314ec2bc48018a962002538c8d314e13cbe0fe8f2ea0ef51144b742338cbe4de205ac031016900be017823295c31414570507186824ed2514c433145119162de8644898716dc261418b8b66062a1d6c3ad271d417655a9446847b0efc11e44d58b36135282dc5b729ed3a5e0398e96a06f02c49b4502b8e12209a807cff909c540167ab93688387074430385b90c36155417c8183089e2ad40e18fe18e6a250a413c59d0e0646220e1c1c30e12209a2d3c17b0b4d2d2e3748b4a9fab0cfc2524fcd85fe44fa7e5c15316051f5617c87d496a31ad45a84fc99f1e517a7d5c2930875133630e870909993e462a186b522813e3e27792c10916054c9ce4f5189d23d427c2c48b07c1070e7cc81c30cb53dbe10588dc9ea314e48b4464582b219127a7d38d1ed13d2e7cc8f849e93014426f4ab99616093455c4f43a23e3e423eec7dd0c653ca69c98f289e6b182428a4f3187821162794c20b02ee201c8ae80251e513cbe1e4809322693cb61df94129e5341dc01381571b2d3c56852949b21ad3c4e47b9327284d3aae755834e985f0be480e8389278a30bc1498655219d3c4614982910cb6009c38493509e17170c9034e539ca650b2782c157047e0d3277bc5dd0a293bbe1da90b29dd303eca504ed180de0e3a764c547273119b6304866c9d6b13ac9998c3704b929b611c8a6d1d57432c1a6406f8b4619540374e63a4de168a72dc1fd189938f601e86569a93109488e408f82ae023a675c17117e204a410c4aa58e0e11545524bf1a06a114c2d0917a81bb00fc75780dc8973005c0ba84b885533f241544ad98caa21423efc5ef03e51f762f181f28743482407f8026849f16dc1dc842502de1bf41d084650fbe3eb43f887f320de209481f836726b649f456c824f0cc21f741924bbd81f64b0a5a9c6b50a7a2d4a3eed25f0fb92d4e944918096a303bca564b2183fa49fc2c591cb078a024c0bd880712da0544079939f004e0dec461c0f700e11dee2298f8e8e3f2bbc176898489e3075c10788e48867230c3bd8433136e304c50d840905be2792219c769086510ee278869e88670ba448b8a510866282c3b18bbd14a510ce21d82e9122e29443bd8433147e2c8438f89f90ed61bbc3698a4f0a923a1a590c76314a629442218b508877286c528876314a610ec3b58b2096a31dec1068b21a2b6293a547c44505f2468c4d0c7030719263e1358d408ef71dac3bd44cf8016133a3bdc76914a2256452785b10ef62a3c3b18a53131e3f5c505498f8b6210cc4d089f9131e3522547c76314a62a3c527498f905e209452888ab0df6263a540c2bb01c1267e2f885f307ed20c656c923f10cd1dee3bd88310ed22c82461c76914a120c6418877b0ec61da42198a3f0bfa425c5a948318ef61da45a8477b9436293c4cf877b14161bf43b18a8120ba294a3bdc959086628fc30287630ef6294c4db86fb1062) (q (ReplayFast.packedGroup 6 0x188c3b18c13232e4f0c0e886210aaa0b7c9b388ab0c1a506c55980e50d564af424b8f76a83702dc90f8cef0bed22ae4e588ab14892d3e2aa860d01aa2d3a9cbc76308224e5c4ff54199522539aa09c4731d1d503634a8656a81352041c7540382b250d2437c9d31376283c4378a38a80327544de8a1110de28ea9cbd32313510e960b783a4a7274e5c9c98a00a7fb110c21c89ac886f26f421b8a20a7f307541488c74a7eb18343c553ed929e2514436895e8b5726a42d58944a74f257c2d589fe9283456c510895f128226f2703ce13064e0ca418a8e06a71303ac07789b4a33b26944e2938913a945562de88db25c24e9c3c550b98776467485c50dba886436c8aa53e99db63c9c1368cf6a7cf50dc40b5019a03210ca7eccfd905414f6e3d0850ea75f022c9d7414182a605029e9c903264624729d4c355027e0d3a0f1c1e31442110c9d452ffa5fe23f29e1c91b278624729e6d36503fe23f2029c0a301023fac029539b921a4e6c48e5259a1b649629e1c91911fa261c4844ca5a12e253a455cca50b62517441b879b105e209403b85ff1692186408d8549115627dc4f991af13e94d964868903123624649b2891c994b252c1d88ca4a5771bf41d392baa77327444e989c513aa4d944d253b5876249d29d4ca21143a456c50f52519376246c9288a588eeb1dd495253a58b16167c0e04b0d8df61b445869150828f051c69150f38bfa3d7238ac71510d21f34879539f849a4cca9cdc8fd2712240a9ccc24d14214e5e9c9843914214e4e218843f14414e3e1a28fae94c310cc4a389d5138229844e8538b93fa52a44ff51d1a3a227529bbc64306194d7e12d82590c96005c18648ab8df622aa652c5ff129616bc65292ee90cf219c21f87e110fa4542578ca5915e226ea98cd15b13a520c62db8830930f1bec4c34af195e2257295dc24d06c9261e4c388aa847b0c3470e4103878e056c57485bd05f2448c08185a7069a266c11e8a8a950f0d545438350a03732dc39e8cb4985f2ad49d447838b6205b43c192ba950f0cfca5e468791a608f200dc2f907121a1c00d93ec8d0f4074149829105f23f84343834d069e05740aa86e910b11a1e80e829120362ad411f8241030a30ba225c15b0b7a169c0bd83c70aaa187ca788a870caa04941aa86e9078e2ba4225870711f22a1c34394708f67005c3d950f3874e093487952f7a4661d6296cc47103714a3617c8445077a40f480e85191d55480675d8354a38716f441a808f25ed440e1a1833d155d41ee0ab92d89fbb29bc25a90e68933466c24c49a1889e2ad2419c177089e0f0417c89a11761201e0e8817703fa201c738931910664e4c88180270126109c1e54f91828625da5a4c0ef1f212cce2a180ef238511ee23d945e8fb71f6c90081f895972ccc5a448c39596025483d8fdd0b8605dc0fe8807291a055c0a883c10fbe230a8d6c5ef0149429e11490a69187009c7fc88c2a02f07f494647df8c424dec3ef93d096cf08a432382230cb246b2012c1ff202e17cc0bb84490fb607e41e182e511a600945b39335a64e21427dec6971f7a0a3a537c55514dd306696983f2971b30645c6532d86a650241a85185889e46124d0c2fd134145a62a49168a62f2a44a7252d984760d5286dc6cb02860d527e4c5bd26593e3e29e93349323182489243b38766514244bc897132111ee23d8f8e95fb2bf47e44fab8752436a4bcc97312f124b6303892c8e6f1cdc7d5514b8b86452a93ec76b297d126e371849aa2e3080498b4281850249f208fc11f22e11eae14487aa9867415c6194f11937e0b944ee47fb844e3c4223bc4770ff53e3e3228f8e8973156c25c405984da0162571c3af15c5032615780c896a703bc5a944f188c213c26c2c5971b091e1e303878686bf0e9c1af45758746276224dc49b0ae946362398e748a531ad4294457d885e15f2290d2d91d3a3d6c33d451d8a42147408d510988c22b52598c54316610096012810500d22d9a883cc5d220e0a625b3d495231a0e422bec7f10afa04247fa85cb0b922d9a104c20922114d760bb8ffaa6a3089c9258872a69316ec03743a182ee44fc0ed83a0a6670e9c0e3868f00f621a43e6827695ab2b5447251698bfa030c8e14b258a96152459245cd945623944dc44c38a7e130c07385cd22d102160eb8084a52318fc948523fa66647cc03d8952874b0e9403e8867247e065a99ac0ed218a1e540618118a667061c03b91f2a65f1c743928a1ea65b0694a06532ba2c2292a978c95d049e283a3a9c6fb0ea5303630192f09603054499d4ae58c3624a44ce84d718190e6e572839b16014c7604b8a269c87390c1f0449981b2126298bc5c122694c366578d47021e36b286dc6fd21b54b9e23092e6a5ff24242d589169a1334246624a5b86ea296a97ec491104d4bee27780d11e694bc63028a3e92c710344ff4845908a258a36dccaf0db639aa973c95d09e22512971c6cb0da252e448b400182220002960c5471475375e6eb8534991f323c64d52538d1e288a926ca27121e14f45124c8f991e099c6464dd78a66162c2ef86329a57435447289a698a7140c0004b35966a35c40898d2a966b043c08a8dd68a0f0ddc2834539966a14e42a2853b164d2cf629e854916792c1608f9376932326441d48b04839b05f40e64b2b802a494a29ccb2b0a722cf25c7c595037d) (ReplayFast.packedGroup 6 0x6b6202840b142505660a990570c1e4554324863f002615543ad82e10ece056425086190f161d0c0d68b7b01962d7c60282ad182106b6587919e831312843c541598e12193c3268937004e095c9fb414b82963a441668dba82970b441638dbc819f033c0d64029938e0ffc4e24013805205ec2aa85bd0a261c24266864920ae0044009860f00ba4afc970815909360f0c1e285710dba1a8c062800d0c8a13dc307855505821d0c15085f71bd60622014c5550b7a05ec00680110026191430792bf25c2056424d85710dba1a8c27b8513269e002c87f85f7005214cc0949304805315542de800b0c1e003c0ac857120ae1a8c008849b0dba004c32d92e1257e0b041498adb0d2614e40bd805d07860f1428980c5001a19141518fc3269e00a40c3855d0e760b84082814b0f06075c8fa877e8297052c6888f451d8a47dc7a3414b8d32052c6ae8e0b1d5a370c087831d1241052e332802f0f821f143cf87810d4e3c6470f831b029514e62aa90570b7a05ec307805d25c20f0c1e28513018a3f0c29c84bd9d2e12f48068cc48a7315542de817b001a004400986450c1e4afc9708159093615c436e86a309ee210c02e83c50a260f0c1ca934f1f86003c0059057115608040fe875b018a22bc082853921322a148e5846517561ad454a8a48915f183c2aa8c63205617dc0e881e927e514e656585389157183c0bd805d07864d3c3a082e10d4513de27b865b0d3a0b023c1c60f02f601741e1934f0e831d9c10a46a38c1e210c0bd85bd00ba0f141e192e1257e191482b87670eb618646af86a3138e102c34346a38d0e102c929461993ba26fc4f389e113d618644ef4687938227ec4ff89f513e227cc30cc5fd0a8a524228ec26d1aa9144e307817b00ba0f0c1ca934f0c3618840ac85710d96183c2de92e1257e210c322821505c22dec30e861f0c362b444f089eb13ce17f437d927089ef192426684f688df28bc22189ae88971d6c4f544498b7a31845cc82b11815078e1568dbc8207040c15982b11a9d040e69f82b71c65009601282df0206078c1de876913d227f42028a1e83c71da40f1420984d235020f1c2e50ec6040c01281e3086617ec50f909714b1078e17487630206009450f81e3041225744e983bb14b24944224843908e23992104c025119e23342de8209089641cc92841e3943e0b7c4f4840513f9040e1748763088a078c1de82f9203a40f408192650d961b9c28c843322ee0d32081c1e305be49240128af105be078c9248025088a40741de903d237e0be484a899f0a6e040c2198a591236292c2fd8b4883c71da417281e2845b11cc61441e388e200940f18fdb15e1078e01283c308e20b7c4f489fd13a608b48cc83b11c5106261f7839280bb16f4a01402585d2017423782df03c6241c2198461004a25247ad882f0da2209481f90b91e2101763b1851303c6009423784330c321a1c130805d0812288202ed1590da23d6c41b879b105e20944168fbf10563fd42d285530bfe184c38e8ca50df6460490b874103121c3c0c686a3056e207408b93ff0a3a017423a46878c3211bc2198f5b105e40fc412851303c60094204894f138a1b4485c46198a261024486451383c6009423784330b4a17fc16f92492132039c7ad882d105e20dc7c48fbf104a1e6c97f93a70e3a1b44432874108220adc4a58117031a485a0f1c2df03c6269c48385130b571d8c4f5451388de40620f1c7630c46078c23784330b4a17fc2898f5b105a3e24946882f207e209439d936527da0b9436890b92339078e3b1817b08de10cc368846f0866144c39d862310ca050c2d581e326c916ae1de8a8e8a2711bc21987630a263d6c415882d1f1216ac97f9437274d144e289876308de10cc2ff8f5b105a20dc3688fbf0f3621940a1942b082224244ff89f30e3a1bec2a5874116724792289c3c308de10cc39d82df0dde1b4423891991c6e0acc747446f85d20b94289846f077a17fc16f89bf0c3200943b1890713d625242d7807707761ea43148d2313be20bc0a185bb104a2a6c54346198a2611bc39d82df0c461a1c62d912328321862343c5ff05be276c4d389070b5e41e230cc2df137e0ef42228c5b020640f480e82f92246084441d8fa1243e232c99b90950a6e145c26d80a315a238bc734826f1961144e174851308de1a1c22483bd030624ac3b18025292a0b7c92485ff11ce20ac41b8ff50f3610244578a21121a253c8ad918116920b4c9b386191432285c50a8f87104d1a1e343851308de0b7c924818308920ef43c185e30c1a07ec0738409121a4d9c50b4783a8324c5c9e246878a2611bc01282df24920ef4473882f104a40fc204890d138a253c92c90b88a2711bc34387630a2608244a08437a7fa10da343c2e50d0e11bc28985ff0e76188c3b1939b27724fb403b83bb0f0610244d6468788de144c1de873b0c46061c0bd8ffb08964f340f1c40903c626b2289c445156a1a1c222912305f240741de903d0e760b7c0818c5b2832232c1a6815d05d211141de82f9212a267c80e87630a6e188c10893d327123e846d382b11a4d11be16f846f0a26276c20389d68a271d8c237851305be269c99189ea8a270b7c60989d713d6261c4a4446f88de104420489ee88df4e5c45582e505be3f6c2228f4304860914005863f04ba11bc28948ab85ca4e5c84c80e70e76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bc35a809713ce150c29390e4812f241c10389490d6a03bc86a871d012e15048018201041a269c4ee842f21920e364088582812f435438e8907040e25241c690030402269c6d08581012d0e3648386b501de1bec3a5420781de1ad41e389e7071a269c1e184310a82081a218c0ef0d6a0f1c4f3838d134e0f0c218874b040f400c10389dd085a0ee4564443181de1ad41e389e7071a269c1e1857f0dfe2dbc4ec842d0872060c4ee89db040e41221e3c5430b62149c86043c38b921c7486a8b4913cd0e3635a87bb02da279c04b871d21a90a462a1842d169217242e38b6f0afe460a0ffc90713c605dc4ee81ff1826276c1c689e70b5e150c01289d90dfa10c41e189eb0ebe11344f487db080e4b744eb882d210a0f1c7c4829128fa06e21e1c5430e4a174c8c1438da0061d943a989ea8537241c2a1829b08ca0cb62168425083e27ac4ec90b713b506460c8847113ba086482b89e9065a100c8c289da865b279c0c884710432415c4f488e710563fd42ff817713ba227c45089d91a16100c4f589db08a6524c399877b18d602dc8e1897b137d06464f385af120e275c0c889e1249e20bc412903f065a07fc012894913b22db43e584ab23d6050c4f489a313bd0cb64f389070322278492788370fee275c4ee838d0a262774196840d13d10cb622781d10c421554307832c871b275c4ee83af21ea27620c8c9d7120e279c306838d13ba08647e085130c8a241c1c689dd075e227c450819113b242647e580e725d2278c2a1829b08ca10b485b89ea832307442de85af120e18842aa87cb13d21cb46008a6f21f2139c4f185430c5a20ac417880b104a47ac3658571205e069c0d289df23fe2d740878190871b07fc012894913b212ac11089de865b1cb491041c993ca05cc0e488dd040a241a0e4c1c91a5653120e4c9a7298a27940b98907041625244f290d5291650540e4887d0d9640fc4cb84a482e705cc4d3832d298a080480184bb0c0e05dc9a790d50b7253240ee815b0d990cb63b089eb129243543b589dd05a70ee49c342a7a2ca342a0b9d4c5021a05cc35889eb03ab0754a0b89d883ab435447281d708c24adc3664173a1aa4cf486a941526e610bc44187f7215626fc43f880d081a075c153816b02e6043486a873b0b72181c30d8555113e4b9c45089d713b2109c0ad8c07106a3f848e1899b133a277c5a881d51e964db44f142a7a452435214dc7f10fea202c8149340852310cc4ee425589ae13642d141598f9249a2014c0291381050637184950cf103869b088d0819f0dd41b783f2810f089c9314013802605ec2de85550c9a193c38480872256179c2f480cf1f9603840ac83c502820624148802704ae126a0c4c3f906d231d20a0c4af028105660708087095e0564619814104aa02641454159819e004c04385550b7a05ec89585e71f9603840ac85e90e121934325863f065a0dec24d4159895e1c24326817b12560e4412b8c2f0283452c17540e1819e15542de817b010e44ac2f485e70c3e186c31084af0e12192431f801320ae0b7c1e18a79004a111449583f90722032c99c815914d6038453382d326fd03862f485e70bca1122067c087019e1e2401283c305be15542de817b225617a42f2861f0c361884266864f0c92004c82b8afd0536041c53e80e1017e0504843846918b224645e2811117350506384864f0c9a192c0bd815327aa4d52067c087095e452c2aa85bd02f644ac266861f0c4211740838b3f178a166448f40878c96415c0678087054e05040c4838d061e1ecc3a0912e871b0e340a090570c1e021c8aa87090c9e1934009817b0b7a15543968fcb09ee0dec1f2849b0582168c7ab879089ef1cb4384864d185e095c25b849b0b4506261c687090c9a004c0bd85bd0aaa18842d184b703121cb47e5844f185d0626009817b0aaa16f438486210b4612dc0678087013e050482b84cd0c964f541878189037d0e361538087019e0baa0c4c3691e9d050606782a702f61c240a083930aaa16f4266889d0b2e18841c68c5f167e1d045f64141854e021c06782eb09ee0dc415387090c9e1934009817b0b7a15543ad849b0b4612dc0a08fe521ce11720a0c01302f615542de870909ee0dc4153849b0b4612dc3ad864f0c9a050401393f908ba193c326801302f615542de87090b4612dc013808720ae183c8aa863f0a720b047ab93e10e86062229cc649002605ec2de860f05764bcc7f9856303e6069c0ee44f7854e021c06787090c9a192c31f801302f616f42aa838f0caa17a49a382eb02820cb63fd8c74854f021c06787090c96004c0bd85bd20ae0f0c1968469054e3f8ca0491f0865b0f0c04380cf0b7a1c242389482854f11a4a2491f0810f0b6c3b380cf078a1c240bd8255071e24ac82b91330b7a15542668087093615c43ad8c33083616f43a190f91566278c4f389df120e27ac077832c810f033c326864f04aa30cc1e2828b010e1c240bd838f1256415c89985bd0aaa1334325863f0026183c0a993d5034a009c39683e7093651342fb84ef09420a9c568862513c1126e2cb8688819f0b9c3b480ce82b326fc35e937e819f415c30791550c9e19342de85550e12192400981590ae2077424d874309ee165c25b80cf004e3f2c307855505c229d455989dd13ae144e1ff89da89ef05ec2d185e50ac5126e096812b218d) (ReplayFast.packedGroup 6 0x52a451c44758c065042234cb9f154e434455e44678b0e16540e0444d84e638a2225c44b1d960a94786444b85660ab47524449856e364a1ccc39905660adc6ae444791a6390a218c73901711016208840b1459066e1898e0f1c3a04fc0cd815e87bf0acc15b8d588337066c70743d793761a944d9419b83362a9a1e1c2bf15210e6676382b11b290e5e15b8d4a865b11cc741401f872e007c1cc88a2803f007c1e1832d07ae05647b6889287af0f7c456432d803e0f0c0c388a30c460cb4202821307ae224a202c3df02b21d6c4774159844e08a40ac43df87fe228a1e1c3c31146224c113822907fe056445643c39146007c111822911160ebc1eb875b11a20f0c36587c887af0ebc11182290eb6234493383c38b5e10bc591401f803e231a1d6c707044a08a422a81830725007e4518397003e1d741ccc40d11990e5e19688b282b3074463a401f865a22cc46888c7003e228c449815926d6222a0acc8931146088c11483af28821b2c0ac401f9146008c008801f00320e5c45489a107fe22b21cbc39706ae0cb41118023002208a41cc820102be0f34709439991ba088c01180110452059c6908e16865b0b7c03a832d0ed2089c114846b07e6104420288ec865b1da447482e905be01d400f801911120cb447092db088a111c46f88d5020203ac1cc824d05ca235a1ccc227044608946e582a51b750cb616f840900e90c5e2f092b48583234c113924a85371e3c9ea86c70e8d08360b783a90a41080e40c8bf683ab11c493641c9898a34120cbc2c1156601d20c9c19308562c620c9ca7f085a29ea0c8c5af16e6239a0c5c7f3263d05ce2d880790a96458c4178825100a40fc0c5921680eb05cc03a89dd032210ac4d3419180ea2774196817280eb05cc03a8191134e080c3b189eb0a621d8c4f5843f02e506460b9920b004a279c915844302e705cc3b589e70ed227a48ad85aa82e701d44ee817313ce43540e4876113d60a6ca5441738322188c4ee80750326276c0cb89e903aa27ac0b989a7010a01d4396820d05370edc611420d8e4216bc03a92170d9642944f0920f0a8a2d1c4ef417393d21cb403a81d102e60f7c1069099089e03ec09083f9241e487c2b1420d93d61bec3908949251e1b2c4ec87c711b22784103c5fd25dd075686f81978326276c31189dd00ea456c4f58197134e2bd4042840d13b242ec4eb419780ea50e485b894907ae0a6c85888e6832727740ea89d9080601d457a89a70dfa0e8c2d789e90eb627ac0b9872122ea3d744c19217129221f42fd866102de40fc3f0819706c619ec0c941d593ba081c4a481d5134e100c4f4875b13d60ffc43689d70bf6415c4f241d580ea228444f81d5075e0edc4eb8b21137d081e4ee83b903ab08343ad936113d5064631189dd00ea06444f581d5030e16c4316882b20de02141dc89a7040e0a6e85b8aef13b20bb40b794ca83ab06444f590df13ba06444f586cd129207544d38af513b242ec103420d880627a20eac0752872081a0c8c9dd00ea1d240c881d5134e08344a48bbb02e508362d8862d105620dc7fa87f7204627648c2917513b5075631189dd03ae07544a482130b6243f4233862d110220ac3a7923701ce0c5c16689e30a66487c72841d5832207548ad89e883ab27745df89db084e1d24311889f20ae27942fd85a5245e44a441589d9246e05ec073831713c63df447985350c32162c0478a70832327744eb819113b207544d3857d1639075637d8aa30e9201d40b989490b6218b41ff882b13b63fd484c931b0f9d06464eb874900ea1bfc1d68397129206444d3938102e506464eb86ff00ea3d641cc8c2282e707f41ef407582e6279c03a820d13b2009410a819113ca277414d89e90806276c85b81d513d50a6e225817313ce08344ec802513ba01d410a819113ca3d6c41b87f70bf6425c21689db08ca197436c89d6841b01d40b989e70b5e241c10689a7042a4084084882b28ba45e2106c17313ce01d40c889e51eb620dc3fb9255012f0e8c87a407582e6279c2d780970a36241c10689e10bfa1524975882b105e3fd4412903f0536277401289d9078627ac876844113b6269c6099049129205ac2558fd11ec23a9c74e866100ea10fc23a88b48787533414dc29b02e6279c483820d13c215242d792eb10561d6c4f592ed13b60f0ca1b89a6878705cc4f38fdb1cb2276214dc17308c227a43b688e5134e05c499e420d82e6025c1068461053627a43b688e50dea269c201859d206a276a14dc90702e6279c14d89df22c620ac2a580970c221d6c86b89eb224a012c72c92ed286e47b44ec89db2132269a14dd1af012d083604b820d235e277a106c17313ce2774483854b22f2277401289d90b5e4b744178825038e3c420b9d4c529161ac40b989a721aa07240eac40d13ae10b48c28575295105ce86a873b120e03ac215840313b607544f5941f286e1c747ef840d072a205c4ec89d705f2200c0b981c90b5213c44bb83b70b963aac2e0817b028626fc0df8bb104fa1c0c1c741d5920e435420181d513b507fe8cd94dc812f278c483809713d607fc4a4820d13ce533414d8479134d0a6e48380ef07720a6a0ffc1ff041b025ca4541ff812e27ac4f1890713ce07fc4d3922d085653320ffc9e713c6241c077809713d607fc14d83a313b242dc103c9db0806437a04bc9e3120e)) (q (ReplayFast.packedGroup 6 0x23742f190f70836023c7af888f1039023e20d80ff02ee08042e0822722220f941d08a531416538c206887d13f2209421382c102ae023c0ed89cf038e28d21d0d29d02ee223c50883a3252a22c40a183a12371223ea54910112ed0ece302876122ba0ecc47e82d312390ece30283b311d64e1c1dc88a6903b100c51043b38c0a1d841ea83b30dd321349c3895f049e28421d9c761044e426405b80ff07661264447938712c5126634986e903850ece40e89a1270e2684368909901fe113c0e8822712be0ecc3d389ff0286299c17c8fcd00ea0a4c841899f058227542a89327047e12644288353148a2d4433993a31fda28ea4d0c395075e0ee41db894b12be251c53382f9085a3e444d0481d94a60b4c4ac46058ec2457452c891b0df610b4302895d077216dc2328fad26c21fc43658a1f049e3fd40e88a0f29c2113c38d83f705f20c144fe92d70dae2942302c76114b2457448d860501fe1bec2e08201299223743198a4314a2177c2f1932721ee2074888825f141e0e8c8ef8b6f840223745288a431472365c49f854721423c8c77389fd0792497a40eca5908c2287c979845918420ffc47b887b13fa28e47c490e119ad18162ec895d0b8208040bb87dc8bb30ee49b08a1f049e426450741d98b661bec38e86170c0a154c5fb88171fea176440e81d922a12db64dd8a5913a650ec51c41538b3e471c02e815296bf2444482891d123616cc347871d12c11b868e78a4488f311e451d463987a60be41e842f18dc252e2177cd7b19ea3c748308f1a800f3f143d782ef05e2001c31c828e96bb02b4034802696af196c1fd4b5596aa2d5c2fb4b518b1a42225a7c587171d2d26399876112b61d8c4a891a90eb625344ae88e7106e1fdc6a48947168f103c16d4b3f881a252a03ac2f900e92c8e1768a6a96431d2458cc3b913764e1c4de4b0fa4fa1d847b78767134a26f44db89bb076e10b4a5441ad835a27bc20089f08f6f352c1588e2e8aef042441587b7101a4eb42bb914295e30dec9af4add834a08620d7c0c5035e0f4a1c9c44f07252226310888895af13242628cf695a7064c20f934a95a30dac9af4337997e328c19b8cfe959738d47168da7194e02d4717415382a6009a564cf5b13f12ace52a907f14552a9e3348ffe954731d41fc844f06412a6e35881f295233f340bf8458888f1924276867882fb0b8417388a102fa111c945945a888f0b9c45083e082fb0b9c4508223030205f42234303a4060c0c27b4a8f8f9e284c2048a2c951728b423a8a2e950f103c52a497f869641c489f47cf881e100450f46638cc6132402c449b8c1a3e1c27592b1264e1874290849b0f9e25fa53fc5fb1eb929f641592ee8e471bec2d787228547384470482671c35036e15180da904f0a8c41347e585462b5a03ac7e500e929e61518adc94eb0a8c97c4a6f8546506a536c2a3220d021e04380748933126403a47c58f8a01d23cfc79f00e9006e00d807485bf0b7c03a4a6ba65a01d2533c2a3230927ae15191aa93d30a8c5c649e78546430a4f2d2fb00e9278e151926a8d5f0a8c35749e1854631424efc2a320291aae15186aa93bb0a8c54549db85462e9a4ecc2a318dd13f615184fc93af0a8c89e49bf8546465239bc73700e91d3e3a78074934f3c1403a49a3a2ae01d24d0d08100e926767968074932f0a8c569498785462c3a4c1c2a3185925c615194ea92930a8c53a4941854630ea1f1c3e300e924ae1518c3086130a8c184492185462f0a483c2a312e1232e15188ca90270a8c40946ed85461bb2477d46f00e9039615180e491db0a8c5d648e985462dc2470c2a3223d237e15192188d471a8c03a48d98546496a46bc2a3243d2356827807491a74abc03a48cf85462e1a45fc2a323d922d61518c70915f0a8c62e48ab854630d2454c2a32265228e1518f9c91430a8c54847798ef201d241dc2a31075227e1518cee847f08fc03a42bf857e01d206cc0d900e90ae615c807485770aec03a4293852601d244ec2a31ecd0a5614a807481a3034403a4239847201d2122c2a30489091e151824684870a8c12142eb85460baa14cc2a305310b86170807485b70b6c03a40e38546038a14fc2a3053d0906120807485b30b6403a40cd819a01d2069c0d300e9222e53680749113060c89540d781ae01d2439c3b726c1036e35580db0cb602c41fc48598a7a45842bf8b6e9087515c01348278256430a40cc60b0e8d204616f807515ae504a403d3e904d209d477547fb856e3cf2222c58b0b3e167476843bd888a0ef480e851920791f9611c83bf06991f6e49e8e5e8f9f234c5a7408791a6021a3e4c8d31fb91f1646993e08f83234c97447bb91a6470a3cfc8d3185d1e4646988068f13234c9a843a191a60e823c1c8d325f91d96469923a8ebf234c413474f91a642a23a5c8d31e251d064698f4a8dff234c81546cd91a642ba0e1c8d303851af646994268d63234c8a946a391a6417226ac8d309a91a66469939c8d27234c78b467b91a622fa2a8c8d30aa1061646981848cf3234c8d0465b91a63f92327c8d3259503ce46980f28c9b234c7ca461991a643fa2e9c8d3213516ae469909c8b07234c834457591a640ea29cc8d317f514c646988588a43234c7cc451b91a621ca289c8d31f3513de469865a804f234c01344a5a2a21f947d5449b91a618342aa8bfe88f3) (q (ReplayFast.packedGroup 6 0x2d2c0e1433789e22c620a7c767029e0cdc4fe876b081e27c219bc14f0ece1dac202414f89321d9c16f877d07a61d8419b83e106c20e141ae8673029e384a1c2ce0f1c3a058c09f92d686c327c44fe938713fd0cde3b3849905be1d841e9877d096611f419b848b02c61bbc70789fd13f20d844ff433785c20cdc1c28551a3e623f403e8910870b0b8491f833789320b84051876705be0f4c3be8cfb066e16e41c289c113a610344e3438596ca186c67c8cbf04ce0aec6698eb515764f441c28c96866f058c377833727ae33fa259c7610966182428785f31eee0c5c06c82df07a612641708767057615440b186ef1c1e27cc48489f713fe14a44a54551814624a45f1815f127a04fc8fd83fb04ba00a483b84bd121e14b65118541144d12ce304850f0bd60b8430d85bf05dd126646d849913ca0b8495383e08933236c53a83e0892f2d9c00f4493898a132c67182a51985000676e8d651b9a3b6c76f80011dc110fe67d82ad19bd0f36499893487270e4c74f82b31df90e4e15282ad1d6d0bbe26f84db21ba16747cf425f8c12235c287825f0162012c94c425f91ae3cd2088c7670221080e51f85471651057659b85471659044602986ef03b2023c3b58aeb0222162c2c785c10c62461c90482a11fb60572088c0530dde044402981d90402058c317876b011e186c12f82b905b60f4c101425f91ae14bc2998591096a4c145374111811e1dac0298aeb0dde07643d686330bbe178c6eb852f016e167c0fa8a810222250414e82eb089e19040ae948713ae040a088c7ad011e0764029876b121e18cc2f185df0a5e167c0fa8dd701fe477c2ee81110c360ae416d806f04be058c9ba9135079644440148a23097a151c512425f8dde3dc44f841118b3a43ac088415d92f2514a088c593011e1dac487805315d61bbc0ec861b044e18cc100816302ba0af44f887c31c4234f40888da501fe4c1453782b882bb1d840ae86ff079a080e70789f082bb18fc321870b13e2383c1b78e1680a70764047861b0aaa181c2dc876711ba1dac1008203206e097c8c3815d0726060c2d187030f0e249c49e829d0542426417782db25a6014c1ae937d0efa0dbc5128a23138e1a3c9f543938ece07640ae825f230e237410092d50a6a4bcc177c52f0a6a07b44cf415d84be461c2dc860703b22374100876b0ece155404787610c36089c0ae8535016e03fc98292f314de07ac0f685d30d26154424c899f1f9a24a4964834120261f04249804505b60bbc4e38e990d1e2624597883115fd05762dc8607044e266c0aa815d0f8214d2177c93b127224bc491886711fd097e2dc860703b2080c46e82010ed6023c113859f0b3a12d425684b305de17c446b869d0a5a13cc7f9917b21320f9412f83930ba639e44cd84f6872739841e682db144624b440189c685df12cc25684b50b3a167c2dc860703b2080c81b88dd04021dac3b38555011e1d8430d8227092e1d7c0e883eb0bee07ec34d889f0e6a0fc415c82db10a2028c1c983d10b5625e43c387c91c3a0d741778a2310062ac421f8a9890071a3c74c47c995da2a4c98a8ade8ebf0a8434d93070a65125e113800d003a02dc53842038c0e089c275850f1f0e4c9c24b86f50f921a6c290924313ca0a820ecc1d909d6080c00a9284840713ac7b9853283b3023c0ec8a290ec2023c3b587670406089c5178a2d135e243c23786fb0e3a03ac8be8fdf02d615ec501860513e24ed420882db138d18169b686070b82056c4cd83c10ebe229a2b0c15b1fc2266c04341d98ed61d9c0478a2d040617043b5808f0ec228bc48789af0e3a1bec368855d181a16a4a1b880322fa205c2ea85810ac228940ec847d1fda288a23cc05f0581080e047876b041e375c10788dd121e02dc9c18ed727c64df424f8a25040618921b0c6fb1161080e2a38a2281a73df43d98a70811f207404780b7161e18149c193e301a61d841d9937d06c2181c24f84790c0e4df43b387610c5e21bc4de89bb136626dc4d8820322a121be4728a391486151c31244798ece246c481862f11c90d8640e80b7011e2c3c30293e326fa04040359187053a46fc3b393830ec20ecc16d82b906c2127c23c890513a6272c4d289c9139e151c23f88e500423cda23cc86f076612f45a884790a8e26cc1db941e88f328d41db847896a30edc5af486f9476291448e89d50a8e12f21b0d383076611842dc88dd03ba0084107815b10de0ebc1b089c0961f034c4c847f993a610344e046058ec2023c40e876702520b9c58786048743251c1dc83a081f3177c8ef40d3903a023c05b80d309d64a14090916c81a7207404780b71dae04843b388fb0ec203e4069804711ae14bc3fc860481f3207404780b71dae048446e876701f231cc47d876107660b0430285c102ea06ec85181c123121bbc1ca9269271627e2302c4610c09268634a84ff1c79207640e894591ae14ca475c40f14b1229e0ad805d279d207640e8ff30a65207629a859f0b16167430d859105b601bc17084ad0ece023c23087610a66375c107881d114e106c1f28445072a0f04437cb6d10de258a453c81d133e0e4417c839516da258c1d9886fa70a2db240ec4bf28024e1c4374605903a181404189bc903b020c4a2460588c2020c59043b3885610b44de43a1a3a2273a047c7670ec218141d985c1040205dca6487dd0c66) (ReplayFast.packedGroup 6 0x495c16d840f0045019e08b81df0ece1d843b594c900ce008c52c406780ee2d1c0338077022e23cc00081df0ec2532408680a306ba1bfc1698c990a82254a033c077022e23cc0ef87670ec25324077806712ae0b4c5264077822e23cc00081df0ece1d843b594c900ee0274052814f23de32620a7c14f01de12620a7cb2700f22632052c76b0002045c479852c813b077ca648001021a028c8cd809d050e0b6c355825f032d01de5258a59147214a44c9406781de292a008ca4b144e100c50c40018b7e000400680108003077c08b80010ed6043417585bf275e182403b80a513be1d9c3b094c90c364a6427781cf0a1e517c246930b00ce0fd4474814f151e101484c897906c1053e3b587610ece0b8c14483bf2536167c257851b0a421162033c1df0ece1dac000810d022e0bac2df93af0c1201dc052929909de143c24681cf13be186c476929b00ce12bc4748521151d02963b391d707c221740cb9053091a123c11188ed0496009c94d897f0b3a12bc181407791ae145491e8fa0804728b42ec895c80031d9c0ef94c905b6053c4f285bf022e043430d8011000242640c1807702aa008c15f839503d501de2aa8f8509160bba011c1df0002060c08b90990b7e279400887670ec21daca6482db029e043430d8155057e07ac0ff80a505de01dc24680230cb21bac0b08352814b16442ac82f309b60d4c24686ea80ef060c08682ef091a029428d8027083644fc0a18241074211948e487f300ee43ba120ca2912a21e9c51640a5a61202941a987030dd507fe0c1822906d20dbc3b291ad0a3507ae24b81eb05c60d3424682fb280d07ae17993091d763fac22284e282ab186c79a83e110ba17ac2768ff3032e11dc8c982fd0e060d1c76840018b7e2794008876703be1daca6482db029e045c08684f907a221140aa801700320604258900f09b630e4245848d26120b8c95391d703f6106c0f589c71406093400041eb8ec21d9c27c835d00024724169925e8023004400781fe82ab0b6c0ef876b0ece1d84a64884507a2053c4f281170b7e043404d84df09c651b423e848d0b3e12bc24b851b004e106c0f4845905fe144c15d82b90d3605541d08077239105565148b07116228b208bc52b05b614ac4f281df03da079c0f587610ed65324086861b029e175412080d9057e3e8431886390b56045c2aa8ad92022191c44c874d0f8203fc2b281550d2644fc0bf833d108a2a5c67a46479756191c6608d050cdb099c66a4647859e0b2c6674639a35e49cc271411783be04343b387610ed6532429585d5048203647d082bf0182053c0f681e701ce16ac08b86390c8e2aec34e84bc8c8f1d8430487670cda42b439c864707e60bfc3e047519496150451c474d83be1d9c3b0876b29921d342a08a39155225a41698ab68e9b1d9c3b594c914961bfc556469d83be1d9c3b594c90d3a1504525852d0dff1d841ae82d312ad1a760ef87670ec21daca648a390a5a0d7416989528c731e547fa89c713a6538c4ea45d5a3360202120c85d03be079c0868609048216fc6c284e2848314ac0ef94c903da17541f081e703d616ac3d08f350b72077c3b594c9029e090411184ed0bd6217408686090c360ae456c8d851f4618e44a1870909ed18e61e8884519be334c1618cf48bab3cd42768609224a077c3b594c9029e27940868197044e4e34150899f05f218e42ea85ab0d371daca64814f062613e44228cfd18fe32fc67d8035281917562df94dc8a57077c0f681e70ece1dac304852b021a22fc28a87850be213b4547829d07f116ae086923e8a5714ac2bdc10d10e114ae08686090a5626440258f768a5713ac30488bf0a29077e0ef810d219512ce2df8f81095a138c47d8990879b026494d41df879a077c25987610ece1dac5a244b38ece077c546852b0df612ca295c3cd03be1d9c3b58a8889671d9c525838d88861ad41c68750879b1d9c0ef8a8d0ec2296452589bb07661bec35a838d2635077e08681070ec20f34259938903be258c4de8a4d0806505c5108a11084e0be42078761137a505c50883c102f623441d985c10c3627944d3802705b627541db87971782377c51d8ed109e2217c98041df8ec212cc1d99389079a17043d6862322a2220c3fb840f215627940ef82db0efd077e8a888830fee42ac20788810f7221ec7c486fb0e3a103442b8fdf03be07842e5816b0af614ac45e89f7139a2864504842705f20f043dd888b148d14ae0f0858103be175429544b3821a1dac48f83cd0ec212cc5138a2f08de1c7437d874d0d6a0e32278c0892336009a259c5c110521eb224cca23144e126451743cd821a1dac3b08767041e23741e682db04be11cc19b8a2908de2a2a19bc33725cd0f3610791310ec21d9c1e692e705a60d721e6c0a3020e247c1e68c8a89331c7437d8df6870b01c4013435d8ece2964259835d22621d9c52c8461070a083a1aec95f13aa182451d835d0b7215b21aec767093227544af8a3b00fa1a3c1dc8a5908c2053c52986d10c0641b423e8403144233e420783d111de13c41ae89bc89331d9c52c8499014612ce20782e0893301cc4af876714b218248988499233602047c08a4d09662c641d98f74896728849b790990dd2247224cc767080629621c2c403123a053c510840f0dd20d7630482f9089e267c1f982bb0a29070e48689171216)))) (q (q (ReplayFast.packedGroup 6 0x4f9c48d85a90c02507ca0b9437072a0edc507879513a60be44458f0b01863b2451c40a588c21d9c00888cd00ea008c3a48a1f184222043dc80a51236042c4dd81cb23f9042e011817704021d9c00884610e9201d446680a51236287c21186fb0b82019c3ee86330bc643dc0859171222a01040a887c12655042e2308f30814b1d9c2e094bf041626ec31985390bc60f0480b409d8bc23342008c075004617040338767013a08040bb842d22a2004443e887f11821f843e980a5084e44445fe81d11416039c08589cf1e5e25b448b87c116a6291a085c24d06be0b54176828d22190296033802300ea10b43b380111ebd02763a483b300ea008c033876722a2220c3fb840f002242ac05240118e3a454443d840f10fe1e6443e88251f121bec18985c1030e185c2a985a900221b44a548475161a13ec5fb943d02860e541db86a1026a120c27f850502921e8c3f786910cfe16140b59499037e082c039811d1222234c48240758046170403387670e9201d404e810b28521b44008840d028627bc08b89a9085e50549c5887b159e2b8c7c4942d0132418ca1e41178b8208040bb910b0836223a085c0230b82181c3198075081e1034011820100ea26a4217941511061fdc85582db1381027620180758046019c3b3846113fa1bec1d7807512363dbca5f8a5113761804850948f021628e203ac76713fa11841d786fb00461704000861b283e26ec1ff820102ee287c31987dd222223742ee85f914a21dbca4787fd16dd008e3b3809d004627f403a86fb00ce46dc52883ff143e1d249b58b1929da246c2dc8607077216dc978842d182e113c5258fad011e1b2c60c409d80ea008c3b3874908c20ee4206836080eb008c3b38b3f12b9008e0118075081e0b6c4a383b7270d01d6169802380461d9c4ae8767077216e4303874926e62c649b08a1f03a210b423287f10fe63fd4a5b9173141e1c6c0cc402380ce1d9c3a4809d022e1804011895d0df60ee403a89d321162c644398a1f05f2113c1f98c17011e292a03ac95d00ea287c0a2c40105b501d61dc86fb00ea299c9b98b2080eb01d485f899c8047019c08b809d085a1d9c3a4814507421d24008847502861a9403a8022828b10b43b38749028a0edc8e44145885a045c1da94a8822f10b43b3874914a2454444187f7081e0b6c85583a0813b10b43b38461013a29444ac8a0b0df621348a8871d0b6e05bc252887d12c2209481f87e1081e4a3c1b186cb05da29ac0a1819504da029616d89ce813b10b43b3874908c202744ae8b13141e21340b780a5143e3084835887d151e1b2c81f87e114e60d8c0a18b22814b1d243b3895d141e4dcc58c8b1307aa0294978891a814b02948ae8a4a814b043430b90b302de16a42a98825207e1f842c2928f26b629cc3df8fab09521b540a28058813b10b442694a880cf1d9c3a4800100ce28fc5218c0d013a25541dc842d0dc1027652185a9081a27d43a485c1013a08044d9840f085e5054370887b08060e541db83a31f12285c4e589a3140d0276008814311ca335c4d98a0702ee10a4447406780ce23743b38001148602744aa8201136610bca0a840d110627d43fb94b92156272c1e491f8813b00043b382d31485019e46e8001146216cc3b38a430b72181c0338fc9040226cca0a840d10fa27d4412815b2972169c36593fb140d019e00082d312a900464bb846324f50006008806700021dac487401180ce1d9c3b58a2d013a0044052876b00ce05b438e81d7022e288c259931c822f05b437d9117204d02963b58067014a28a4a7689ae814b1dac0338767145a18243b5809d00ce186c05289af040a074417087ad0b0e163c7b28bfd083629bc2398474814b1dac3b38a8f05c1027603380778ec21dac51740678ec201dc033876711d501de3b38761002201dc9b98b1880ef00443b3807700ce18249b794ed22ba027451c8a51149612a42a9846122ba292c37d85b70c2e4c6c43e858502de283ca5d8a8e813b103c033407780ce00043b3809c80cf1d84000876705c200440c386091236247419b83b90b6e10b493a94a91212245c2dc8403054e070a008c07705c2019c03b89e50ed6004400087610ece4ca4a648903123624742179415081a21ec43e89091f122094201890d25c6109c37d80a5122e16a430194a927f60e541db890b13462412052c88508f6191448880270b6605e438787bb0d1e241203bc76b002200043b3807726520276207891a80ef1dac0088767081e2572033c00111f9004600089512652243a000c00122da019c00087610ed6004489891ef0931019e3b3876b145a004600087ad0b1e1d9c3b081df299200441ea8f65089e1ba4978401180ce00043d6858f226223743b3876103be1daca6486090f9e35fc83b801103ea4aac2f991d7101e1f1428780ff00be3e943d08a8506a60b6c01182ed0b561d4400240118ece1f3c03380e7000244c43d688dd0ec2077c3b594c90c12106c0f7802314b228e450f8c2100ee21fc8928f35002220343a894da80ef287c51c8a5901b201dc7bb87531495008e201802280ef142c21884a280cf00043d6858f226223743b381df299218240fb81cd17fa07cc2f987cf20ee3cd406c850f101e4f6c25191d306a6190c2c483548047286c510894f077252a2000c7670ec2077c3b594c9022e000403b80670b56) (ReplayFast.packedGroup 6 0x88c16f80db062e530a259c2df09660b7c1568ee505963bd221fc4a5087e133467482b718fa4eec3868cec899b0ab468382cb1a3d12ce161918c8953311c16f44a59a320ab4673449989962b5c791449788e64eda241c33f27a911d66a182de88df36643868d9e88c33d9431386b0888f39441528e2e888b0adc6a644319f3e026a215c42b1cd9082636d8209085739141358e88841311cc15b82bd041231e2214cec505663d121efce2f05663a0a1c2c5950b22156c1c243cd856636d474682d11c89078e9ac82b303c50f1e1e382ad05663a8a1e3cf09054a3b1a1d5ccbb055a33220f1c1e326b10e966ca82ab1e110a06140881f0086065a1d0c3831ae60adc7864383855a0aac6cc43619e1e0a94767435d97520ac460743078dde0c1c32187868607235c1f5824285ab0f7c6c182b11d6d090e46b88d907060a62106c2a70ed60c0c10682d5054e0b7c172835d07e6090c9368471054d091608692988487090c122800f26ed0d7623582a686070a9c3b1830285e30bc415682a51d7d0bc675082b31dfd0836153846d054e11c410682f0842300fc02381b8841b0a9c108820d021a3e8401f804725b10c0e17782d513de26a44f6914513fd0846177820d021a084415382df05aa0bc4058829d0c82237c17289d906050cde5658e3286070a9c172846d184a2702178c2f1054d0bf66a08d2705a23542178c2df02060b944f142ef85aa27ec4f682a70ec61da44ff89fd0b5e0bbc2ff894b20be304c4f742ef85aa27b42d882a70ed23f5c4fe42d5854e1dac153802513f50b4e35a83c6840f110c103420d841a0a9e04689f0841b0ba44844207a86e20ac97785cb0b92393a0fbc54b0c6e458a0f7c16f08ca433c3f887f30fea41bc412903f20520d8c38b945d0cc208320f0c10d2985072e08681538002530a049c4e90a7610ac078857703c20eac2c08524811b02344d480930ec227ec57a89ed0eb650cc4b7409393fe02344d4801f012627bc0e5801113f62efc5c1886d183a20ac2fe85fb13fa27d44fc8f6d12962bf44f9853f22c627dc484840107c5024e4ff81ef13fe02344d482a701d6242407889f701ce15f4230862303ee252c217801f040e20b44178f89100a11944798f7d0a6a14cc1ca89f513e6129c25a85df09e6151434394250126054c4fc4207803e3d6c4fc849b040e27d2153c08d135210bc91b882b25de172c2e491e9167507de04689a903ee3db44fd425fa87233aa046c08d13da07dc4fd825f1cb227fa12fc08d13da1d6c4fe824191ce07fe7bd809683ef00445f441198b5e4eb2046c08d023227fc3419246823304640f7c01113f5046608c89f7052224240f789ef213204a47ed41ef823227dc148890903bf10041704119a2be27fc00889fb085a1d5448481df13e602348b1882b1fea04640739099184227ba08cc9f322c620dc3cd854b246204644e087fb05b5077e3118183003e118421681f713f23d6c41588371fea1fdc61089ef21323f6c07d82191e1642ac4e0408d8306007c22a844f13fe27bc04689f303be27ec0f789f7184222048148f5b13f207de2aa85bb099a1e0c7f641ef8836115422781df13f627fc4f7872525ca22048148ac908aa27fc22789ef0e4a02344f981df13f61ad42bc89f5003e15542dd888920ee07ae245902f02d230ac36e84ed09ed077e00889fe811b11544ff801108aa27fc22789ef0e4a106c0c189fb011a077c4fb86b525ca21fc440880d2052148c2e3932483bf27bc4ff92c72412007c8b18d6d121227d407d84eb03e607349588511004d02364fd85ad08aa27fc22789ef0e4a106c310801f03d207b40ef89f703d651747ad8d6d13fa27e44fa808d0aaa3e1c275867883d711544ff844f258e27ba0efc53f11ea4b920eed13f004d076e0398806839f190422341c38b2e11120c4c72d031106561d9846e82db304c3c8416b8b6a0e920aac9e1057100c60188662829f007c32741498242395a01ec03d0ce104d61128b5c823b0f2483d4117a14e007a085cae9003d029611486c309ed01d630389b680cf13f415d4023956a1d3a008c7670002008c03a80112972056c36588dd040202940338117023a47e4085863d08060edc4e2411d82b60bc430385c11b723f249e7834d0b4e4fc208bc023002201d4a5c86cb11ba08040ad80a500ce0e54085d44126c226b2052cae911260e54a20406780ce008c03a801111ba181c2aa85c10002186c21680a525c24afc8a8810b081e06840cb89a7011e02f48bf410b8c0e01741ca9104814b008c03a80110c3600042e0860705e2109c052810b00ce23740ad899b0aaa077432d8027023a12bc1e684e3097e067c08b411d8a4213d427b41178046004403a842d02b6000457286f7220a453a085c5c102b6181c4cd94b90aaa000430d817b07820be4887805d114e196c8fc912b048e158428940678046004403a88dd04023dbc03387670002233448d89bb0df610bc0858a0f02f61814995410ba82e246a052c15b001600540ee8ff90112138a008c075004617043b38461002223340528427021652fc10586331376178c794410b804601d405284270ece004437d88cd00ce000448d810b137610b4100817722222ff450791610746292c3e080ff02ae25b412c81db16dd042e3b380111236019c37d842f26561d9c008891b014a294403a802300ce)) (q (ReplayFast.packedGroup 6 0x15541e187a10ab200cc2ab86751f6900ce2aa855b0057013419f8166800f001c6218251189e15541e187a118ca17ac2ee85970a2e164c2ca802b00ae14641c78c1f06b620f4502402b98862ea42aa83c30f4231942f585dd0a2e17bc2f6828d07b60fec11b8c691636131463640078bd617742aa83c30f42165c28b82510bde17b4015827b0a32015c1fd852d000e4d0c3a38033015200ec34b8c3f189214941ed8315051e139420b403b84f64d0c28c82d700ad00ce2aa83c30f421202003c51900ae09ec29685ed0bde0fec2f585dd0aaa0f0c3d0851704a200cc003803b1739001e2aa83c30f42001c064c2df0d2e19a401b8505158a289450b879308063d8a019c5c909f900ae06480330bd617742aa83c30f42165c28b85ef0bda0e7c15c805707f60d2c3a3802b09032e745c8852307b622421a5c04d0aaa156c1a58166805717b42f782b907f6015c2c9859504a20e3c2ee855507861e843a3802b05ae15dc62442d7806e141416b402b8aaa0f0c3d085290aca149401582b905ae015a1cfc0330b261654128838f0bd617742aa83c30f42165c28b85ed0b6a16dc2dc88ab06b61d1c15b855507861e845ce8523161611fc58440c9806609442f585dd0aaa0f0c3d085970a2e17b414393430e8e03242dc82b70af10326128828701924d0c2aa83c30f4217bc2f682b900ae0fec2b0848108fe0b5c5c8852307b62c7a16bc0a9158a1e343c98fc50f024f6455383db0e7a3112064d3430aaa0f0c3d082d6806717ac2ee855507861e842cb851704a217bc2f680c9050e13f433a929f13ba423c189805707f60e7c5ce800797b630fc6248033000d0e7e16f803b0a0a164c2ca838f0736162461e439b939628941cf8a0680772e545be8b910076001a064c5eb0bba15541e187a10b2e145c12885ef0bda2d3c2e382b900ae0fec0648b9d172a2df45c88b5507b6063443b40c98b2e17ac2ee855507861e8428b85c709fa17bc2f682b907f6015c1288b4f0b2616541c784fb01922f6c5b5818d1891032615c805705be09442aa83c30f42141406485cb0472157c4b9839a8b97272c5128a0700fa0e7c5b244fb8bba0b7c5a785eb0aaa0f0c3d085170b9213ec11c85cb0a0a25522e5cc3f16d6306c62483db04d225922afcc4916ca312c264855e8b9319d42aa855906261bc22e3c251169e164c2ca838f0bde17b42f585dd0b6a16dc2dc835b129a0adc5be818d16a916e615b8b948b6f0adc5c845b5856e2e222cbc5970a230afc02482230bde17b42ad85910b2a0fec28885190162190401388ed01ca01c22cbc2bf0b0e015c2cb88ab055a0d6612883588b2f161c02b82510aaa0f0c3d08597169e16d46328c4f17ba310c6368b77099206341ed89808b6b0ab415f4597857e4f941a888b48b0f0afc02482230a3202c442488af0c8223b41c2425184a20a1415f8a750672012412386410a2217b42ee93bb0e8e1bb42aa83c30f42161c2ab8433151d161e12882bf050a0124123864114ea0ce428887e5055a015a288c5ef0bda032c1fd42518b0e15542ad851112fa0942288c5590aaa1442128c55507861e842c385ef0bda15642ad84fd0a2619bc18682b904a1161e1a28339068e13f62ee85ef0aaa0f0c3d085ed0bd6145c3a385130572015c1fd84fd0b0e14a439e8c450b130f6c50b45878aaa310c2ab83db143513f62aa83c30f4224fc50f83db187d0f0e2c384fd0aaa47142f585dd07861452295c5910b2614aa2c3c5910b0e0a1c2714585800208622bccbaf0e1a2e922b2c73d16f115862c98595071e157c2b0873d0aee03245c88565171115de61f8c1b0acb0f6c1ad8afa8ac3319c0648bae8abf2e540648c488a7313fc5d0452d855a0aac5d4400787b60b7c50989c5076a0e7c9c880070f39032601b850501922b82295c68914c514a629185050a4b1cf463345238e7a2eba290c2371485144e2f685dd0e8e14842ab8513056e2eba290c55514a2103c51445138aae0adc5be855f1739144633a86f086570cac5ef832918a90cae195833517b113f62c8858709b513ee046897489eb283c1d4895c899b0b949d4813f1c3a0832259cd531a7e0c8c6a2447588ea28c42a5891289533e3404c89dc88eb15242a2891088e3331c1528ce688db49a4106446b86a6385c10642e9841a2b6c70342e586aa0846707820c81b70ba43b180da8413393473b82cd1b5d036e3b4876b0412036c238846d05be0b9493682df2986235c05880cb1f4226fc320804b042220ec2878c250c1a0b8c530446197f20acc5f04445a94e14c2215c75922762362158cebf0562362a1dec52f1539082606d847102060b7a0aac2d51abe09c413a8c7b056e332206dc46b08e211b43b582e505d21d8c3b4842b02aa0b7c450847513b601249dd80db0c8220420aac2df05ca228403984df05d2146410491f305ca0ba416f88cf13c60ef446b93a5157e14bc492815514ba29946d7420980e6082221fc4cb098e3642215c2df087e146446789e3077a12a4230842b05be0adc3da8519131e1112230c2df13c6233c1de87b50a32088c25982b718f2204c0218be708c229746b38d8d05a234c2259ccb505be23b433a8e8e89531ed428c84b311420adc2548c7f0cea23b2259cf331dbe0b3c79044a987c20adc6b28d7d1b0e1cf455c443f85be10fc16f88ed0c7e4dc425984a881b7) (q (ReplayFast.packedGroup 6 0x764297853303a2167c2c88a6f0c5e07d2027c19711ae2dec06d8309042e0ac40278299115e236405d82370eda3184985928105e508de911852c809f0c2406d82170646013c19d819707de04fc46b82eb05ba0bcc0bb811d250214143c4920700be0a2a027c19701b6085c19183ef07e20c2409f88d716f608341c7876d214a318416e82f302ce0e6455f804f0082137c0d382d5075e08dc487438fa42a1d62191d0831ef21db457782f2842f036c1758197042e0a641f2828f1abe164c14e8641113e0c245bd82dd05e619841e48453041a1db41c790a50b8e4a1c1cc84df06460a5e2658910842f0c2406d82eb032e02ec05b8217052e0a3c7f782dd05e651fc56e828a852f0efc1e28926842f0074006830901b60bac5bd81970a4a0a3c14b82170b8e0b741e48166842f065c92180db051e0c243b68aef042e040a14bc197003a149414780b701760c2406d829708ae0b74330947e8a4b0f94a3c92428613036c17282eb08d6065c46b8b7b05ba0bcc0bb83c9078a0834454830922720fc41f78f6522f617dc0da80b7114627a4320800f1e9e0e64297859d22761db4987840b121e1494515435d86ba0acc15b8b84851f387414746519c7213ac0834505844e14bc53884b505810a7e1b483e50622194414f4037806e141456286690d2e4f1a331c5bd257e1352330c1a70431193632681f306e61162329c2651c4905960b286528cb33ac476c82671e3d194e74c86531bea32fa329c2730ca51136735844d195d09461288e288c9f1ac45fe415f82be4fd40b3464782560baa2e7ca250b9e28a2019c033145918e632586430c32429231bc58d23cd18c6600820e8c4f007446b8243113e074c2fb46178b8207021d2c3a5056e0ab46b84605938e0e9c501460399f2131c79241db83b6016a300c4bf287d17667608cc48ba707242e98d028bab072402d85d39e6e132479d41c9839234042658f388393131c0e4449999ea3c7c24c8b4c8b970bfc01345c98dba1b8c27b45c78aaa183c18145b982c640bc3ed45b7a38a44c43d04059805a01622dad293054116ae6018dfc8b2f0b6c1e945038152140c7de44b399c60abc64043bd91ae0ef2191c4b3022a32b46538323196d0b4e07782d282cb3a6413881648b2b17fc4bd459385120baa012c0251426396451040258ec61dac50e87691442009450085af143e4e4c95641738b262434000860d0b7616f450a894f0eb6287451084ab02e628041dc80251425164e0008a1d115a1da40f58a150eb6164c510858b0b7a1bec04289ad203e464450c459385c222b400087690c1a24dc2c986e720ae266481890fb010a21742e989ad0302516a2c9c769035907ae2dd81eb0916451a2c4c7611439161e3ad8a1e8af3271c1268a028aef004448e45658aca38541988eac8acb0c7418d8e0a8ac34a0c5554405880a0a9a2afc6810d7e49822acc027017633822abc6e30dba004c27b45518662099c708437d896e0df229cc3bf062114b620d924708790e3e1c78ccd063e32f21c7c31b066633ca14dcf7905350d2e1c7834a8a5315542758f87264e19e2292c54b0a86288c7f68a268a47010c7a445218b56154228bca7b154224c458a9311162d144e51691a5144a28bc60693a08a2301244f5436186c20ab41598ea889f7044c27d83aa89fb381c1a6820c89f706c4936414f8d82053c272c0130de10eae1d582b3054a33a224bcb3d148112063b080010022293448e853d148911be48780c31449119e1e0834e88670f2c11ec4cd047a08321cfc20d0642381a155c3a10e1a0e7c15b82ab26ad0e7e23782ad1aed0e7677e8f33059a37920c6c18d121d0e6e1368e9084cb0e6c76a826519cd0e6e1398267199d0e3e1c78ee304ca34121c7c2730cd90e16139826719b50d2e1a58ebc86b309b4711434b9d2a09b4660432b92364c4c48e43158bbe4192158c2b1056e0acc6ad42f3842a040a16ec21902050b5e4e2868f14290a3e1a7820c851b0ebc1d8839d1531094665382751c61051e2fd8146846f2c9416e418da766152c5a1416584d609d465c40c99d363b2c1368cc880ff01fc15b82ad1add01fe77e82ab1b05015e05880e280772434201840905be243a019c407142500ae1dc85af084a07ba003c555000e10cc1e1802b00660a1c0958eaf254d00ce01582bf009209442f685dd00662d3c03f88ab067e1d1c2888a8e806715540158033025a0afc1e187a10bd6177401d82ad00ae143c848403b80560bcc00382510aaa0f0c3d08c65189e31b45bb8bdd099206344ca403380560afc02482510aaa156c233803302ca22ac19f851106b2161c239403384a2119c01582bf000e155401982e70f6a125c4ac403384a200ac15f8049000e119c2aa89591f42125a015c0070aaa0f0c3d085550bd6177428b8a3f046e2e7429c8ba8800f15542ad8007005600cc00382510aaa0f0c3d085ed0bd6177401d83410e8e0a3428b85130572015c14780c90e7a24fc2908b9c81932ebc0648c66851f08e416f855507861e841a0831307aa0be41478baf18aa319c282839a851f1a5c2aa83c30f421cf4333841714721f9c3f68fc50f024f6435680a908fe2e72146c0330446012415f82ad00ae1464058828d11da0e1409182bc851b02c428c82bf0092088c32088a3104e0e1201dc55504a200ec33a8b1080770cac1064033800e) (ReplayFast.packedGroup 6 0x53c0a0872d003e065c06c801716ae0c143e386c30c22156c0e988f107f201ac06b82df26c617dc28594d7031206d445286f109be18fc25c87570abd06260cb814103a61cb416f83f9003e036400b8b57060a0a7c0a7861100d6065c0a081d30e5a156c06b82df26c617dc28594d707f2008400f80d9002e2d5c18287c7222a0b7c153841b0d860bb4378863f05b61dcc1468189061615e423287f10fea41bc8148f5b139e0d7c505430b9dc23b4c126c2cd1b9906264e88a0d1df609342a88e92829f1cb40a081d307f2007c0cb80d9002e2d5c3e3806b01ae0b7c7d98585027505063e3806b032e035c16f80e10282053c3e380e1032e007c3e2806b01b2034406b82df06160c848e983430b820854945818902750d0e0bc928b031206f40008b7e864305e455792130b863fe40c480cf26c64fba185c14f0f8e03840cb801f0f8a1cb403582df0642527463a8343155e170c18583ca86871f1c06c8251a3a64a2a0a7c7c701c2065c00f87c50e5a01ac06b82df029e0c84a4e82510b7a0c2c1e584fc86170b7c8ee829f88be1d745bf4251841e4a5c106414f832e007c3e3806b01c21cb40a792030aad07ae19883291d65053e06b82df0283083c1068597157904ee55e820c81c31cb40e88aa280d7065c06c813b04a21884035801f02ce401c9a980e10f8e07440e78c750aae4342070c2df04a201ac0cb813b00020a9c06c8167200e16f40a080d1003e1ac49a980d70eb60b6c0f580e1138e0ec40a7862112ce4f441e584590cb107ae0a0801f05be429431c843300260f32070c2db05be3fa43a1875b150a0a9c1d7801f03d64a2c9018557079611640fa8add093101ae00082510276065c16f875b053e1f1c0358117072a22b407088b280d7429418b90fb0f8e1d6c06c80d101ae0b7c35887c506161984326833b03ea01ac22c8467223615a40b0430b8f8a10f406880d90d62429418b87290e5617b487d87c705b61d6c31080d705be0a3c6ba830b092a15a4366837d0a610c2e407830b13a2271c54289cf13aa29fc4e2430b88d251fc0fd8add06f6059214fc6e7032e036409d86cb05b61d6c128814301a20b7c18587c5087a0e1c14f819701a203640a1813b0d961b9c1858251032e04ec3e2843d01b2115c0bb83430692034406b82df0e86480c35e846908da2b7427881f30fd24a2a236c4b704a2065c06c813b08ae05dc3ad82df02ca106412b87e9251631d422c81fa88d32aec5828164870f0e1c4e8443d89d612d407f8536870f28ac52b8a49149e1bec98d85a9076e4462185c019118e2194962428188360fcc21e4251832e04ec1c387c505be035c000821501b21844234846d04a2115c1a4941d0fd10946308813b032e035c16f8001042a11a4236850b05b61d6c1c380d1214a1f1c31c872b08ba38e429984fb04a22a7c0c9820884a3065c06b850b01a238e429980d906760c2c09e8531091a1204140825104de09c465944fb88ba269452f91bd1b5d120661289a5237a36aa236c20d1fd20a6c934446985b60e1c16f819701ae000410a813b01b203442368167200e08340af814108d2053e2ab814f240511a61e5846888db435c08382db0eb60b7c10a8611062e143c94590a509da2e5c57c84570f1e0d2437286df153e14c434c813d097e145a1c3c387044a006416f819701ae000410a82db113243740d58c24870f007c112822900320b7c0cb80d70002085409d80d901a213e439d875b02021f1c55a845706922fac22f41a9a37a224a09dc0010eb604ea09ece6f1c960b346d6413b827a04fc63a813b0ab6005c0cb80d101ae0b7c27c873b0202188416d848108da04147a781cd08b2198410c81a91da205441c38165005111b630882df032e035c39d84f901a2005c09f813d18ea04042ad82db0902030427588f10e8614cc14791af01ce198427d815108d913ee2908cab03ed120600b8add0f6607348d792bc83ef287448681f71429040616f82150202117454f81931c9a38ac73a8daf0d2e02ac7dd4457a9f205821f8c01113a90fa63b587610aee243a1e6c6190aea1db21e2c5bd29690ef62f891a8871f2c1402f8a9d032d0cae1958918866f0b6c42840e580920392191c04b117d0c2625d87e885bb247c74782b71a4d0b563b18219121e05c4004c9030eb60022158c3ff054d0a7e43289ce8533036c17540339ac641dc0194297822a314a145c2e70256228426f411d82f23e7c0df404f842649b402794c30002036c109927f043205dc31082eb07ea24ac08e804b0a1a4a6445f80af1eae07ec145846b07d20a62145c04f023a012c94c80af2986000406d821324fe08640bb88bf03f6078c286862107ea3d5c1e3866115ba0a3c1d583e902262434200890e823b084c1e3804f2986000406d821924fe0c5c94590a5023a00840f1828b05ca0e4c56e83ab0226243c1d1876d2756242a145c3c70432484427d83ab09be0a5c225411d809e530c85280db04260bac000927f12564a0405688bf137e0474235838f0ed9084e06d82eb009e530c058889f214a26fc235892112560b9414f92990096279c00086ab01b609fc3b6913b071e16741e483bd19d6084c145429988d60b943638539061d0a2e1e68336809f036c0cb8b7b009e1d9c1cc82378ec2000446b821700a6023c2998513115e106c05d42178002120492640bb91ae))))) (q (q (q (ReplayFast.packedGroup 6 0x7ec4ea820313a2425c1ff85fb042d08a610481fb13aa10b4101931913a1085e4e79057011907ee06d8209040627440fd89470eb6274c85a882b20de0ee456a8403134a271457782ed286626144e141fb8eb6085c11490bb03f508a610189d10412274c2ff85af138607fc31442178ff2082606d89c684071d8406d83f1138d07ee06d89c5138e100c4e941f781b628b20eac0db0e661cb43b641d39aea08f20d6c0db0ed906a606d8a23081a28e20d0c0db092e1524598419381b6289207ec19301b60fa43b38761000206a40cb822305d60a14143827b26fa3f3c4b881a101fa144c0d6852f0836427c37784f307120a0411d897f004e03fc29a41a18ec2068207ec0db096a16742cf82230a26106c1c881ad213e1bbc140823b01fa25fc01341ad855601fa0d4c0db0ece186c11b41a1831a0044960415d81b6057436882028327036c10b418d80021d840088a4483131c1c215413d825a2dd209dc0db080904d60ba8151037d040606d8223044e00a2070cd69056e3bb206ac177128103160c18a6c807b00f4014406b9e0e0a94762402b8dfa00aa014c0c5005201ac1b083c707ea065c16486110e5a26647ab9141032e209c1d580e101aa048c096808303c6147c45e864f136903860cb890703c6044c28f8914818b00a41b081970eb603842008a8514420bc435a8af9018a2862070c02906c2065c3ad91b1145e0bc435a8af9144e031686b88f31c920c8a035c06b005249bc0cb406b807a00a4000927f0052013c01e806b001e03840d6406b832e184401483f5009e1d0c3108f57253100f60ea802880730ca41938e0d055a3812014c75b05b600a485285e70bda43ec01e803900d6065c06c80d101ae0b7c000846b05ca08a41ca80c516fe08640d081b524221d9456c810123620d2a080c9c5138e4d844ea40c5818a1ac40fa40c585be2b4c328820880530b6c3a1803d007201ac0cb80d901a2035c16f8001240604ec080862102ee04f40c48f6903f623cc09a85ef251613f490881b5031a007c06294dd0051063631086e70782475421a93d129ba0d2c44c41898002030430880e703ce36148568b0529123d3c55d8419026a07dc27e839502b2475401483c1086a174c1a58ab726c2271a014c20d0aca0634542834b0051056682b8557079504f60bb90f703f24a2c09e921d23a616f40dd413d8b8646bc58281ba820304ec3a19203000200f401c806b032e036406880d705be184427c873b042a1944080822909aa04d43de833d041a2b4409e8209150a4d2a09ec2df032616ac1988e2a826b1b0c09a410185be08540808a9f2426064c16b8e7282771d0c9018001007a00e40cb80d901a2035c16f821902b2194409e88f319ba026c27d84810276006403083d1031245ac35e41598002065c06b82df04321d0c901803d007201ac06c80d101824aac0ac84fd153e0f4c4868a1d0dce16bc8a08a1b143217ec59941598d8606241888adb0dca111209ec001032e035c16f82190e86480c01e803900d6036406884f90ca223cc27d81590d86062409e877d108a1b9417d853083130cf41e9415985be086439d84fd02022a7c1e983d10032064c37286df09ee095c1a5414f876e0eec4a841418c7e192c272413b87a6083c612413586222b6c372833d0889042e1b8837b09f900f620d803900d60b7c000875b05b600f41068f710d96042c50e83ff1455042e01483b102161c8c517410b88ca0ffc54a8a20807b0b7c3ad803908b24d1c57c82db000201ac0cb80d901ae042c1a6846b227e0f041ba83710e861b9410c803d0f8a026c44c8e3b0ca60f6c456403da406006401e410b85be1d6c01c8459268e01ac0cb822905f60da41bd837f0f8a0b943a186e5240600f633d852b190e01b201cc06b032e035c16f84f90e760f543e386cb02760c4c01c803d004200043ad82db042a08640e8815915221b6463a87c52026440c16f810b0c0212fc48789c70e2a280a085c39d0c6a033e3458416807b1f1c373872d01b2035c16f8c6b07e61e7c1fc85ef0be618c48818250807304ec3e3806b05be00e419e8c7507e6074401e910f0f6100f639682df02761f1c01c833d07e600049018c7503a2065c06b85f30bde1b94373806b0d8a0b2401e858d0b1e17148d7875b05b605a45f28107190e095427b889903522eac6ab8652807b1f1c09d86e700720cf463a81d1032e035c16f85f30bde0fcc164872d01b2034490182db07a2033c1b89141007a10c471c81a9113233c464782731b4d00f663a85ef0e5a2d5c03686bc80731f1c09d86e707aa01ac0cb80d909f21cec085834d05fe0be43e28135069a050401c8e251c6a0b2c715403986260b7c7fb803d0072098413188450372440c03191d31c7d00e6117889b007238020a0cdfb1cda38a472582a9107104d6035813b06260f5439d813517aa2f845fc8ff7107104d6308819701ae01ac3e3813b05921b14372834d02160bfc3e2814107ce0be439685f70e82142c09a82df096e136c16d80a30a422114657406d896e168c0368688826b065c09d82c90e5a1844035834d07ce17dc28586c50f8e1b94085874105fe1f140a082f90dce036416f8c870b1e337409a84df229a1d742e2414187ce042c0bc9331037a06e43a08063190d04ee396806b032e036400f8141002e2d5c182814f02760b7c16d83ca829f) (ReplayFast.packedGroup 6 0x6b205cc0db005222840008677057a02e4470804b050a09ec4768fb10f4222fc09e815b14ed04f606d821908e6468c9e08e44817300a445086770446022c000827b01b6321c1e6402980963e8405c848b01b600a4000927f00ba1db205cc0db0096022c7d08029009e1b04889408b81b6142c025850d017204f42c8855b0aaa0ca41fa8323044e02c402782eb004e475404584e2864704f419183298aaa0f0c3d04323825a118209ec50b0a1a23c42fb82c911c204f406d82c911c2083431081070816247c5e782b317710c861908e37066a37ca190c3330662380a188c2e704250c2e06d88b2860b02540b642ff814605b4042852114d10bee06d82eb05710bc626f816c82d729144aa816b140d0b7e383818320010b5e04c816c85633df40e342ab9a9202120ccc1d103310aa6275829fa3be05b2146c0db0105071e3b0805d81b61d6c0e383d515661d6c14f805d038e0a34153c403141d0a363ad829f051a02140b6868f0b66071c871886b2052458c20082a705c2246a153c29f0806071a14fc0db051a021402e875b02da07dc501829f0bfe1a3c1d38ccb0a9614fc2a2890f040639240c9429f81b6071c1ea875b15650a3606d81c707aa1d6c54782da8477036c426823a80bb1d6c0e3816d01b60f54547805d02af1a3c11b405d81b60f5455985ad00662a3c22a828d03ee0a7c96e882f100a017410190d905b6021485e807d121e396c4a8405d81b60eb422a8183177a4eac8d48c4d0bc208641e09137154a1f0411f805d02ae0b946138336853f036c2a5853f121e2ef4101428d81b60f54547845508060a342a5853f12362ef4525428da67e20dc3fb8281883e098e85582368477280c1d48950838f1d6c11d81c704bf1d8452a423b8eb608ec131816d038e097c48d9163106e1fdc04b945484bf036c311825f04c7071c2c3423b838e08263ad81f68407036c51341c7840608240e3876101b608ec515425785b6094606d80850af24cca11ec07b010908ee0b685b3206a036ca49877b016e2bbc1768453156a1ccc2d087071eca283410c8425012e433c3f886d30da241bc1538a4f06be31ac3dd80848413080c06d876104bd080e2c481c781b6082406d823b02da16b4311873b29261dec07380b70406243c906882f104a071c4f891272866280a0e3c0db106e1e6c41788250a96114c55a8733216e31ac50186fd0956071c4a889c702ee1eec51491a51672046a11dc5ff02da08eca1c823d264a2d24415882f104a40fc10180db1016184ca198bf10986280a11ec0db08a62ef41018a268477036c104ca13040705b4104840f0806080c2ff824114024eac0738801046f0b6c0424209881e42dc2ff86230412039c17088e705b620bc04288251002071c485420981b60b843bd420385c200ea0b6c16d142a080c10484031471080e3ad8203147505b6101820914761d840b6421781b61162101c2090022080c104c0db1445080e1048a37040628e410b84231eba0ffc2fd808d20ae28d2104c209042f05b450a420992a6308444087b9204a036c101816d142a28e44d882b1142a30844409029146e085c1048952842f3084440902910fa209431088b70df628dc2d7928f1eb6413431484010d9628d42fe90fb146214a41708a330a862442104d0571eb628d2101c16d146e17fc43c8a1483f710b4733416d946e07ec0eb816d0406036c206921b15aa023485d8a0483f707eca198a05146e025c3fa902911ce080e3ad8a3883f726c451b8a3b085a396454a915b08ca281451c83af0db202320b6c16d146e28ec4d88207122105b651d8a3702da07ec51b89b1085e15f485582e7010907ee77480fb2132254c0158a0482db28dc51981fb03ae05b451d8a3904063e5c518420381b61cb4852817d05c21b2c0148203140a42647ed812111ae158a101cdf9146d07ee51d8a330df626c4078c0f1071906a6368915b0b5e17fc23192a882db07ec5198a37136205b44a983b9216a20ac83781a91476080c50284030dfa05bc38f8a14840706a451d8403216e28520d4ca3712a6525c85a416d946e17fc0bb816d1476103404681a9140a0f0443c915b142a106c8bd901d1ce2481c81e41a982da28ec51b85af29bd05b606d8a37040628d40d48a050b7a05dc45b8a3303221f2c365808d02b615cc20190331f9e285451883552926114c0b6912122f614ec1e49211240e12f404241a981b616f42aa81770c421cec38383fd154a0f040d482a68407036c51b873b0aba1b442018a1522b206440a18a051066103415341fb8ec2004451d409381b60862042c20313a207ec4ea8217134a02141038904810b036c1018217134a08244e78093010908261048217134a080c0fd89d513a217ec2d28acd1eb621b489486b5105627144e189cd246e039c7db8535072a19742c881c305f20232049c209042e269410181fb13aa274444c8237139617f4049886d139a271453e923720ce039c7db89c30a660e540bd8fcb0bbe017453842378412085c4d281fb13aa226411b882b170648dc4e280f10936273211bc20313a2082444c916f139216b4990945d0a7e274c4e6905707c6102c4e04217841207ec4ea820313a2085c72c89c2842f080c4e88209042e251c0fd89d5045f10b4114c3b91ccd085e10481fb13aa10b410189d104522a5410b89c50db22c744e042178412)) (q (ReplayFast.packedGroup 6 0x1d49be816c80eb02843b380f5011e01d40ec8a290ec2000430d82dd0df607dc60681210da2106c07c92c30d1e021416d80bb115d04862d98a2905ba2c3420c8156820f0e6416d40f9a40a11fc0c9407581f218bc07c85df23be05b4305915d0142023c3b08001051a0eec4d989bd00ea2fdc40d887511720b8207cc0a101f2235c17040f98a5e14cc2c581290c6503d646e80a100a6038e17081291289028603c8001032e028446e812d26fa221c0a4918b1ea5028603c8197000202849be91da814301e4a05816d0ece02843778c27027a0c4ca05816d00f2065c00082e105b60fa407184cf010a09743478107097a2eac66389a11a3102863b3940b02da1d8400080a105c20b6c1f480e3010a07243478d1d02ba3442071c3e9047a05b2050c079032e013c091812d1bad01e607c816d01c6182c2fc8761000218bc2d9807922ba0a3417382e1137a26ec03a808507ae1b44347838a80f30fa4071862f014203e40b680f50002181c8e2860b0bc6177c115852f0b3e04840fa841b02fe021414282db0c2e056407e808f198a0f9c03c8d95066e1a941a1417f81f205b407185b30142181c30587610002134c34781c9148a28fc586834c82430fa407c816d01c616cc05080f50002181c8e2860b0ec207640ac82db010a134c34781c9148a28fc1a689b308862c32050c0e30bbe14cc02f828701c6010c07c816d0c0e182c2fc876100020214050809f0d1e072493e915d038a0e9c4de904700e903e607c80e281eb1d8407a915d02fe048414689bd002209e20bfc0e30bbe14ca07ac00129860afa071c0f502fe0e84071937d234e477a071c17f01ea0fa407182db07420bfca328021270602141118761000205b47e780af09a61754522844313650bfe10782fe8743038c16d83eb07410bfe7d382fe87d70804a3243a181ea05fc1d0937d0a464efa1d0c08501ea0fa43b0800102da24b405181c909a6064a07ac2e101c705fc00083a101ea038c1d0817f05ce049c09488a126fa18cc0b6858b02b2461c45143a185320a1c9be817f0002144414c8287000e186c0b68fcf02b222bc46b83eb017505661d283a1098a132c2598d0e81b7036c0ac442b81b6191a20fc0db0b9d106606d85128817036c5bf414f81b6053a202c0db0af10ff606d856087eb036c30243f181b625421f7c0db0a590fb606d843287cf036c23743e381b647ba1e9c0db10890f4606d8adc835f036c0d743cd81b62a3a1e5c0db15650f2606d9362832b036c0ca43c381b617321ddc0db15050eb606d89668753036c8d843a781b6214a0e2c0db03890e7606d8e528723036c3bd438981b633aa019c0db00650e1e06d83ec870b036c7b8437f81b651821bec0db22990dd606d92f486c3036c583435981b60f2a10ac0db0429083e06d820e869b036c59b434381b6262a19bc0db13250cae06d8a128607036c51542f381b6280a175c0db121d0b7606d8a2e84f7036c1e9427981b626ba121c0db07a1073e06d845a83931d9c008818d076e2964a178a5283131a3c042417f81b605fc115876100023dfc0b681890ece072417082b905b60fa449680850d1e01ec0e78243172e17cc299424381b650c484c80a307a2211467c41cf82da0fa4042807b0d1e08341d882790f9a21a406d871128b22bdc57541c9839e072429980fd11ae0e920e7c1c91efe05b417380850d1e25141d041c98312001c000861b0092261c15f41898be214ca0bfc0db02fe0afc3b38a8e82ff00047bf8fcf000e05fc30d8243074a3dfc0b687611bae03f406d915d025e117456981c882ff3dfc0b680070446186c17082db07d20214347807b0a6a162c2cf859d00de05fc02180d282ff346c64d82d119b1038e02480e2801f036c9ee800f049249dc19c817f267629aa083c68f1a1902be04f805f01a5022e16d80dc810733c4139835880cf036c195890e805300a4083804b015e019c04588a080cf00a408380af00964a6406d8029020e012c03385f50bd217bc2f1800108fa04ac09682e7035a429401e86cb04860c0c31383ef010607444de89b90df616bc0c483950e26218c7c4896b136e26642b3856b218e0f4a0c4c08502ca13f44ec8457278a478a083d1d70051019e06d80670446089c0cb81070311019e014806723ad062693782ea820f00a4057804b0115019e01480af0096019c045c2e72531019e06d82eb025a2284936804b005217d42f485ef0bc63e8412183030312019c09582e70cb61d644ec88e28053022c17380db00522174000808b05e609ec47082c9065219dc23e828511da073c3b68a8f1de60cdc08387a1038e183410a851511ae350a083c0db235e18dc81a8215020e4f7c254884d05b90cde06d88ab20e22bbc1fd83f7042a235c1f593df0372183427a8897109a0cd67f38a28839f0b241948223214a073c35e8999190e3ec43d042f3811600a4000819705ce0c4446b86730a2a158c30680db05e62a3c3b686eb0e0240d2045c8a10052022c06d8001032e357c46b8563010a1db4347816d066a055431b80b90eb20dc44ec433581b60af41754323907602e215ec12f020502e66af80b905660e1205ccd5f01920adc28e8c7a81172174014c50d011600a449b80b9114204b444f926c843308949e8818500dd04f61d583c70996112a05cc2e70053022c0008029044619dc05c86190aea) (q (ReplayFast.packedGroup 6 0x3d142638d18809b0b840938110801b002c093804d037203dc17082e71142021409084df0c9205b412e815903b622bc7ed83d30d1e180a005c22305c20b9c00683470262010c00580a70176041c3d2400d85ce0b84006864113ba04c2006c2e105ce003433a89971a850036026822305c20b9c1a8800d001601fa006c2e1001a0a746a1407f839a03cc05380bb030614941e9807e80170b84111800b0255013617082e71142088c02688ab048e19040908125025700540c0864f03e643ec1e64125839a22ac02688a10446029c05d858f030605840158971231e06b2090c1271146044626f815902d9041e2cf858f1142136a07ec6af06f20ddc9a484a081f320ec3578fd281eb48941cf40e9868e4e3a055c0ab06a903763ab81ac81a7160c0d640cf851a26ca05dc177014d02be21582be81570dbc1a940a7839a210a047c3330299015646e85b6805b001c45082b71e81001e01682991142001c095812d09be05b402a808f098e39f2047c02d0532001c0968e8080ab00b414c8007025604b46594007805a0a640038c85025e3532003c0551ae600b44f180551ae614646b580bb1b3201cc02a8d730a3235ac01688a11b22001c6bc808f1b0209a41ad89c32792070c270816d087e364a047c345068e34ec6ce873d091213fc6c94055870600b615f80551ad600b40478d3302523532047c2bf057235cc1668d9a80ab0ae415f80ae805b0a6415f82fb1ae600b40698d88805b0a6415f82fb1ae6366434b8223001201546bc83db011e00b46ce87d126864f6469d80a701d20c74699820d00d2518c11f81dc80ab0a645788313047e033a016c7d9043e1a5c0478d9d268634ec18e81370fae0bd41ab863b18724dec12c8c851a66015401680ab0eed034e1658d9a819f0a6415f82fb1ae636645738d9d0e7a199c0678d8907b2105c3f687811ed5033e1bd937b1b360b3469940af9ae60b1469982c3015d02ee19c8d8104d20212057cd8900423532046c5ed1fb1019e264816c80bb12b40b6403b915e16d414a92f280130fa4004806700120bac48c891d00ba10b401d822911f900ee00482eb123a246401d8e59121500ee00482eb1232415c48b85fb123a10b401d872d110a06641e082f9120608547ad8a95159a41f4415882d105e1ad40428ff51f12201448a925d260645cc7db874b02da11d42eb90551225017600482eb011a0ebc48e86fb123216bc01d872d085a1c8484692170d1a245a01dc2eb007602341ff890c8077243400482eb123200ec48b85fb10f2247201dc00905d624742118919007643cc489403b80120bac82b88fd0dce0b2448e8725084640bc852816d0bea4f2c48c8885209a14fc294891480130bac01d8215001100ee3ad805d0076246a02ec2eb1232017416a83910eb6039c48d88e7106e1fdc05d80af122e1b440c8890b217602a2057c88508f602bc48940bb85d62454a198f0b0556242a057c8e71056202c8378aef05da114c39982eb2546450c57994330b02242c1d18365059e0d8a050c5bf02d9023e18f86670e7a033c353408b880e083202cc15b0b4d00ae0e3805908a600ac19587610116016422980a081170164015841b05ce023c045820c811f1014179830b11860fc47d587e320521d6c47381f68117101c104402b80b2114c0158a010eb60a9a015c05901160b84229808f080222b4461802a811f1d8444e408b80b2114c3ad9076805700ac4a7405980b2022c04782e081431d6c1e5408f8ec21d6c543408b80b21d841814059977a12ec086808f04060bcc04581fd07e208ec37e816f0eb607dc2ff88e7246a4104415882f145241bc412903f0b763d847538e9d296e1b3c02c836501420bb484140a187e20bcc11d832b075a05bc37e85af11ce48d44158a2920de08841b180a10325023e0478623011607f41c440a9881a0832047c08b03fa077c04740a18c2617f429d84e9275a315c1ee408f8476280437e894f0b5e0eb40f7408b85c205c43ad83cc80f3010c0928bd70c7e0b2412440038a8205b426f853d0a3e000c15f82b900f231dc6488c9d0152197c41f8fbd04c20f6c46d8c9306720d0464a870d194101e62a0853d0a3e045459a8d35046620fc423826104ea1ebc46d8d2f06720d1c1a28d2d1a6e34941ed83248007150429e851f0cfa01e43328003005e09cc95c4003993a20fc1308271191e32545ad8b59043619f4119869510963f1c41c8c89035e0c4c1a4833b043a328464980030d762d8a03cc5410a7a147c5db8dc7191a2ee441f826d022a098413a8dbb1a52369c6df82bb1b7a0b2c6e0837127a206d41214075957609fc029c4eb2669010602083e905c201041f4807900ea013c46b81270a65013e0958196808301040b684ad021a01d403c800100a6065c0ec804f21d60faa029c5bf095a4ec43ba404f821a01d4029804f044e01040b685bf095a136c02293bf01a5013e020816d0b7e12b408680790002136c8dd8673009e0b6a020c10d0976022c0478040811701d403c8001032e054c045404189760434020818700ea028c05d82da808316cc25d810d00ea01cc03c8761000202842e080bb05b6037404281970d1e089c08881d904020fac2ef80af0a5e01042538cd7222a0d841ca871710d21f347d482770e32151c1fe40bb80f2054c07e8398814312ec08694a501460d0c2a3810680eb) (ReplayFast.packedGroup 6 0x11405a84d909ae00647e980fd0dca1d1c2f682c9077e040c1a98007261244b2081c36f06d903f637280c3a4020d3a00cc4d709b20b2405a855518562664373872d0e52006408b93371aea1864895870907021a2200cc9991856155426c82c90512001c02280190862090c384861880330064144912c817338740cd8e62816b3f3c8e285bb008a19dc987832904460a1c94482490e8e43ec7bc8faf059203a43938619000e35849df84310e120f4c05a876707a102d61118a9b2726073c73240b383ca041a035c06b09be05b467282a50bb1019e0338007024202d4a6192a7005202cc28740b581860e9453c88d70242001c06180670e8e158c33a80b511c201443738fd2816b0a64081828701fa02e40b682b70169048600380c302420e6446b800700ce3e84a61804b0a1d048601e94c31725044678382ad1e89041e0f381e90a35040e2248f448187040c0008103018605b400380090a82152c03380291eee2922081c0c302da001c00480e3018605b400380090a82151c0208a3c809b124c23884c71d860a9478140318062129402684c7055a3c0a061c007018600a40b483e109be13bc4f340c38ece001c14c94c3001203840618a410a8628f4785875b12aa08bc52240c38012019c061853d0a92292430e8f0b11ee024c5c08d4314f22522070c1930a920c0a033c0070c1e184407091c500ce182c00480e302da03f614c828709bd038e2a585471481038630880072986065c3a2821280cf0384060839900ce0a1c003829880cf183c30880e101820e648e2805b056e3cfc26f80671e890386308800729860e6400382990c22530c30791c5050e02e66c78c831b2601fe26f806680af001c004402b817207dc02b8a0f00fe26ec0708a5900561d840048a5501c6257407e8a43020605c450f4103958e051404240fd81c2296403f89bb038e1d8452a80e312ba16c402b8a0f03ee00ac00481391496150c0ff862c81c702e40708a5900fe26ec0e3876114aa015c0158009141e07dc0bb9121143e16bc20e83ff041a5234042911d0fea433c81486cb1eb64e54528902f148503860fb80e100222952070c057141e39640fb407f80ae283c03f8a590206038403fc25f00ae283c57a81f680af015c2e880e3137602e40fb842f24821bec004807f14aa01040008a4b22c2290a03fc0e3137607dc05c9241040e002202bc0e3137607dc03f805681c7038c52580f7008206b207bc0f7038d03ce00881ac81c702e40718c4d14b1038e003800901723f6c50f81f7265e108c148885914aa000452140b9817203f44dd820114aa07dc0718a5901e6396450741038882295207cc20b001103ce079816d0172038c52c81f701f2002407e89bb040229548b1854b10564bb47fa8a1f03f653841d7871b0332083207ec0f90012038c52c86fb01fa292c076838c81fb03e40eb8041042903e607180f9017103ce05c80e301e6002407cc20b035903ce0fb80e301e629640868011042903ce05c820114aa038c52c81fd001207dc14881fb14963c2c31e40e3817203cc4dd820114aa07f400480e3141e07dc0e380f71496150c99f88370fee50cc50f8401050103de1de8c4081e702e40fb80f301ee082c02b40f783ae1d8410a40f3a8aa038e05c81f701c6295410582010012505c4dd40e38c4602e40fb88cd01c6043410a81c7012e1fd48148f5b249e294423d8a4281c707dc05c800903fa2bd44dd40e183ee004452c40b98172033e0038092817307dc03fc01124f1015e50f805703be002202bca55084248b47c58a4b12ba424c3f8882b2156458c0428f0b02d900b61f78436801b170c0b6400b85060cba003c2e100ae01fc0038111025e350a003c02d0a320b84173807f00ae043400380e1001604bc1cb8e828017137c0b6800d056e02d47a24007805a1464170807f00ae001c0b684df025e049c00580b91a9e140473f40b9856e0bf2005c07f09be04bc02b807f07c2002c0674007805a1464170807f05ce02e400382b71e9a0134778812705a237b205cc2e7031100b6170805700fe0af46af839909be05b426584c5005901fe17082e71142015c1ae8b7b032e00a4042807f01c602e40aa89d901fa03e2071c05705c20b9c45082bc80ff22840cb80450645015e17082e7024601fc01480e30096015a071c2e105ce048c03f88a124dd01fe21580c109be05b4071807f0f6a00c400340e38856137c0b680c1018a1ed400380d599ca0ab405a40c589be05b421480b50566176205acbef1e7d01fe03f84cb098a330c1598d0e80ff01341598ec31d9a331c05a8dc4809b34642638f408063132c2628d0f055a338a016cc81056e343a006c007001a320c0188d8e801b10fc2628c80801700340be82e105ce22840058085040a07f4096812f0252137c088816d038e233c28c80e3213200b40ed934502d500b600682e705c22284005812d025e04444678129213207f4121400d85ce002c042812d025e04a41708197017205544ec837121320312005c00b05c2040c17382e1001a013400580850856048c4908165005a4264121404d9196276484c8183128100b6a5080d4801b002c93682e080170b9c17088a102fa002c639828b045a05b2005c2e105ce2284005898313c60442005c2e105ce228411180850016049c006804d115e3f6c12188c302da1a3c0168007056e)))) (q (q (ReplayFast.packedGroup 6 0x15c74182b705720b6c0428e811c5e02dc8e0827300d24dec6588d391fb6033a072c151057603941ef41519b620aec1ef8e850a320b447204147a866009209bc15102ea06f2066c03f02f6061404d80cc81f70dac1b880c0819f104c1504079987205ec03c40c1953e01f61f980248077045c09c4019826e006409c4025804a051416d402581822874042817f00760cac1da802500fa030450e80cf13de051c50d87a90bf217fc2fe856d005605cc50b40cf807600940608a1d0f52030450e85ff0bf600ac50d87271331009619580c1143a00ec07d8a19004a288454282d31f2e1ad450b8f01110240a47ad90b5143600ac097817c804b036c01d80c1143a0cac0128a01030e44244d680cf189903ee060832b004a280450e803b030e03ec07b875b135a442401540fb80ba060451080fb0dea285a07dc0e7065600ec0608a1d0b6217f4314882b106e48dc3fb89ad1dde03ec042916905b506060c0816714310606060803b143a061c02b809301de22520b0c4eb02c105f603380d707c103063b080c11441043636885530dfa3d8481688b110c201cc260847d20b6129c09840f1a96e062a01dc03b143a127401d8a1d01831d2402b83a90002010405a8a1710b2286201dc94f007605140bf823680771d6c311832b00ae00ac01d810d135900ee02b802b0302286c7ad882f100a20940a2803b001a152c3689051046d00ee01586230656009450080c10b2200ec0788a1881831c1c0bd9233235100ee02b8543065617fc31180ef0c5603040128a0108aa1c1c0be840d275646a44f7803b0e5e169c5618483032d0606311832b004a28040be8059289d05f602b8073030205f40c88a1b0aaa16f40cc875b01e200ac50c88e70a8620dc3cd818e833328840c88a1b06560ea40fd915b075e00ac82b89ee8323015c19581811eb620ac416882f1fea3e244128191144241d40d489ef00560f04033817f052253840428a190e360b5c11c8f1521b6285a0c8cf5b106e1e6c02b8073032228642a1818e832305f407b818082fb01cc02b89ad02fa285c9278549106e1e6c913417d832206640a180a31436056c0be40a3814621920ccc18103221c1c30f8623135a015c0ac80730332286c7ad88370f36066c66b94690019066e7ad88370fee27bc19583af280906660bd85550b7a0e743068645031215ba0c8c9ad00ae081c51041818c46060450041899f3e168c04f812883030094195417f865628841d48a95215505f63ad803282db16f40b640598b7a01620b7c6730279009650e80250eb609040154025804a28720b6c15b026a49120b5c05d026d05a6083813682cf017429a404f820e013a0b0c05d0a6d04360ac88e4813f043404f409b821a026a06fc10d01bd0416086810482bb043411a4159821a0852049c10d0125055e086820e82ab043414c4009860a002206bc0d7001104b6096800881f703ec00440cd819a00220a9c1fd001101e613e8078810701cc041414d855e140a0a0c14123f50526398843a815f0a1c057413b80ce04ea0a2c0670799027e25d809e827b12ec251413989c605b209bc4db02d904c626e816c825f122c0b6412b891e05b2094c4d702d9049e248816c824b12340b6412389b205b2044c08902d90246048816c824316ec0b64117896205b2083c4af02d903f600f84f681eb0ca423b40bd8be217cc05e83f8800f001c10a40138026019c396888d10aa1cdc27b40f185be071a06dc75b005502d638e80b4817714f495040b58ece00aa059c73b035902ae98482e281471b2c368802b0c22478204cc2bb057e00f204ac2dd04061bec078408da38a3f3c2dd80510cee4c3c111801901864a243a38fb10c31013e30f87050b4500660228019009e19dc8e28fcf261e415c04c9154810f07ac04383271c15013e00c8045009e3e4c3399149261e3f4c26c84d70e86025482b801f01320214004855501121d9c04680a3037a0dd406d88f90282461c106838f26e202ec8e0929703420da408183b30b31028e2aa859b0cc605d42ac8196811b025482b801f013202142aa8089033e06c41e48215200a0bbc05981971c0e0ec42fb8bd71fe60f9432c82a306623a4c1678eb8810f07ac70c404f90b600640278087034606741aa4087803201140279057093e02640428fd30c8618fc16482550eb61c2c9b883c121e202aa027c01f003201140278087012a02249528027032e156c0468747261e0264321934d07da13340d58b02811b43ec2f085e70e5a3f62043c01922ce183c65480870ae1013e0038067009e0b6c757404f808a007400c804f02ce06ac307808785360a3a027c067008a007400c85711fa6190c1068e0f1c2e0c3c18683690e5a1a8a00cc04500ce02d400c80871fa6190c3398163011a013c6b082890421013e0b1804f0ef211aa046c007254a065c046809306420832046d0fb0c36182c40c8f790119021e00380c3010a183c2aa8019016a019c6b080a3078a44b49b48c2b002e0184031893d032e4b4436e827b18120ba4043912b01e9030e03382da803302d4022806705920064250914922ce215487d85550c1e1cb406182d9294a2cac7ec8196818701142508641236a028c150804e80330b2405a804509b2135c00c85dd0c1e4c3c37280c30512090c08183532612001c04d4019816a011400c8fd301fa041c1448242820f) (q (ReplayFast.packedGroup 6 0x7441fd833906820cfc12981bf027a00fa064c67700a20224111802702f2032401f813d01623fea064c1bb27ba070205cc17703a22da41fb8339037d01860308057012208e415f82b90002014433b8093017204f4306912500d602aa05cd2030446475c01b83fb06820c0417c87c709ee00ac096901b190e044c08a937b1a4d018602b809104720b24028832902ba026c091806100be039415f82b923ae0fe41fd82f90002024c3ab837c816349dc9ee9032814b2d5c82985ca81231ccc3968144810f12fc1fa4049809202c4122406380c6026a036c2a90405012e0c980e10a7a0104101404783aa0fda01cc20d0c9618fc00f808700964acc023806d0de6383c235803905e205a41448ad1190d00e601c85dd0bb6083400080470c7e021c959864b003e012c03686f308d6383c32480cb00ae30dc03583c701b20b6c5688085190e024201cc20d0002011c31f80872566192c00f804b00da1bcc2358e0f0c92032c02b8c370a1e00e42f585e501b20b6c0428ad1190e05a403580918122027c25e40918c96005c25b8103061901b6325863f003e18349664047810e012c94583170c92032c00f804707f600ca023c0470c9604fc7aa90090282057a025c087041a192c31f801f0096092c048806d0de6058c8c4813d001a387408381ab027101b60438029009602449a982db010a092c02b8001186e083409785690ad601ac03d8d170b72032404f81ab096e01b438480b8812300a416d80850096143402b8c3700020834325801f012204bc035807b1a121dc40ae409184960834325863f0de604f4707846b020e2b4434487050359021e1f0824b032e00a416d885d000208343258649003e47ec0d683ed28661c143ac82a111aa0e1400e860d1581007e02b80990002007c2b1802f252222ec1f0812f186e0834033806b0156050416d824b06b2021a00fc01f214a026442e401f80020834308801f012202641f08563224a19cc18484ed014a17240b780510aca01ac02b40c98c422e2c9c48bc680d7150403540918002184410680670e7613e416d809900ae0f842b191d711aa092c097812b024a17ac2f284ed09de0f5405280fd0d721afc00f80850122003410c80e5004e04cc99d8175031205941ac80cd17460d5c71380c905ee0f3c31a409980ce0262055c09300850246106816301264a5a044c00d0b7a04f201fc091007d01fe2cf819f027101c612180aa809b045c038403f8112009a017c5df2365002e01f8167009a002c03f802f1be1002e01f8167009a080c5249389010a0354015875b0016293206ac5ff12f62824057d099015b100c012407f807e059c026803f05760afc01e8bcf179a376c16380d51ba500fe2a3803e805f0b6c15f82bb007a37bc01784cb007e327a01ec03d0a96292447980e2807f00fc056809f00ca14d201ec69502ce00f45e58bc91b8a3764335807f058e4de46f48dd110963f1c0578c9b107214241378da31b66378c066c1a7012502be112812300c630e40668bd6807b1a5441f867d0466211c4278823102a1adc2a68749035a00f40d0800b876e07ea001c2db0a8214f4005802f015e000a017c2bf05762f445e98def1b92377432f86970d52212c7e38841005e153c64f8dd501ab08940318c3919ba043c9b840038a8614f452085430a7a150416d82bf057600f4042802b118e0c0c35a86b314ae0edc06f80d505e2000c23e812f149e1cfc39e906c81bf2324462803d00561a540a5866b00fe4de442388210df222c4527812f1bd2099c6e740d58c3e018c61c8cdd26e21f140668707001a041c874400b85b60afc15d8df11bda376c6e38003010a0b2c16382711bce374c0058de4815f00043b086b5148902b62a58a49009b000451e4039841a00e402688e100620bc2026c04d07560f1c014804b0226037c05681e280730554057828900720e4a018c03101aa0442035c54b14910136035804d05e104b60838138819f04b40f08067019e051600081ac819f04b40f08001019e102ca498144819f02c409680cf00920912067c0b1025a0a740aa8311025a019c0e581e1048a024c32293bc818f38d474582671c8d023e207830280ff19ac27f80c680f307ec522404380f201fc0678037088e0b6c02b8bf317ea023c01f8e85008608940318cdd04b2097404f810f801a033432a4043819e010c72840e5822e3e7c09c4079819e00dc0cb80cf006e111c16d80571ca2012c03c810f01ca027a087c0cf006e111c16d80791d0238bc5f98bf50246043c0a891c104e209645eb83771cd105460678037088e08da087c0cf1ca2039602f8063090d01e601b8e2f1d0232c41398084806f033c196803680870b1c72040379d023a0c15f8d4b019e394402180371cf5010e0878287010a010c5f980e51cd209ac720806300ae027c04d812300f1043e658810f1cd23a0413a8236821f01fc072c285019e39447418697057e352c028867711b64f7419c8dff1f06397203fce81196201fc73d40cf81ca352c0678db100ae043c658815105720a1c0aa415181ca352c0678db100ae043c658808f9d061edc16d8d4b1c5e00d402b8e811d0a1a540478e8702a20ad432b91c104e20c6c03182591cd20dac72e41519d0238bc27c8625008a3e4c6ff808506624704138820d00c6096473483c10135023e335873d2016023a067c0e51a96) (ReplayFast.packedGroup 6 0x15c0fc81f30eae17bc0c4928a806300a400a81ad05b60aec0158057006200cc2428c3911e600fc0758403080a0fd41f18dcc807f00a416d8085057e102c6124033806200540d6802905b6021415d82bf01a20594112937b04b623cc31f864b007200cc0758047007d00ce08881130dd500c600a81ad00520b6c04282bf0062059401993ab01ee2aea019c015005606b40a38031080600cc02c8a29020e102c0dc8143014500c601482db00ae13e424288f327564e240328003001500a6014805700020054015808f0126103c021854b0a8601b2014c0150056015c0148001011e018c178854b07c20314024803080c7103c02b8001011e1044106840902aa0a1c16b854b241a0194415817701f23fd4179904305ba02fc067839880c3152c083404780c2015a022c6f50b3a02c40d6401f835a034c0584015803e040430880990a2a13bc01784ed0d7a019c03f8197012a005401f82db0002475c02b80850126053c0228037089a0cf41a482430216011a022c0570002007c080861101321454277802f09da1af4033807f032e025400a803f01260b6c04283e1025617ac164812300c6026c0728c250e12090a01fc00d01aa00fc096401580ce0b6c000861101321454017912507c2015c00a8045010a02e603594f2804b02e401240bd817a009208ac7d50049004e0098024808f011c012411387aa05b2088c3d503a5043e866802482130c1c012410787aa0f2a081cfcd004903f6635802481f3299c01240f587aa2a12079c3d5075903b61ea83a88047008c012403387aa00ca075d493004903a68bd802481bf2d8401240d787aa3fca06ac42700490336779802481971b6401240c9a2160092060d099004902fe82c8024816340d401240ad8e6a0092053c72d004902963998024813b0744012409587aa0a82048c3e50049023617c80248113113c0124083a03a009203fc00707c101de149802480d3019c207802a80cb0564021406182b201ac021405f82e2009202dc9b9141a01467ed8024809f099465d839b1d4900de6788083182900b60a7844c8037141c9e840158ce605bc91c86e7003d003e05b805f0209001e12580150572001c0078239238a19dc0289239024202341948223035a015c0169277067203a402d90390bbe178418a801b0eb213dc1bf804e805b02340d6802b238a056c33b8051247204841648329044600b40c9830301c216bc97588370f3600dc03f81bf00e606240c785830292080a016c08502b604840168cd726ba23941e18595135500b60ac94930159005615c8007238a003c0ad867700a248e404682390652181c00a80e9010a237488a80f9005a0edc3b080f3008201344de80eb17163782016c8dd024220a40168059025223e4032402d905203e41fa8061004a0fcc0108167005a080c0768de080cb010404a406190520bcc8a2807680b70ce404e80e880ab114c012402795de0092007c007238a19dc02892390242023411c832900ae0214015814f004e024c0ab860701d201043b0804d001e064c16e8b530405003e3b08015005608e404282c90022100c01282b9001e0fcc77c8f2b27324f440f6824c809b1d84020802d031a004429e8a4c805b064c29e8202804f08e4003808d00ae19dc0289239238a0ca402a82bf057202140a7802b02420b2411181ad006e012c0139277067203a4121903901820c5452d810709ed009e7368e6b1a8e392c201865f0299006e34f8582802b0d047ea400f889e006a004d1a90359001e00080570472001c15f8061004a0144111800905720214049814f005a003c00a930d0672090c1b88373195601340534015817e02140f89125002a04bc03d806b00b5005605f91250592088c23e885d0a2a480c27780a5020a42943ad86df0cf601a410b8c8701e9003e03080250572001c11c82bf0012024c042814f00a219dc00a800f00ca2e2c306813d0551003e016823904464c3482983390486003c655837106e6009c026c07b009901968928b8a805b030419c8b40802b0afc8eb40098472001c0ae82c90652048c028809b1f3e017c0b0801500c2088c42e91d701262a6c9c4802d070e36ba003c2bf000e01940048001019219dc028808904720b24194822310ba14548eb84ed09de00fc58081750682062485280d280cb032433b8051027a094c3658239011202c40ad90570002001c0398061004a0b24194847d010a00ac347806501ae032c06687850121033634785b300e606cc25384d1100a3ea4417886911ce1c441db8302819716cc37b91d90e1e054c430886910d604247d4902909a2239c2c083031f7226e2032c0850cee014434785b301120b24194809f1f3e017c03286f70e1e21a44358fa9205242f48b18ffd1491001e000867700a2022411c80cb027a056c05881b9037e05dc00340cb819a08e402880c90cee022415f82b90a2a480c27780ca819b0afc42e40cb844604e4096859d022e13dc013813524ee1b22064c0610c1202fe306861108fa029601580250796100c19a40918cee014404481370191018611c80510cee0ca4111809100ae018404482bf0572032c2ef85e3013a18349678339067e0be409e842705924f4406680bf014a00fc471811c819b00840de8177053e2e2a065c2b900c2109c33b80510112015c048823905920ca411190d3004e03240bc800102b2))) (q (ReplayFast.packedGroup 6 0x4001819300ae02ac3b3802b0082080c0058b5305b9000e00080570006002407180ab0002000c02b800901c60194003800b14ae10b4007820d00220214347939f07fe3cec0448a0c8023003c09d82da801f000c005800f018606b2007c085076e0004042800300ae00240718007001e28341e0868f1e4d003e0428057273e00260008003000e290402b80090a7a2924008805d0016003a008c0070016000c52b8057001a024c4ad93732966093c02d40098006015c004800d0155002600180070012292402e800b0002003e00c81ac80130004003800b0006295c2168a4100ae1ad48b0857f0011000e000804100ae002c008818d009a293400183b3137a3e3c86287f104c5000e02b80410016004452680ef0ece00ac0018797168e0212001c00100ae010400580110ece00ac02680a100860804317895f000603c450880af0af60054007808106320a1c0cb401580d2080401581ed03ce100c00085550142186c05e85f7015a0054082801d016e020c9688927021100562aa87eb022e1c2409881270045000e000800b0022015c02680430402257c1dc80a10082293430a818d0ece00ac529904500061e9c201820d011203040a1808d00fa15ec081847900760b02003c007076e021403482da800f015c003886b2052493c00d4007802a015c3118017003e006c92788370fee01a4003802103f61b2c0058057280a26f40288093004a294c2b9878b041a183c369802a804b1b4436b802b01960832010c0570036493c41b87f7001603b4232401f803e015a00bc01500ae005c00fc01b249e20dc3fb81fb0016025c508401b8002002c03c401783f6000436580570c46002c522924f106e1fdca028465137a03d4310809d00a2024c00b820d0da61b5c0158a53005e029c63040178782043a00ac0010b5e015c311800b242e1c4c52286f70afe4a7492788370fee0054106940508ca26f407a8051022a0f040494015802a00ac00080570016291492788370fee20b47c4882b10162344311846507fe106c1d9818301d201440738093281e29340098a5312d6510c23e800d02d5005631180b3001700543ad802b0152002c00d8177002e015407480eb016e009c17680a5013a037c3ad802b0ec2005406680fd003e283437e83a3012e10943f887f320de20941af8901010a1eec527401f8002005c005809d019a1d6c0158015003e0904503401f8eb600ac2d7945d106e1e6c2ff800b002e015400d817701d2029404e80cd25be039c00a80570a92103c08d807305b60214400800d004a12f200dc7610016015c049805f002f036c20180158ec21d6c0008057009600ac0218001002a0bcc00583030b5e064c02b804b25d620bc4129127041a20dc3cd882b1016024c0bb801704a247347f8820314520ac441a80e700e6046a00bc0010016015c0498177002a0c0c2d7819300964bac41688090c3e003400b805d05620a7c07f85eb09ce4b24a3a82db0272021c20281b11db5005e000801505e6002c18185af0326015c02592eb0dfa20b4404882b101641bc1f18203228610542c082db010a021c20292bb06ce0bb40798026802b00040c980570096002c18185af25d620ac405845503061c1c07b83e304063d448a184a7189a4bdc00680928017000402b876100160384032400b8002015c3b0875b005605641e188e5136615240324009a0963c02002c0c90329000e0008a4514224a7422880a102190006005802905b6000402b808500ca02ac00d807b0006466c04f8e550011000e014800309f233146418d151a26001401a86950636195a004c1770052000c03f819705b6475c42e8001002a015c007919b013e07cc9408017034a06c427e82e501221b0c00487fe8037015c000800b00ca00a405581770c42000c16d808500fe065c8eb82a9001a007c09c800f03e6006c940401f8052000c16d807f07c216742c8812900de12f200dc00d0052000c03f81970002005409c81a5036213f404880dd01ae3bdc0d9400b8052000c16d807f07c2000402b801f010a05640058b8b00d64e246da8bb51b4e36cc6db8bb31a4e0a5c1388267191636b46d481230252006a005c029000601fc0cb805711e61bd405b800a803f0054015800100ae007c01082a90806041c2a182028043000400a806100ad007e00a8001008a00a4001807f032e01dc11383e10002005402b806b024a007a005c4b51a71000e0008029057e015c16d80850042024c001811f006e014c55d40038052015c010809300160b6c15d82bf0006337407d802d0109002e01480570042024c02182db010a0afc00a803111e601ac0018cdd04b2096c178863f007204bc03840038052015c010809300860b6c04282bf09f200dc063800b0a3e000a018c11f26f600da010c015005606b401880210782022c0a3402180520b6c0428033009200c400a81ad0c3e0aec15f802b00ae13e401f817701d603cc023805900c62eac1a5804f020e100c16680210a86101401e8dd280c700a416d805700ea096c479806b0259016600a84bd04b61a14037863f0c96155437582308093015c2c5800d0dea02e2023c177010a1f7c01b403f806600a416d8085057e00540158057081601941e1854b006e0034096825a806700c40148015035a0b6c01580d900ae13e424281b1036e1eac01980650786150c00540338c3e) (q (ReplayFast.packedGroup 2 0x1408c8302800b0004001819300160b7402b80bb101a21fc05a92e5083610e400240098002000c02083030012064c2fe805700ca001c00582dd29de02cc0158067001a095c179400d8002000c0208303032635b44168f890616004c065841f04190026020805d0012002c0d640098002001c0068018800f) (ReplayFast.packedGroup 1 0x280010006012c02b40058002002c00182dd0326015c003800904060f8c35a85271056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37014 : (runProg 6 (evenMask 217) (s37014,get4 s37014 0) p37014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h60 h64 h78 h87 h88 h120 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u119 := (R u128 (R u120 (R u88 Z2875 88) 120) 128)
  have u118 := (R u128 (R u120 (R u88 Z2881 88) 120) 128)
  have u116 := (R u128 (R u120 (R u88 Z2884 88) 120) 128)
  have u104 := (R u128 (R u120 (R u88 Z2886 88) 120) 128)
  have good : Claims4 f s37014 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z810,(R (R Z5127 u14 14) u78 78),Z810,Z810⟩,⟨(R u30 Z1521 30),Z6296,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u45 Z2334 45),(R (R Z7184 u16 16) u118 118),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z165,Z3885,Z165,Z165⟩,⟨(R u88 Z1021 88),Z5268,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1746,Z6724,Z1746,Z1746⟩,⟨(R u49 Z2579 49),(R (R (R Z7383 u16 16) u104 104) u116 116),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z347 u87 87),Z4749,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1287,Z5664,Z1287,Z1287⟩,⟨Z1956,Z6856,Z1956,Z1956⟩,⟨(R u107 Z3037 107),(R Z7612 u104 104),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z556 107),Z5003,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1400,(R Z6038 u16 16),Z1400,Z1400⟩,⟨(R u43 Z2223 43),(R Z6996 u116 116),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5147 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1575,(R Z6388 u118 118),Z1575,Z1575⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7281 u104 104),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z191,(R (R Z4132 u14 14) u78 78),Z191,Z191⟩,⟨(R Z1094 u87 87),Z5363,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1780,Z6746,Z1780,Z1780⟩,⟨Z2751,Z7415,Z2751,Z2751⟩⟩,⟨⟨Z381,Z4786,Z381,Z381⟩,⟨Z1315,Z5741,Z1315,Z1315⟩,⟨Z2015,(R Z6879 u118 118),Z2015,Z2015⟩,⟨(R u45 Z3117 45),(R Z7744 u118 118),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z597,Z5046,Z597,Z597⟩,⟨Z1419,(R Z6078 u104 104),Z1419,Z1419⟩,⟨(R u107 Z2240 107),(R Z7034 u119 119),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3795,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z927,(R (R Z5167 u14 14) u78 78),Z927,Z927⟩,⟨Z1591,(R Z6516 u116 116),Z1591,Z1591⟩,⟨(R u113 Z2507 113),(R (R Z7314 u16 16) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z247,(R (R Z4166 u14 14) u78 78),Z247,Z247⟩,⟨(R (R Z1146 u94 94) u118 118),Z5441,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z1841,Z6785,Z1841,Z1841⟩,⟨(R u113 Z2924 113),(R Z7468 u104 104),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z455,Z4881,Z455,Z455⟩,⟨Z1342,Z5777,Z1342,Z1342⟩,⟨Z2056,(R Z6918 u16 16),Z2056,Z2056⟩,⟨(R Z3179 u64 64),(R (R Z7823 u116 116) u118 118),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z616,(R (R Z5075 u14 14) u78 78),Z616,Z616⟩,⟨Z1442,Z6130,Z1442,Z1442⟩,⟨(R u107 Z2275 107),Z7074,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z989,Z5198,Z989,Z989⟩,⟨Z1625,(R Z6630 u104 104),Z1625,Z1625⟩,⟨(R u49 Z2524 49),(R (R Z7349 u16 16) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z297 u78 78),Z4426,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u120 (R u88 Z1243 88) 120),Z5592,(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨(R Z1887 u116 116),Z6810,(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨Z2982,(R Z7528 u119 119),Z2982,Z2982⟩⟩,⟨⟨(R Z507 u78 78),Z4939,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1382,Z5976,Z1382,Z1382⟩,⟨Z2176,(R Z6942 u118 118),Z2176,Z2176⟩,(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨(R Z749 u16 16),(R (R Z5094 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u30 Z1474 30),(R Z6234 u16 16),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u109 Z2316 109),(R Z7131 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z820,(R (R Z5131 u14 14) u78 78),Z820,Z820⟩,⟨(R u30 Z1528 30),Z6312,(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u109 Z2357 109),Z7192,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z176,Z3998,Z176,Z176⟩,⟨(R u88 Z1032 88),Z5275,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1756,Z6731,Z1756,Z1756⟩,⟨(R (R Z2626 u116 116) u119 119),(R (R (R Z7388 u16 16) u116 116) u118 118),(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4755 u14 14) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1301,Z5678,Z1301,Z1301⟩,⟨Z1967,(R Z6860 u119 119),Z1967,Z1967⟩,⟨(R u107 Z3045 107),(R (R Z7619 u104 104) u118 118),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z568,Z5012,Z568,Z568⟩,⟨Z1407,Z6046,Z1407,Z1407⟩,⟨(R u107 Z2227 107),(R Z7011 u116 116),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3357⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5151 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1579,Z6418,Z1579,Z1579⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7297 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4142 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1102,Z5373,Z1102,Z1102⟩,⟨(R u43 Z1789 43),(R Z6765 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2757 u56 56),(R Z7420 u119 119),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u88 Z387 88),Z4794,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R u30 Z1319 30),Z5755,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2021,Z6886,Z2021,Z2021⟩,⟨(R u109 Z3137 109),(R (R Z7755 u104 104) u118 118),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z604,(R (R Z5060 u14 14) u78 78),Z604,Z604⟩,⟨(R u60 Z1423 60),(R Z6086 u118 118),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7054 u16 16),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3811,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z933,(R (R Z5173 u14 14) u78 78),Z933,Z933⟩,⟨Z1604,Z6542,Z1604,Z1604⟩,⟨(R u113 Z2511 113),(R Z7321 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4171 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u23 Z1162 23),Z5454,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1853,(R Z6789 u118 118),Z1853,Z1853⟩,⟨Z2942,(R Z7477 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4906 u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1349,Z5805,Z1349,Z1349⟩,⟨Z2064,(R Z6925 u16 16),Z2064,Z2064⟩,⟨Z3211,(R (R Z7838 u104 104) u118 118),Z3211,Z3211⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z5079 u14 14) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1453,(R Z6150 u116 116),Z1453,Z1453⟩,⟨(R u45 Z2300 45),(R Z7079 u119 119),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3862,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z997,Z5207,Z997,Z997⟩,⟨(R u88 Z1659 88),(R (R Z6658 u104 104) u118 118),(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u49 Z2528 49),(R (R Z7356 u16 16) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u23 Z303 23),Z4462,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R u120 (R u88 Z1247 88) 120),Z5611,(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨(R u45 Z1892 45),(R Z6814 u118 118),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2992,Z7550,Z2992,Z2992⟩⟩,⟨⟨(R Z511 u78 78),Z4943,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1387,Z6000,Z1387,Z1387⟩,⟨Z2196,(R Z6953 u104 104),Z2196,Z2196⟩,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z753,(R (R Z5100 u14 14) u78 78),Z753,Z753⟩,⟨Z1505,(R Z6244 u16 16),Z1505,Z1505⟩,⟨(R u109 Z2321 109),(R Z7153 u116 116),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z825 u78 78),(R (R Z5137 u14 14) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u30 Z1537 30),(R Z6336 u118 118),(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u109 Z2363 109),Z7205,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z182,Z4115,Z182,Z182⟩,⟨Z1076,Z5319,Z1076,Z1076⟩,⟨Z1771,Z6735,Z1771,Z1771⟩,⟨(R Z2651 u56 56),Z7398,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z357,(R (R Z4759 u14 14) u78 78),Z357,Z357⟩,⟨Z1306,Z5701,Z1306,Z1306⟩,⟨(R Z1991 u104 104),(R (R Z6869 u104 104) u116 116),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7628 u118 118),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z5016,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1411,Z6058,Z1411,Z1411⟩,⟨(R u107 Z2232 107),(R Z7017 u116 116),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z905,(R (R Z5157 u14 14) u78 78),Z905,Z905⟩,⟨(R u23 Z1583 23),(R Z6430 u116 116),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u128 Z2480 128),(R (R Z7302 u16 16) u116 116),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4149 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1112 30),Z5381,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u107 Z1819 107),(R (R Z6773 u16 16) u104 104),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u23 Z2802 23),Z7445,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R Z401 u104 104),Z4849,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u30 Z1324 30),Z5761,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R Z2044 u104 104),Z6893,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u109 Z3145 109),(R Z7761 u116 116),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z608,(R (R Z5064 u14 14) u78 78),Z608,Z608⟩,⟨(R u60 Z1428 60),Z6096,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u43 Z2249 43),(R (R Z7062 u16 16) u104 104),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3817,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z960,(R (R Z5181 u14 14) u78 78),Z960,Z960⟩,⟨Z1611,(R Z6556 u118 118),Z1611,Z1611⟩,⟨(R u113 Z2515 113),(R (R Z7326 u16 16) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z283,(R (R Z4186 u14 14) u78 78),Z283,Z283⟩,⟨(R u23 Z1167 23),Z5473,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1861,Z6795,Z1861,Z1861⟩,⟨(R u60 Z2958 60),(R Z7484 u118 118),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z488,(R (R Z4911 u14 14) u78 78),Z488,Z488⟩,⟨(R Z1356 u94 94),Z5855,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R Z2075 u56 56),(R (R Z6929 u16 16) u119 119),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R Z3236 u64 64),(R (R Z7849 u118 118) u119 119),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z5083 u14 14) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1464 u124 124),(R Z6158 u119 119),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2308 45),(R Z7090 u116 116),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3521⟩⟩,⟨⟨⟨Z139,Z3874,Z139,Z139⟩,⟨Z1004,Z5217,Z1004,Z1004⟩,⟨(R u128 (R u88 Z1671 88) 128),(R (R Z6680 u116 116) u119 119),(R u128 (R u88 Z1671 88) 128),(R u128 (R u88 Z1671 88) 128)⟩,⟨(R u49 Z2532 49),(R Z7360 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u23 Z320 23),Z4562,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1276,Z5638,Z1276,Z1276⟩,⟨(R u109 Z1930 109),(R Z6834 u116 116),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2996 u124 124),(R (R Z7557 u116 116) u118 118),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u43 Z525 43),Z4954,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1391,(R Z6007 u104 104),Z1391,Z1391⟩,⟨Z2204,(R Z6965 u104 104),Z2204,Z2204⟩,Z3318⟩,⟨⟨Z767,(R (R Z5117 u14 14) u78 78),Z767,Z767⟩,⟨Z1510,(R (R Z6269 u16 16) u104 104),Z1510,Z1510⟩,⟨(R u109 Z2325 109),(R (R Z7167 u118 118) u119 119),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z829 u78 78),(R (R Z5141 u14 14) u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u30 (R Z1545 u14 14) 30),Z6372,(R u30 (R Z1545 u14 14) 30),(R u30 (R Z1545 u14 14) 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7251 u104 104),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z187,(R (R Z4126 u14 14) u78 78),Z187,Z187⟩,⟨(R Z1089 u87 87),Z5353,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1776,(R Z6742 u104 104),Z1776,Z1776⟩,⟨(R u49 Z2694 49),(R Z7406 u116 116),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4763 u14 14) u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1310,Z5716,Z1310,Z1310⟩,⟨(R (R Z1995 u104 104) u118 118),(R (R Z6874 u116 116) u118 118),(R (R Z1995 u104 104) u118 118),(R (R Z1995 u104 104) u118 118)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7719 u104 104) u118 118),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z5027,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1415,Z6070,Z1415,Z1415⟩,⟨(R u107 Z2236 107),(R (R Z7027 u116 116) u118 118),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3765,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z920,(R (R Z5163 u14 14) u78 78),Z920,Z920⟩,⟨(R u23 Z1587 23),(R Z6440 u119 119),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u49 Z2499 49),(R Z7307 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4156 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1122 88),Z5395,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1833,Z6779,Z1833,Z1833⟩,⟨Z2893,(R Z7450 u119 119),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z420 1),Z4866,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1335,Z5767,Z1335,Z1335⟩,⟨Z2050,(R Z6901 u16 16),Z2050,Z2050⟩,⟨Z3153,(R Z7798 u116 116),Z3153,Z3153⟩⟩,⟨⟨Z612,(R (R Z5068 u14 14) u78 78),Z612,Z612⟩,⟨(R u60 Z1432 60),Z6112,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2269 107),(R Z7066 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z983 u87 87),(R (R Z5192 u14 14) u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1620 u87 87),(R Z6608 u104 104),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 Z2519 113),(R Z7343 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z292,Z4274,Z292,Z292⟩,⟨(R u88 Z1239 88),Z5483,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1878,(R Z6801 u116 116),Z1878,Z1878⟩,⟨Z2965,Z7523,Z2965,Z2965⟩⟩,⟨⟨Z500,(R (R Z4915 u14 14) u78 78),Z500,Z500⟩,⟨Z1361,Z5958,Z1361,Z1361⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6936,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z3263 u119 119)⟩,⟨⟨Z736,(R (R Z5090 u14 14) u78 78),Z736,Z736⟩,⟨(R u30 Z1468 30),Z6194,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u45 Z2312 45),(R Z7102 u116 116),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3557⟩⟩,⟨⟨⟨Z159,Z3881,Z159,Z159⟩,⟨(R Z1015 u24 24),Z5257,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6715 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2574 u116 116) u118 118),(R Z7375 u16 16),(R (R Z2574 u116 116) u118 118),(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨Z333,Z4596,Z333,Z333⟩,⟨Z1281,Z5653,Z1281,Z1281⟩,⟨Z1943,(R Z6843 u116 116),Z1943,Z1943⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z7591 u104 104),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R u107 Z547 107),Z4992,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1395,Z6022,Z1395,Z1395⟩,⟨(R u43 Z2213 43),(R Z6987 u116 116),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3322⟩,⟨⟨Z775,(R (R Z5121 u14 14) u78 78),Z775,Z775⟩,⟨(R Z1516 u94 94),(R (R Z6278 u16 16) u118 118),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2329,(R Z7177 u16 16),Z2329,Z2329⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3649,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,(R (R Z5128 u14 14) u78 78),Z811,Z811⟩,⟨(R u30 Z1523 30),Z6298,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u45 Z2335 45),(R Z7186 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z172,Z3886,Z172,Z172⟩,⟨Z1023,Z5269,Z1023,Z1023⟩,⟨Z1749,(R Z6725 u104 104),Z1749,Z1749⟩,⟨(R u49 Z2588 49),(R (R (R Z7384 u16 16) u104 104) u118 118),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z348,(R (R Z4751 u14 14) u78 78),Z348,Z348⟩,⟨Z1290,Z5666,Z1290,Z1290⟩,⟨Z1959,(R Z6857 u104 104),Z1959,Z1959⟩,⟨(R u107 Z3041 107),(R Z7613 u116 116),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z557 107),Z5004,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1401,(R Z6040 u16 16),Z1401,Z1401⟩,⟨(R u43 Z2224 43),(R Z6997 u118 118),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5148 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1576,(R Z6392 u119 119),Z1576,Z1576⟩,⟨Z2435,(R Z7293 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z192,(R (R Z4138 u14 14) u78 78),Z192,Z192⟩,⟨Z1095,Z5366,Z1095,Z1095⟩,⟨Z1781,Z6754,Z1781,Z1781⟩,⟨Z2752,(R Z7417 u104 104),Z2752,Z2752⟩⟩,⟨⟨(R u88 Z382 88),Z4789,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1316,Z5746,Z1316,Z1316⟩,⟨Z2017,(R Z6881 u119 119),Z2017,Z2017⟩,⟨(R u45 Z3119 45),(R Z7748 u104 104),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z599,Z5049,Z599,Z599⟩,⟨(R u60 Z1420 60),(R Z6080 u104 104),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u107 Z2241 107),(R Z7048 u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z930,(R (R Z5170 u14 14) u78 78),Z930,Z930⟩,⟨(R u23 Z1592 23),(R Z6518 u118 118),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2508 113),(R (R Z7315 u16 16) u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z263,(R (R Z4168 u14 14) u78 78),Z263,Z263⟩,⟨(R u23 Z1159 23),Z5444,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1847,Z6786,Z1847,Z1847⟩,⟨(R u113 Z2928 113),(R Z7469 u116 116),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z459,Z4892,Z459,Z459⟩,⟨Z1343,Z5778,Z1343,Z1343⟩,⟨Z2058,(R Z6919 u16 16),Z2058,Z2058⟩,⟨(R u128 Z3185 128),(R Z7830 u119 119),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨Z617,(R (R Z5076 u14 14) u78 78),Z617,Z617⟩,⟨Z1445,Z6132,Z1445,Z1445⟩,⟨(R u107 Z2277 107),(R Z7076 u104 104),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3859,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z991,Z5199,Z991,Z991⟩,⟨(R u30 Z1626 30),(R Z6634 u116 116),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u49 Z2525 49),(R Z7351 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z298 u78 78),Z4430,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u88 Z1244 88),Z5608,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R (R Z1888 u104 104) u116 116),Z6811,(R (R Z1888 u104 104) u116 116),(R (R Z1888 u104 104) u116 116)⟩,⟨Z2989,(R Z7541 u116 116),Z2989,Z2989⟩⟩,⟨⟨(R Z508 u78 78),Z4940,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1383,Z5978,Z1383,Z1383⟩,⟨Z2177,Z6944,Z2177,Z2177⟩,(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z750,(R (R Z5095 u14 14) u78 78),Z750,Z750⟩,⟨(R u30 Z1475 30),(R Z6236 u16 16),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u109 Z2317 109),(R Z7132 u116 116),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3680,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z821,(R (R Z5132 u14 14) u78 78),Z821,Z821⟩,⟨(R u30 Z1530 30),Z6320,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u109 Z2358 109),(R Z7196 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z177,(R (R Z4050 u14 14) u78 78),Z177,Z177⟩,⟨(R Z1039 u116 116),Z5276,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1768,(R Z6732 u16 16),Z1768,Z1768⟩,⟨(R u60 Z2636 60),(R (R (R Z7389 u16 16) u116 116) u119 119),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4756 u14 14) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1302,Z5685,Z1302,Z1302⟩,⟨Z1976,(R Z6863 u104 104),Z1976,Z1976⟩,⟨(R Z3047 u124 124),(R Z7621 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z573,Z5013,Z573,Z573⟩,⟨Z1408,Z6048,Z1408,Z1408⟩,⟨(R u107 Z2228 107),(R Z7012 u118 118),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z883,(R (R Z5152 u14 14) u78 78),Z883,Z883⟩,⟨(R u23 Z1580 23),Z6420,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7299 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4144 u14 14) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u30 Z1103 30),Z5374,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1807,(R Z6766 u16 16),Z1807,Z1807⟩,⟨(R Z2758 u56 56),Z7434,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u88 Z391 88),Z4826,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u30 Z1320 30),Z5756,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2022,Z6888,Z2022,Z2022⟩,⟨(R u109 Z3139 109),(R (R Z7756 u104 104) u119 119),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z605,(R (R Z5061 u14 14) u78 78),Z605,Z605⟩,⟨Z1424,(R Z6088 u118 118),Z1424,Z1424⟩,⟨(R u43 Z2246 43),(R Z7055 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z934,(R (R Z5176 u14 14) u78 78),Z934,Z934⟩,⟨Z1605,(R Z6550 u116 116),Z1605,Z1605⟩,⟨(R u113 Z2512 113),(R Z7322 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4172 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u23 Z1163 23),Z5463,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1856,(R Z6790 u119 119),Z1856,Z1856⟩,⟨Z2946,(R (R Z7479 u116 116) u118 118),Z2946,Z2946⟩⟩,⟨⟨Z483,(R (R Z4908 u14 14) u78 78),Z483,Z483⟩,⟨Z1353,Z5809,Z1353,Z1353⟩,⟨Z2067,(R (R Z6926 u16 16) u104 104),Z2067,Z2067⟩,⟨(R Z3232 u64 64),(R (R Z7840 u104 104) u119 119),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z5080 u14 14) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1461 u124 124),(R Z6152 u116 116),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2301 45),Z7082,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3863,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z998,Z5210,Z998,Z998⟩,⟨(R u128 (R u88 Z1660 88) 128),(R Z6666 u104 104),(R u128 (R u88 Z1660 88) 128),(R u128 (R u88 Z1660 88) 128)⟩,⟨(R u49 Z2529 49),(R (R Z7357 u16 16) u116 116),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u23 Z308 23),Z4529,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u88 (R Z1248 u87 87) 88),Z5615,(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,⟨(R u109 Z1918 109),(R Z6815 u119 119),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2993 u124 124),(R (R Z7552 u104 104) u116 116),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z512,Z4945,Z512,Z512⟩,⟨Z1388,Z6002,Z1388,Z1388⟩,⟨Z2201,(R Z6954 u116 116),Z2201,Z2201⟩,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z755,(R (R Z5101 u14 14) u78 78),Z755,Z755⟩,⟨Z1506,(R Z6256 u16 16),Z1506,Z1506⟩,⟨(R u109 Z2322 109),(R Z7161 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z826 u78 78),(R (R Z5138 u14 14) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u30 (R Z1540 u14 14) 30),(R Z6340 u119 119),(R u30 (R Z1540 u14 14) 30),(R u30 (R Z1540 u14 14) 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7238,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z184,(R (R Z4122 u14 14) u78 78),Z184,Z184⟩,⟨Z1077,Z5342,Z1077,Z1077⟩,⟨Z1772,Z6737,Z1772,Z1772⟩,⟨Z2681,Z7401,Z2681,Z2681⟩⟩,⟨⟨Z360,(R (R Z4760 u14 14) u78 78),Z360,Z360⟩,⟨Z1307,Z5707,Z1307,Z1307⟩,⟨(R (R Z1992 u104 104) u118 118),(R (R Z6870 u104 104) u118 118),(R (R Z1992 u104 104) u118 118),(R (R Z1992 u104 104) u118 118)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7630 u119 119),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z5019,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1412,Z6060,Z1412,Z1412⟩,⟨(R u107 Z2233 107),(R (R Z7022 u104 104) u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z906,(R (R Z5158 u14 14) u78 78),Z906,Z906⟩,⟨Z1584,(R Z6434 u118 118),Z1584,Z1584⟩,⟨(R Z2483 u104 104),(R (R Z7303 u16 16) u118 118),(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4150 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1113 30),Z5383,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u107 Z1827 107),(R (R Z6774 u16 16) u116 116),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u23 Z2806 23),(R Z7447 u104 104),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨Z406,Z4859,Z406,Z406⟩,⟨(R u30 Z1325 30),Z5762,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R (R Z2046 u104 104) u119 119),(R Z6896 u116 116),(R (R Z2046 u104 104) u119 119),(R (R Z2046 u104 104) u119 119)⟩,⟨(R u109 Z3147 109),(R (R Z7763 u118 118) u119 119),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z609,(R (R Z5065 u14 14) u78 78),Z609,Z609⟩,⟨(R u60 Z1429 60),(R Z6106 u16 16),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7063 u16 16) u116 116),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3462⟩⟩,⟨⟨⟨Z87,Z3818,Z87,Z87⟩,⟨Z970,(R (R Z5182 u14 14) u78 78),Z970,Z970⟩,⟨Z1614,(R Z6560 u119 119),Z1614,Z1614⟩,⟨(R u113 Z2516 113),(R (R Z7327 u16 16) u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z285,(R (R Z4188 u14 14) u78 78),Z285,Z285⟩,⟨(R u23 Z1168 23),Z5474,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1862,Z6796,Z1862,Z1862⟩,⟨(R u60 Z2959 60),Z7491,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z489,(R (R Z4912 u14 14) u78 78),Z489,Z489⟩,⟨(R Z1358 u94 94),Z5862,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6930 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3237⟩,⟨⟨(R u109 Z663 109),(R (R Z5086 u14 14) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1465 u124 124),(R Z6160 u119 119),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2309 45),(R Z7091 u118 118),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3540⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨Z1005,Z5221,Z1005,Z1005⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6692 u118 118) u119 119),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z7372 u16 16) u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z328,Z4570,Z328,Z328⟩,⟨Z1278,Z5642,Z1278,Z1278⟩,⟨(R u109 Z1931 109),Z6837,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2997,(R (R Z7558 u116 116) u119 119),Z2997,Z2997⟩⟩,⟨⟨(R u43 Z531 43),Z4979,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1392,(R Z6008 u104 104),Z1392,Z1392⟩,⟨Z2205,(R Z6966 u116 116),Z2205,Z2205⟩,Z3319⟩,⟨⟨Z772,(R (R Z5118 u14 14) u78 78),Z772,Z772⟩,⟨(R Z1513 u94 94),(R (R Z6270 u16 16) u104 104),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2326 109),(R Z7173 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5142 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1572,Z6374,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7252 u116 116),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z188,(R (R Z4127 u14 14) u78 78),Z188,Z188⟩,⟨(R Z1090 u87 87),Z5358,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1777,(R Z6743 u116 116),Z1777,Z1777⟩,⟨(R u113 Z2725 113),(R Z7407 u118 118),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4766 u14 14) u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u30 Z1312 30),Z5717,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z1996,(R (R Z6875 u116 116) u119 119),Z1996,Z1996⟩,⟨Z3105,Z7741,Z3105,Z3105⟩⟩,⟨⟨Z592,Z5035,Z592,Z592⟩,⟨Z1416,Z6072,Z1416,Z1416⟩,⟨(R u107 Z2237 107),(R (R Z7028 u116 116) u119 119),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3771,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z923,(R (R Z5164 u14 14) u78 78),Z923,Z923⟩,⟨Z1588,Z6442,Z1588,Z1588⟩,⟨(R u49 Z2502 49),(R Z7309 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4160 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1124 88),Z5402,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1837,Z6780,Z1837,Z1837⟩,⟨(R u49 Z2902 49),Z7451,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4867,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1336,Z5768,Z1336,Z1336⟩,⟨Z2051,(R Z6912 u116 116),Z2051,Z2051⟩,⟨Z3158,(R (R Z7803 u104 104) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z613,(R (R Z5071 u14 14) u78 78),Z613,Z613⟩,⟨(R u60 Z1433 60),Z6116,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u107 Z2270 107),Z7068,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3847,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z984 u87 87),Z5195,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1621,(R Z6612 u116 116),Z1621,Z1621⟩,⟨(R u113 Z2521 113),(R Z7345 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4337,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z5487,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R (R Z1884 u104 104) u116 116),(R Z6802 u118 118),(R (R Z1884 u104 104) u116 116),(R (R Z1884 u104 104) u116 116)⟩,⟨Z2971,(R Z7525 u104 104),Z2971,Z2971⟩⟩,⟨⟨Z501,(R (R Z4916 u14 14) u78 78),Z501,Z501⟩,⟨Z1362,Z5960,Z1362,Z1362⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6938,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨(R Z746 u16 16),(R (R Z5091 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u30 Z1471 30),Z6206,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u109 Z2313 109),(R Z7103 u118 118),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3559⟩⟩,⟨⟨⟨Z160,Z3882,Z160,Z160⟩,⟨(R u88 Z1016 88),Z5258,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6716,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2575,(R (R Z7377 u16 16) u104 104),Z2575,Z2575⟩⟩,⟨⟨Z335,Z4624,Z335,Z335⟩,⟨Z1283,Z5661,Z1283,Z1283⟩,⟨Z1949,(R Z6844 u118 118),Z1949,Z1949⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7592 u116 116),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u107 Z548 107),Z4996,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1397,Z6032,Z1397,Z1397⟩,⟨(R u43 Z2214 43),Z6993,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3323⟩,⟨⟨Z776,(R (R Z5122 u14 14) u78 78),Z776,Z776⟩,⟨(R Z1517 u94 94),(R (R Z6280 u16 16) u118 118),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2330 45),(R Z7178 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3654,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z812,(R (R Z5129 u14 14) u78 78),Z812,Z812⟩,⟨(R u30 Z1524 30),Z6300,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u45 Z2337 45),Z7189,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z173,(R (R Z3978 u14 14) u78 78),Z173,Z173⟩,⟨(R u88 Z1026 88),Z5270,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1754,(R Z6726 u116 116),Z1754,Z1754⟩,⟨(R u113 Z2616 113),(R (R (R Z7385 u16 16) u104 104) u119 119),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4752 u14 14) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1292,Z5667,Z1292,Z1292⟩,⟨Z1962,(R Z6858 u116 116),Z1962,Z1962⟩,⟨(R u107 Z3042 107),Z7616,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z558 107),Z5006,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1403,Z6042,Z1403,Z1403⟩,⟨(R u43 Z2225 43),(R Z6998 u119 119),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5149 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u23 Z1577 23),Z6406,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R Z2456 u64 64),(R Z7294 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z193,(R (R Z4140 u14 14) u78 78),Z193,Z193⟩,⟨(R u30 Z1100 30),Z5371,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1782,(R Z6758 u104 104),Z1782,Z1782⟩,⟨Z2754,(R Z7418 u116 116),Z2754,Z2754⟩⟩,⟨⟨Z384,Z4791,Z384,Z384⟩,⟨Z1317,Z5753,Z1317,Z1317⟩,⟨Z2018,Z6884,Z2018,Z2018⟩,⟨(R u45 Z3121 45),(R Z7749 u116 116),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z602,(R (R Z5057 u14 14) u78 78),Z602,Z602⟩,⟨Z1421,(R Z6082 u116 116),Z1421,Z1421⟩,⟨(R u43 Z2243 43),Z7051,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z931,(R (R Z5171 u14 14) u78 78),Z931,Z931⟩,⟨Z1599,Z6526,Z1599,Z1599⟩,⟨(R u113 Z2509 113),(R (R Z7316 u16 16) u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4169 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u23 Z1160 23),Z5446,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1849,(R Z6787 u104 104),Z1849,Z1849⟩,⟨(R u113 Z2934 113),(R (R Z7474 u104 104) u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z474,(R (R Z4904 u14 14) u78 78),Z474,Z474⟩,⟨Z1347,Z5788,Z1347,Z1347⟩,⟨Z2060,(R Z6921 u16 16),Z2060,Z2060⟩,⟨(R u128 Z3196 128),(R (R (R Z7833 u104 104) u116 116) u118 118),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z618,(R (R Z5077 u14 14) u78 78),Z618,Z618⟩,⟨Z1447,Z6140,Z1447,Z1447⟩,⟨(R Z2294 u124 124),(R Z7077 u116 116),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z992,Z5201,Z992,Z992⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z6638 u118 118),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2526 49),(R Z7354 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z299 u78 78),Z4432,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z5609,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R (R Z1889 u104 104) u116 116),(R Z6812 u104 104),(R (R Z1889 u104 104) u116 116),(R (R Z1889 u104 104) u116 116)⟩,⟨Z2990,(R Z7542 u118 118),Z2990,Z2990⟩⟩,⟨⟨Z509,Z4941,Z509,Z509⟩,⟨Z1384,Z5990,Z1384,Z1384⟩,⟨Z2178,Z6949,Z2178,Z2178⟩,(R u128 Z3300 128)⟩,⟨⟨Z751,(R (R Z5096 u14 14) u78 78),Z751,Z751⟩,⟨Z1503,(R Z6240 u16 16),Z1503,Z1503⟩,⟨(R u109 Z2319 109),(R Z7133 u118 118),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z822,(R (R Z5133 u14 14) u78 78),Z822,Z822⟩,⟨(R u30 Z1532 30),(R Z6332 u116 116),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u109 Z2360 109),(R Z7198 u118 118),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z178,(R (R Z4052 u14 14) u78 78),Z178,Z178⟩,⟨Z1042,Z5296,Z1042,Z1042⟩,⟨Z1769,Z6733,Z1769,Z1769⟩,⟨(R u60 Z2642 60),(R (R (R Z7392 u16 16) u118 118) u119 119),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z353,(R (R Z4757 u14 14) u78 78),Z353,Z353⟩,⟨Z1304,Z5691,Z1304,Z1304⟩,⟨Z1987,(R Z6864 u116 116),Z1987,Z1987⟩,⟨(R u60 Z3067 60),(R (R Z7623 u116 116) u118 118),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z579,Z5014,Z579,Z579⟩,⟨Z1409,Z6050,Z1409,Z1409⟩,⟨(R u107 Z2229 107),(R Z7013 u119 119),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z894,(R (R Z5155 u14 14) u78 78),Z894,Z894⟩,⟨(R u23 Z1581 23),Z6422,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7300 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4146 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u30 Z1104 30),Z5375,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u107 Z1815 107),(R Z6768 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2759,(R Z7438 u104 104),Z2759,Z2759⟩⟩,⟨⟨(R u88 Z393 88),Z4828,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1321,Z5759,Z1321,Z1321⟩,⟨Z2035,Z6890,Z2035,Z2035⟩,⟨(R u109 Z3141 109),(R Z7757 u104 104),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z606,(R (R Z5062 u14 14) u78 78),Z606,Z606⟩,⟨Z1425,(R Z6092 u119 119),Z1425,Z1425⟩,⟨(R u43 Z2247 43),(R Z7058 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3814,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z941 23),(R (R Z5177 u14 14) u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1608,(R Z6552 u116 116),Z1608,Z1608⟩,⟨(R u113 Z2513 113),(R Z7324 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z276,(R (R Z4182 u14 14) u78 78),Z276,Z276⟩,⟨(R u23 Z1164 23),Z5465,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1858,Z6791,Z1858,Z1858⟩,⟨(R u60 Z2947 60),(R (R Z7480 u116 116) u119 119),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4909 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1354 u94 94),Z5810,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R Z2070 u56 56),(R (R Z6927 u16 16) u116 116),(R Z2070 u56 56),(R Z2070 u56 56)⟩,⟨(R Z3234 u64 64),(R (R (R Z7843 u116 116) u118 118) u119 119),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z5081 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1462 u124 124),(R Z6154 u118 118),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2306 45),Z7085,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z999,Z5211,Z999,Z999⟩,⟨(R u128 (R u88 Z1669 88) 128),(R (R Z6674 u116 116) u118 118),(R u128 (R u88 Z1669 88) 128),(R u128 (R u88 Z1669 88) 128)⟩,⟨(R u49 Z2530 49),(R (R Z7358 u16 16) u118 118),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z309,Z4546,Z309,Z309⟩,⟨Z1254,Z5616,Z1254,Z1254⟩,⟨(R u109 Z1924 109),Z6816,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2994 u124 124),(R (R Z7553 u104 104) u118 118),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u43 Z519 43),Z4950,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1389,(R Z6005 u104 104),Z1389,Z1389⟩,⟨Z2202,Z6957,Z2202,Z2202⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z758,(R (R Z5115 u14 14) u78 78),Z758,Z758⟩,⟨Z1507,(R Z6262 u16 16),Z1507,Z1507⟩,⟨(R u109 Z2323 109),(R (R Z7163 u116 116) u118 118),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3694,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z827 u78 78),(R (R Z5139 u14 14) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u30 Z1541 30),Z6350,(R u30 Z1541 30),(R u30 Z1541 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7242 u104 104),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z185,(R (R Z4124 u14 14) u78 78),Z185,Z185⟩,⟨Z1078,Z5350,Z1078,Z1078⟩,⟨Z1774,Z6738,Z1774,Z1774⟩,⟨(R u49 Z2682 49),Z7403,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z366,(R (R Z4761 u14 14) u78 78),Z366,Z366⟩,⟨(R u30 Z1308 30),Z5708,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R (R Z1993 u104 104) u118 118),(R (R Z6871 u104 104) u119 119),(R (R Z1993 u104 104) u118 118),(R (R Z1993 u104 104) u118 118)⟩,⟨(R u60 Z3076 60),(R Z7691 u104 104),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z589,Z5023,Z589,Z589⟩,⟨Z1413,Z6062,Z1413,Z1413⟩,⟨(R u107 Z2234 107),(R (R Z7023 u104 104) u118 118),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z907,(R (R Z5159 u14 14) u78 78),Z907,Z907⟩,⟨Z1585,(R Z6436 u118 118),Z1585,Z1585⟩,⟨(R u49 Z2491 49),(R (R Z7304 u16 16) u119 119),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4152 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1114,Z5385,Z1114,Z1114⟩,⟨(R u107 Z1828 107),(R (R Z6775 u16 16) u118 118),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u23 Z2807 23),(R Z7448 u116 116),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u1 Z411 1),Z4861,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u30 Z1326 30),Z5763,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R (R Z2047 u104 104) u119 119),(R Z6897 u118 118),(R (R Z2047 u104 104) u119 119),(R (R Z2047 u104 104) u119 119)⟩,⟨(R u109 Z3150 109),(R Z7764 u118 118),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z610,(R (R Z5066 u14 14) u78 78),Z610,Z610⟩,⟨Z1430,(R Z6108 u16 16),Z1430,Z1430⟩,⟨(R u43 Z2251 43),(R (R Z7064 u16 16) u118 118),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3463⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨Z971,(R (R Z5185 u14 14) u78 78),Z971,Z971⟩,⟨Z1617,Z6562,Z1617,Z1617⟩,⟨(R u113 Z2517 113),(R (R Z7328 u16 16) u118 118),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z286,Z4202,Z286,Z286⟩,⟨(R (R u23 Z1169 23) u24 24),Z5476,(R (R u23 Z1169 23) u24 24),(R (R u23 Z1169 23) u24 24)⟩,⟨Z1863,Z6798,Z1863,Z1863⟩,⟨(R u60 Z2960 60),(R Z7496 u116 116),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z495,(R (R Z4913 u14 14) u78 78),Z495,Z495⟩,⟨(R Z1359 u94 94),Z5954,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6932,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u128 Z3241 128)⟩,⟨⟨(R u109 Z664 109),(R (R Z5087 u14 14) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1466,(R Z6170 u16 16),Z1466,Z1466⟩,⟨(R u45 Z2310 45),(R Z7092 u119 119),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3553⟩⟩,⟨⟨⟨Z146,Z3876,Z146,Z146⟩,⟨Z1009,Z5247,Z1009,Z1009⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6694 u118 118),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z7373 u16 16) u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z330,Z4572,Z330,Z330⟩,⟨Z1279,Z5645,Z1279,Z1279⟩,⟨(R u109 Z1936 109),Z6840,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2998 u124 124),(R (R Z7561 u118 118) u119 119),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u107 Z542 107),Z4981,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1393,(R Z6012 u116 116),Z1393,Z1393⟩,⟨Z2206,(R Z6967 u118 118),Z2206,Z2206⟩,Z3320⟩,⟨⟨Z773,(R (R Z5119 u14 14) u78 78),Z773,Z773⟩,⟨(R Z1514 u94 94),(R (R Z6272 u16 16) u104 104),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2327 109),(R Z7174 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5143 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1573,(R Z6384 u116 116),Z1573,Z1573⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7255,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z189,(R (R Z4128 u14 14) u78 78),Z189,Z189⟩,⟨(R Z1091 u87 87),Z5361,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1778,(R Z6744 u118 118),Z1778,Z1778⟩,⟨(R u113 Z2726 113),(R Z7408 u119 119),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4767 u14 14) u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u30 Z1313 30),Z5723,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2002,(R Z6876 u116 116),Z2002,Z2002⟩,⟨(R u45 Z3108 45),(R Z7742 u104 104),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z593,Z5040,Z593,Z593⟩,⟨(R u60 Z1417 60),Z6074,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u107 Z2238 107),(R Z7029 u116 116),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z924,(R (R Z5165 u14 14) u78 78),Z924,Z924⟩,⟨(R u23 Z1589 23),Z6494,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u49 Z2505 49),(R Z7310 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4162 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1127,Z5411,Z1127,Z1127⟩,⟨Z1838,Z6782,Z1838,Z1838⟩,⟨(R u49 Z2911 49),(R Z7463 u116 116),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4868,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1337,Z5769,Z1337,Z1337⟩,⟨Z2053,Z6915,Z2053,Z2053⟩,⟨(R u30 Z3176 30),(R (R Z7804 u104 104) u118 118),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨Z614,(R (R Z5072 u14 14) u78 78),Z614,Z614⟩,⟨Z1440,Z6118,Z1440,Z1440⟩,⟨(R u107 Z2272 107),Z7069,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3848,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z985 u87 87),Z5196,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1622 u87 87),(R Z6616 u118 118),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨Z2522,(R (R Z7347 u16 16) u104 104),Z2522,Z2522⟩⟩,⟨⟨(R Z295 u78 78),Z4338,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u88 Z1241 88),Z5489,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R Z1885 u104 104),(R Z6803 u119 119),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2978,(R Z7526 u116 116),Z2978,Z2978⟩⟩,⟨⟨Z505,(R (R Z4919 u14 14) u78 78),Z505,Z505⟩,⟨Z1365,(R Z5968 u16 16),Z1365,Z1365⟩,⟨Z2155,(R Z6940 u104 104),Z2155,Z2155⟩,(R u128 Z3293 128)⟩,⟨⟨(R Z747 u16 16),(R (R Z5092 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u30 Z1472 30),(R Z6218 u118 118),(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u109 Z2314 109),(R Z7104 u119 119),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3561⟩⟩,⟨⟨⟨Z161,Z3883,Z161,Z161⟩,⟨Z1018,Z5263,Z1018,Z1018⟩,⟨Z1731,Z6718,Z1731,Z1731⟩,⟨(R u49 Z2576 49),(R (R Z7378 u16 16) u116 116),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z341,(R (R Z4733 u14 14) u78 78),Z341,Z341⟩,⟨Z1284,Z5662,Z1284,Z1284⟩,⟨Z1953,(R Z6845 u119 119),Z1953,Z1953⟩,⟨(R u60 (R u43 Z3009 43) 60),(R Z7593 u118 118),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R u107 Z551 107),Z4997,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1398,Z6034,Z1398,Z1398⟩,⟨(R u43 Z2221 43),Z6994,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3324⟩,⟨⟨Z808,(R (R Z5125 u14 14) u78 78),Z808,Z808⟩,⟨Z1518,(R (R Z6284 u16 16) u119 119),Z1518,Z1518⟩,⟨(R u45 Z2331 45),(R Z7180 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3656,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z813,(R (R Z5130 u14 14) u78 78),Z813,Z813⟩,⟨(R u30 Z1526 30),Z6308,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u109 Z2356 109),Z7191,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z175,(R (R Z3980 u14 14) u78 78),Z175,Z175⟩,⟨(R u88 Z1027 88),Z5271,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1755,Z6729,Z1755,Z1755⟩,⟨(R u113 Z2617 113),(R (R Z7386 u16 16) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4753 u14 14) u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1293,Z5671,Z1293,Z1293⟩,⟨Z1963,(R Z6859 u118 118),Z1963,Z1963⟩,⟨(R u107 Z3044 107),(R (R Z7618 u104 104) u116 116),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z565,Z5010,Z565,Z565⟩,⟨Z1404,Z6044,Z1404,Z1404⟩,⟨(R u107 Z2226 107),Z6999,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5150 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1578,Z6410,Z1578,Z1578⟩,⟨(R Z2457 u16 16),(R Z7296 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z194,(R (R Z4141 u14 14) u78 78),Z194,Z194⟩,⟨Z1101,Z5372,Z1101,Z1101⟩,⟨Z1784,(R Z6764 u16 16),Z1784,Z1784⟩,⟨(R Z2756 u56 56),(R Z7419 u118 118),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u88 Z385 88),Z4792,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u30 Z1318 30),Z5754,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2020,(R Z6885 u16 16),Z2020,Z2020⟩,⟨(R u109 Z3134 109),(R (R Z7754 u104 104) u116 116),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z603,(R (R Z5058 u14 14) u78 78),Z603,Z603⟩,⟨(R u60 Z1422 60),(R Z6084 u116 116),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u43 Z2244 43),(R Z7053 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3810,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z932,(R (R Z5172 u14 14) u78 78),Z932,Z932⟩,⟨Z1601,Z6540,Z1601,Z1601⟩,⟨(R u113 Z2510 113),(R (R Z7317 u16 16) u119 119),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4170 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u23 Z1161 23),Z5453,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1850,(R Z6788 u116 116),Z1850,Z1850⟩,⟨(R u113 Z2937 113),(R (R Z7475 u104 104) u118 118),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z475,(R (R Z4905 u14 14) u78 78),Z475,Z475⟩,⟨Z1348,Z5794,Z1348,Z1348⟩,⟨Z2062,(R Z6922 u16 16),Z2062,Z2062⟩,⟨(R (R Z3209 u94 94) u118 118),(R (R (R Z7834 u104 104) u116 116) u119 119),(R (R Z3209 u94 94) u118 118),(R (R Z3209 u94 94) u118 118)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z5078 u14 14) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1451,(R Z6148 u104 104),Z1451,Z1451⟩,⟨(R u45 Z2299 45),(R Z7078 u118 118),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z993,Z5203,Z993,Z993⟩,⟨(R u88 Z1656 88),Z6646,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u49 Z2527 49),(R Z7355 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z300,Z4445,Z300,Z300⟩,⟨(R u120 (R u88 Z1246 88) 120),Z5610,(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨Z1890,(R Z6813 u116 116),Z1890,Z1890⟩,⟨Z2991,(R Z7546 u104 104),Z2991,Z2991⟩⟩,⟨⟨(R Z510 u78 78),Z4942,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1385,Z5992,Z1385,Z1385⟩,⟨Z2195,Z6951,Z2195,Z2195⟩,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z752,(R (R Z5097 u14 14) u78 78),Z752,Z752⟩,⟨Z1504,(R Z6242 u16 16),Z1504,Z1504⟩,⟨(R u109 Z2320 109),(R Z7148 u118 118),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z824 u78 78),(R (R Z5136 u14 14) u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u30 Z1534 30),(R Z6334 u118 118),(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u109 Z2361 109),Z7200,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z181,Z4113,Z181,Z181⟩,⟨Z1067,Z5306,Z1067,Z1067⟩,⟨Z1770,Z6734,Z1770,Z1770⟩,⟨(R u60 Z2648 60),(R (R Z7393 u16 16) u118 118),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z354,(R (R Z4758 u14 14) u78 78),Z354,Z354⟩,⟨Z1305,Z5696,Z1305,Z1305⟩,⟨(R (R Z1990 u104 104) u118 118),(R Z6865 u118 118),(R (R Z1990 u104 104) u118 118),(R (R Z1990 u104 104) u118 118)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7627 u118 118) u119 119),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z5015,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1410,Z6052,Z1410,Z1410⟩,⟨(R u107 Z2230 107),(R Z7016 u104 104),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z904,(R (R Z5156 u14 14) u78 78),Z904,Z904⟩,⟨Z1582,(R Z6426 u104 104),Z1582,Z1582⟩,⟨(R u128 Z2477 128),(R (R Z7301 u16 16) u104 104),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4148 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1105,Z5376,Z1105,Z1105⟩,⟨(R u107 Z1818 107),(R Z6769 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2760 u56 56),Z7442,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u88 Z396 88),Z4839,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1322,Z5760,Z1322,Z1322⟩,⟨(R (R Z2043 u104 104) u119 119),Z6891,(R (R Z2043 u104 104) u119 119),(R (R Z2043 u104 104) u119 119)⟩,⟨(R u109 Z3143 109),(R (R Z7759 u116 116) u118 118),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z607,(R (R Z5063 u14 14) u78 78),Z607,Z607⟩,⟨(R u60 Z1426 60),Z6094,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7060 u16 16),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z954 23),(R (R Z5178 u14 14) u78 78),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1610,(R Z6554 u118 118),Z1610,Z1610⟩,⟨(R u113 Z2514 113),(R Z7325 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z277,(R (R Z4184 u14 14) u78 78),Z277,Z277⟩,⟨(R u23 Z1166 23),Z5472,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1859,Z6793,Z1859,Z1859⟩,⟨(R u60 Z2957 60),(R (R Z7483 u118 118) u119 119),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z4910 u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R Z1355 u94 94),Z5830,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R Z2072 u56 56),(R (R Z6928 u16 16) u118 118),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R Z3235 u64 64),(R (R Z7844 u116 116) u118 118),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z5082 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1463 u124 124),(R Z6156 u118 118),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2307 45),Z7088,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1003,Z5214,Z1003,Z1003⟩,⟨(R u128 Z1670 128),(R (R Z6676 u116 116) u118 118),(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u49 Z2531 49),(R (R Z7359 u16 16) u119 119),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u23 Z310 23),Z4550,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1275,Z5617,Z1275,Z1275⟩,⟨(R u109 Z1925 109),(R Z6833 u104 104),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2995 u124 124),(R Z7555 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u43 Z522 43),Z4953,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1390,(R Z6006 u104 104),Z1390,Z1390⟩,⟨Z2203,Z6961,Z2203,Z2203⟩,Z3317⟩,⟨⟨Z764,(R (R Z5116 u14 14) u78 78),Z764,Z764⟩,⟨Z1509,(R Z6264 u16 16),Z1509,Z1509⟩,⟨(R u109 Z2324 109),(R (R Z7164 u116 116) u119 119),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z828,(R (R Z5140 u14 14) u78 78),Z828,Z828⟩,⟨(R u30 (R Z1544 u14 14) 30),Z6364,(R u30 (R Z1544 u14 14) 30),(R u30 (R Z1544 u14 14) 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7246,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z186,(R (R Z4125 u14 14) u78 78),Z186,Z186⟩,⟨Z1088,Z5352,Z1088,Z1088⟩,⟨Z1775,Z6740,Z1775,Z1775⟩,⟨(R u49 Z2688 49),(R Z7405 u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4762 u14 14) u78 78),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1309,Z5710,Z1309,Z1309⟩,⟨(R Z1994 u118 118),(R Z6872 u104 104),(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7695,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z5024,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1414,Z6064,Z1414,Z1414⟩,⟨(R u107 Z2235 107),(R Z7025 u104 104),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z908,(R (R Z5160 u14 14) u78 78),Z908,Z908⟩,⟨(R u23 Z1586 23),(R Z6438 u119 119),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u49 Z2496 49),(R Z7305 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4154 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1115 30),Z5389,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u107 Z1830 107),(R Z6777 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2808 u56 56),(R Z7449 u118 118),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4863,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1327,Z5766,Z1327,Z1327⟩,⟨(R Z2048 u119 119),Z6899,(R Z2048 u119 119),(R Z2048 u119 119)⟩,⟨(R u109 Z3151 109),(R Z7797 u104 104),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z611,(R (R Z5067 u14 14) u78 78),Z611,Z611⟩,⟨(R u60 Z1431 60),Z6110,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z7065 u16 16) u119 119),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z982,(R (R Z5186 u14 14) u78 78),Z982,Z982⟩,⟨(R Z1619 u87 87),(R Z6605 u104 104),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2518 113),(R Z7330 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z289,Z4262,Z289,Z289⟩,⟨(R u88 Z1238 88),Z5481,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1867,(R Z6800 u104 104),Z1867,Z1867⟩,⟨(R u60 Z2962 60),(R Z7517 u116 116),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z499,(R (R Z4914 u14 14) u78 78),Z499,Z499⟩,⟨Z1360,Z5956,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6933,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u128 Z3244 128)⟩,⟨⟨Z724,(R (R Z5089 u14 14) u78 78),Z724,Z724⟩,⟨(R u30 Z1467 30),Z6182,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u45 Z2311 45),(R Z7101 u104 104),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3555⟩⟩,⟨⟨⟨Z158,Z3880,Z158,Z158⟩,⟨(R Z1014 u24 24),Z5248,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6713,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z7374 u16 16) u119 119),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z331,Z4592,Z331,Z331⟩,⟨Z1280,Z5652,Z1280,Z1280⟩,⟨Z1939,(R Z6842 u104 104),Z1939,Z1939⟩,⟨Z2999,(R Z7562 u118 118),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z545 107),Z4985,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1394,(R Z6014 u118 118),Z1394,Z1394⟩,⟨(R u43 Z2212 43),Z6969,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3321⟩,⟨⟨Z774,(R (R Z5120 u14 14) u78 78),Z774,Z774⟩,⟨(R Z1515 u94 94),(R (R Z6276 u16 16) u116 116),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2328 109),(R Z7175 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3718,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5146 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u23 Z1574 23),(R Z6386 u118 118),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7279 u104 104) u118 118),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z190,(R (R Z4130 u14 14) u78 78),Z190,Z190⟩,⟨Z1093,Z5362,Z1093,Z1093⟩,⟨Z1779,(R Z6745 u119 119),Z1779,Z1779⟩,⟨(R (R Z2731 u118 118) u119 119),Z7413,(R (R Z2731 u118 118) u119 119),(R (R Z2731 u118 118) u119 119)⟩⟩,⟨⟨Z380,Z4774,Z380,Z380⟩,⟨(R u30 Z1314 30),Z5730,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2006,(R (R Z6878 u118 118) u119 119),Z2006,Z2006⟩,⟨(R u45 Z3115 45),(R Z7743 u116 116),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z596,Z5042,Z596,Z596⟩,⟨Z1418,Z6076,Z1418,Z1418⟩,⟨(R u107 Z2239 107),(R Z7032 u118 118),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,(R (R Z5166 u14 14) u78 78),Z926,Z926⟩,⟨(R u23 Z1590 23),Z6506,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u113 Z2506 113),(R Z7313 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z244,(R (R Z4164 u14 14) u78 78),Z244,Z244⟩,⟨(R u88 Z1133 88),Z5433,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1840,Z6783,Z1840,Z1840⟩,⟨(R u113 Z2921 113),(R Z7464 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4874,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,Z5773,Z1341,Z1341⟩,⟨Z2054,(R Z6917 u16 16),Z2054,Z2054⟩,⟨(R u30 Z3178 30),(R (R Z7819 u104 104) u118 118),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z615,(R (R Z5073 u14 14) u78 78),Z615,Z615⟩,⟨Z1441,Z6120,Z1441,Z1441⟩,⟨(R u107 Z2273 107),Z7072,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z988 u87 87),Z5197,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1623 u87 87),(R Z6620 u119 119),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2523 49),(R (R Z7348 u16 16) u116 116),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z296,Z4422,Z296,Z296⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5588,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R (R Z1886 u104 104) u116 116),Z6808,(R (R Z1886 u104 104) u116 116),(R (R Z1886 u104 104) u116 116)⟩,⟨Z2979,(R Z7527 u118 118),Z2979,Z2979⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4920 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1381,Z5972,Z1381,Z1381⟩,⟨Z2175,(R Z6941 u116 116),Z2175,Z2175⟩,(R u128 Z3294 128)⟩,⟨⟨(R Z748 u16 16),(R (R Z5093 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u30 Z1473 30),Z6226,(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u109 Z2315 109),Z7129,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3572⟩⟩,⟨⟨⟨Z164,Z3884,Z164,Z164⟩,⟨(R u88 Z1020 88),Z5267,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1742,Z6721,Z1742,Z1742⟩,⟨(R u49 Z2578 49),(R (R Z7379 u16 16) u118 118),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z344,Z4741,Z344,Z344⟩,⟨Z1286,Z5663,Z1286,Z1286⟩,⟨Z1955,Z6846,Z1955,Z1955⟩,⟨(R u43 Z3018 43),(R Z7608 u118 118),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z554 107),Z5000,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1399,Z6036,Z1399,Z1399⟩,⟨(R u43 Z2222 43),(R Z6995 u104 104),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3326⟩,⟨⟨Z809,(R (R Z5126 u14 14) u78 78),Z809,Z809⟩,⟨(R u30 Z1520 30),(R Z6286 u16 16),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u45 Z2332 45),(R (R Z7182 u16 16) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3637⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37014 ok37014)
