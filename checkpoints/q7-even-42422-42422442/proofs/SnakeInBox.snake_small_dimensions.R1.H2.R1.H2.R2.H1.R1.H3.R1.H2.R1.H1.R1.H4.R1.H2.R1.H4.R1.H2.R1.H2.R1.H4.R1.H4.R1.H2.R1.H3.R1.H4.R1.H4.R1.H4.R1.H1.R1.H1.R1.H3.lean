import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s20827 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6862972516317008347180) (lf 90117) (lf 90117)) (node (lf 33538124898341) (lf 8707745998485074772004) (lf 33538124898341) (lf 33538124898341)) (lf 1777863) (lf 17249001711)) (node (node (lf 2885804043) (lf 1098994316682887176) (lf 2885804043) (lf 2885804043)) (node (lf 11879702701) (lf 8707664940288851722288) (lf 11879702701) (lf 11879702701)) (lf 876645) (lf 3326257)) (node (node (lf 14026940553) (lf 6494001586253917896712) (lf 14026940553) (lf 14026940553)) (node (lf 1614019) (lf 1153051255569743932) (lf 1614019) (lf 1614019)) (lf 15906726091) (lf 3457393)) (node (node (lf 1368227) (lf 1062927584633257998) (lf 1368227) (lf 1368227)) (lf 1695823) (lf 68727597867123) (lf 9663873040))) (node (node (node (lf 1204363) (lf 138550143057966) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 936839987327369254) (lf 1433647) (lf 1433647)) (lf 8120967257) (lf 17249050849)) (node (node (lf 1417349) (lf 1044928579018317866) (lf 1417349) (lf 1417349)) (node (lf 16443138213) (lf 8781532981377116962864) (lf 16443138213) (lf 16443138213)) (lf 1925283) (lf 3350935)) (node (node (lf 1243039678253408260) (lf 9002803816279254106120) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1026937276495052932) (lf 8707908145663846449220) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1135037413930598572) (lf 3416479)) (node (node (lf 10847144907794593103878) (lf 7674611227969055965204) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1712209) (lf 8121147507) (lf 7600959357463881646096))) (node (node (node (lf 1613957) (lf 116561655005256) (lf 1613957) (lf 1613957)) (node (lf 91277957943850287122169870) (lf 9445525692740786323498) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1728715) (lf 3457291)) (node (node (lf 96217938927759) (lf 127550328823868) (lf 96217938927759) (lf 96217938927759)) (node (lf 33539064422427) (lf 1153019369732145202) (lf 33539064422427) (lf 33539064422427)) (lf 15638241477) (lf 3408207)) (node (node (lf 3959676955) (lf 7674728314962298044424) (lf 3959676955) (lf 3959676955)) (node (lf 99135754527527676485877828) (lf 9003083094431732973676) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1076488969238724782) (lf 878304192522305566)) (node (node (lf 11879620745) (lf 9003074038853966594068) (lf 11879620745) (lf 11879620745)) (lf 6510223377) (lf 16980599027) (lf 442392))) (node (node (node (lf 11208417415) (lf 15033368672) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971407) (lf 7674728333653995716650) (lf 131403384971407) (lf 131403384971407)) (lf 16980353237) (lf 3309861)) (node (node (lf 1140973577) (lf 6272532570977943535624) (lf 1140973577) (lf 1140973577)) (node (lf 68723570860077) (lf 1044942872669356092) (lf 68723570860077) (lf 68723570860077)) (lf 16040911015) (lf 3375457)) (node (node (lf 86441664369572064459407374) (lf 6493992582353198022670) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 8560226109437932765320) (lf 8657903665) (lf 13423108168)) (node (node (lf 90068884532267569981440010) (lf 7231916400593078714404) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 64327135043605) (lf 114852675792889672121417788) (lf 138546787221528)))) (node (node (node (node (lf 155659) (lf 113261241024556) (lf 155659) (lf 155659)) (node (lf 59926672416805) (lf 8707908128071660404772) (lf 59926672416805) (lf 59926672416805)) (lf 2023635) (lf 16846282943)) (node (node (lf 1400971) (lf 116009483075620) (lf 1400971) (lf 1400971)) (node (lf 97318457409680) (lf 1044931877553012784) (lf 97318457409680) (lf 97318457409680)) (lf 942187) (lf 3277107)) (node (node (lf 1204243) (lf 765686707470549000) (lf 1204243) (lf 1204243)) (node (lf 46734412161093) (lf 7674728344649111994430) (lf 46734412161093) (lf 46734412161093)) (lf 16040943787) (lf 3309941)) (node (node (lf 1315075282931302404) (lf 8560226076996030562318) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 100949364644900102929465358) (lf 66528306045013) (lf 774698305845559312))) (node (node (node (lf 7158066364012550996100) (lf 13825065014) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34637904994343) (lf 1153012772662378534) (lf 34637904994343) (lf 34637904994343)) (lf 8120901657) (lf 3252619)) (node (node (lf 43432789811215) (lf 1098994318964588586) (lf 43432789811215) (lf 43432789811215)) (node (lf 2007189) (lf 9002947953457562779696) (lf 2007189) (lf 2007189)) (lf 8929278100447367282850) (lf 3342661)) (node (node (lf 14295408773) (lf 855758700152324104) (lf 14295408773) (lf 14295408773)) (node (lf 13893181639) (lf 8707908152260916215888) (lf 13893181639) (lf 13893181639)) (lf 138554371768492) (lf 3539325)) (node (node (lf 15503581351) (lf 8560081965106489327636) (lf 15503581351) (lf 15503581351)) (lf 44535523155985) (lf 70926621139049) (lf 8265069165716397735952))) (node (node (node (lf 1006706695) (lf 13825065036) (lf 1006706695) (lf 1006706695)) (node (lf 131403519221931) (lf 855777391849996330) (lf 131403519221931) (lf 131403519221931)) (lf 1663131) (lf 3408145)) (node (node (lf 113810124955787) (lf 140751649374268) (lf 113810124955787) (lf 113810124955787)) (node (lf 94905178124558541550600218) (lf 8560172053591711318066) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15906676901) (lf 3539279)) (node (node (lf 1532059) (lf 8707800026287440527368) (lf 1532059) (lf 1532059)) (lf 114912455614661) (lf 7449976881) (lf 954870333990141982)) (node (node (lf 1450121) (lf 747687702123823140) (lf 1450121) (lf 1450121)) (lf 123709085524113) (lf 2056427) (lf 12482723864))) (node (node (node (lf 9739988966106397196292) (lf 1008916274136842312) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 131404458745999) (lf 8707800044979138199594) (lf 131404458745999) (lf 131404458745999)) (lf 778319) (lf 3227943)) (node (node (lf 5435957263) (lf 8707502788712033533960) (lf 5435957263) (lf 5435957263)) (node (lf 1564735) (lf 1153029265336860732) (lf 1564735) (lf 1564735)) (lf 1908841) (lf 3490145)) (node (node (lf 104464276209806) (lf 747675607495917582) (lf 104464276209806) (lf 104464276209806)) (lf 1663051) (lf 13577299093589848621104) (lf 13826023502)) (node (node (lf 102815948431499) (lf 9445525689442251440164) (lf 102815948431499) (lf 102815948431499)) (lf 134704470204565) (lf 141304224719085) (lf 94568603549726)))) (node (node (node (node (lf 1138821) (lf 138550008840236) (lf 1138821) (lf 1138821)) (node (lf 130304007577771) (lf 9445804912619148918820) (lf 130304007577771) (lf 130304007577771)) (lf 2023575) (lf 140754267521214)) (node (node (lf 13624270987) (lf 950352991003951142) (lf 13624270987) (lf 13624270987)) (node (lf 11289920815357025861650) (lf 1153018270220517424) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1990885) (lf 3506487)) (node (node (lf 12013723795) (lf 8560054936911655288840) (lf 12013723795) (lf 12013723795)) (node (lf 97926681115941660810297348) (lf 8707908142365311565886) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1941613) (lf 3424633)) (node (node (lf 10773348923200854310916) (lf 6272631656766815633428) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 131405666967695) (lf 16980549875) (lf 109960827043856))) (node (node (node (lf 4630585349) (lf 12482871354) (lf 4630585349) (lf 4630585349)) (node (lf 61026184060943) (lf 9445795906519405789222) (lf 61026184060943) (lf 61026184060943)) (lf 761931) (lf 3350935)) (node (node (lf 81605370723237347941498886) (lf 1044951123838697520) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11437512784544503578646) (lf 9003056039848619868208) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 7047258149) (lf 3424585)) (node (node (lf 3691192343) (lf 1062924286098374664) (lf 3691192343) (lf 3691192343)) (node (lf 13893165191) (lf 9445795929609149972560) (lf 13893165191) (lf 13893165191)) (lf 7449927759) (lf 89619861962768)) (node (node (lf 1368229) (lf 1044916484390223892) (lf 1368229) (lf 1368229)) (lf 5436465169) (lf 13872528070710259515480) (lf 954849988058529816))) (node (node (node (lf 4765048839) (lf 16912449612) (lf 4765048839) (lf 4765048839)) (node (lf 105015240155279) (lf 1062942977796046890) (lf 105015240155279) (lf 105015240155279)) (lf 6510321741) (lf 3293461)) (node (node (lf 113811198697607) (lf 1153035862406750288) (lf 113811198697607) (lf 113811198697607)) (node (lf 102816351084699) (lf 8781587025672157134898) (lf 102816351084699) (lf 102816351084699)) (lf 7047274535) (lf 3473749)) (node (node (lf 12550627475) (lf 8707908112678497615880) (lf 12550627475) (lf 12550627475)) (lf 119311039013061) (lf 8657952817) (lf 11543085091)) (node (node (lf 1044931881714614408) (lf 7231889378995314442276) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 123159329702032) (lf 2072701) (lf 622616))) (node (node (node (lf 9731907719) (lf 1008922872817385556) (lf 9731907719) (lf 9731907719)) (node (lf 8781505959783715651726) (lf 8707908131370195288106) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 141302345474257) (lf 3162411)) (node (node (lf 44533509398537) (lf 7674512142180183867400) (lf 44533509398537) (lf 44533509398537)) (node (lf 34638307647519) (lf 1098992666072973372) (lf 34638307647519) (lf 34638307647519)) (lf 15638241481) (lf 3309923)) (node (node (lf 6509813785) (lf 792711603769704462) (lf 6509813785) (lf 6509813785)) (lf 13893197963) (lf 1990771) (lf 15033172035)) (node (node (lf 8633913991695816810658) (lf 936838887815741476) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 9003002017000365523092) (lf 1153060609606975724) (lf 109961766567966)))) (node (node (node (node (lf 1138823) (lf 11677564974) (lf 1138823) (lf 1138823)) (node (lf 11879686309) (lf 7231916401692590342182) (lf 11879686309) (lf 11879686309)) (lf 5973385289) (lf 8658067577)) (node (node (lf 1417355) (lf 950356289807319082) (lf 1417355) (lf 1417355)) (node (lf 1466533) (lf 9445588746434104508464) (lf 1466533) (lf 1466533)) (lf 1990887) (lf 3178813)) (node (node (lf 46730922074117) (lf 7674638242969750470664) (lf 46730922074117) (lf 46730922074117)) (node (lf 1026937276696404162) (lf 9445795919713545322558) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 68726792233005) (lf 3187075)) (node (node (lf 1368103) (lf 8781388850795878055956) (lf 1368103) (lf 1368103)) (lf 936862535504150670) (lf 16980549845) (lf 123154966773776))) (node (node (node (lf 1122437) (lf 12483231802) (lf 1122437) (lf 1122437)) (node (lf 61027123585067) (lf 7231916403891613597738) (lf 61027123585067) (lf 61027123585067)) (lf 1810643) (lf 3211529)) (node (node (lf 113809185431691) (lf 1062965522482430002) (lf 113809185431691) (lf 113809185431691)) (node (lf 34638710399027) (lf 9445795912016963928112) (lf 34638710399027) (lf 34638710399027)) (lf 7852564517) (lf 3440973)) (node (node (lf 86871553228934) (lf 7231979435594699227144) (lf 86871553228934) (lf 86871553228934)) (node (lf 57729796874309) (lf 9445795942803289505896) (lf 57729796874309) (lf 57729796874309)) (lf 16040943791) (lf 1597464)) (node (node (lf 1368201) (lf 8707745989688981749780) (lf 1368201) (lf 1368201)) (lf 6510223437) (lf 8389615731) (lf 954857684640038936))) (node (node (node (lf 13355786375) (lf 138552290541646) (lf 13355786375) (lf 13355786375)) (node (lf 96218744414351) (lf 8560145027595900534826) (lf 96218744414351) (lf 96218744414351)) (lf 8389369933) (lf 3178789)) (node (node (lf 7600842263877932630150) (lf 1071984268823871592) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1126004372998078618) (lf 1062953972912341052) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16040927463) (lf 3490135)) (node (node (lf 14765211796) (lf 9445804897225986129928) (lf 14765211796) (lf 14765211796)) (lf 128107668971721) (lf 7315726385) (lf 13087653934)) (node (node (lf 32438747488267) (lf 9445498667844487168036) (lf 32438747488267) (lf 32438747488267)) (lf 1990867) (lf 68727329366077) (lf 983064))) (node (node (node (lf 13490004101) (lf 936823494854443016) (lf 13490004101) (lf 13490004101)) (node (lf 3288719405) (lf 9445795908718429044778) (lf 3288719405) (lf 3288719405)) (lf 140752589652184) (lf 3522863)) (node (node (lf 11879456911) (lf 7231862342004387381256) (lf 11879456911) (lf 11879456911)) (node (lf 12819325087) (lf 1099005860212703292) (lf 12819325087) (lf 12819325087)) (lf 7449960491) (lf 3285391)) (node (node (lf 319523) (lf 9445525677347623534606) (lf 319523) (lf 319523)) (lf 12249052440094493458500) (lf 16443662515) (lf 16912769148)) (node (node (lf 1417261) (lf 1153011673150750756) (lf 1417261) (lf 1417261)) (lf 974919) (lf 1153060609204256988) (lf 123155906297886))))) (node (node (node (node (node (lf 155653) (lf 11543167020) (lf 155653) (lf 155653)) (node (lf 59926403964965) (lf 8560226089090658467876) (lf 59926403964965) (lf 59926403964965)) (lf 2023641) (lf 17249001663)) (node (node (lf 9814001136677396004875) (lf 950352989393338382) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 97318524526737) (lf 855780690384879664) (lf 97318524526737) (lf 97318524526737)) (lf 942181) (lf 3162419)) (node (node (lf 14027202705) (lf 747672308961034248) (lf 14027202705) (lf 14027202705)) (node (lf 1630403) (lf 1099009158747635772) (lf 1630403) (lf 1630403)) (lf 15906726059) (lf 3482023)) (node (node (lf 1400995) (lf 1071934784022216718) (lf 1400995) (lf 1400995)) (lf 61028331806735) (lf 66528306159701) (lf 79169937670160))) (node (node (node (lf 1335435) (lf 12482723894) (lf 1335435) (lf 1335435)) (node (lf 26941189349415) (lf 1062940778772791334) (lf 26941189349415) (lf 26941189349415)) (lf 6510288921) (lf 17249042656)) (node (node (lf 94567664795780) (lf 1044951123436044330) (lf 94567664795780) (lf 94567664795780)) (node (lf 16443138197) (lf 8560226095687728234544) (lf 16443138197) (lf 16443138197)) (lf 1990851) (lf 3547567)) (node (node (lf 1220755) (lf 9445525674049088651272) (lf 1220755) (lf 1220755)) (node (lf 1630279) (lf 9445777908613570691140) (lf 1630279) (lf 1630279)) (lf 130307833233580) (lf 3441021)) (node (node (lf 10847144912192639614982) (lf 8781415872393642328084) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 44535523156041) (lf 8121147447) (lf 8265042144118633463824))) (node (node (node (lf 13221666949) (lf 123158724870216) (lf 13221666949) (lf 13221666949)) (node (lf 97318524510375) (lf 8560090984400371990570) (lf 97318524510375) (lf 97318524510375)) (lf 2056403) (lf 3162383)) (node (node (lf 113810124972175) (lf 127557509644348) (lf 113810124972175) (lf 113810124972175)) (node (lf 67624059232299) (lf 8560145031993947045938) (lf 67624059232299) (lf 67624059232299)) (lf 15638241445) (lf 3440975)) (node (node (lf 1302683) (lf 8560172030501967134728) (lf 1302683) (lf 1302683)) (node (lf 99135164195684672269221896) (lf 9445804952201567518828) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7449976937) (lf 10940039198)) (node (node (lf 15637815461) (lf 9445795896623801139220) (lf 15637815461) (lf 15637815461)) (lf 123709085573321) (lf 16980599019) (lf 109955995058200))) (node (node (node (lf 7305658333200028598407) (lf 138553498501216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105015105872015) (lf 8560172049193664806954) (lf 105015105872015) (lf 105015105872015)) (lf 1810645) (lf 3326245)) (node (node (lf 26939175854089) (lf 639585917903945736) (lf 26939175854089) (lf 26939175854089)) (node (lf 173726931304492) (lf 1062957271447273532) (lf 173726931304492) (lf 173726931304492)) (lf 16577781927) (lf 3408225)) (node (node (lf 105014032031887) (lf 738668408241160206) (lf 105014032031887) (lf 105014032031887)) (lf 8560262138234951729288) (lf 7047094321) (lf 13423370312)) (node (node (lf 102816082665643) (lf 7674638258362913259556) (lf 102816082665643) (lf 102816082665643)) (lf 102762974726248130400632900) (lf 114852675792886373586534460) (lf 1008922871206674456)))) (node (node (node (node (lf 548875) (lf 116559775957036) (lf 548875) (lf 548875)) (node (lf 59927477755949) (lf 8781695104366632828964) (lf 59927477755949) (lf 59927477755949)) (lf 1728663) (lf 16577847487)) (node (node (lf 1663115) (lf 950373881590972452) (lf 1663115) (lf 1663115)) (node (lf 1466419) (lf 1062946276330930224) (lf 1466419) (lf 1466419)) (lf 106994141370981130044981282) (lf 3359031)) (node (node (lf 3422724115) (lf 7010528434717234380808) (lf 3422724115) (lf 3422724115)) (node (lf 55530505183301) (lf 8560172060188781084734) (lf 55530505183301) (lf 55530505183301)) (lf 16846250155) (lf 3252619)) (node (node (lf 1315106069726666786) (lf 8707800029585975410702) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 100949364644900102929432590) (lf 13724936103172250681444) (lf 95667175669776))) (node (node (node (lf 1089541) (lf 14227767350) (lf 1089541) (lf 1089541)) (node (lf 26941189316623) (lf 9445669805729839185958) (lf 26941189316623) (lf 26941189316623)) (lf 15101272277) (lf 3285391)) (node (node (lf 43433863553039) (lf 1153037514493132842) (lf 43433863553039) (lf 43433863553039)) (node (lf 16443023509) (lf 9445669811227397324848) (lf 16443023509) (lf 16443023509)) (lf 1876069) (lf 3293511)) (node (node (lf 1745045) (lf 882780298319200264) (lf 1745045) (lf 1745045)) (node (lf 15503794375) (lf 8781695128555888640080) (lf 15503794375) (lf 15503794375)) (lf 1957999) (lf 3383707)) (node (node (lf 127005338427527) (lf 8707655917696434176020) (lf 127005338427527) (lf 127005338427527)) (lf 5436465225) (lf 70926621122665) (lf 10603446296))) (node (node (node (lf 2617319431) (lf 14227767372) (lf 2617319431) (lf 2617319431)) (node (lf 105015240155303) (lf 882798990016872490) (lf 105015240155303) (lf 105015240155303)) (lf 2056347) (lf 3178773)) (node (node (lf 113811198697611) (lf 1044939574134595646) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015911276715) (lf 8707746006181656166450) (lf 105015911276715) (lf 105015911276715)) (lf 16443547845) (lf 3375445)) (node (node (lf 10671579283) (lf 8781587002582412951560) (lf 10671579283) (lf 10671579283)) (lf 110514274869385) (lf 8657952873) (lf 1008913529518686238)) (node (node (lf 1908913) (lf 6494019616045590200356) (lf 1908913) (lf 1908913)) (lf 123159329751240) (lf 2056379) (lf 102259682131992))) (node (node (node (lf 79791760533807327459983364) (lf 8265069196502723313736) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7010555477762724118670) (lf 8781587021274110623786) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 778271) (lf 3260711)) (node (node (lf 44533509398543) (lf 9002650693891923230728) (lf 44533509398543) (lf 44533509398543)) (node (lf 34638576148527) (lf 1044949469739221052) (lf 34638576148527) (lf 34638576148527)) (lf 8121032777) (lf 3514795)) (node (node (lf 104464276177038) (lf 6494019603950962294798) (lf 104464276177038) (lf 104464276177038)) (lf 5302231115) (lf 13577380159482921353264) (lf 14228676692)) (node (node (lf 102816082649227) (lf 7674647265562168016932) (lf 102816082649227) (lf 102816082649227)) (lf 9003002018649834406084) (lf 141304224719069) (lf 95668115193886)))) (node (node (node (node (lf 1204357) (lf 1008900880974053420) (lf 1204357) (lf 1204357)) (node (lf 11611234469) (lf 765703200144965670) (lf 11611234469) (lf 11611234469)) (lf 1108004269683425430) (lf 140753999085758)) (node (node (lf 11476885643) (lf 950356289538883622) (lf 11476885643) (lf 11476885643)) (node (lf 12550824083) (lf 8560145030894435418160) (lf 12550824083) (lf 12550824083)) (lf 1876163) (lf 3359035)) (node (node (lf 7748434236364146507923) (lf 8707628889501600137224) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97926681115943859833552900) (lf 8781695118660283990078) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 8389501005) (lf 3449251)) (node (node (lf 1417381) (lf 6493992585651732906004) (lf 1417381) (lf 1417381)) (lf 113813078204559) (lf 16443662549) (lf 9664299024))) (node (node (node (lf 2483200005) (lf 113262180548666) (lf 2483200005) (lf 2483200005)) (node (lf 34637770743847) (lf 9445804913718660546598) (lf 34637770743847) (lf 34637770743847)) (lf 1007709) (lf 3482023)) (node (node (lf 81605370723245044522893318) (lf 1062965522348212272) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11437512780695877238806) (lf 9445777897618454413360) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 7315693637) (lf 3457353)) (node (node (lf 3691241495) (lf 1071931485487333384) (lf 3691241495) (lf 3691241495)) (node (lf 15503777927) (lf 9445804936808404729936) (lf 15503777927) (lf 15503777927)) (lf 7449731119) (lf 286744)) (node (node (lf 1450151) (lf 1062930883168141332) (lf 1450151) (lf 1450151)) (lf 53331750395977) (lf 13872496543863466164312) (lf 94561624227864))) (node (node (node (lf 9597689991) (lf 116562057658446) (lf 9597689991) (lf 9597689991)) (node (lf 131404458762415) (lf 1071950177185005610) (lf 131404458762415) (lf 131404458762415)) (lf 8389402717) (lf 3490073)) (node (node (lf 113811198828687) (lf 1153037517043269712) (lf 113811198828687) (lf 113811198828687)) (node (lf 138001260109995) (lf 9445669812326908952626) (lf 138001260109995) (lf 138001260109995)) (lf 7449927751) (lf 3490133)) (node (node (lf 12550627467) (lf 8781713103371979554824) (lf 12550627467) (lf 12550627467)) (lf 128107132035269) (lf 7449747505) (lf 11544059948)) (node (node (lf 1400875) (lf 7674611236765148987428) (lf 1400875) (lf 1400875)) (lf 696403) (lf 70926889558125) (lf 13825064984))) (node (node (node (lf 110510650499207) (lf 950352988990685192) (lf 110510650499207) (lf 110510650499207)) (node (lf 8781505959783715618958) (lf 8781695107665167712298) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 141302345441489) (lf 3195179)) (node (node (lf 5436219409) (lf 6272631650169745866760) (lf 5436219409) (lf 5436219409)) (node (lf 1432179320012783646) (lf 1153035862406725692) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 128108541542600) (lf 3342691)) (node (node (lf 6509813777) (lf 7674638246268285353998) (lf 6509813777) (lf 6509813777)) (lf 1053955576127045770) (lf 7852679219) (lf 15033983072)) (node (node (lf 8633859947400709554314) (lf 1044925280483246116) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 974937) (lf 1153060609606975708) (lf 10603823134)))) (node (node (node (node (lf 1204359) (lf 116559910174766) (lf 1204359) (lf 1204359)) (node (lf 15906250925) (lf 7674638259462424887334) (lf 15906250925) (lf 15906250925)) (lf 8120901717) (lf 70926889590881)) (node (node (lf 1187973) (lf 116009885728810) (lf 1187973) (lf 1187973)) (node (lf 1466517) (lf 7674728336952530599984) (lf 1466517) (lf 1466517)) (lf 1892547) (lf 3244349)) (node (node (lf 1243006692703223812) (lf 8560081958509419560968) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 954873085387358340) (lf 9445804926912800079934) (lf 954873085387358340) (lf 954873085387358340)) (lf 139104127639725) (lf 3219847)) (node (node (lf 30239724199943) (lf 747678906030800916) (lf 30239724199943) (lf 30239724199943)) (lf 1071971074416656526) (lf 16443547861) (lf 9664659472))) (node (node (node (lf 13221568645) (lf 138550948364346) (lf 13221568645) (lf 13221568645)) (node (lf 61026049810447) (lf 7674638261661448142890) (lf 61026049810447) (lf 61026049810447)) (lf 1810635) (lf 3227913)) (node (node (lf 87420906365063) (lf 1071972721737187378) (lf 87420906365063) (lf 87420906365063)) (node (lf 34638710399019) (lf 9445804919216218685488) (lf 34638710399019) (lf 34638710399019)) (lf 6778560549) (lf 3457357)) (node (node (lf 1677893641) (lf 7674701293364533772296) (lf 1677893641) (lf 1677893641)) (node (lf 44535120437257) (lf 9003083092232709718120) (lf 44535120437257) (lf 44535120437257)) (lf 16040911055) (lf 13087211544)) (node (node (lf 1908903) (lf 9445615752638705991700) (lf 1908903) (lf 1908903)) (lf 5436448785) (lf 8389615723) (lf 11677319192))) (node (node (node (lf 10134610055) (lf 123159530176596) (lf 10134610055) (lf 10134610055)) (node (lf 131403384971431) (lf 8707718980185845383210) (lf 131403384971431) (lf 131403384971431)) (lf 15101305045) (lf 3195173)) (node (node (lf 7600842271574581174410) (lf 1099005866588143720) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1126004372998013082) (lf 1098982770468175932) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16577798375) (lf 3359067)) (node (node (lf 1302559) (lf 9445831918823750402056) (lf 1302559) (lf 1302559)) (lf 128107132035209) (lf 8657936433) (lf 1597494)) (node (node (lf 90067113590792198824411146) (lf 6567833613938326896676) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1728659) (lf 114852675792889672658419804) (lf 16912449560))) (node (node (node (lf 13490069641) (lf 950373879711924232) (lf 13490069641) (lf 13490069641)) (node (lf 3288719377) (lf 9445804915917683802154) (lf 3288719377) (lf 3288719377)) (lf 140752589652176) (lf 3178801)) (node (node (lf 14026940559) (lf 7674584199774221926408) (lf 14026940559) (lf 14026940559)) (node (lf 12819226783) (lf 1153049056546455612) (lf 12819226783) (lf 12819226783)) (lf 7181262891) (lf 3375473)) (node (node (lf 352291) (lf 882783596854083598) (lf 352291) (lf 352291)) (lf 12249124497688531386436) (lf 16577880243) (lf 16913031292)) (node (node (lf 26941055131685) (lf 8707718976887310499876) (lf 26941055131685) (lf 26941055131685)) (lf 581655) (lf 17249034487) (lf 10604183582))))) (node (node (node (node (node (lf 90119) (lf 109962706092076) (lf 90119) (lf 90119)) (node (lf 59927477723179) (lf 8707800041680603316260) (lf 59927477723179) (lf 59927477723179)) (lf 1777815) (lf 17248936127)) (node (node (lf 1171595) (lf 950352990869733412) (lf 1171595) (lf 1171595)) (node (lf 11879702673) (lf 882802288551755824) (lf 11879702673) (lf 11879702673)) (lf 876647) (lf 3195187)) (node (node (lf 114910844559497) (lf 7674593206973476683784) (lf 114910844559497) (lf 114910844559497)) (node (lf 1663171) (lf 1153052355081388092) (lf 1663171) (lf 1663171)) (lf 16846282987) (lf 3506545)) (node (node (lf 1466531) (lf 1152999578522845198) (lf 1466531) (lf 1466531)) (lf 100949364644900102929465414) (lf 68727597867109) (lf 86871082516496))) (node (node (node (lf 1597579) (lf 13422362678) (lf 1597579) (lf 1597579)) (node (lf 26941189349391) (lf 1071947978161750054) (lf 26941189349391) (lf 26941189349391)) (lf 8120901705) (lf 3187075)) (node (node (lf 1171471) (lf 1062965521945559082) (lf 1171471) (lf 1171471)) (node (lf 1351829) (lf 8707800048277673082928) (lf 1351829) (lf 1351829)) (lf 1990819) (lf 3195205)) (node (node (lf 14295408787) (lf 801715504489578504) (lf 14295408787) (lf 14295408787)) (node (lf 5302198343) (lf 9003074065242245660740) (lf 5302198343) (lf 5302198343)) (lf 138554371817644) (lf 3473789)) (node (node (lf 88859811120685952352403462) (lf 792714902304587796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 53331750412365) (lf 2023667) (lf 927820693310636048))) (node (node (node (lf 13221798021) (lf 13422755912) (lf 13221798021) (lf 13221798021)) (node (lf 105015240155307) (lf 8707664936990316838954) (lf 105015240155307) (lf 105015240155307)) (lf 1728667) (lf 3244303)) (node (node (lf 113811198713999) (lf 129756532932668) (lf 113811198713999) (lf 113811198713999)) (node (lf 34638576115755) (lf 8707718984583891894322) (lf 34638576115755) (lf 34638576115755)) (lf 16443613413) (lf 3457359)) (node (node (lf 1269907) (lf 8707745983091911983112) (lf 1269907) (lf 1269907)) (node (lf 99135754527527676485877768) (lf 9445831973799331790956) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 8657952877) (lf 13087522846)) (node (node (lf 1908901) (lf 9445804903823055896596) (lf 1908901) (lf 1908901)) (lf 114912858284177) (lf 16980598971) (lf 5100716056))) (node (node (node (lf 1122313) (lf 16912449656) (lf 1122313) (lf 1122313)) (node (lf 131404458746023) (lf 8707746001783609655338) (lf 131404458746023) (lf 131404458746023)) (lf 2072797) (lf 3162407)) (node (node (lf 44531361898505) (lf 7231763262812585050120) (lf 44531361898505) (lf 44531361898505)) (node (lf 1423205656064114732) (lf 1071964470836232252) (lf 1423205656064114732) (lf 1423205656064114732)) (lf 15503777959) (lf 3440993)) (node (node (lf 87421510402190) (lf 7674584203072756809742) (lf 87421510402190) (lf 87421510402190)) (lf 8560262142083443769480) (lf 8657707057) (lf 1335372)) (node (node (lf 96218878664843) (lf 8560081973902582349860) (lf 96218878664843) (lf 96218878664843)) (lf 102762089264516544363790356) (lf 141304224768237) (lf 116556286296088)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123156845821996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477723173) (lf 8781713118765142343716) (lf 59927477723173) (lf 59927477723173)) (lf 2023623) (lf 140754267586798)) (node (node (lf 10403045515) (lf 1062965521542905892) (lf 10403045515) (lf 10403045515)) (node (lf 11289920815357227327522) (lf 1071953475719888944) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 1892581) (lf 3408183)) (node (node (lf 10134659219) (lf 7231889363602151653384) (lf 10134659219) (lf 10134659219)) (node (lf 55531042086981) (lf 8560226103384309628990) (lf 55531042086981) (lf 55531042086981)) (lf 15772246187) (lf 3375481)) (node (node (lf 10773348923200854310916) (lf 9445669792535699652622) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 131405666967755) (lf 13724936101522781798484) (lf 9664118800))) (node (node (node (lf 1409359877) (lf 15033172022) (lf 1409359877) (lf 1409359877)) (node (lf 61026184060967) (lf 8781695105466144456742) (lf 61026184060967) (lf 61026184060967)) (lf 14564368585) (lf 3318163)) (node (node (lf 43433863667727) (lf 116010288382000) (lf 43433863667727) (lf 43433863667727)) (node (lf 134152365310100) (lf 8707908134668730171440) (lf 134152365310100) (lf 134152365310100)) (lf 7852597349) (lf 3375433)) (node (node (lf 14295408773) (lf 936823494652952584) (lf 14295408773) (lf 14295408773)) (node (lf 13490512007) (lf 9445777915210640457808) (lf 13490512007) (lf 13490512007)) (lf 7449960527) (lf 10939924496)) (node (node (lf 1035923583015338118) (lf 882786895388966932) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6510223439) (lf 113643749955258445950943320) (lf 900806791724777496))) (node (node (node (lf 2617368583) (lf 15033172044) (lf 2617368583) (lf 2617368583)) (node (lf 97318524477583) (lf 936842186350624810) (lf 97318524477583) (lf 97318524477583)) (lf 1126020867216195738) (lf 3195157)) (node (node (lf 96217938911367) (lf 950373883738456132) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015911211163) (lf 8560226096787239862322) (lf 105015911211163) (lf 105015911211163)) (lf 15369543845) (lf 3391829)) (node (node (lf 10671579275) (lf 9002947931467330224136) (lf 10671579275) (lf 10671579275)) (lf 128107132035271) (lf 7449944145) (lf 107212987891742)) (node (node (lf 15637815433) (lf 765702100633337892) (lf 15637815433) (lf 15637815433)) (lf 114912791167120) (lf 16846315707) (lf 954865381221548056))) (node (node (node (lf 9740205138888510980100) (lf 1008919572671742028) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8781505959783715651750) (lf 9002947950159027896362) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1843297) (lf 3309863)) (node (node (lf 3288473609) (lf 9445372551661757775880) (lf 3288473609) (lf 3288473609)) (node (lf 34638576148511) (lf 1062963868517138492) (lf 34638576148511) (lf 34638576148511)) (lf 13282196222757368004680) (lf 3162467)) (node (node (lf 855771350710796430) (lf 765690006005432334) (lf 855771350710796430) (lf 855771350710796430)) (lf 5167996939) (lf 13577380159482652917808) (lf 15033172003)) (node (node (lf 129205167055019) (lf 855774093315112996) (lf 129205167055019) (lf 129205167055019)) (lf 8117540287063797563540) (lf 141304224653533) (lf 10603642910)))) (node (node (node (node (lf 1335429) (lf 11677384750) (lf 1335429) (lf 1335429)) (node (lf 130303739125925) (lf 7010528451209908797478) (lf 130303739125925) (lf 130303739125925)) (lf 1777753) (lf 137455464202430)) (node (node (lf 13624500363) (lf 116009617293350) (lf 13624500363) (lf 13624500363)) (node (lf 16308986035) (lf 8707718983484380266544) (lf 16308986035) (lf 16308986035)) (lf 1876131) (lf 3391803)) (node (node (lf 1220629) (lf 792708305234821128) (lf 1220629) (lf 1220629)) (node (lf 117111478853765) (lf 9445777905315035807806) (lf 117111478853765) (lf 117111478853765)) (lf 8389500973) (lf 3473785)) (node (node (lf 1351813) (lf 738671706776043540) (lf 1351813) (lf 1351813)) (lf 131405532717199) (lf 139104664461525) (lf 113259361976336))) (node (node (node (lf 4630683653) (lf 116560715481146) (lf 4630683653) (lf 4630683653)) (node (lf 25841409253391) (lf 792726996932493354) (lf 25841409253391) (lf 25841409253391)) (lf 1007691) (lf 3514795)) (node (node (lf 87420906365067) (lf 1071972721602969648) (lf 87420906365067) (lf 87420906365067)) (node (lf 11437512784544503480342) (lf 8781713125362212110384) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 7315693605) (lf 3375437)) (node (node (lf 10671546515) (lf 1098953083654209544) (lf 10671546515) (lf 10671546515)) (node (lf 8486430125394151096454) (lf 8781713156148537688168) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13503516619794991923246) (lf 1335320)) (node (node (lf 11879637129) (lf 1071938082557100052) (lf 11879637129) (lf 11879637129)) (lf 5436448841) (lf 13872528070710259417176) (lf 11543085080))) (node (node (node (lf 10134560903) (lf 123159127523406) (lf 10134560903) (lf 10134560903)) (node (lf 131403519221903) (lf 1098971775351881770) (lf 131403519221903) (lf 131403519221903)) (lf 6241820749) (lf 3359007)) (node (node (lf 6420178585566483398790) (lf 1062977069569114216) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 855786745484361882) (lf 9445795913116475555890) (lf 855786745484361882) (lf 855786745484361882)) (lf 7449927719) (lf 3359063)) (node (node (lf 1269909) (lf 9003074032256896827400) (lf 1269909) (lf 1269909)) (lf 114912455598217) (lf 8657936489) (lf 11543273516)) (node (node (lf 32438747504683) (lf 8560054952304818077732) (lf 32438747504683) (lf 32438747504683)) (lf 1745107) (lf 70926889558077) (lf 14227767320))) (node (node (node (lf 13490004103) (lf 950357387037261832) (lf 13490004103) (lf 13490004103)) (node (lf 8781505959233624260750) (lf 9445777894319919530026) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1153045214430691536) (lf 3244331)) (node (node (lf 10035389090457605750792) (lf 6493992579054663139336) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105015911243935) (lf 1062977062656868412) (lf 105015911243935) (lf 105015911243935)) (lf 1925227) (lf 3211625)) (node (node (lf 6509764625) (lf 8707655914397899292686) (lf 6509764625) (lf 6509764625)) (lf 59928820162629) (lf 16577896691) (lf 1335416)) (node (node (lf 8633913990596238000266) (lf 1062939679261163556) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 680007) (lf 1153060609606910172) (lf 113260301500446)))) (node (node (node (node (lf 1335431) (lf 123156980039726) (lf 1335431) (lf 1335431)) (node (lf 15906218149) (lf 8707655927592038826022) (lf 15906218149) (lf 15906218149)) (lf 5973385241) (lf 8658067553)) (node (node (lf 11611021445) (lf 950367284923760682) (lf 11611021445) (lf 11611021445)) (node (lf 2007219) (lf 8560172052492199690288) (lf 2007219) (lf 2007219)) (lf 1990891) (lf 3162431)) (node (node (lf 10182981044251920580612) (lf 8707655911099364409352) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1026930679425286276) (lf 8707800059272789360708) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 139104127590573) (lf 3375485)) (node (node (lf 10846928735012479320070) (lf 6494019607249497178132) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1071971074416623758) (lf 1135041812513980628) (lf 138548129792016))) (node (node (node (lf 1220741) (lf 13422395464) (lf 1220741) (lf 1220741)) (node (lf 61027123585063) (lf 8560081977201117233194) (lf 61027123585063) (lf 61027123585063)) (lf 2056413) (lf 3293449)) (node (node (lf 96216999387271) (lf 116011630624828) (lf 96216999387271) (lf 96216999387271)) (node (lf 34638710399003) (lf 9445831940813982957616) (lf 34638710399003) (lf 34638710399003)) (lf 15906709733) (lf 3490125)) (node (node (lf 10330573011789929414664) (lf 8560145008904202862600) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 57729259970569) (lf 9445804950002544263272) (lf 57729259970569) (lf 57729259970569)) (lf 16040911023) (lf 89620801306654)) (node (node (lf 15637733513) (lf 8707908119275567382548) (lf 15637733513) (lf 15637733513)) (lf 6510223433) (lf 8389615675) (lf 927837185984806936))) (node (node (node (lf 11208351879) (lf 14228062292) (lf 11208351879) (lf 11208351879)) (node (lf 105015105904783) (lf 9002866885365735079978) (lf 105015105904783) (lf 105015105904783)) (lf 16980386013) (lf 3227941)) (node (node (lf 7600842271574581174406) (lf 1071986467847127148) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1126002723126591642) (lf 1153025966801928252) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15638257863) (lf 3391835)) (node (node (lf 4228112411) (lf 666610814203101198) (lf 4228112411) (lf 4228112411)) (lf 8560262142083443769540) (lf 7315529777) (lf 12483584058)) (node (node (lf 90068884532267570048622626) (lf 792723698397610020) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (lf 1744981) (lf 114852675792889672658419772) (lf 116553870311448))) (node (node (node (lf 900799099506311300) (lf 936823495659749384) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288702993) (lf 801737494722134064) (lf 3288702993) (lf 3288702993)) (lf 140752589619408) (lf 3211569)) (node (node (lf 114910844559503) (lf 8560027915313891016712) (lf 114910844559503) (lf 114910844559503)) (node (lf 105015844126878) (lf 1071986461069115452) (lf 105015844126878) (lf 105015844126878)) (lf 16040960235) (lf 3408241)) (node (node (lf 417827) (lf 936826793187835918) (lf 417827) (lf 417827)) (lf 12249124504285802504266) (lf 9224480056519836713138) (lf 123158389325900)) (node (node (lf 33538393350187) (lf 7674728330355460833316) (lf 33538393350187) (lf 33538393350187)) (lf 103367511432038938879508502) (lf 17249034479) (lf 138549069316126))))) (node (node (node (node (node (lf 548871) (lf 11543347244) (lf 548871) (lf 548871)) (node (lf 33538393350181) (lf 9445669804630327558180) (lf 33538393350181) (lf 33538393350181)) (lf 1728711) (lf 16846348479)) (node (node (lf 1269899) (lf 950356289404665892) (lf 1269899) (lf 1269899)) (node (lf 11879686289) (lf 936845484885508144) (lf 11879686289) (lf 11879686289)) (lf 942183) (lf 3227955)) (node (node (lf 936845489248256136) (lf 6494019600652427411464) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1613893) (lf 1153055653616320572) (lf 1613893) (lf 1613893)) (lf 16040943819) (lf 3277173)) (node (node (lf 1351717) (lf 7674728318260832927758) (lf 1351717) (lf 1351717)) (lf 100948774286038799349235726) (lf 68727597867093) (lf 94567664025616))) (node (node (node (lf 1597587) (lf 622646) (lf 1597587) (lf 1597587)) (node (lf 61026184060971) (lf 1098969576328626214) (lf 61026184060971) (lf 61026184060971)) (lf 5973286937) (lf 3219847)) (node (node (lf 25840603766799) (lf 1071972721200316458) (lf 25840603766799) (lf 25840603766799)) (node (lf 2007205) (lf 8781587024572645507120) (lf 2007205) (lf 2007205)) (lf 1597603) (lf 3260741)) (node (node (lf 1220741) (lf 7674647250169005228040) (lf 1220741) (lf 1220741)) (node (lf 98531217785703672605851654) (lf 9445795923012080205892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1135037413930598572) (lf 3506557)) (node (node (lf 11745419399) (lf 7674638249566820237332) (lf 11745419399) (lf 11745419399)) (lf 5436465229) (lf 2023655) (lf 1008885487811264528))) (node (node (node (lf 1105927) (lf 138551887888456) (lf 1105927) (lf 1105927)) (node (lf 97318524510351) (lf 9445534699940041080874) (lf 97318524510351) (lf 97318524510351)) (lf 2056395) (lf 3293455)) (node (node (lf 96217938911371) (lf 130856044576828) (lf 96217938911371) (lf 96217938911371)) (node (lf 94905178124558541550665754) (lf 9445588747533616136242) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15906676933) (lf 3490127)) (node (node (lf 1269899) (lf 8560226073697495678984) (lf 1269899) (lf 1269899)) (node (lf 99135754527527676485861384) (lf 9445831974898843418734) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7449976913) (lf 900827138461597726)) (node (node (lf 15637717129) (lf 6494001601647080685604) (lf 15637717129) (lf 15637717129)) (lf 123709085573265) (lf 2056435) (lf 138546787041304))) (node (node (node (lf 40133852274697) (lf 927851479636213832) (lf 40133852274697) (lf 40133852274697)) (node (lf 131403384938639) (lf 8560226092389193351210) (lf 131403384938639) (lf 131403384938639)) (lf 794719) (lf 3211559)) (node (node (lf 3288473615) (lf 7674485120582419595272) (lf 3288473615) (lf 3288473615)) (node (lf 173731159187500) (lf 1098986069003108412) (lf 173731159187500) (lf 173731159187500)) (lf 9076870068535266164902) (lf 3473761)) (node (node (lf 104464276209814) (lf 8707601871202370748430) (lf 104464276209814) (lf 104464276209814)) (lf 8560262142083443753096) (lf 13577380159482921549904) (lf 1597516)) (node (node (lf 129204361732267) (lf 8707655926492527198244) (lf 129204361732267) (lf 129204361732267)) (lf 102762974726248130400632852) (lf 139105067245805) (lf 123153356161048)))) (node (node (node (node (lf 1106053) (lf 11543707692) (lf 1106053) (lf 1106053)) (node (lf 11879686315) (lf 9445795905419894161444) (lf 11879686315) (lf 11879686315)) (lf 1630359) (lf 140754267586750)) (node (node (lf 11476787339) (lf 1071972720797663268) (lf 11476787339) (lf 11476787339)) (node (lf 11289920813158002606098) (lf 1098975073886765104) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1925349) (lf 3424567)) (node (node (lf 12013707411) (lf 7674611221371986198536) (lf 12013707411) (lf 12013707411)) (node (lf 97926681079912863791333380) (lf 9445669818923978719294) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9224444023324234301610) (lf 3408249)) (node (node (lf 1315106069256880132) (lf 8781713106670514438158) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 114912858300559) (lf 139104664576213) (lf 102264245534736))) (node (node (node (lf 2483101701) (lf 109963645616186) (lf 2483101701) (lf 2483101701)) (node (lf 34637904994319) (lf 9445777892120896274470) (lf 34637904994319) (lf 34637904994319)) (lf 15101272265) (lf 3326211)) (node (node (lf 81604190059559036492267526) (lf 950373882396278832) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34638307680295) (lf 8781695110963702595632) (lf 34638307680295) (lf 34638307680295)) (lf 7047258181) (lf 3408201)) (node (node (lf 2080579607) (lf 1044909887320457224) (lf 2080579607) (lf 2080579607)) (node (lf 15503843527) (lf 8781713142954398154832) (lf 15503843527) (lf 15503843527)) (lf 7449960495) (lf 13087408144)) (node (node (lf 11879637157) (lf 936830091722719252) (lf 11879637157) (lf 11879637157)) (lf 53331750412305) (lf 13872528070710259515496) (lf 86866519113752))) (node (node (node (lf 2617434119) (lf 983116) (lf 2617434119) (lf 2617434119)) (node (lf 131403519221927) (lf 1044928579018129450) (lf 131403519221927) (lf 131403519221927)) (lf 6510321749) (lf 3277077)) (node (node (lf 113810124955783) (lf 1062965524495695952) (lf 113810124955783) (lf 113810124955783)) (node (lf 138001528610987) (lf 8707800049377184710706) (lf 138001528610987) (lf 138001528610987)) (lf 7449944167) (lf 3424597)) (node (node (lf 12550660251) (lf 9445669789237164769288) (lf 12550660251) (lf 12550660251)) (lf 114912455614601) (lf 7449944113) (lf 1135014319085289502)) (node (node (lf 1908873) (lf 7010528450110397169700) (lf 1908873) (lf 1908873)) (lf 123159329751184) (lf 16846250171) (lf 13422362648))) (node (node (node (lf 9740205143286557491204) (lf 1135030259721961548) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8781442908838841073806) (lf 9445669807928862441514) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 106390194929471084095537232) (lf 3326247)) (node (node (lf 5435957257) (lf 666607515668217864) (lf 5435957257) (lf 5435957257)) (node (lf 34638576082975) (lf 1071971067906097212) (lf 34638576082975) (lf 34638576082975)) (lf 15638257865) (lf 3260771)) (node (node (lf 2080579601) (lf 8707628892800135020558) (lf 2080579601) (lf 2080579601)) (lf 15772278987) (lf 13577380158383141290032) (lf 15033720928)) (node (node (lf 6862972516324592599178) (lf 882795691481989156) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 9003002018649834406036) (lf 9445872513900345131228) (lf 102265185058846)))) (node (node (node (node (lf 1597573) (lf 102266258800686) (lf 1597573) (lf 1597573)) (node (lf 15906218155) (lf 792724797909237798) (lf 15906218155) (lf 15906218155)) (lf 6510288981) (lf 2105473)) (node (node (lf 1187979) (lf 1044951123167608870) (lf 1187979) (lf 1187979)) (node (lf 1089973376418857106) (lf 8781505959779352690736) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1925351) (lf 3522875)) (node (node (lf 46730922074131) (lf 7231916385199915925512) (lf 46730922074131) (lf 46730922074131)) (node (lf 125907571875973) (lf 8781713133058793504830) (lf 125907571875973) (lf 125907571875973)) (lf 7315497005) (lf 3506553)) (node (node (lf 1876133) (lf 8707601874500905631764) (lf 1876133) (lf 1876133)) (lf 1071971074416656582) (lf 16980549861) (lf 116557896908816))) (node (node (node (lf 4630814725) (lf 123157785346106) (lf 4630814725) (lf 4630814725)) (node (lf 61026049810471) (lf 7010555475006696325162) (lf 61026049810471) (lf 61026049810471)) (lf 104576584825608356753915930) (lf 3178761)) (node (node (lf 96216999387275) (lf 1044932977064828978) (lf 96216999387275) (lf 96216999387275)) (node (lf 1531963) (lf 9003074054247129382960) (lf 1531963) (lf 1531963)) (lf 7852564549) (lf 3391821)) (node (node (lf 10671546503) (lf 1152996279987961864) (lf 10671546503) (lf 10671546503)) (node (lf 1646665) (lf 9003074085033454960744) (lf 1646665) (lf 1646665)) (lf 16040943823) (lf 548888)) (node (node (lf 15637815463) (lf 1153002877057728532) (lf 15637815463) (lf 15637815463)) (lf 44535388905489) (lf 13872528070710125199448) (lf 94563100622872))) (node (node (node (lf 11208302727) (lf 13825409102) (lf 11208302727) (lf 11208302727)) (node (lf 105015105904807) (lf 1153014971685634090) (lf 105015105904807) (lf 105015105904807)) (lf 8389369941) (lf 3473695)) (node (node (lf 7600770206283894702214) (lf 1071984262045827155) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1126004372998078634) (lf 1044939574134423612) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 6912794663) (lf 3424599)) (node (node (lf 1810581) (lf 9445795890026731372552) (lf 1810581) (lf 1810581)) (lf 128106595131529) (lf 7315726417) (lf 13087637548)) (node (node (lf 58827831877675) (lf 8707628904894762926116) (lf 58827831877675) (lf 58827831877675)) (lf 1728707) (lf 70926889492541) (lf 15033171992))) (node (node (node (lf 9731907717) (lf 116007604027400) (lf 9731907717) (lf 9731907717)) (node (lf 1450033) (lf 8781713122063677227050) (lf 1450033) (lf 1450033)) (lf 123709823844560) (lf 3260715)) (node (node (lf 9731956873) (lf 738665109706276872) (lf 9731956873) (lf 9731956873)) (node (lf 12819325103) (lf 1071984262045827132) (lf 12819325103) (lf 12819325103)) (lf 7315742763) (lf 3162479)) (node (node (lf 303139) (lf 9002803819577788989454) (lf 303139) (lf 303139)) (lf 100344827939109294114947140) (lf 16846332147) (lf 1597560)) (node (node (lf 8633913991695749628042) (lf 1071946878650122276) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 974931) (lf 1139548161054703836) (lf 116558836432926)))) (node (node (node (node (lf 1597575) (lf 11677925422) (lf 1597575) (lf 1597575)) (node (lf 1062946280693907620) (lf 882796790993616934) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 6510288969) (lf 8658034785)) (node (node (lf 1417361) (lf 950373881993625642) (lf 1417361) (lf 1417361)) (node (lf 12013838485) (lf 8707746005082144538672) (lf 12013838485) (lf 12013838485)) (lf 1925315) (lf 3277119)) (node (node (lf 1243039678052057092) (lf 8781442887394336833544) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 8412670170696942895236) (lf 9445669822222513602628) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 138554371817700) (lf 3391869)) (node (node (lf 10847144912193109418018) (lf 765693304540315668) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1071970524325265550) (lf 2023543) (lf 900799095412162576))) (node (node (node (lf 1351813) (lf 113263120072776) (lf 1351813) (lf 1351813)) (node (lf 61026049777679) (lf 8707655929791062081578) (lf 61026049777679) (lf 61026049777679)) (lf 1810587) (lf 3326217)) (node (node (lf 113809185431687) (lf 116012436029500) (lf 113809185431687) (lf 113809185431687)) (node (lf 33539064487979) (lf 1062947375842558002) (lf 33539064487979) (lf 33539064487979)) (lf 16443580645) (lf 3359055)) (node (node (lf 1269787) (lf 8707718961494147710984) (lf 1269787) (lf 1269787)) (node (lf 57729796874249) (lf 9445831971600308535400) (lf 57729796874249) (lf 57729796874249)) (lf 16040714415) (lf 107212987351070)) (node (node (lf 1450149) (lf 9445777882225291624468) (lf 1450149) (lf 1450149)) (lf 5436416017) (lf 2072827) (lf 102258474139672))) (node (node (node (lf 13355835527) (lf 138552693194836) (lf 13355835527) (lf 13355835527)) (node (lf 131404458746027) (lf 9445588743135569625130) (lf 131404458746027) (lf 131404458746027)) (lf 1843421) (lf 3260709)) (node (node (lf 1187857) (lf 1099009165123027054) (lf 1187857) (lf 1187857)) (node (lf 9224227823600260169882) (lf 936856480001851452) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15638257831) (lf 3318163)) (node (node (lf 4228112399) (lf 6272631653468280750094) (lf 4228112399) (lf 4228112399)) (lf 7969930299079227113608) (lf 8657903697) (lf 13087752250)) (node (node (lf 90068884478223274941366282) (lf 7010555471708161441828) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 64327672045589) (lf 114852675792889672658288700) (lf 123151745384472))) (node (node (node (lf 1138699) (lf 1071972718918615048) (lf 1138699) (lf 1138699)) (node (lf 1369121227842879504) (lf 8560090987698906873904) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 843877) (lf 3244337)) (node (node (lf 11879456905) (lf 8707601867903835865096) (lf 11879456905) (lf 11879456905)) (node (lf 565315) (lf 1099008059235991612) (lf 565315) (lf 565315)) (lf 16846266603) (lf 3441009)) (node (node (lf 1351843) (lf 1044913185855340558) (lf 1351843) (lf 1351843)) (lf 12249124504285802504260) (lf 2007157) (lf 123158389522528)) (node (node (lf 59926672416811) (lf 8560172045895129923620) (lf 59926672416811) (lf 59926672416811)) (lf 1777875) (lf 17249034431) (lf 1134993975838081054))))))
set_option maxRecDepth 524288 in
private def p20827 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24b432c87190ce2190c376862700160aec4a5893b05fa15040ad838101650fee0c2829700360fec0d6458b830a125c24e81ad00360a5a1efc04f0b16069c1ef458b9232013c1fdc4e109be2f1a1efc919009e08a40dd83fb121e0f7c496400b89f2133c00543df800e23ec0fd81850582196438c867107be02044738b5d04c6252c49d823989f208e21fdc9471232013c12d8bc487d308a40c28019004201fc14b8499125a06b416086590e3219c41ef8089121d0f7e00388fb040e05dc0ef862709f20aec2fc894a8453061411082290587006401081ad09320a5a114c221030a08a40d6801b00ba0a5c473849d044a0fea114c221092e13840fb894b044e243a027c919030a2414027822104562e2c116822911ce252c49d808f0a120b2c0fb404f9232013c38c8659125a0b0600388fb040e067c14e894c8057131400388fb005600dc019894111e20c041f48320833f05dc25c818a809f241448c828b030a001c47d81770cca19c414d829d11e224b44a6820717a22ed44878bc905860aec160893b1696013c2ea894f0c0a252c26a84f91799013e00388fb02ee00cc0c4865f0df21c1c25c887d10f22efc0ef8485091213ec0cf81a10b16163402785a307be0ac421b868d0e421b725dfc00711f612e40bb80050342121c268858d128e0f8425e8bad928201045df4b4b923225245a5855b17592ed65e9850917692f4e496800711f605dc48c82070066062432e870b0d3602240fa8217129217641734bd1800e23ec0bb8919040e23c401981890cba1c2c34d82e2979319c433281dd03b6121400281a085c70adc1714b7f800e23ec0fc81fb03ea243a314c65d0e161a6c171462782ee07ec0ed43fb83ee243a18fc42d082508560bb84b10321054e0218b7e800f06c4003400b83be002c245415182a6054401440078532249c0c9831f0cea18a43438007037e2e2c313821507f5189e4828007121e05ec0df8b8b038a251c268831f0ce6189c333819f055e24ec40088e7123209a45e2431f920a07144a384d1000e06fc5c5890f063e2f240bd81dd03b61224002800903422e641484bcf8326148a5e6c17b0cca19c40d0800503bd2e765ce893a9797252c13488e697930afc4964215856e08525e1c6750de620025ddc4f912950fee003890f037e246414c892d07f6249a5dac50316952e5e12c805d03e6125c0d64b4782a20b6234cc6650e321a0e33d827e800f1a0c28480068d0707144a381bf178a2462003c00703260adc0bf8b96800f2ed400382148c571c2c34d462588ca17da10ac1b1120a05e415382a5129a23c42b9810b0521001e0d88905038a251c26886850c4e199c43d81bf123205fc003822b045a239c4a5808f0a12064c0f94007968e06c448286850c4e199c0bc81c5128e13440d0804d11ce023c003887b0d1218ac37786830c4a1a6418f817f095a15cc24584f503e60854496894917731764172487b82f208840cf81a1055e013449d825d11cd0c7e0df8919063e13244a4820b12590c7e5a381f9125a06fc48c820b129207f4487850302fe02240fa82b710f62eec4a08bc30362071414c82a5120a0d8449388f102f20c7c5dc4bc7928e2f162a7894a978700d415288f0977700fc18083210a4e04ac2cc8bba9783142c2264bbf87ba0f845d98940977b0bfc25b83e106252eee18083210a4e0114230842d07dd2ee62b9810b023e0a445dbc64b0e321a0a5dac299124d1c262c6811f0c5b18b438445f984ca24ea2f8c5f1087a17e25d9c301064115f62e3857c97631c6433246f38c5219a2318c48b0c621bca5d7c4f703b92eb6302894e9757147c5d4c4ff174f14042264ba58cce2e8e38d8672974318ac3444b9f82920b62022c301008a133418e4b9d929e18144a5431f87ba0f844a08301008a133418f46518602011426683208c5b18b43284b9b8e3219c25ccc6670e361a125cbc08903e92e562168b9388c60fba5c8c24503dd2d1e153894c96831c2c32e4b3b8a1a02540fa4b378a1207ca294c45b085611da292c525091e14a2400c17b009a08d40d046558e56195206ec4d909e5036e06d801901b91e863d083bf076a20023d0cb3710020e9c3d04b3787760ec443346539676194c59b8545167d2cee3298b3a90031e941d5879e8d67012c26881a08ca7194c2aa8543168d194e5a0854b168918d604a844c8c67023c28181f687f707f415f8800827b1c5438b86330c6a1acc329834507f604f25c7c715171b1c0c3594b8b920a2464111890e971310bc1e48476970f02ec5c2c14302c92e0e12d85090a812e061658297093a07da2e6c50b03e50d9e2e785cd095105360a68028834713440d1436186ce10041b04b7f86020fa4265832096fb0c04266812b06411416283850508992dee0a2814700512de63718b778e421b325bac7210dc50de61b5837896e70dc41cf4b71882617ec22646078826181c22646c78c6a1b1a5b7c5c516db078c16d4b6b86520e725b4c32907860e625b3c5cb0c212d962e285f696c714240fb4b6183de07cc0a4850b05af143422642d585ae112c16a4b5f826a052c0b64b5d84ce06b25adc4bf09e52d6628d851d09512d5e0a7816696ab10a42d84b538a9a151c57a4b518ff621845a7c1710fb12d360a181669697252c4a485491231021e043808b089908e60bd8239057607725a4c1770319) (ReplayFast.packedGroup 6 0x48c5bf412d825a1a125cac7210e1d2e4e21e843f05b12e461e9858707cd2e2e2cc83ee970f02f4083469596ee1c3a346c3d517290b1e15882c70d1a1c8434a4b7587a60c241f14b578072028a345c72b0d1514e629c8b369697052408f46d58e561b541fe4b378b4a169c254494d89fa1314291494b87aa2e4a4a3c42f08e9249e08a81588d8b1c0c36249198b7e183a482c59908c217ca478c2f916ad21ee31086e988ba11e2367c4250d9b13ac2da468f87b211322b8c3d50ae11a26389868e8d0f144c5a24685824a00a233bc4650b8a17ca339c5c90b8e12a22bec3d90af919c62e582f90c2919a61ea83ee87d70f541f546658dd61ba22f7c4650bdd197627e81888c530cb4209462788ba17ca272c5390a7a12a2271c4650be9122609b8b86890f140c0f9448388be11e21efc32906c90b8e390871e855f0d1c147c6cd051b1c8435741dd8e261b3a0edc4d90c1906965ba871e833b1ba43758716831b00dc0c641918112096c59b418f80da02ce33287190c6d00ae27284e30825000e00388fb000624645a5802b125a02cc3144189897a148a059c1891276002c0ee89268007062449d82210016249c00388fb02ee06444a684b90ae602cc162890f048e090c12488e7120a252c02682af09aa069433286670e321c6c32c8685051e000c0c740b3816606cc48240b3833a243c0058927032225342b9800711f6062449d822102ee0abc14686890df219ac33b80b311ce09544a584f909aa0f7a059c081009a02cc0f0419d8016249c0c8894d0ae6001c47d8189127608840bb824704860924473890512960abc02684d5051a2e640d24191800e23ec0ce8191095612d44a481db04730844281852283b706740c881891276002c493800711f6243c16282e311ce093448281db055e19d4385823883b7062449d800b124e0b1411081da8473120c0bb823885c70624171800711f606740c884b1128e02940db827485c706740c8847f031224ec110800b124e001c47d81770492093c12a890f120a239c16282af009a02040d28ba503c106760c4893b0442002c493800711f605dc242819d120a0abc171894b0492095448788e7058a01340d286670e3619cc0edc1db12590b8e0058927031224ec0ee8221000e23ec0bb819d120a12140058927031224ec15784f9121e091c473804d034a199c38d868509120a320cec243049e2eec4874191831224ec0058927032206741578905049e252c26781b7128d06760c4893b0442002c493800711f605dc171894b0492093c12a890f120a239c162804d0102078433a870b0cd20672171c487031224ec110800b124e001c47d817709aa2414121824d121e239c162808103c219d438582398d0e0a320eec2b9125906460c881cb128d064600388fb125a064401982a911e1068e0bb818e8323062449d800b124e001c47d81770322080448782470486239c482804d055e08e40d141918016249c00388fb031224ec15c822102ee064432c87190cca19c40ee8627121e241412382af05c6239a1efc1a5000a07820c4c00711f605dc0c489050496095c13282631232243c4a588e703f619740cf4189925a0f7c487800711f608041ef8189121d0f7e0058927000e23ec122825f1232252c26a887b0cca1c6432c8b4b0055062601586590e32001c47d83df03122f2a5bfc03d00512d2e103892c90fb140c044821703e9197633a870b0cba00aa43cc09308991c1e0448b908ddb003c05142c3830a0b0a315c4c50be508e611c86648c4f088412181db121d1206315865c87bf13e4313419f89f208ec04081de8057001c47d817700550626026823502ee06240d0847f090a062c1ef8642831305dc33286670e321c6c32c867303161204321402b8316067c0c484b5129a00ac4a446dd80b6104a34dc5bf0be5190e040823503bd189e11b84d5179917e60bb81888ae3116c1f743fb88be11ea160c08f05810fa6262829b88ca17ca11cc7190cb2063a0edc00711f608040bb823903b6252c040825511cd02ce24281a48017001c47d800b129202cc106892c8167001c47d829b0016252400388fb053a253425c80b3056e05dc0c8865d0e161a6c5dc892c87bf2e6c32c400b81660524005432184361492160c24703e5002e005821b05810b965d88658853700cc14d88f085831494232829b02b1047e23281588167002c0c2800711f624b40598201041a243c4a480890a060b02059c29d129a0a6c478892d00160614059811f052d0b8e02681a4823f001c47d8177097200cc0c8865f0df2193c0c28109023e009c009802107ba0f844a082e505c6243a172c2c1091e0c82171c3e11282001c47d8177097200cc0c8865d0e161a6c17184c1098e251c4a485d905ca150c2aa82bb17390b8e1f0894107ba009c009832081670a744a6829b11e224b40058491093a128c2b882e3129202cc2e8821b0a4102ce14d88f1053a25342488571000e23ec0bb84b90066064432f86f90e0e02ca171c00711f605dc25c80330322197c37c87070bb216341ee83e11282010419042c1841e07d2114c32d005102ce2c683e11759013e17f83e10621002e48c800b125a0b0432e870b0d36001c47d820705c5002e0278919030a001c47d817704520fa41ef858b16fe07dc48783fb093215c42bc81ad129a011c02e81bb0972239c4a380810316)) (q (ReplayFast.packedGroup 6 0xc9437c4b95817e00a2066c16d018f031c0668028901f1194406429180ba0a42406cbbb023d202e5bd8158900f10e40ac48058d8a1b9a401c35f06ca13043f4c04117651e1e19483ce80171e1c00547b580821682191c32317291e1e3da8429101d002e401880d177a20344078be500161e1c3da880b17ea201403384eb02de1fa40a18bed100e0abe1848455055e0f925fac803085e21ea5f9cb7f07cd203600587870f6a05d44064bed9006045408f480397ca200c5f6880a97e304ac1f64bef80820c725f6c00b0f0e1ed40b787e917cf050c408c12b17cd200e408880f0c32200a369c6d30bb52f6e354837e9007161c4018bdb0e1d200e40187b497b71aa41718bda97cb0e84005878707820efc4068be510092fae0678b8497d302140514be788c605625f2c45f17c710bc23b4bdb88ae201c2898bd986fa10d42ed4b9d855205625cac06506c51d460a485c50ea12026029807c8eab0be43a9c5cb0c1d195e36286568c53016c31447518bea17cc22684c50a02148a356c51106fd1a060f582da8b43021c05142d385a61132298c5cb089914b625f8b5b0a0b12642ce4427868e0a3e14783e2872b14141ca837287df0ca41cc4385864a0e1a185c03b0635002e185800b100e0ed4402834588be2e22185c80d173a002e3da800b0ea60f241e38807100a20242138325101e13ac1858b9501762ef4405430b80161d4c1e48805101e201c1e3880906d61ed421380df0eaa1d4440884590a260c2c5eb880b08b610ac23c842706d611642898bd7101610ac30c84eb07de1c3c354837c8617144c30c845909d60dac192842702760d1435686af0d622e3435f86a90dfe1c541c283770ade16d429985310a5a0c2c2d0868104fd2f5e18483e506ee2f4635d86d090072d544014757812e026c5eb47538f6a20343ab8753001605c43f48b8189122e0205dc455061202ec1f24bbd885621ea5d7c6c70e092e5e095859c972b117408a8805100e2e54405842b07da19a42ca809b06392e56192842708aa0c241a086af0d520de2146c341051a0dda5c0c09b01f6025c5eb4b5d826a00a24a0c5130ad51cae2028b848e43026c5bd400b8f6a002c4078b5d0e42002c3da85291016107440787530eae045422f8b89100a2f6c3958811023e051c0a2809b00520c6c03889408e5714a4405858708ae1cac5bec69507c51c8600587b5101e1c845aecb5d10222de622e862108f52d76294880b083a161c22b83e716ee1c3c22f872b971211ec402861709d616da38dc45f08ed002e3da87530eae20344078b5d16f21c6c3f4872b101604ac005472b88461caa5bccb5d0f6a20343a98757022a05c400587e896bb20343a9875716ba202c38d87e916c3050c2448bd296bb203440787b508461c84395cbd1089e186c2c3846716f20f9a390c13b0f691c6e0b887b48017050c04d8489012e2f64014800b0e3304d408946cd8b7e1842320c61f0d990c9e19386408e23130418e470b8e2216b2383c6b70e0e1c2c183857f07e11c4e30d858716a91a0631886808e230fe41a0470b89d6187c2db47078d621adc275861f06820fe42da47038b7e183237cc36b07091bde021831c8de3130418c46ef80b2104a375c4fd0a451b7e2298b94827b109c09e46db83062d8236cc03f16f91b5e0c28b80831b12ec0c646a383062e5a321c20f0e0d11be0bc8642861f05ec5d7429183022d720bec17d052106860bc81a083bf05ec0ef41e182f6078217fc2ff061d0c4617f831086270bfc189418b82ee062a1c3c469070d0f9e1e983e687c70f4c1f1446788ce11ba0b0c46b02c10e2e234838a870b11a41c2438988d20e2234bc6a30d2d18be375862e8c771c2c31d46a58e361a92326c71b0c99196e38d865a81071c0c04146bb8e061aea1fec71307f91ade38987108d531c8435b44378e5610da349c72b0d251a8635086a8864f1b7c19346478dbe191a31ec6df0c791a7e37c869e8c9f1be432746ab8e321bda34ec7190d39122e377848a8c831bc424544378db610da1fec6d707f918be36c83fc864f1aac19340838c82020a006c62f00192d562d18b54970700d45de419f82f6067a160c183058106460c181908c67060c3194b6389c22e0a2e6c1830b9923ee0c18b6286330c0418c411387b6044a0d6c181035907be0c181ee87e30f541f843ed87aa0fb21b9c30506e50c6e180831a863b0c0418e433586060cd20fbc18303ed07c60c181f083eb060c0fa41f3830607ca003c00711f50a5e0c282968afb16942be487d830621f259dc18316752f8622f8bdf885e11e21f7c5b707de18844084bdd887a05625edc309100d2f66244809701ee2f5e014813517092f56060814f05ea05a21f7c58710160f54231857f02560fba0edc5a703b52f4e2318159025204945e44b8b88c60f540958b8a97a320443a9875702e205d43f48787179b050c2448bcb823e048c0938bc9812e00a25e3c7270d7b1bac35e46d38da61c9a146c28d0d6d02ee1478340816b02d405d8028972b108430d8b94978b168c2d84b95972a177a5dfc5c30b8212a25ddc44b0bed1ac638986b09773168c2da43e587a60f92591c30916452ed62b78bad8e221c4c37f4b9d8772201a369c6eb0da51afe39586be890f060c24347018e061c025ccc5970bed19e63518678972b16c438fcb950e3d2dfe34a85b08d0b) (q (ReplayFast.packedGroup 6 0xa2356c6ad101d30d60b4816b087e30d21f2c3b507c91a16342811e9a43116421084670dc60b8c35485871a052e362318149025605621f7c3c507dd0f9622a8309068f10a436784eb0e1e1c545bb8b8d07ca04ec1a34d1b969600f468d470b874e0dac28984eb0e15347e4938c109a3b10bc1e18476988301cc196836106c60f141ff8c4097b71154367830917b61c3a68dc5c516de0b6c0f580a29a3315fc68a470b884a11642c383090e161ae41bb4d1588be345268bc3c71a2e100423b4d17818a14fc1ce4b8f8cd233942bf83070b6e2e3c1a04d15885604ac3344d1388aa30a2688c137021a00a2687c30719fd311e22c8c469873023c61c4641883e19021cac43b07290abe20c82ae8177106405d45b3885216ca64ec3ad193930c60fd8c308fcb13743f24bb988522ee2624c45f1891339e2278ce6993f018464f4c9580aa04e20c6c509192905de0bb818c8c87060c3214ce588563392686c2950af931d61ce839b066231d218fc3d5063d2dfe2c38b7f07c5342e226839581220e522d9c5a30b6534260a781649a0f0c045f8c46317e134163bd861b0eed312e0a18c4a984f309c3934d0388b22f62680c42f07861c6a67fc42b08b60faa67ec30119f710ac22d8bf099f30c04181842f079201ec1af46d38b0e1b4a406c465025616644064b2b96522a8c2a48b2a99ef16fc2fa4adb88a22b6a166c2cd089933d62e285f499e7119418283d719e305242e2844c99df16fc18283d708ca050c2264ced895233a43bb43ed88c60fb239dc1710e7533ae0b9872e99d3187c3b9437186e20e62673c41708cd1b4e22b86d307cd25061dd894099cb116c1f645e385ee1d4a2eec27d19c910ce2ee84330bc5339628a856a994b023c2848ca499c710a42d1813117721c3434582b299c3003c00c80a299bf010466ec4c71765336e0b9878099b3218c3fe81710fb530760448c1c99af06140c182dc8fc71ec4359cca10fc505e60bc86b299ab069c0314cd385ca068a668cccb0345333e04481ee8c9b15cc0be463980d2046c3268638999b01b4665c63d0cc1332615385f2998f015c029826e998b1fdc18487f0998719645cd819e998313dc0ef4cbf85ca32e265ec04b196d32ee27c81de9973013411f8cb789aa068265ac08501ad32ce0268cb189a20682657c08f11f532b602980d6995707ec654c02f1691329e28182110581329613081f2994701b4350863e871314cc1d68388994305c43ea4c9f8822183430784e104ca06b2433c3b910cd32761d383ab10d1219e1d683bd10cd326e27e851e97fb10645fe4c99884a13ac3854c97811207da1abc03b09820d5c18e4c95849207ca649c33709e5324626384cb0be128f651e8a4f13e607ec5444a3d947a07f410389d4947b27941008a3c991f14246094c8d821e0a5a645c13b00dd2b6e21083b9190d138e2df84e293f7007400f8b3693bf28dc4ef8201150527b656d8c8b13f6082c4f64c8b840e082456c4adb93be2a541068a8294ab295452e82bf15b5295616282b914a932263a68c878c3e309256bcad7058a0ae45274ad795ae0afc52c4c85849232120cec19d0b69321628481f0852313841484c8388b610ac23c478387820ee43c14c8188a2119a63fc4510772119a63ec0cf019200a263dc48f0a8131e623183ea805700ac0d64c77881e04dc1cc8c7586e200a2639c50106e531c6216836498df125c2794bf9807a2fe205ac14b01692676483813b1339090612082b098db12f40e84c6b834e09aa5e9cb7b17a502d605a814d829605ac0b48137029931a659b8612816f02dc05e802898cf051c0a2807780ee01c40144c658b7a177a631c08501b1318633985398c1e14e43084c5f829e05a262ec405081e0d8a62dc331017e0e6262cc4b116920b940d0414b829604d40b34bc981362f2238cc14b0e31315e2d8871f0bc531562328c5382860562628c391079d313e1b58388989b078c16a4b5d826e2d72625c0c102d131261e3847a8c5f18bc2da447d885e0f2423e4c478b7a144c2f04c4581a605a2621c49d0a4531061b9844c982b30540b04c3f829205625fec45506122ff261ec5a3182130ee17581d514bd30e60f781f504c2172430a4c378a32178261ac40508f130ce0fd8209040e2942618c20104062a2a09cc10d0271137621084dc985f010c5d94c2d818a041a26ec41b08521f8a1acc45507cd0d361ac834d0825136e26e84db082521c661683988fcb1f942118870985b09a41cb417b82f607ec0c64c2b8402081c520448183160b9e24082e698530c241f24c278cca119a612c5b1033b06742334c238b0e2fca610c5c50bea307416e4c1f86122fea60ec217090d304620d858708ae2fca5eec30917b501462258bdc801b18c4028800c98130524604435d98220d7260dc5870b613066008807c97af10645eb4c17811e00a2351c08f0d45305632b838a982702240f94c1180762eca607c30508993036208816c84830afc1204c0b8b7e0a6a604c5cb05b1301e5a486638d42198a602c6170905300e29d853709513006263831c97ff1c742ed438581520e125fec3e317a20dfa5fdc45506f22f441f146958d2a16b2394c5bd086d1c5e35a837c8c5f18bc38b46978d2e1ca25fcc04107d92fde2e5861497eb10341b24bed86520e5a385c6b70d621c2a5f2c36b086d2eee020831a8df3) (ReplayFast.packedGroup 6 0x5bc159845908be0ac4697879707a6161c15a8d1d1a66144c1b58bfe856b1e5c69f8d368563117c1a2809f0562002c56287230d6e0ad4420858716aa209215ac2b1158a1c9438087230d6e1c7428c8459056a161c1da84eb0d9e15bc1fb82790e52206c186c36b1a2e214a15ac4eb07e50ace2948cfb1a2a0e84183857f1ada34bc2de85131aa90ac641a8d3f105d0a560fd89f8851718d436d400d801a1f5a0cdc4bd09e505762bf87cc823304ac08c4117834e0742006c00d022e17140a484650ee61dbc214816f1b262d2c5c68799022a025c42d8bcb08aa057441685a317e615fc5b28cdf05ee0b6c1f281ed1086148c0b0c4bd188105765c6885b08aa1dbc3b9814902de1e645e58b4b022a1714232812f0852207441685a305e22fcc2bf8b65183a0b7414583e50562210c348868b00e61b1c3868d910b6a215427483c51a91045e0ae8429001a045c23287730ede04bc0b787991afe16fc41685a302c2066c08a812b024e048c42d802908aa2fcc2bf85f30bee18140ebc0bd034e0a1443e826e833720b42d1876f0ee635fc08f809f0892051404d800b0052145c05e81d710b60f940cd88430d6a1ae4039868b0d6e0ad45dc819909d20a146c5865118ba33520ebcc271019066e22a83e510860fbc42a836b074e0df20b0c76f0ee61194214882d0b4616fc6bf8161022a04ac093812310b600a422a819b17e505863b7877308ca20b42df8d7f023e027c0a2809b001600a428b80bd02c2066e2bf85f7050a35ca0b0c5a30b7e20dc2148b550e1a1c3c3458b77056a0ac40cc81610bee21f452a41618b7e1dcc3b785990b2e164442d853909ca0d642f48273027603fc49f415d905a056c17e881d001a045c41b87730ede05bc3cc8d7f1b1a07e40ea81ef1876145c13c8a5b146e17a40e481cb037e06cc52e890b14b2273c50a84ad09d600bc0d1819b1999045e41b82ed1059020e2cb859109c90036431882d001a058441b85a308b21dc43b6812f085211ac0b78b8d0f32216c1e9858718222dfc08b8b55061a1c3404f868b0daa002c28c82b30b7216ec041400d90c620b40b08837029211643b9876f05d20bc440e85cb16da30242f182db00160a542d381ed0a3212a4255800c8233166c4a5400d8b9605242d187710eda04bc214846b02ba2e3442d83d30b0e304408b8b55056604643868715086a16e42dd868b001a1b520b0c5a308b21dc43b6812f085205042de82ed1b26002c1708519186e315c38e87230b0a160432a868b0d261adc0b082b505922ee426881d70c6219bc4004d9382de027c3cc4d91874e02b46274657874e02b40b08657189d363e2fa85f30b1e2d626c6c09f00151b1636286d0975b0fcc5d685669b1713a427581d100f6210a681c5131a053626249849b09e5136e26d84f29b0b02146c24c238b46308a6c3c2110a49361602980d49b07183404f86ea964713ac5914d818a0607da18ccc91063135fe00c814717951ab608a857f0d5935f60a282969af702240fa4d79810a03526bbc4631aeb0fc43468b9517dd35ce05e81a710fa09aa6b8c4950942148a6b7c155089935b609583450ae310ac2b88ce51ad7132c5f74d69812a07da621c491188510c61038a0e86ff140c0fa437b86f610c41bf4c27920a118c2f48b95184d359e04f85248e230d4c3884b9188362e426b2c1490b960b6a6b1c38f0899358626385010a3d357e25e84f3092e147a6aec5d91671356e196807506c527064e0813b12a93566247849d0b39355e10781d28f73132c3f4417d8f7205f26aac45906fe2f1c2ed4bff8b7a1ca45ff4d398b9207d25cac4c5098e0fc23dcc491093a147a394c46b0e5116c6196836489af140c0f8448b813e1ee205fc0bf020d0ace69c85b083a7022405140b981722e520bec4c50b39020e15882b502fa135c245400d82660ba40af82d905b60a2c0e982b30106135c0064d5394ae290410389d89aa30cc41cf4c278d1a0c741f847cd88c61a341f8828b008a0ab23e3c46308991f0e2c38bfc81a3034401447b98f9a30dc3dc47bf843e028a1fac3f5070d1ece22887c30f7e1ecc3e383b3184e30de2de82e1186d353e2c38d429a9b14641be4d11828634445a64d4b81862e12688c169010a34423c3c3630f0e0d826a4cd4119be0d826a3c39b073e0ca41e84d458b9618d416d4d4385c61aa422c851917b11c863908bca9a8310b45c5480b8142202a5edc3b509d62f6c1fc80ba9a7f161c5be4d3d8a66313c5d7856a92830eec2998c4f175e2502627c533189d34ee21783c307bd2ed65da85b48e0b1af438249198c42246269cc71f0bb534de3c887cf02de1fc269ac3b507761e4251fc9e7186228fa5b6c2f70b9625ba562c2e1188d237645988d50a9e237255fc7fd0fb605bc3ce496f82922db24b3c98112ce08044b74a45948a296c56282bf15b1291655f8a510572291255fc2c505762afa699c7950fa605bc3fa4d318a2e15aa697c7c90fde05bc3c74d2d950a27841068a9e9a5702f466ac32d19a934a65428a8f07c22692693c32d00c534961b2835f1a4713045d945e38c46178a5d0ca6f15a60afc57947a987760ee41d387a88b5f313c5d7856c851f0a3c1a0448b9742122a1f9c5af07e616da157c3b509d60aba5bec455083613ac1848b7d0b6d1ca60a087288da7106c369473f81962dca39ec73d0e7e)))) (q (q (ReplayFast.packedGroup 6 0x34aa349c3a7189d0e5622483948d1f1064689458b8a1a35a2161c25705960b0c2c581f68d171094383468188ca1d42337c421190d17c604d8bd28bbf04d463b44278832109a2d6c2f717ed166e30e88648b3313245e7459780821a2a2c4c03f0b350bbe17788228b070f5c607456f877a0f043c84567917e080444f452f8c9e1a9a269c3db07b20a5a068caf30bb22cc2065c0cb01a111ae206806287cf1a9437a436784fa34c2193c2f70a710a8e25483670d1d05862cc812b1aee17c20aec285170d054634a83e682671b0c358815c81eb05443408028815b03d42df8465026611b41a2862110f60a8c2b7800d08f6312414d840305d220c43e887670eca20f41d088490b2e16443068141025e0c9429584e5182a02b440c41338bbe0b2434983370bbe03d41a184dd08ca16fc04d868b08d60ee464086e10dca1b9c35f86b70e0205c439c87350e6e1ccc3ea872107a6011c33784e90f8204cc2d185ad0daa15fc2c185890bee14442b3852b09a605843dd8d910a5e0c9a0b0c34303ae05845a546938bbe03d41a184dd059203d41a184510772320437186a916ee05c43e787d516fa344c18486ac8d172ecc66e8b988cdf01ec62e83611a560f143dd8d910fa517860a48cd681270a2c04981f28bbf003442643f3805e12d40d142a390f6100c48c4161812e052423285c505ee302416d82a303da2d941f98cdf02c116de096868c88b706140c182d4868704ac2cc8d77101903d622d80f50fb5057619283a3068503d622d87d101ea05722c0c2f716cd15b61d3885487d7131c26283ea891714cc2b6445b88b605c4431858110a1116e0b8815d0b6e122c0a4845f08b6178468f85a30cdd16de0b8815d068a003441e84eb08b617842c384290bbe1c3c2db45df8b7a161c22b82e30bbe0b846c6445b82ba14a41e383c90742116c21581710852003441e884909d60c940958b8e8cdf160441345e1801a212a0f1c19303c6087a245c58110610b260b887d083ab05042de82ef03aa0b8428a82c90d2e17821f2c4a10a410b1e02f86dc82bb0b1c3e8815d171a1a4a0aec2c709161f7c0ae82c709161a2c095894b0afe0f943ef448b858e057422c800d08420ee428984671a421b8c35482e3091604ac337894a82bb0b1c3e8815d0d270b1c00687d50d230ee42898d208d171f742c383e5813e1f2c3e287b70b7a168c17086de858f1a2c0b8800c82bb10545c6812b08c610b404f83e50d22056409f87df0f961edc3e285bd05c2168c09982ed0dbe05741634691882a10b404f868b07cb118c0958b8d08b200340b887b30b460ee42898adb08ce15fc37183f10d520f92345c171109919be2bf8d028cab014c014464b8836306a324c64b023518d622f8c3e8c63021c1b945b9861216e42f1c3a30df10e2e361838a8bbb1084612456d8ada2ebc1c545bb8292346a2dcc6c5083611541f14387870e11322dac7b918b9166e10981d2815307e42d0400d81ea0032053c0a7015115c62cb8591095102a605487bc81eb03d4158845f0c4215c45ef87ce8ae30ac42cd80f50c42117c3ea83370b7e17cc2fa8319098a15c4591459b977a03d22b8c1db09e515be04f857087eb10bc1e18474876f14441be43878b96351416d83798a1a0dca1a0c3a906f10c8e358834081eb0ac422f87db08b216043c08513076e0fd43ea83d30b0e03d400585e30fa60dac0548bff07de1f245b687ba81eb161c20d842f077609f42cd856f0d82192437e84e90bba14ac2dd8d1d0fa602a45fd838701ea0c1c19143f5876e0ac43ed85130b021e041dd84590b72002c2f187d306d602a41f787bb07ea2db43e443f58b6a1c7435f83f50e51178e68083b68b730eec22c82b10b361bf42ee852b0b760ad435d8725158a16e22ddc36906d61f4c1e18bec876f0ac43ed85130b021e041dd83b70f9d15be28983bb04fa166c37e856e876f0d743e187d4870b0edc1b583848b371aa428c8d431a9e0dec2bf8d0f0fa9160615887db08b2117c1a287cf0a2616043dd8d170fa61c2c3ea859b0b6a16e65c687c88b6b16f468c85da8b370dac1da85858e4e1af41be458185620d143e783b509d61f6c2898459013e002c13c856f0df61bf435f8d910fa60f1c2948bdd0fa915c631086770b96117c2fa84c50a461d4427e8435881218321fbc48d0a810c36217832907860d7a114c30304510ac615883f706190fe635482e317b10fde22f85cb085e0d140a4815b02de34740ac887b08ee1e746998115007a0e8422c851306d60df435a86b90d7e07746c88b910f161e5c5b683d50b410fce2e282db16de07b429143ef877609ec69e43e5860e0dea186c2b1061a34d41ae815b1a6e0524214845f07ca249c1f7430d82920d7422f809f02b2002c08a842905660c344238841104a1164611430d8a2e10a422f84eb076a2f6c42f882b08b2168c5dc8bb50e1e09e4354881b061a0df21f7c45509d630a405d8b7707f21c3c36743e582de1e5a1aec12b0ae10d665df8d8e868f0f0c194842f06ba34ea158c2b108be18842df8bbd053615fc159816f17be1e5c5be8790856718842df829b0b2e117c2fa84830806360a158c2b105650ad61dd851706f90ace214845f02b62afc1a288471ada217c22a8309076a13ac1a383f906821abc358809f0d521bfc00585170ade0ddc13c836b1042345c42c42b182b6) (q (ReplayFast.packedGroup 6 0x1bfa2b9c27b11410bfe01b82fe875311641d444b7896e15ca147c455051d1dc601b8a96896712cc3b840bf80e602fa37ec5610df91df6012877c8e9f07fc3a7439581ee3612027c4b7009d0de62208394812b02541bc4697812a1a5a345c3bd0d15054620d8150916f0e9c69e48a1815625022d7c3a70b5d0d9e1dd836687df02ac1f7477d804635fa3b4c45517ad0576038815c8ebf118c5d942ff89760bfa3adc04119be31c4600474f844a02046604749881605923a3c44d0816059a3a0c4b5195119fe09d89a687530ea446c447f81ce09fc33f8b410de62d2423f86c48e7b098465747138ffa1fdc2c387fa83c70a040f145838a7e273a060c2fb1889009e06080270b061dca013c7770e26341401380ad19d511ee22e847a8e2733cc060467188061c0a060c0c10ebd009e060875f0b061dcc01380c10ebe11b467788f10822188c3aa438b871619c2317c75507171044478402781821d043b4862f0e960eb43bb8017004e009400f8cf30e7a1d3c2d1838a8c5f03042c1874087fb00343be43ab949a28ec10389d28717187c210845308ce1b9435b830119121904325857f0e8e1d242168c7883332ebc39741338b0e1daa060c73912161cbc3bb8769093e128c253849b092603043a280ad0c2e33b430c8cf90ef61d8c2418c8308061dac38187670a5604ca060c7770eb604c42d182b7004e128c14b87130852242c397876908d2127c01283ab1b121d8c192819903ee030417d838b0c5e232c45b82b911810e2e24f84a3094e126c24988a083331da4485872f0eee10a4389875b0b460eac3b183251b1204c4234849f0946129c24d849307161d64060828505f609ac0cc83fd1143185c61a8cec87fb04c42d184290c5e338c45082c511950e2e3bb875b0b461da424f849b003e08840d6854107150eae3bb876919f21dcc67483ad033a114c677877a871714cc2348d890ec629cc51688d7064a0eac11a83fd07151c4e485872f0eee1da4180830309d213ac3b18cf900f61dcc6748363075a10b43b5875b19ce1b9435b87130ef633bc493c0ad0e89242e5dc8739124e0c1422e83d70b7e113400b801f1215249e3bb8017003e1dec2de861908be33f43b587670a26242c49386d297732ebc3b9490b82de242a5dac26701b12ebe0ba8738974f05cc3a241338612107431485e3027604ca2c1c5cb08be05242c14b998bd2147a38bc443082511d622e8474895b12b419e804e886f11a41b584370e2d2e4630c8d3e8eaf2454376c0e711c517be04286ed18c51786244875683b7076c0cd8b5b0bdd03d62f080f4971f09541444b8785f6312a5bfc25504a61aea5bbc2e502f116ae30b847887ef13f41fb86ea851f106418483a3064a0a3a16fc35b07a10b5e16b82de86471b0c2d583228d4f00c43534b6f942e25c411a8a3496a700f40ac40af846a013440080af0c8e19b228cc5bf08990c4e2608bee823b0f84259810b023a14641894b3f856e0a5a36ec33d0062145c36e404f806a013a591c35500f91936085864c95b7010418e868d17651c26292852308ca170c043457387c200d408585730e112afe2448bc8952f12ec188866302ed18a6314868e95272d7420948d986d63532365c5490ab22362314c6cb0d7e178a169c8f105f2172c31442d185a20b4a212c4250b0e307a52ec46502922e9c35749898256252a283c50706e5261e206835e8d4f12bc3534485829e172c17c82da800b135427c8237000911be5d88b9b1002121423748e79312239c19e8986921f298419e890e94b30cf44fe4a55897a147a50acb0514ae08dc51449cf85f6034c30a844708960e7c207816c8b37187c2cd470f86120dea1fcc4550a26192c2c383f90e1d122e055848a939b181413749bb81c224724a3c785001a1e4a048c09101b124fe5498a970a862a52485c1430e8a1d0c5bd463190ba0c24422434f8c621132046c08d0286035a19ac34f00b20cd240ac181030609ba176c8170fd60bb440a481982c6358a145c149059e0a2a3efc7df101b2d4c575854315d91f7e5778af70aae2bf23eec0f902c91f363e68c33186228d23e6c9dd13ea07fc4e644ed9aba2cfa17fcc0705fd109e184842687cf0f9c27647cb85ca2d223e2c5bf08ca050c43d862107fe100c202860d1a162e123e1c40308f11ef60938d10883f107c1d98ac50f6f069464047b391e20be42e5840b0c53104435d8d0b0c29180658089f90406295a239c10304aa31441c8847318c60f3430086288f0f2f0c237477186ea0cec17f476d83f2148a3a8cd050ee51cde65f81a28af715442b2855b165d00ce01b8033137515d62ba857b05591bee25c8033034518b601886fb00d9068625881a2800b068400281de8b1b0f244a3452f80a6318a08ec10b07c215cc08e862d0b190c4e08e852f06251cce085811a8e531e1c1e847258f56336c3eb4715926e0cf4574470b804a005c05147078046005405146ff806e196c35281770a2e0bfa1b7c36f073d1bf62a7855916851bee6658176833b10840ce40bf878a02fa37cc08f03ed015e02b81ac8deb023c0f746df8dbe2acc2a68aaa8dbf154c2a78b2c8dbb12bc0bc82ff0d4a199a1c3c5cb070d1b1e6858c0c8d8b013411581a08d77050c0b446b18b7e117431085f283e3142c0f846af88ca33d2356c5cb0c191a9e19e82fe8d2f14340f9469580f6) (ReplayFast.packedGroup 6 0xed43d340c181822f0442640c1819e030442640cf8d762d3462885828183050c060881d07a20e844648bcb019210a406783f8885316fc232881887f31dbc3b9882d10c2218c3eb85a308522ee422c8c5707f215fc2db885a97970f441948143130a05941788c9f145208ac11a8a910c86295a5e0caf3177b0eec3cc47af879e2bcc3d487ae8c632ba45d78bd902de18c45e0879a8c630034056879288fb11f45eb8bbd0c622f2c056884e97b31f4400687d8977b11746418bdf06322ef25ebc2ef0b731fe40568b50844f088c11282270b71162e281858b10f207da5e9c00514511ec6292881316011ebe3d383cf10da0ec457947ad8f5e1ec418487ac88fb2f2c23e8bcf90c62ee46b38b0097970bbc6418bcb17c22eec5de4bcb978618c66418be117762ba4006863097871f440b787928f431e841e68af288fb11f46418bbb17822ba40568bae978311f46418bbb15d22114427830910b92ef65d78ae8952f1fcc28987fc90df162c5e0481390262a5c4374bb98a262132409c5150a26204a5dac0ad0f552ebe66287f2974b20d441c8587107522460fc8b650bee34e43e647e18a2a145c3f045e38a2a145c4284233846628d22dccb051122261208ec02f00de332c10a4035806a0472191c5b90646178a1a6c34d09e5122e1d884eb09152dde25d81a296eb0e5c63a4311895e0c4207ec0fd18a11bd637a8c388ce318843384215805e0852403c4bf100d12ce01884b28e23010438843f98c320fe2384c0990e112dce22d87bc815f02040574a5d8b9e2972212c3a308490b4e17d8538829f053c1694b678ce618522e3c303060a0e7a29cc5c70a712d262be84e487d70f541f58baa968f0e6401340b7804e02da5a0c46917c916462c88d0c81770c941d180ba8b07104438240c785f605ac0a58027018d05ae17d858301a610440b547058c261c1430a4add8e06146c59b454185f22d9a24cc4990a81139629f802709c90e2605583888a8312742a04ac18a7e16b23e1c43d0f851c162df862286cf33240e842b586ce1c1415a448b864a122a54bc517001529ce6a383ce85b3111c22482d8891709ec245439f873e009a4ebc2f90b96050c22f8b4d07161aec2058d0a87270254166409180be101c22683930121272e21f82dc833b168c0ce43ab8756275c10089ca93af275c4f84a39840228e251fc9150402241a4cfc9a503f6267a4ebc3ab03fa278a4e5ca4d03f62a1a14acd5313960a5454849cb985607f44f4439786060c141cb80268f9b1f3451f89cb03fa082c4eb49cb93ce08144e54a3f8f9a30cc1068a3e945b0a4c5a349cf8112250e43e8d390be921a622a8868925300dc25d87368b8311842e0858f0be505361158a12818f031c0a6470f876a1c3a455c42108cd1da61b587688a0b123428246e98a7a169c2d646718ce21ba2392cbe1079918260648b7285e3111c304839e85df1c94455817502de1fe2176c2ed05de0bac17887ee85df0bbc3f646c788121b1a46dc14316ba2fac342429b8ae22efc14d48ab8e4a1e640b887849153023c06c48a787220f32452c069016632f23f3c0f918c51f963f2881c8ad31c042b444818bb212023f2c61f103d13760138c610a8110763f284dd082e10743f347b78c3a1eda451c92912120b1449245c78b8e17242728c68914313443c345d3926a24dc2e9893091372b7444d8ac0913f06040c1826c91370b1452b47b787721edc623489987d6147a0d2c1a50bb522461488a28910b08d411d8a24910713246364873878e30b237ac25d0de9201e1ec83d50b391d1e2ec88da8de3089c65d419b8336221434cc2a50de112e644e822d0d31066e0cd81c90336226c3a388a3096212e40fc8187043e273c17385d1100e220c32a84950942147a403c19b0972061c10f89cf0e8e228c44c8a2d0cb22ec436281b911211b1626886c48e8f073c0cd46f1888a201a0cdc873005e061c3a38899145a198431e86f10336228c454890b11060744450854f114d066e44c819b005e28b4330863d0376224402580ed00d9066e19b8899113e229c26c819b0972061c10f489f805e28b432c8bb1114a22761168cbc8de30f5444f8563114622ac19b833b0de22272455c0f1005e28b4330863d00da012c452c1bb11211d1e43984b903960a0414381b3114622440258747113e155c4a14747915600bc51686610c7a12e410d88a5115211142218441087201b42a180e1114e220c1c886050e8e036a455c4b9115615544a14a2d897207e42fc4943843622924a0cb77034522a61ea8940897328b40d988910396228c5398873115212e401781a30cb22ec40bc82210cc218f4025828901be040c4a1806c94e7072451648a99152111421c8b9c945b226444d82070015273e1ea803719be22724a4c0e100d910d6221843492870cfc44f4941866e0cf45dd889c92170124071806c88ff08ac23f465580720f5c1ed80850ca923c6478888d040a2212478c20d0402229246cc3ff0899191e65c866d0c8e02c23e3c3d50f8d21a620c8b748f3f1e7c1dd83b90f451e7e3cf83c110d10e4e2038393089913e604780d4859f13e411b8cbd174a077a166c2cf0599235e46b8aaf0aaa2ad246bc5450a962ab2465c0671285230619e89488eb31d6413d872e86230cf418842e785ce2d22450c08501f60e4402e8bb4864f172c19346ff8976))) (q (ReplayFast.packedGroup 6 0x1be035807f013e01bc5798a910162197410c40b195e6068c548407f80d601bc5798a91007201fc0e980a3052a02144c280eb07721e2203fc06b00de2bcc4fc8a91043207e42b7833706ae0b04574406f93f22a4401c851108da0e84080810503a6028c52b829500fe02140378985160a089437583d10a4a324419b80b0820b11b408083a10a2207e410b8a5700de2c1462883d1130a0cdc1aa8225010202c6574817b0ee20bfc32c844f19ce2e6c37181df0d5213ec1be406f85be153c57d406b9192041410d806b007e070c2648afb0dd62c14037854d15e501be10d8103029d01ae082893713f200bc0378af300d62bec19f84b10162037c07c89850092334403640b180d601bc57981050436232438587070ade0d8402084c70eb61d7c2d0832b09fe2efc293406b80de2bcc49b89f9005e041410d88c9097a0c8437581891ae208e42328b05072e14045d48a57028a05544db80ef02761e0c07c8bc9130a0e6c02383830476020443380b1066e191431d806a80df27e4082821b08da040c1e883cf0642119403786eb098a1a6a037c937005e0cdc19488c904220c84232806f15f6086c1ad84c519222c1c2f98ae9088e351c04280a3007a26dc1b6c6fb0cc612b21adc32108ca086c4648523175202ce0a182ee80df086c46484bd0dd606245828ba902aa06dc4db8a29142a04ec0258cbd016601ba082c1050992087454881c506b62bea11ac8c9029f1c2405141059522041404f814f15e60864082809f029e2a4425e8af30dd6068a0a7c0df126e2a4407d8985029e2bec11a84c706b71bac2db423593f224dc0248a91005e2ba438a890b0c5a18dc14a8bb10d8a153c51481911609053e4fc8a91097a1c4429186eb15d2140c58284bb14ae0a546618caa820b24dc548810515e6053c10cc56315f5053e54889f9097a08640a78337097a2bcc07884ef046a1bac64d80a105822ba41808bb30b822d641dc873085830ee417f423595e6068e2a98b04820b24dc54889f9005e11b40828afb09620f4419b81a3005e198431e890b0a9e26146288b04820b27e454884bd020a053e0fc847c820b1c4457484bb08da0f4419b83a1005e1444654877105fe1964330844f19ce2ec45cd863d0dc6242c354898506fa31441b68b050de2227452b8a2904b2307207ec0c101fa08d40e089f9160211b408282c1020a2bcc01c80ff1aae295c101833706ea053c57442c195e603fc2b74105807203fc6ab8a5704060b0457d810506aa2ba426b862e85830d6c082423596022a4407e823502020b0211acb01152203f4060823507f20b021bac37505fd0fe61ad85ee846b18c410cc56f15e503f606080fd07f2070c0bf8937160211b42b6821902060d841808651085a16c42f842199602070c57d8219007e355c0518a57010a13dc4c285c9035e28a411a86dd15d2133401f875f0146051c36c81588b9306bc4508a288adb172406f810301f22bcc4c280490ad9172610c803f014602144c2804907a22bcc072856c87f30fe407e456d808a15b45748031194612ca1fcca91160207142f740fd926e2c0406089f901fa2a442e483f88bdf156457d45c9858200bc10487410cc218f419b890b130a11b407d8c510a922c121fcc937018203f406089f915222c04104874107f219645cd846d0b92295c3a7898501f60f422e4ca9104121d0432d867d0b92037c04f827f0a9208846478b048b9318c406043f995222c04160c55d15e503f658089f901fa080c52b81f9126e0fe41608af30206355c0208ae9066e02240c68b050512091c1218985145232e437f866685830cdc1018a57011207e40c68b05005e0e841608985009203940368637176232e42a18a29036e2bea160c089031a03e416082470a1a2fb42f743f988da0fe4579810307a10fe6044818d160a151c58040fd93f224dc017846d0b922bcc081874107f21984388863d15f61cfc19b8543160a03f44c2804912911cfe579863188da0f421fccae915e6040c236893707a20cdc1fc8afb0e7e18b402486308e7f2bcc23680e10c63261407e862f8a862c121fcc1770cc218f4017862f0c5a012c1fc462f87f2012c0ba806e8b9327e42e48ae9074224dc01787410cc218f41e0862f0982155c57d462f808224dc5f78bb3066e10b403680470092012c4c28a29036e09341ef87e68b9327e425a8937005e301c25944d781fa06d44c28a2908de19640bb42118422361c3408c8509ae1cfc1bf45b78a9e2c12082c10507a1160e2638bee8adb0cfc19d8afb06262ba223ec5230a060a521fcc1b71451053e0e6835515f6155c57940c187f203040a78be119062eec318414f88be23240a743f9818218bc06083f9013e0bba214c84d10b60c2442143f991921a043d842f183f2028a113c2f10c1906b62d381ac818311f4060814308be056401e8483080a059404283fb01f6028c21788a7160a2d3446487a11032034c40489370b921be452b822707f22a42113c0ed044e1e2a1fcc1f90432086c4fc8b010e82150c32c8afb17622e6c0db8bd2818303041fc842915e5122664e886b076a21b2214c56d10990fe606087af08fa009c3b78b80818311f406084891a96030c207813508520fe41cc442988760c14223809f17921ec46b885f487f311f406080c3028605a46a58411081e2324178860d071a11342328bce819f) (q (ReplayFast.packedGroup 6 0x20bc1848830815f057c057428b8b96052460482dd05ee0a2a0d2c417089e06922b7c5a30c81130e13b84c30aa115b6300856d141e08144ec456d8402083453c455b8dbe2aec59e8563166515362a68aa3155a151c557454d8ab6155c2a68ab48ab7178455245519656154c2ae8b348987153c2b18b2e88c315442ad8b3481bb08144af40c58986037205bc0c5016d033e2b6856f019e1e8a1acc46106b10b6e0a482da834b144c0d28c7e8d6b21bc0fb46ad8aae2a222eec4510bb910de1e984368d43248c07388ec8d372b1c15f8a5e8baf175c4aa41a3966e1d4a07ac45b0b96068c51680f48347009c06281a28cbb1c5c30a41a38926068a04fc3c1013d192e58782bb14dd17862a18aa683b3076416743e985f20fa22efc1a904b62d9a1f4c38b07d21212213c455084d0c8e1d18322807700ec59143038606177a2b6c0df0ad916961ed85a48a73096429c44dd849a13722e7c10101ee0c0c2f042d78b9e0b5a037c06f1521191630b806e8c7f0a14635463b93562a7c1f08ab68c671e74431862b82ea1f6a307c61900190c8e1848419064a0c8a2f7c3090f9d171e1b5832507461b5435a83768b4f120c2028b8501f60fea22bc58708ae192c38f8c648583115c160425184a20a22051c0a30b4202142058b848b372ed43ec455f96ba2d32297c9bb12e9136e2478c6e89af040c1444489928e1e6a206cbc30fe504f61df84eb00ce04f436743e9994a317a1d9c279116d0ea60a187b286572b145e383a885831164425429197b21eaa133c45f169a101423b41ad88be1cac23b40f1873a0e6c200843b08ed027e1dc879280d701ac037c225013e03c4037805d0b7e0a440d6424b99de236a075c4d709b5027e078806f04c6099c316406f80de06e4078406f80de027c2cd863b013e08e42b2406f80de03c4127824b0c5901be11280f101d6027c0c0859b0b7e00e403785c7086a1724206406f8b7e13f41f4806e81d7027c07881810b36159407583cf0a7e171c2e4862a813f03c404f810305820a142cd8303050e060419084350c5a026c04b868102da0bf2160c09f050e166c1608320862318fc1d983a5107d09d648481fb11ed03ce0188310813f027c07881bb04e9027e2cd809f1acd01be27081810a7e01ba04fc09f0582166a078c2250b3603c4079821b058316fc232894d0be509ae07b852e844714fc0138183065503ce2cd80f104d6307424485bf0b4e157c3f2856501e60e5423281431a1622544568223033503ce2cd8c1d01e60b022afc59b0bde09ae244859b01e213f42df85990a7e157c0e8826b04d20214029860f195a119404686c684d7166c0e8826b0c63085c18e455f81e214fc244859b09fa16fc25e865d042e09ac13480850c1e10444fd8b4d01ad09ae318826a8913169c24480f10abe166a2d3c59b01e2169c1e78c510a7e17be60e85ee8b4f166c07884fd0b3204042af81d085830b0454345a588ca051422645658f32187c3cd455f813e197226dcaeb125a0cf456f4489891215942af8a8889132a1c2b08aea8707219c244430386060c145a340f18b3603c428181830c5a0e0c047825d090e18cc35685a50b4e089428e8cec8707166c07882250b8e060c2e4887d0a06148c26286768033006460c436788ca33c218ec08916ad09d626d836681e30e0c18e827501ee03c21b3ca8d0a962a2218ec31d04ea08942df846506cd136e2a8856115ed0c760e2831c881b11942d0431d870609d42cd80f1044a03ec07b84350b7e1c0c0e8888308061044206831d09b518fe42183a310a90e0e11285bf0d9a09d407884650be60bbc0b18b9c863b0d7c4828cde81e703cc18e427584ea0a141c187e484eb09d42cd863b84360a2213ac27504a218b636682248c5729cc316843b088e18aa13ac2750c630bec177462d8a461404539438381f20e0a078c0f104de1f922f7c0f10fc9172628e8adc85ff2a1419e8a8881d703ac17f891488d71044235423984721d5a17fc2ff150d08e611c80e112e1170619b83d080ab015437740f181e22dba2dbcaf50a8a2bda0d1c4a3060a13940d145b18a96155457e459b80d6138c112456d877e1e7a1d7c3bb075d14e602e88a88a4f031c17744fb93ee080c52944dd80ba1f9a26bc4d715c20cfc49543af909a0ebc42444d786720cec497447d88fa2bd2266c8f71262080c484437586ea2bb2074c0e101d2000a256c403130d0d6e1ad8a2288fb27cc1018a4e87f3258c101896c873f3564156438387062894509823b12d10e0e1c18885046e260a1c1ca53047e25b21bec9ef0406292a1baca4d040627c21adc9c90406284a195c25f0a710c76077891485ff03944b842df8f3618643ce42c1949a088c51042258b36218430c886282db2d745c2414d96ba05b2078c0f112da088c4b440f1844a0532075c0f1125a03ac471400597360012132c79d0f36186c3cc423981da1bb211ac20915e9086619b83cc842303cc57641df845a32da0d6c1ad0c19068e181839e82f7150c544414f866e0c72082c547151903c607880e312f9035606f80d481fb1a8431f80ef00d9030607c8b8e80ff0924284807e816300dc39b407f841e304a037c26509b901ae06080fd119201bc10d806b007203fc051808b028e0c84232851880df01ac548806f038e2bec03f81010ac62bca03fc06b00de087426480390469) (ReplayFast.packedGroup 6 0x14c6200840500c50fe60a4853081bb259c1fc820d01b91efe180837586ea1efc102820d13a51efe53482011409184e479820511fd037606e89668c23184c3e186108e1f131437545a994ee2bf41008a0c88fb12a401944698ce2149437584c50d610ec634b82cd00410a361d8847c83e30a342d4846880431a5c0f8887903dd004e010801305e108ce1198a828d1f0254639821e8c3b1a3c5e8870e834b18740d240f585ee03d2316c6170c591dce64b821e8af715ec3b9463f817a18fa3b4c3a30ed11dee0c0877a8d9f060c36747bd830a15e41eb47b58b06337c2168b8b0a49171e1f2844c88d311a42e347b3887a272a290c49502fe128429087cc8f631f1442347af90221e5a3d4cd150f2d1e9e51f88f48f4b066c3d281fd040a22ca3d2c8ad03fe23123c4c789122d1dde471820511c11d1e2ce82ac8cc7018c01445d786720cfc486820111f117562ea8887111a082c44445d58baa081c10688b28bab231410488ac888723c40cd88c504062222220c44308821ddc3a388c28ba7174c2ea85d712b517562ea85d912ad013e331804e8f471e8c5524127824e048c01447a18f4a1e9c3d088f48f4f082410588f68f4b247447f820712611e8e10689e28f43083448a479f840e27fa3c4c20711f11e0e10389fc803f048c093801e8eff0a5c156477b810a0174014477791aa1132367c4d90d9d0e361c685068ee71dcc2a9855d16851dce598854916651dc63cb879106121e4a3b5c3fd0c2900ae02e802a8ecf0ed44214763800a196204fc09f0eb70ee45de409f813e21323acc48d0b591d5e12382450d750b26164884c8ea7044c014412982520f54096816d00be1a1216dc5c505b51bb628481f48aa315443768a9503fa296a376c20b0dd9154656c8a4903fe2a0a2a6c67302c9130e2a684c30ab215423a8c2a505321c620f4c1e90d0302841cb41f983f21a0233bc1f90ced16860fc85a08e9f07e44a144d783f235ea1f4c1f909ad028e0fc80a2878307e41f4435983f20f02145c1f90515002e1ac800a8e9b3134005474b83f22fa2128c1f904a11d160fc8ce0863b07e418e40c183f203023a0c1f9102517262e4800a890f07e4243473f83f2273a049c1f901251cee0fc8cce86ff07e41bf43f783f20fda0c4c1f903111bae0fc86ea8e7307e43da473183f22e3a397c1f91a7107c60fc81f08d2f07e434b470783f21c1a0f1c1e300151cae0fc8c428e4307e46b841d383f2074a251c4a300151c7e0fc8c8e831b07e40c6471783f2329237ac1f90de91a8e0fc86a2832307e40c8471583f22cea2e6c1f90b99146e28d800a843b087400542138426002a10dc21b0015085e10b800a81430284005420f841e002a0f3c1e7001507960f2800a8327064c00541ef83f207ba144c1f905110a0e141800a8a4b07e429241f583f207d20f9c1f903e5147628e800a8a4307e429046db83f21b6a143c28700150a06140800a813b027400541e983d2002a2cacc910b2a33fa05cc0b916e91c2e01c803d126204ec4d946ff8952315233bc6770d5e131437584350d011bc60cd86f103fa07ec44446f1915a080444346ef9122022410f45a1807a1682376c205146d00165d880048dbf191458046d982ae35ba36acaed13e2082454346cf8a120f5a00bc017157d1b1e00b8b6086b3005c1ac40cb802e032a343c01718f9068e00b81a28bbf005c2ef4685802e2a4a0b6c01702d9053600b814c85a7005c16945c9802e172214dc0170535033600b80cc80ef005c03b40b9802e02e22b8c0170ae119ce00b8b5c864f005c19345f1802e2f322f0c01716e5157e00b8bc88107005c04142a3802e0a8a291c0170e4113ce00b8c668953005c3de412d802e04b2253c0170d09128e00b880a893f005c2f840b5802e02d224dc0171701124e00b8c02891b005c59b43fd802e19ca1f2c01716f50f5e00b84a88053005c01443c1892a0f921d8c3b11412080453843b1841a08144ea4235876227cc11a8a8887630ec4103820d15590ec6504820b13c90eb60fe88f2872f005c2af43058a2a0c121a3c88b08990c1628b87fe86031ea418083ad07621e9a180c7a90f4a0f0443642e794f228c411b8b42835b03e408181ac84ab236423b421f843e1f34005419985c21eda04cc099001504ce4b7800a8067117c6294027891a31ea012cb6d0015007e00b8183182d005e00b8cfd0ee6066400f8017004e341c67e84051a9600ca00fc017093e128c253849b092633f46764017803e1dec00b81330eed005e3b383fd07ae124c00f849f0a3e0b9c0138301002e0c140128cf9061a0f0c5b48347072e095413081c70f7d0ff6249801f093e147c17384a30b3a009c18083d70a2633e418683470eb2073455b43d78eee1dac5c8876285cf007c3bd87770ed6161c3b387510946124c2ce849f0a3e188c343403387ae0b9a00fc01f19de00cc3a280ad0eed0f5e493873b0e9900ce0198cef0bc10b9e3bf83fd0e9500ce00f8027006614fc3384033804e1884624875908ba16fc2fa849f0926148c0fc807d093613cc1eb8305089a1744180821d043605544f48ab3152200cc25882e680fb11741fa401f8ece185c013849f0946129c24d849319da11741fa84f31892005c00f807d06021ddc3b587630e721cbc27583091195190619c893c8c0308344f445e18e5e2e9c3b9444f906a))))) (q (q (q (ReplayFast.packedGroup 6 0x18c27e81fd066207e20fec4fd06de07e633883ca80c7075c11482fd03621854031416188ca2ea400881610206146c28186990de105862328159007a1404008851b09fa1d2c3388a7280232de400840cf82aa0952052c0f901fe14c2008c51b09fe128423280a50be2050c3a280a30022129a052c2ef019e350466f84ff0a02169427e8bed0a361284288809b012e157c03d822902ba35241af83ff06ce0b8c0e58107014a2d4405687eb05920ecc3fa40cf8a02146c27e84ff0942123c23285830b4a02e40678187007e05843228af315be22fc2f4870917521b64054823b15e201dc0a189af07c2001c09d87e282c3033c01f8187094213f427f85010a36140c2d280b90b0611940b08273088a050c0a3814907ca02a403b834302ba001c17181f914de29844d085e902760c0c53641f9894213fc27e80cf08ca146c28185010b4a02e41398143029200fc22280a907ca05741718187028e01dc00381610686160c0fe81f90bd206fc4d38a9b155219fc181c3e10d661eb20fcc1f915550b8e17e862c84e71a645d441618a0213fc34c86d8819f128427e84ff0a02146c28185a501721194067816102aa0b8c36c4161819e128427e84ff0a02146c28185a50172160c24e82730c2e058426d8677052e0c0c535854b14cd0c0e10089fd089e27aa139c0cf094213f427f8501091e146c28185a50172127423280f50bd209cc3f082e3868e08040cd4273855a052414b40cf894213f427f85010b4a02e424e864515e622fc2f483670db21dfa05cc0b90136033a05cc3830172033a11dc3d50db20fc20fccd8d0a4a11942f980f90206263453788d3166603d40fc823b05422e8440b40f5940e2bcc1008a6e81871c7c2b640b58eea218442782e3013602d41d083a5018502d61718775013602d42f8886510c2050c408885d109e03d41398ce685c721843cd81750fb109ce37182e305f2363456288388187215c6a580c3060503de5a880f58eea218411285f10fb205d42b240f181fe04040f485cf01e203d41fd884d0ff2218c3078b5081eb03c431180ff1b1a071c10f834509b603d2078c0ff03d2173c6c681c7043e025c23286a7095e185c2dc8d8d012e071c07f85d5043e1b6c08080f7068a2d6c26d84df09b2135c13980f10725008621f844502920082436c03d05e117be14b849d03e910a65d7842902e217bc650486b8ce63422417c039010a20ba230c8d70ac2118237ec6fd167a2ce42a48ab2845f08bc0af87ea90cf363417741a38a12068a37ec6fd1572150c2ac8aba8f87270c4e28543137d1e8e24a84a10a3e07a23ccc40317e91dde4d589a5041a264a3b3c04103a51d6e4cc89a3040226d23acca59000d1906290893b16120cf458645218a4224e419f8b0a8a430cec320439b8306148207ac08903e6135c07a82a5053230fc17b8b9281eb02241cd81f3063a135c080803902ba03d2285c15d024d0e6e286850b063a03fc2ea80f70db21424286818309e60e6c0ac46f78e2a1f0a2d6c4030b591b2e46e86cb1162150c45a439b88be0c74080807b03320e6c1c146f590221942377c1fd12251ab6377855d0d591bbe5758559150d1b565458af50a9e2bf227cc0f704ba014c27c468d80ba35e22abc5570ac62a2a32acb4d0d760f0420886f48af7172c39744af88ca1bba211c93f084615642a48b128847108c588445788ae1fda233c41318f20d2437b44579942216a229c3b90ecd108e2a78b1687cf1a1c0b64035827600d2066c673019903ce19e84af07ce03ca111c2230c190f4612e82610e090ede2bd8ab91576151c555431186220b2616487f284cb1f6430c87da83d305fc0c1821e83331b543d1820b040e2812065c79b01961e3c3c685a30c8a0bbc0a184570f5d032e39681e905dd031e27e848c8123032c6a88028801f027c232800f05de050c3c0872d018e16fc3c68199013205b43c9875b012209941ff83db07aa19543438597079e23341af877084cb1e64228875b0b7e108c22683690f3615942d1866f18fe15fc37185f70d520eda0ccc4650b7e028a007c7930f020bbc008800f0e5a050c0cc84a70f3906663cc84230f3202841e081990f1d03465aa878c813f09943ce879901a215fc04f40d184ca03443cc879d013f114c21083d1013e119a1e8c6e50d6e2f143c640d18c4609943ce85870f2e04ac231868d1aea033c1e880d08e9f05645fc83e4850707d414181f68e8f188467b472585ee3592357c03f0e95184e2e2872e899b1334309820d0402244a2d4c97f12d21ddc36e897a83db060c0f68758894b0614252874689f713ec2d446a788ca1abc3a746118fda05cc41644018cce1a9428b86a6844f0fec392810308be18441288be108f20f342008403044d1c9608183e90a7e1c92424c773107f142427e821e8f53161c3d441e9890a0be41e081e884970264050824a905f014c0144055888a01541f2444f857e113a40cc0990051204e47e820112210eb63d382070759202e40c8813101604ec1d6c3ad11e9206640c882f0276267a417ca3f03f6242240cc995027623da409c20704022672405c99303fa26423f0c74117521db23a0c5ed0a490c1618287e102e21d0230ac4110c2920260428d468f7f0f3c3df47ff92a224bc10289108fcb0e841808b6b019d1f36501820d16511f0e397844c8cc7102c20383db0cc5) (ReplayFast.packedGroup 6 0xd744208845006604544128c3d0f61085642286190f61033617a845b05ea05243a68293014202640664211814220620f8c62108e9077e543891506762a120e6c3ab147a0cfc1d680ea838f05246be41bd89ae087a0d5c1ab04de139c1978cb483570ccc0d584e6836b050c0a641a387ca1d4a0cfc25b043d04c614286da81e724740798a9e81ef04c430f80f68263089423286170b7e138c2f984c50262067c3758866833f089423286170b7e17cc27184c50ede18340b0848c8263089423286170b7e17cc27184c50ede050c098819f09fa14ec14d419f886a18345d4848c82631dbc30b822508ca16fc2f984e3098a0b4c40e882d033e20dc17588610b46213432288550a6617c43eb8565026209ec05586930d861b2434486790481067e2a082f9034612120c7c5690da1062e1b58388820f1ecc61f406f80de0346068810713f10346068843080df01bc0688ab882c72594106898a82bf00ec3178afa829716c42db4107841200ea078c0f10dde2472078c2050416241a071c4610df903461058600819725d4102896a81632bac5338201140502be0578a6504022802057c20d040a274204ec5bf0c4208ec338408f85d20b54176406983a600f45a5406587460dac19283d308aa0c240f840578466285a026c45f0e8d00ee02b804d00761e0422f87470f361e7430c80650afe10cc39186b701a1019601d804d00ae1ea457f403b8dbe013401d8afd00ae181439682ef0dfe032c319404d809a2a2c032803b15fa01a4047805718a1023e0268a8b00ca01a40268a8b03d200ec57e8391011e00cc25480ed04d209ac498408f80d200ec57e8391009a2a2c02b8085195a03b44984069809a0844545406581ce2602026c04d039224c2026c03b15fa015c46280ef01c22bb44c08c51114e11cc5f0403b809a00ec2958068809b06fc01dc0af043e01940268057118a02c4078803b1446023c050877a811f14e41c7868d02960b0c04781570e3100ee07880b1009a0274498803b072902760578a8b00ca27d444e82e5013900ee05780b101e201340f48a8b01c62b6411684d5043e01944fa8057118a014c417826b07020e3c047803b02ae2b8c38c81770596196437c86ab09ea14d2071c2e901c624c4417814b072903c605880af043e013412c8a231516038c498852b039e1b52071c0ed097102c605789f500ae01340628ae3006e087c54586a30e960c74511870b126203b4139408f811e058c16686b4815f02bc058893100ca27d4071809d041e196452880050366288a071c057051102be4fa80b1126200bc032804d00ae08841268a23197a199c32d809d015e0316020874a816302c40268057018a021401c82f0818b27d4258818b0cb206d45118005041e2942036c02f000a19642fc406580da2a2c0e5880c809b0194545804d00d902be5bb8ae2809b2604032804d126227d4017821f00ae03143b38ae3097602bc0328a8b0a9e06ec57a40c59516038c118809d0cb619f413f409d842a05dc57a871115c501360328a8b009a01b62a98aec809b0194295809d00ca087c545898113ea14ac02b8a23009a077c333865b00da05dc57187110da901b63b3892915c501964c08065126201b41078a51033e19d437981b501e102c60e68af480db14ac032893100da07343ef406d80ca24c44c089f500ae073457a81b50962288c3a2803b01622b8a032c065130224c407089f5130201b40178057039606cc57a8a2309620a243e58cb880db00bc024852b00ae088414081cb03662bd43ef8a2302f219b431e806d066e0cf4571876714a20f340408381009a08fc323405780ae06fc06240f19972288a062c9f500ae03fc498802f018a2604024810315da037c142828703961f7c0d9871f15ea288c52884d1067e063c400409d837a1b5202bc09d13ea015c36a8afd1516154c576871115c612ec0808931005e03144c081bb015f1cdc511409d80ae01a60e286d480af015c03481b11445015e0348a2309c2087c12d805700d2288c10f8191011220fc12d81f7013a2d8c54581e9018a26044358107045e0f1c56c86050dbd01a654580c5130202bc03480f113ea11fc017803712620d5c57140f180d203144c08a8b0456037c1098a5108de1a0a034c0af018a26040348931038e087c41f84d70e3e04045ea825f15da2b640af807b0fe20ef40784069815e03144c0804d01be231403281070e222b8c018827900d204ec4d981c5043e02241c680890af61b6213cc0af018a2604545822b0c6e1a740e2821f107e135c13c871e85c712fc3de40af818a26045458af501be0b8c52884d1015e2b642b0860516010b8e57a8a8b0112142406289810d8a2ec433d866b0d3e08ac06f827f0e3e07d413cc25f056e2b640af82f2818b03ec0624273809608b445240c595da03e4545855315fa0de4062827303d2231431186050bfa0d9c37f85a515b21cf42af863f05d9031657680f90aae2bd4545855315fa0d14062821f0e2e3632139c3fb0dbd095602286510f320c7a11dc45d0c4e1c3c3a3422985ee116c19341fd807a074c093850b0202045a0fcc6f10b4105860b08063028613f433882ee80c7140c00881010206146c0b0815500c6202c25081450abe05240a184fd03af075c17682fd13be09e43dd4063894205840a2855f002203ec080809b0292051c0a184fd09fe)) (q (ReplayFast.packedGroup 6 0x35ac3da8529044601aa00bc0170f6a005c0908191097a06c41ff840705be075e1b180ac8363005c0908191099212f40d8806b0186359c2f2872109360bcc04b809b03be02b41e28c5d18e60fe40e282eb0db21a5440583f703ad077e00b8121032212f426482cd038a08fc1618a3d03f607d20e2c191097a13243908d67183a045c29141b1802e04840c884c50d62359a0c8c0631acd048600782e503fe2a1400b811b1512277448a852502c21db42628a8f02420bc401e836d1349048600780850471046e25e81098eda04160b08524802f041400b82e4820b005c00787a101da04140dd803b043e04140c88a8d0a8608d2082c017043e1d9c08280ad059a1e8450b808910da003c0568067134a2774017821f00760fcc32c865f1762193c0908733023634a453e8109097e15e43678a8d197a088411e86d713d904163d08a17009600ec4ee802f002e087c044833705e200f44d283f30cc218f46454017802e077c0d88045038a030a00bc1df00760c0c04b81e9068a041435684d909e2088c1fe8623061e141c2d2801705fd0c3e26c81e90a6e15c2181c34500d506c605687a1033206c419f831304690bfe28b82c883bf07a424d803b0bc6145c02682c883631e8401d81b103bd0bce22e85ed00d50bae23285c685bf21dc45e833d11850b162c6806a842b184c2fb41ff81be03b443b81ff0a4a058410a876d10fa132411f41ff80761e840ff803f03a6242210ec3f5015906fe11083e880af015c0794001837e0002109c5e3007505ee29287410bca02a202bc5431266289436e8ae480030b7c17581d10426087401d817b05e624545448a17146a012c26884f70f0e25c43028057150605e4333866d174618f4660830f00020b1453e829f134a229c19b8c8a85e70b7c17581d1043a00ec007855901da24ba175c1d105cb003c357823885bf040c0e88d8d02060b7c01d82a5054e203c2f142df9ace220c031417b82f62a342ac8af6859b0bfc48a42c3949e0cf452542b381de003a14dc81d0f7605c43f5427f89a23162111c623041316fc3124105841215740824209950e152457741f5867a27ba0d6c1ad136106c60cc8209067627ba0d6cae107c22be20d5c7d10a261f6a0cac7650a261de20a3c46d059103ee294880281e724bc070897e80c73634031876c8023131c6c68d6700221db205bca8715120ce45424047854e00ec01f808902b20bc404f845f08c611940238cd904f22d4417089c10b0e20d2023c15908c6117c14c803f01120bc404f8651056e02dc328808905e20b240238428816f25145928acb027600b43268bb70e65011e0e2808918ba0d840d180fb0362349a01ac1c5028e00fc0a481f5091e00840f483e5034e051437680470442050c2258445087e17bc15282a7015202dc56d85311ab602b423582230c2e065401a820b01e626f40d5895081e703cc19e89b9035704ec2cd40f38a9e254a01ac035035603cc658891f1542100455a40f3899e150c275863b01e506ae480833d143100d65588a7f123626a454e80351559065601d80f902f715240bd40f992662b9419e8af681d705240a28143089611240f4821f032a065c1f280f901d6069c14c82a7169215f4137850f016e27ec0d583d681f3071410f40eb85fa0bb42a840c386c203ac056409f8286026c6c68b8707821cec13f817f035a204414d80c307360d6404f87dd01fe040c07c8375080a103c0b48d250c0a0e741c140c3853609fc250817f092a2e1c0a18d8d08ca030c39081e8818716fc3ee810301f2102c2078169069e0e743758605018509fe2f8827e8537185c2d380f684ff005c6c68b8707821cec04b809b02da03e43a88d67043d09e63ed82e10f91027e0bf818306b215b203ec21f0d1e01f2041c16f0fdd01f62f2844c801f003c041872d00f9003e007879a80fb01f4063407580ea02b2041c79301061e143ce879b0c1e1e6c236809e81071cb4041809f0f35076e19480ac831f05241c34083810611f20a0c42f015904a6019845f07aa10ac64185ff0c06021c094408380fa1e6c16f879d010600cc0a181150f1a30f43d7408380fa0b7c236848880fb020c3c087c50f0a04bc0c786b1009a13142df862105d2117c236879b04fe1e2c3c984890ac209e43c781410f2a01f424981db07b2163c2bc858b06321dc45708a63057e2b2213cc6b1009a13142bf878d0b66164438684930d7e36443ca418f831e020e35880830ce1063e358804d098a14442bf87c50c420ba43c0879b04fe14ac3c2878b025e09e43c781410f2a01f424980ad0b1e1e4c2758797076a063c43441418282195c3c942798d62013426286eb04f109fe2df860d086a0bf452e848c84f3188435880250292117c04c829d1841031e02686b1098a188448c80c70d9909d607f821e84e7037c2064241856e1dca11fc7a7075a09d205dc7690c52150c05d41cd839a08ee1b080ac846712540bf84a484632fb4056422f8c32213a116cad71585076e2df81da8457026434741ad835a36343e2839a842b17140a484650b420562056c2151086211411587f102e61e4407b80ac84570854421822b0f2205d43e7422b842a20f42298761045617c4423422b907a1d843638841108a20942d182151086186c2c385dc842b1f3c41e82150fe22114236816f0f22183c1598846844b0b8401d4215842a) (q (ReplayFast.packedGroup 6 0x17c08b82ad1abe167421780fb0e223392038c83f034e09ba027c039198e0f92017c105043d002607b80a11b1a08440488cc7079e0c044a780f7001e0f3c18080ed1555001610f84ff0a0220fc00180ed115e2a9c51d89e314361b6401782cf000a19fc4d380090c91012610f801b03cd011e026870303da1c142f583b08037175410f8089003600840238465009202cc37b4047808e1e8400080210036003c2ea821f0112012439787150c6603b436c82e10eee04ec3e4404980360084177821f00921c7c1c54049843e006c01082ef05ea1952023c01b063a087a010c01b0e8a087c04481e9024e00cc22f846d0036003c0ac8c3f07ca00e400087a101da1ddc09d82790d4e185c148401b8baa087c044809f008e01c4010801b068a117c36d811710e6025426d81bd05a20a2a010c21f0112119444882a9053a008200dc04f02f2006a023c09f0136087c04481e90abe0f94093852302b2008422f8293009e05ec01d4021813e037c0f48021008e01c4279852302b2117c1824047843e00043d0820b041a276c3bb802d0216012c02489c70d462582010c21f0112175401082ad008e01dc05e815d022e069c388853107da01ec24183c908e21d1c296407b813e006a03bc09f013607a41f2815908be006a023c03b03d20404038807b039e066424f80ad061608d419c814a8037006c10f82ef1b1a175404b81e9013601dc010811703fa127c0d182ad0b6a011a03bc01b05de36343d0821f0baa025c0f480df037601dc50e8a8113ce012c017810b135604ac0ab8155024e011c37b80bf09e213bc1c982d905ae0a8a085c13b021618e2010c69700421cec2e681f310220d9c36c839e80ef0bbc6c6803b040e03dc037859b044604ec1548996808f00ec17782c90342363200dc04705de006c6c682a501d5006e0f485230036363404b815f055601dc01a811e808f0bbc6c68305007605ec0f48b8d035a0a9461f8b93087619440a482c9012e011c27c810100ee01ec0898429081e2c741cc8382808f0bbc0238d8c835b05ec3d287b3051505e60bc8299043d05e666c80f70a2a00ec0bd82cb0c4601bc14f8179008d06865dd8429029505e6177814910221944164817f02f20564080843b087a28b42af807318b610a41888b1c82f30bbc091809702f105ee66c82e104f21fbc0b8883682f305fc03b82ee82bf11943be8214808f00d408f82ff01ee05fc0238623138503ae075811e829734b41038a008243052416e40fd921e081407e411b86c202b43e680fd041a1d6207ec8c1163903e607c833f067223e4106894481f303cc1068547141503ce4a8833b164103be19f8339128a081448640c186c202b4473833f06722392040c6410475013e1828d8c806f095c2ef403195360cf45514017939a0bf2000c081006e005c01881210386030c0d78001009d020601880578992042201bc031006e13243754037802e048401881c30186040c14482530442030403f81af007616a401b892b1212240c49784f7010232cc3338ba30d4a078445182a1053e24d44778517170500de00b80310242070c0618103035e0304144822100fe00ec10985a88063048400b80370062093c0db83e9018500c600b803700fe015c077803106ea040c0794031802e00dc03f805701de1334090803b06fa00c41ad804b067603f425940f3802e00dc03f80ef099a003c39881f481df12f43754057802e00dc09080c302060a2402b85250dd6131429f86b1079d015e09080c3002e06fc01b807f00761334146835b0dba0df201bc121002e00dc0ff80c3020603bc02b8247051103be0d9801680af005c09081ff0186040c01b81bf0512091402b887d0b76149202bc03b002e0484061810300ae003a027c14b02bd00de101811b024200dc572820303f6005c06180f9020602b4084817b098a1d6c0278b02806f005c0d980ef0406005c09081fb03fe030c08484c5126a040c3958525125600dc25d890301e61cdc47140f38026005c2e88121125609443a582db007a23bc25b8297124903be101812101e6030c0fd801702f212ec0d0800f051206dc11080ef005e074c51041a18242030c25e819082f312f456f8191056503ce10181fb0242005c08183e90236003c0848221098a03cc5708179135a00f43a580e112f505e657386fb0cb22ec40bc81b3143d03ce0fd8203002e046c08484c507d2088401780f3022a06b40278af9034219645d881790366289a0d6c017021214941798b95098a040c007811b0242019c19e81ad0fa903ce00b8103001e046c11e80ad067a26c401e874b01e508f600b811b0242040c0bd89b1021212ac1f48221005e08f44ae824d1282266a11ec0170206084e070800e82f7004c3a28721023600f4014874b011629cc2178be106c6101c0bd404f809e1bea101c1fb002e133427d82030206003c14481f5044200bc01d84b5049a074c1ad42038076080c2a38a4c83f727dc0fd81ff8396005a0fdc1fb0076150c14641fb824227bc47b80170236030c4f9852502060cf40078721015a0384081874512c6094437f8cb507860bba0e9ccd31979048602081210e0e1d141f286f5008204843a581d3001e1ed426681f581c203720efc5bf0bed06c614281f2824301043da812103622ecc265820883631ed4109412188c60d0c09082c5068a188a090c0170206) (ReplayFast.packedGroup 6 0x87c0448612806311a4009c045000e119407b8013052a1cfc03785c50be613140844013808a00440038013008e042425e84c700c6307401883cf0e52100c5604063890a0bba023c013008a001c2ea821f008e14341b34047808a001c10f80890baa004c2328b650b8a0044049804706ce1ce4018838d0b5a1ca2023c5d5043e024c37482f705c63022009c045000e004c2e185e50379004e022800700360114008800708ca17a443e81f900261cac3bf40458002004400780070b121abc02b80f101da0384065403f921e0ce419f890c806b299c531833b122100c61b080ad000200c402280350676246c10388fc806b1e7c54e403186c202b40008035007e0cfc3c18030807f1e24000403586720cf400140118022001c01a821f08ca00fc15581de807f004400380eb006b001c0088465007e056402380350035011e01f846502b2004400381e909e500fe23280110112184c2fb80070556006a008c007007e0714008403f8e421df4008837f007e121a022ca03040e2a8a01fc10116961df4285401182c21db426284c7097a1c840088007147a302c01f81010756158c02280ad00e6148a022c3ab147a0ce405b8a3913c100fe04e8011000e05843b684c7097a073451e86f10efa027c232803f02aa01f41e280ad09d62d4201fc617000e027c405859a802305842cc4007808a001c0448011050a07ba008c0450206119400380890c2600442fb80f900f2027c01f800100fe2d2c0a9811b097e03741a284ad05fe233c0234045800e004401f800100f2003c2c480450512091c00180e102c501160038011008a1c54026810a808b01a40034011800e00fc044887d0022040c03d403f81fe0c72008c00710fa02243098487048a2e7c1218503194e01fc0c184650022001c044807b10f900460a4809b0cc62d2c0878b75069d001e03c80e5000e03fc01f81610312018c00884c9008900fe00380ff01ca01e41ba80a5007e02ba003c00701ca2de2022c00101620d84056890f04021d6201fc0c5015a011401f408d965a0cf458f403f81fa0002003c0a30e0e1d1401f874b05e20f9404580f7001e039403c80e9011a0dd405280af030e07040628007008a038406040e9801e03d44c6818703820384003408d82c2039403c84650bca042426483470ace0d3a01fc745001e039403c8465007e010401e803906ea05640b08189011a0a2405880e90181028e07b80e500f2119407780f301ea0dd42f282ef02862d4c05140f38e0e004c01f86af16e903be1778b7f0511039608183e901de00f4178808b01ca0f3c4048b7f05dd039623480e481df039408484c509921cac23282ad038e0562072c04d020603941f487bf02d60bba072c3e9020605fc01f804d0a4d02e659c8957067a2c9a057ca671652081457540a583860dd203cc079015a02941df800e814b01e41d080af0e420394281877d031a184c0f98283048609145a58b9f021e157c05c80a50e35039607280af00f202b407784bd098e03fc00080f302260cec4ff820114c5044e409800081e7175c00040ef832202ba072c285015e13243b6850100f2070c0e08699008a02b404f836705da0bf429040af80f202b407280af008a03ba057c0ad04ea0004266833b067e0a3418980ae81df070c0e0800101de1ffc079833b040a298a072c0e508ca1df407cc6990261039603c80ad08ca03fc044807f0002184c2fb8d6b01f2037626d81b080f301e400783a101fe072c6a0846506c216fc2cb40c583860d846a0865080f3037c14480df0742119403c8be3060101e606f83a100f20e8408f80df02260ca423280dd0e9603143988251007212b4186870480f31c841948013021212f4263836100f220bc1b882f081bb110c06f83a10732037422380e5015200e4266411f848e09245b541138652044c0e081c304aa10141ef41138382070c1b0410b85120f3c12382491a8d04161e180ac81f7079c00240d382de1fec3f987fd0fea10943fb40cf90aa14cc40e40bf8faa05d442d40bd817a03b40708976817b23ac0738920816703b40708978812f05d43e9407b90da2d2a038cd8d02e6003a036cb4f0ff5017e41c82e110c9013e0ba8734805f05d4004cd8d001d001600281b90942087c017883f000a013c27f8cc704220f6c2808d8d089a117c177805f0012128410f802f107e001402784ff198e08441ed85011b1a113422f80f70142123c3af80d306020f3c5378b33163e281c515876302ed017e250883f000a013c10f84ff005e331c10883db0a020584226845f0c45002641f8005037209ba002c21f02c2123c004815502ae017c03680710942087c0178d8d001e028404c8501107e02443bd8301079e0012036c071043e140427f800902ae128424e802f1b1a055446c8725191a003c050809902c220fc06786d90f8e101c1ed819b19be02443bd83cd06c6201c036888110ea21dc15f8ba480db03b4449888700da22d2038c0090942087c01784ff0a0220fc13786d907b6069c1084009805e3634007821f0a0220fc004845f00e229cc3f2800300ef03a4076897280e3002403884a1005e117c21f8d8d001e028404c867301a6059c18083cf04c60012038c00908be00bc433405f87b62eaa004c02f01420264250849d043e0584280883f02b205140e383e500be188c004405f893a087c0b0848f00e2)))) (q (q (ReplayFast.packedGroup 6 0x8dc410402791be223c24088c68033016c09480730052117c23c8099003204142368193009601e401387e907aa00ac03ec0110fe501e604980788097024c347804b00f300fc035816f014e06ac085898e80b704a4039802908be11e404c8019020a11b40c98c7300b6360410d810300ba05544a585e9028600fc008806b8fd61fcc2b987f480bb0f5403e83ea80b7052466f83d506ce0faa025c849004e05242fe87c70fd100de01d82bf117100ae22f8479013212641c6860500fe21ec0c785fd010611340e3802b148900c62ff8603069e12843424029825201cc004802908c603dc1d08989173a15fc0a182c916a218442d185dd00221fe2016c67300b500a63dc80370412002401483a1060e0b2422b803f08aa144c1bd86b903ba00b420e83e2805b00fc2c38b508057144c01f4029801203c43f481430252125403c802908160f6c018402980ba324409480790996125404d8143006e00a404e808900e6064c015802d01321a14305814c805b064c09480730136022404e8029006e01742658079192200ac24a81430c121532015c49500d60e3c1c88687019204d424a848f0a8207dc1cb8541010600ac329814301ee181c0ab87c3005a2084173804b1466150c517404b81462cf44ac8a11009604ec08e40a38a8608dc53a402d89da174c2ec802d141e28c45a18a790096076413f405d806e1fa42658222806f131c3f4812b006e131c56d85e90c4500de66f821b0252028c1ea805d098e002404e809b00e6064c2318037071e07443bd8145024a2eac3e385e7129501760788008806f03dc059402983260a04094809d00ba00a404d825903a100a60c9828100ba07940f3818302520274044809b00e6045c0e8825b04ae00dc2658079005206d4073865d022204e415640e780ba060c0f281290136064c140809d03ce074401b80790012131c12b81b504b6038c26585fb0c4a08e407380bc806f060c01b405d82960172081ccdf043d0176140805d102a09bc0c9821f19be131c07d8129013a026c0398099022e06a409683d70b26252a02ec193043e337c26381030252027404d807300ba098c0e8405d810a087c07d80f704da227c02e812d12962e6454c8b150a9e2c6a081c193025201cc174810302960a0407d821f04e209b444f8099098e337c02e812d12962e6403541038206052e0a580088207040c17480f70502064c094809d00e603ec10f827104da227c04c84c719be010402e875f025a19a45cc8a4114f6153c53a414b8a7e03c2094c129001102462248145012104de0a4814305f904a609480f48017002c29d8056826301040a74129808202b40a784cb1a29014e02980d8816702cc35040e799b204a407380ed0bb223a2094c52f0bb200fa083c2f9010502060838082806b00d411d403f8fb605bc3fe4035807e00d200fc01f002a2d3420584050286178404180810906099c23e8169071e125425086d90252179428f412988fa06140418a45009a0652040cb4d081e101404f812b0952061424a812903d230bc0e581c903ae03d404041298952128424a851f028605a40ab80f702522d34208840b0bca342c382412981aa12a200ac129169a04dc0a1809f095205a400a82810fcd04a65a6840b028612a40ab84a100460dcc28c87a2803f2d3409b801f0d75047e0f580828187047c07f40818476020406182bb057200fc5214003875e03c40014047808e08ea08fc11f0d3503560c2818308b6020c44d80d5023f0aec15c8a4681ab06140c1845b01061a6c44d405b80b6035208dc2fd05da23ec21140a58282076c05241138b0a176a087c1e30105042e3e985330f7504263fe800d10a1011e1df804682070ba415d8d650105040622f814108ed03fe16a8082818f117c02240158046005407940839072020c003883b0c3203fc41b883910460404081408381fe208c41c883708be031c0a085ab106e1f2441c8009010604062d1875d0f8a00cc07c883b022a304441a40c78f92208c2d180c7001204f40b7811500661fba063c4eb08be1d7430b861910761f1406386b100ae0bf42bf88310a7e14f44198101051e20d207fc7c902ea03fa081c7ef001a20c2080c6210b2a002a01bc48d006d03fe04f81710fdd03f607784768153076c1ce40a58152348c05240f9825211f206fc0df043103d606f85c081e7037c17840f181be0f3a06bc0df01ad036606f80d881b7037c144409381be036a007c093001d03be1e3800e81d7040c00740e98202003a072c287001d027e04f800e80cb106403240e1800e092a06ec00702f50346231874e819710e4220405f800e017a062c27701a1002e003800a8183001c2f140b7800e1492058c007013102be003851c815b0cdc18d40a986ca02b2052c35f0159028e18a80ac813b0d4c056409b86aa02b2049c3c5015902361a580ac81130d24056407b89de02b203cc317015901ce1a880ac80df10b40564069865a02b201bc181006d012600285030091018e00780071b19015e00385c919ed011e046894e808b02b45c4800e80631a1c0b24019815a0f2400740138afe1ac2008c16f0521001e003801300220c72003c019000e1e940098039002211942df80a88033004c008863100ae0044383801300721d141f2846502b20bc400381f90bca0a5407b8be10031004e0098621008a001c23280310bea) (q (ReplayFast.packedGroup 6 0x1adc34887f71b22214c4158173033a15bc0a4800f09d22cc409a823a8033174400a802316a1005600d811100da174400a801b003204440008459005a1fdc0b981d50011006608885bd0032161c0d2401987ba16f42e88861034a105c3db82e1006d00562e880010c460064014858710c2105c3db801516a100de0388712805317440008029005a216c21087b7002a115a016c4591312118c095806f076a04b4455868b0dc900a6430885d131201bc3ec841f005d00662de84590a262c1c2ed871d0e4e199400c83b918fe339c45584151312217200dc5bd013e050c40880bf0052069400d88608053161c05a402380520004289862302862044011886110b6161c5a28abd1b0e0232011c0290a26188c04f83bb08b2008c37387010ad614ac04d40298c46050c4088029013e09ec13e83bb08b2033440f881d1036161c337859f011100a60008623013e050c408841d04f6005458387b710c2161c42d401b828604c422c85130b0e176c39186b7105a106c5e2401585c2027c1dd86230a26005440e81930502012400d4015813e005407d4023915602d200ac09f0c4600040ba8014803705ac01182fb01e2124459880c50c96295459f855b04c22d7a00ac09f0776116428987c10fb2168c0b582fb0cde03c400a8587166235dc3ea4019903a044404f816b05f60eec0788855161e2344090400582de1fca000c0010396000425f801905520a9c14e802901ee188c016859308c6001405b8a55042e03040248050800b03dc00d821f000a1b3c1db402d80520a9c14e82a90032000425f8d5902fa14142ce81cf07b215d42bb801b0132028425f862301ee1e8c059803b021e029c016834d006e0eda01dc21f07a20902014c2a70552006400084bf08da117c01980291ab205f4282859d0036324c0e783d90aee02840a080a5069e01fc23b8479027e0e8430b803f002216f416087f7152e1fd421b87f28053000467d87110a510066153802880030064153800100530024010c0b70035000615382a90032027c0e480e5000211b422f807f0052017a000c0010c4602e200cc2a9003203dc31182a7053a0084023803b098a05f428f84ff0a02085c02487c700a304dc061403b8132188c07187a301ee014401b8681014e00fc1648513007500de31180f7006e02a4083803f0592144c55c827b0535011e00c8623054e0a740108099014203dc10781c90502030c040802b02861c6440882330f720f9c0788046804303dc05b801b0ada072406d805100021d5c12280d5014d001607a800502650066019846d054e006405b80210052072402f807a8033016400c817c80b301f40e4807b0f46026405082a70066023c0738449028a0f94417801900b201d406980df0a7e0242069c033073200fc069811c81cf117c5ce40c5961e0ae4569403b80762b5415c8b1880fb01f403d40c1898a05f41ea8baa811f039c10f407d853a0a9c22f803308da00646ac817d0466128c060820f0502023c015822d148a00fc289855500f9030608b824080bf017c00040b981ee031404f80090642042405c4019803233ea05cc7b9001203ac06080b90475031606280088187030c44d80fe81e7041411840c5816e031409d89e88083001402080f28293002407480b701822cc209dca91016e083455c40a5820a029209ac4c71ac2326c118413380de0fb2089c5bd022504c6408885a825b2f9c088412982861d2436c41258a561972090c2bd168104763e887ab0fa611641c286c10d520d04183830919ca1f52084c0d500ed017e170810900bd046e00687fc8223042c3fc410d8fea003442b410b81ee21340068860820705cc0ba87aa81f705d43dd406980d2075a041c18f0105039e15b811a81bb04840414017856e005a02fc2b700bd035e4eb808281ab0adc06e40cd819a020a068c2290105032e15b86b48193160404140a9856e2122053cb9f0105028e3928082813b0adc269409b8a82020a046c485010502263aa808280ff30fc041407b8c6a020a03bcb8d010501ce0998082804b0094041405d856e190a02dc5cb0105012e0a4808280870bdc041402b856e0bf2011c2d305f6035200ec01d00460362014c617044e03da013c51504490066002852880070a04014800304da001400c8217098500660c980fb000a0064001889f026201ec013400380062f9c0154003800600ae00280190fd1000e014800500320264001800902620d5c04684c3042e09bc66380d710e21124408400388c6001400c819301f6000c10f813100de2e2c44c4003800a006412e8009026202a42948003075e01da014c041013206040028019176600a40d3812c8053001400c8bb3026201bc0c081a701a1009e246876a8033131c26084c2800b064c09480730136022404e8029020a0064002802708e200ac02181e90d9608ac020811707ca08440ac810d16e1010e1408018805700641408193003200140158129013a026c0e8403784a6097c10f402b849e067a013c129005201cc2414005825200a422f84c700320414039819319be085c10d80991906001402e8b9902aa252a00cc1290052117c00c80730b550066014805b009a016c00c812900520414039845f08f200cc00f860502a6010c0a18099013a02240c980310752102c1ea86cb09a6020c5c287e9041e1374255819b006e009c2a180cb112e) (ReplayFast.packedGroup 5 0x5c008801f00520004095801a8003001400e8029002e007c00880310002024c02182690656000c67d40318052117c1ea85ab002100be00e802d0ff618643fe4011800a00a4236801d005a0a4400f80210a26116400887f50e260e9c1b5802b00d6044c0214011800a007c014846d001a215c008802b800a006c06381150175004600e802908da004200fc005003a00b4014846d0236219200bcc0500510006014801d005a117c23b84790c2e17fc3018087002e0564025801f00823394119800100720152000c029005a007422f847708f2185c0ac804b003e3394015802d005211b400e845f02b2012c02f800105220a0405e816f0e25007e236800901d2017a00bc02908be11b400e84790bfe021c30286030c2e11dc01681550db20d3c2478497094212745cb801708260d3423383350fd2007c02f800901be01a4093401f98e6025400f401798e60254014801d0c0a17fc30b802d027232540308017003f028c06e829f0d1e01e407540178c2e11b4015805f0502005a00ec02908be050c019803d003e00bc24185ff003a2e14094840b081e022c018401d805200cc00f802f0906181430182fb01ae027c00e826b010a03e406c82c7013a00d445d887f118e03b415f88b500ba066a01ac029005a00bc24186170066007c17d80d7022a00d42de80370a6620a442b8c3d10a500de0028513103e1b4c40d403590b214cc410402f800a00cc00f82fb01ae00f404f83bb0286117c1ff8405085605045c280df015a09ac042812307f6032c2ff8605069e123c24b849d1752324c59f87df006a0afc5678ad10a862b32016c007005221ec5bc814101be0022014c0050052027c07b800f19b2018c014c00501ee003c014886308ca001c088814310aa21843b780f10dfe02c40ac82fb01422074067816d04f6122c1f780ab00a616bc28884e909c6088c0a9823a8053001407b800f012e040c0ba87db000a0eec0ba814308a211940ac801f05f61f643dd88ab100a062a013c36901e50096289861c8047001400788648043001442e82b10fed00660828100802b001c0174005802a00140318850802b001442882730f8a0052002c021016e009c413800500ee212c1608023109a117c022801b022a213c11785a309d600640a84023800a027c0a34021800a002200dc45f0012056405b80270095001600a87d1000a08bc4278765006603e408a884b187a209a00cc57f0b0e34544254015909a05d43e8400f8ba200540118623022201dc007801b0032207a00dc6911036006606880a3019200940cb811f031a0082007c5130ba2188c00a802302220ee403b8459003222ac37086e50d7e))) (q (ReplayFast.packedGroup 4 0x87400987fb10ba00cc3e28115004a2192009c45f0c2e087430c8011002e019c00987f70f8a217a00bc7ab0f8a1f6a009c00509d60ed41578427022a15fc01986b10ff9004604f80ef08f61ff2001c00500161fec3d58003085605040108b9116fa004c3fe400b8002027c01987c5022a0064095800500162194012885c8017001400587db17221f52005c00500ce0abc41585a30279000e002845f00021fec3a187ab00060134358862103e202bc2bf810500162df40104003800a1fec3d5874300021ff454b85bd000600845c880188007001422c812b17e2046468a859300360c1c2bf84930776176c39387230d7a3264013837680030014014846d08be00b400e8001003e004400b80310e861ff454b802f00561fdc1ea80830256006c035832b17e2046468a859309ca000a015c00508b20dac1d3845f0b0e00ac0358113000a016c0398083056a102c2048407024900c6002801f002e00a4236845f0b56003200fc029003a00b43fd886510ae1f640b7801b005604ac42e4001803a00b401480010856005c3fd886510ae1f6442e816f0055005e0028029028210ac00e802d002e1ff45c887f6802f0014014846d005a0074008814108560034307826510be04bc191854500c9004600288590c1e1fd2000c005003a00a42368017021a) (q (ReplayFast.packedGroup 3 0x11b4006861700220992007c0050006056c07b800f19b1002e009800b0046000c085800700e1002e009846d0006056c148816f0006004c236815b0522000406380ef16f214a443280210016006a009c0030002185c07b87d9002305bc07783fa8017001428981150c39000e002800300161eac08880f7001e00543fe400b800a002c07b800f10c618ac04f400b80160384000400b813e013c3b740038002006400280130016000400187fb00221ff43d5845f17221fdc21587ed01fa168c09e811500fd0046002874308be174402686b10c42015c00885110afe087429583bb09d62eb2009c61719060014000845f0c2e) (ReplayFast.packedGroup 2 0x6056c0058001000a013408840058016001c03880028003002c0038003001205cc002800b000e00242888001076a000c0ad81110d6218842bf8bfd190605bc3ea40018016001c001807108ca000c0ad80010222188410e400b800a002c0018001001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20827 : (runProg 6 (evenMask 217) (s20827,get4 s20827 0) p20827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 51] [40] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6513 := (m.poolC false [24, 51] [40] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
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
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h56 h70 h78 h84 h90 h92 h94 h102 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u92 (R u90 (R u84 Z1441 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1450 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1453 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1454 84) 90) 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s20827 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5420,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1100,Z7470,Z1100,Z1100⟩,(R u107 Z2228 107),(R u127 Z3242 127)⟩,⟨⟨(R u1 Z206 1),Z6022,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u84 Z1228 84),Z7639,(R u84 Z1228 84),(R u84 Z1228 84)⟩,(R u49 Z2491 49),Z3551⟩,⟨⟨(R u70 Z392 70),Z6794,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7793 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2713 113),Z3829⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7141 u94 94),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1996,Z2947,(R (R (R Z4741 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5549 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,(R Z7533 u94 94),Z1148,Z1148⟩,(R u43 Z2248 43),(R u127 Z3293 127)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z6429,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u90 Z1342 90),Z7670,(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u113 Z2517 113),Z3613⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z6827,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1782 u102 102),Z7823,(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R Z2782 u120 120),Z3875⟩,⟨⟨(R Z959 u20 20),Z7221,(R Z959 u20 20),(R Z959 u20 20)⟩,Z2049,(R u43 Z3002 43),Z4869⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z5755 u32 32) u96 96),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1172,Z7577,Z1172,Z1172⟩,(R u109 Z2322 109),Z3366⟩,⟨⟨Z334,(R Z6581 u94 94),Z334,Z334⟩,⟨Z1474,(R Z7704 u94 94),Z1474,Z1474⟩,(R u113 Z2551 113),Z3682⟩,⟨⟨(R u45 Z634 45),Z6863,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1858,Z7849,Z1858,Z1858⟩,(R Z2836 u120 120),Z4212⟩,⟨⟨(R u84 Z1027 84),Z7288,(R u84 Z1027 84),(R u84 Z1027 84)⟩,(R u56 Z2069 56),(R u109 Z3137 109),(R (R (R (R Z4992 u32 32) u76 76) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5780 u32 32) u96 96) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1190,Z7612,Z1190,Z1190⟩,(R u109 Z2361 109),Z3495⟩,⟨⟨(R u16 Z358 16),Z6735,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1528,(R Z7777 u94 94),Z1528,Z1528⟩,(R u113 Z2614 113),Z3758⟩,⟨⟨Z750,Z7070,Z750,Z750⟩,Z1886,(R u56 Z2858 56),(R (R Z4554 u32 32) u96 96)⟩,⟨⟨Z1068,Z7427,Z1068,Z1068⟩,Z2175,Z3182,(R (R Z5034 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5466 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1108,Z7479,Z1108,Z1108⟩,(R u107 Z2233 107),(R u127 Z3252 127)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z6314 u94 94),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R (R Z1251 u96 96) u120 120),(R Z7655 u94 94),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,(R u49 Z2499 49),Z3559⟩,⟨⟨Z406,(R Z6809 u94 94),Z406,Z406⟩,⟨Z1742,Z7797,Z1742,Z1742⟩,(R u113 Z2720 113),Z3848⟩,⟨⟨(R (R Z904 u20 20) u26 26),Z7158,(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,Z2020,Z2960,(R Z4805 u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5665 u32 32) u91 91) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1153,(R Z7538 u94 94),Z1153,Z1153⟩,(R u43 Z2252 43),Z3322⟩,⟨⟨Z309,Z6442,Z309,Z309⟩,⟨(R u92 (R u90 Z1349 90) 92),Z7676,(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,(R u113 Z2521 113),Z3641⟩,⟨⟨(R u78 Z503 78),(R Z6848 u94 94),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u107 Z1815 107),Z7833,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R (R Z2786 u102 102) u120 120),Z3879⟩,⟨⟨(R u84 Z969 84),Z7233,(R u84 Z969 84),(R u84 Z969 84)⟩,Z2053,Z3057,Z4884⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5761 u32 32) u96 96) u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1178,(R Z7597 u94 94),Z1178,Z1178⟩,(R u109 Z2326 109),Z3393⟩,⟨⟨Z341,(R Z6598 u94 94),Z341,Z341⟩,⟨Z1490,Z7713,Z1490,Z1490⟩,(R u113 Z2555 113),Z3688⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z6870,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,Z1864,(R u56 Z2844 56),Z4232⟩,⟨⟨(R u92 (R u84 Z1032 84) 92),(R Z7402 u94 94),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,Z2093,(R u127 (R u109 Z3145 109) 127),(R (R (R Z5002 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5791 u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1194,Z7619,Z1194,Z1194⟩,(R u45 (R u43 Z2393 43) 45),Z3501⟩,⟨⟨(R u16 Z362 16),Z6744,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1572,(R Z7781 u94 94),Z1572,Z1572⟩,Z2628,Z3762⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z7086 u94 94),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,Z1890,(R u56 Z2863 56),(R (R Z4564 u32 32) u96 96)⟩,⟨⟨Z1076,Z7433,Z1076,Z1076⟩,Z2201,Z3195,(R (R Z5212 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5471 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1125,Z7487,Z1125,Z1125⟩,(R u107 Z2240 107),(R u127 (R Z3261 u111 111) 127)⟩,⟨⟨(R u65 Z233 65),Z6350,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1279 u26 26),(R Z7659 u94 94),(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u113 Z2508 113),Z3578⟩,⟨⟨(R u65 Z446 65),Z6813,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1755,Z7808,Z1755,Z1755⟩,Z2734,Z3860⟩,⟨⟨(R Z908 u26 26),Z7189,(R Z908 u26 26),(R Z908 u26 26)⟩,Z2032,(R u90 Z2979 90),(R (R Z4859 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5709 u32 32) u96 96) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1158,Z7563,Z1158,Z1158⟩,(R u45 Z2299 45),Z3328⟩,⟨⟨Z323,Z6474,Z323,Z323⟩,⟨(R Z1383 u28 28),Z7680,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u49 Z2526 49),Z3654⟩,⟨⟨(R u43 Z522 43),(R Z6852 u94 94),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u107 Z1828 107),Z7839,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u56 Z2793 56),(R Z4018 u102 102)⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),(R Z7260 u94 94),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,(R u56 Z2059 56),(R Z3075 u28 28),(R Z4931 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5766 u32 32) u96 96) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1182,(R Z7601 u94 94),Z1182,Z1182⟩,(R u45 Z2331 45),Z3418⟩,⟨⟨Z345,Z6669,Z345,Z345⟩,⟨Z1509,Z7720,Z1509,Z1509⟩,(R u49 Z2579 49),Z3712⟩,⟨⟨(R u109 Z663 109),Z6874,(R u109 Z663 109),(R u109 Z663 109)⟩,Z1874,(R u56 Z2849 56),(R (R Z4329 u32 32) u96 96)⟩,⟨⟨(R u84 Z1038 84),Z7416,(R u84 Z1038 84),(R u84 Z1038 84)⟩,(R (R Z2101 u102 102) u120 120),Z3158,(R (R (R (R Z5013 u32 32) u76 76) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z5854 u124 124),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1198,Z7623,Z1198,Z1198⟩,Z2475,Z3517⟩,⟨⟨Z372,Z6758,Z372,Z372⟩,⟨Z1589,(R Z7785 u94 94),Z1589,Z1589⟩,(R u84 Z2670 84),Z3773⟩,⟨⟨(R u16 Z784 16),(R Z7109 u94 94),(R u16 Z784 16),(R u16 Z784 16)⟩,(R u109 Z1931 109),Z2893,(R (R Z4571 u32 32) u96 96)⟩,⟨⟨Z1090,(R Z7455 u94 94),Z1090,Z1090⟩,Z2206,(R Z3206 u94 94),(R (R Z5268 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5543 u32 32) u96 96) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u70 Z1133 70),Z7505,(R u70 Z1133 70),(R u70 Z1133 70)⟩,(R u43 Z2244 43),(R u56 Z3275 56)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z6402,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u92 (R u90 Z1335 90) 92),Z7666,(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,(R u113 Z2512 113),Z3598⟩,⟨⟨Z474,Z6823,Z474,Z474⟩,⟨(R Z1778 u102 102),Z7814,(R Z1778 u102 102),(R Z1778 u102 102)⟩,Z2754,Z3866⟩,⟨⟨Z936,Z7199,Z936,Z936⟩,(R Z2044 u111 111),(R u90 Z2991 90),(R (R Z4863 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z5714 u32 32) u96 96) u124 124),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1163,Z7571,Z1163,Z1163⟩,(R u109 Z2314 109),Z3352⟩,⟨⟨Z330,Z6518,Z330,Z330⟩,⟨Z1467,Z7684,Z1467,Z1467⟩,(R u49 Z2531 49),Z3674⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z6856,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1849,Z7845,Z1849,Z1849⟩,(R u127 Z2828 127),(R (R (R Z4084 u32 32) u76 76) u96 96)⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),Z7274,(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,(R u56 Z2063 56),(R u45 Z3111 45),(R Z4960 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5772 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1186,Z7607,Z1186,Z1186⟩,(R u45 Z2337 45),Z3488⟩,⟨⟨Z349,Z6678,Z349,Z349⟩,⟨(R Z1515 u94 94),(R Z7772 u94 94),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u113 Z2602 113),Z3722⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z6882,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,Z1880,(R u56 Z2853 56),(R (R Z4384 u32 32) u96 96)⟩,⟨⟨Z1056,Z7422,Z1056,Z1056⟩,(R u109 (R u107 Z2140 107) 109),Z3176,(R (R (R (R Z5018 u32 32) u76 76) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z6005,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u56 Z1205 56),Z7629,(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R (R Z2484 u80 80) u111 111),Z3543⟩,⟨⟨(R u70 Z382 70),Z6786,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u127 Z1614 127),(R Z7789 u94 94),(R u127 Z1614 127),(R u127 Z1614 127)⟩,(R u49 Z2694 49),Z3823⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7117,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z1965 u6 6),(R u113 Z2928 113),(R (R Z4582 u32 32) u96 96)⟩,⟨⟨Z1095,(R Z7460 u94 94),Z1095,Z1095⟩,(R u43 Z2222 43),(R Z3210 u94 94),(R (R Z5272 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5444 u32 32) u91 91) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1102,Z7474,Z1102,Z1102⟩,(R u107 Z2229 107),(R u127 Z3244 127)⟩,⟨⟨(R Z218 u6 6),Z6118,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1230,(R Z7652 u94 94),Z1230,Z1230⟩,(R u49 Z2492 49),Z3553⟩,⟨⟨(R u70 Z395 70),(R Z6797 u94 94),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7794 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2714 113),Z3830⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7142 u94 94),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2006,Z2949,(R (R Z4743 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5653 u32 32) u91 91) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1149,(R Z7535 u94 94),Z1149,Z1149⟩,(R u43 Z2249 43),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z6430,(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨(R u90 Z1343 90),Z7673,(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u113 Z2518 113),Z3620⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z6828,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1784,Z7826,Z1784,Z1784⟩,(R (R Z2783 u102 102) u120 120),Z3876⟩,⟨⟨(R Z960 u20 20),Z7224,(R Z960 u20 20),(R Z960 u20 20)⟩,Z2050,(R u43 Z3009 43),Z4871⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5756 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1175,Z7583,Z1175,Z1175⟩,(R u109 Z2323 109),Z3382⟩,⟨⟨Z335,(R Z6582 u94 94),Z335,Z335⟩,⟨Z1475,Z7707,Z1475,Z1475⟩,(R u113 Z2552 113),Z3683⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z6864,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1859,Z7850,Z1859,Z1859⟩,(R u56 Z2841 56),(R (R Z4214 u32 32) u96 96)⟩,⟨⟨(R u84 Z1028 84),Z7289,(R u84 Z1028 84),(R u84 Z1028 84)⟩,Z2080,(R u109 Z3139 109),(R (R Z4993 u76 76) u91 91)⟩⟩,⟨⟨⟨Z139,(R (R Z5781 u32 32) u96 96),Z139,Z139⟩,⟨Z1191,Z7613,Z1191,Z1191⟩,(R u109 (R u78 Z2362 78) 109),Z3496⟩,⟨⟨Z359,(R Z6739 u94 94),Z359,Z359⟩,⟨(R (R (R Z1540 u14 14) u26 26) u32 32),(R Z7778 u94 94),(R (R (R Z1540 u14 14) u26 26) u32 32),(R (R (R Z1540 u14 14) u26 26) u32 32)⟩,(R u113 Z2616 113),Z3759⟩,⟨⟨Z764,(R Z7073 u94 94),Z764,Z764⟩,Z1887,(R u56 Z2859 56),(R (R Z4556 u32 32) u96 96)⟩,⟨⟨Z1070,Z7428,Z1070,Z1070⟩,Z2176,Z3184,(R Z5042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5467 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1110,Z7480,Z1110,Z1110⟩,(R u107 Z2234 107),(R u127 Z3255 127)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z6326,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1254,(R Z7656 u94 94),Z1254,Z1254⟩,(R u49 Z2505 49),Z3572⟩,⟨⟨(R u1 Z414 1),Z6810,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1743,Z7798,Z1743,Z1743⟩,(R u113 Z2725 113),Z3854⟩,⟨⟨(R (R Z905 u20 20) u26 26),Z7159,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,Z2021,(R Z2968 u26 26),(R (R Z4816 u32 32) u96 96)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5666 u32 32) u91 91) u96 96),Z35,Z35⟩,⟨Z1154,Z7556,Z1154,Z1154⟩,(R u107 Z2269 107),Z3324⟩,⟨⟨Z310,Z6446,Z310,Z310⟩,⟨(R u90 Z1353 90),Z7677,(R u90 Z1353 90),(R u90 Z1353 90)⟩,Z2522,Z3649⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z6849 u94 94),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u107 Z1818 107),Z7834,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2787,Z3881⟩,⟨⟨Z981,Z7234,Z981,Z981⟩,(R u56 Z2055 56),Z3063,(R (R (R Z4927 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5762 u32 32) u96 96) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1179,(R Z7598 u94 94),Z1179,Z1179⟩,(R u109 Z2327 109),Z3412⟩,⟨⟨Z342,Z6609,Z342,Z342⟩,⟨Z1503,Z7714,Z1503,Z1503⟩,(R u113 Z2556 113),Z3707⟩,⟨⟨(R u109 Z657 109),Z6871,(R u109 Z657 109),(R u109 Z657 109)⟩,Z1867,(R u56 Z2845 56),Z4236⟩,⟨⟨(R u92 (R u84 Z1033 84) 92),Z7411,(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,(R (R Z2096 u102 102) u120 120),(R u127 (R u109 Z3147 109) 127),(R (R Z5004 u76 76) u102 102)⟩⟩,⟨⟨⟨Z163,Z5797,Z163,Z163⟩,⟨Z1195,Z7620,Z1195,Z1195⟩,(R u45 (R u43 Z2395 43) 45),Z3503⟩,⟨⟨Z363,Z6746,Z363,Z363⟩,⟨Z1583,(R Z7782 u94 94),Z1583,Z1583⟩,(R u56 Z2645 56),Z3763⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z7095,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,(R u45 Z1892 45),(R u56 Z2864 56),(R (R Z4568 u32 32) u96 96)⟩,⟨⟨Z1082,Z7438,Z1082,Z1082⟩,Z2202,Z3196,(R (R Z5225 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5483 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1127 70),(R Z7492 u94 94),(R u70 Z1127 70),(R u70 Z1127 70)⟩,(R (R u107 Z2241 107) u111 111),(R u127 (R Z3262 u111 111) 127)⟩,⟨⟨(R u65 Z237 65),Z6354,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1286 90),Z7662,(R u90 Z1286 90),(R u90 Z1286 90)⟩,(R u113 Z2509 113),Z3589⟩,⟨⟨Z455,Z6814,Z455,Z455⟩,⟨Z1756,Z7809,Z1756,Z1756⟩,(R u56 Z2748 56),Z3861⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z7190,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,Z2035,(R u90 Z2982 90),(R (R (R Z4860 u32 32) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5710 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1159,Z7565,Z1159,Z1159⟩,(R u45 Z2300 45),Z3335⟩,⟨⟨Z326,Z6478,Z326,Z326⟩,⟨(R Z1384 u28 28),Z7681,(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u49 Z2528 49),Z3656⟩,⟨⟨(R u43 Z531 43),(R Z6853 u94 94),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u107 Z1830 107),Z7841,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u56 Z2797 56),(R (R (R Z4081 u32 32) u76 76) u96 96)⟩,⟨⟨(R u92 (R u84 Z1020 84) 92),(R Z7261 u94 94),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,Z2060,(R Z3076 u28 28),(R (R Z4954 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5768 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1183,(R Z7602 u94 94),Z1183,Z1183⟩,(R u45 Z2332 45),Z3437⟩,⟨⟨Z346,Z6670,Z346,Z346⟩,⟨Z1510,Z7722,Z1510,Z1510⟩,(R u49 Z2587 49),Z3713⟩,⟨⟨(R u109 Z664 109),Z6878,(R u109 Z664 109),(R u109 Z664 109)⟩,Z1875,(R u56 Z2850 56),(R (R Z4330 u32 32) u96 96)⟩,⟨⟨Z1042,Z7417,Z1042,Z1042⟩,(R u45 (R u43 Z2103 43) 45),Z3169,(R (R (R Z5014 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨Z174,Z5978,Z174,Z174⟩,⟨Z1199,Z7624,Z1199,Z1199⟩,Z2478,Z3519⟩,⟨⟨(R u16 Z373 16),Z6780,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R (R Z1596 u32 32) u63 63),(R Z7786 u94 94),(R (R Z1596 u32 32) u63 63),(R (R Z1596 u32 32) u63 63)⟩,(R (R Z2675 u120 120) u124 124),Z3774⟩,⟨⟨(R u16 Z786 16),Z7112,(R u16 Z786 16),(R u16 Z786 16)⟩,(R Z1939 u102 102),(R u49 Z2902 49),(R (R Z4572 u32 32) u96 96)⟩,⟨⟨Z1091,(R Z7456 u94 94),Z1091,Z1091⟩,(R u43 Z2213 43),(R Z3207 u94 94),(R (R (R Z5269 u32 32) u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5545 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u70 Z1137 70),Z7506,(R u70 Z1137 70),(R u70 Z1137 70)⟩,(R u43 Z2245 43),Z3276⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R Z6414 u94 94),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u92 (R u90 Z1336 90) 92),Z7667,(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,(R u113 Z2513 113),Z3601⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z6824,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1779 u102 102),Z7816,(R Z1779 u102 102),(R Z1779 u102 102)⟩,Z2769,Z3868⟩,⟨⟨Z953,(R Z7206 u94 94),Z953,Z953⟩,(R Z2046 u111 111),(R u90 Z2992 90),(R (R (R Z4865 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5715 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1164,Z7572,Z1164,Z1164⟩,(R u109 Z2315 109),Z3353⟩,⟨⟨Z331,Z6522,Z331,Z331⟩,⟨Z1468,Z7686,Z1468,Z1468⟩,(R u49 Z2532 49),Z3675⟩,⟨⟨(R u16 Z576 16),Z6857,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1850,Z7846,Z1850,Z1850⟩,(R u127 Z2830 127),(R (R Z4112 u76 76) u124 124)⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),Z7277,(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,(R u56 Z2065 56),(R u45 Z3113 45),(R (R (R Z4969 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5774 u32 32) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1187,Z7608,Z1187,Z1187⟩,(R u109 Z2356 109),Z3489⟩,⟨⟨Z350,Z6682,Z350,Z350⟩,⟨(R Z1516 u94 94),(R Z7774 u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u113 Z2603 113),Z3733⟩,⟨⟨Z724,Z6883,Z724,Z724⟩,Z1882,(R u56 Z2855 56),(R (R (R Z4476 u32 32) u91 91) u96 96)⟩,⟨⟨Z1063,Z7423,Z1063,Z1063⟩,(R u109 (R u107 Z2141 107) 109),Z3179,(R (R (R Z5019 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z6006,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u56 Z1211 56),Z7631,(R u56 Z1211 56),(R u56 Z1211 56)⟩,(R (R Z2485 u80 80) u111 111),Z3545⟩,⟨⟨(R u70 Z383 70),Z6787,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u127 Z1618 127),(R Z7790 u94 94),(R u127 Z1618 127),(R u127 Z1618 127)⟩,(R u49 Z2700 49),Z3826⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z7138 u94 94),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z1966 u6 6),(R u113 Z2934 113),(R (R Z4584 u32 32) u96 96)⟩,⟨⟨Z1096,Z7464,Z1096,Z1096⟩,(R u43 Z2223 43),(R u127 Z3238 127),(R (R (R Z5274 u32 32) u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5464 u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1104,Z7475,Z1104,Z1104⟩,(R u107 Z2230 107),(R u127 Z3246 127)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z6298,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u84 Z1233 84),(R Z7653 u94 94),(R u84 Z1233 84),(R u84 Z1233 84)⟩,(R u49 Z2495 49),Z3555⟩,⟨⟨Z398,Z6800,Z398,Z398⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7795 u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2718 113),Z3831⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7144 u94 94),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2017,Z2957,(R (R Z4774 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5663 u32 32) u91 91) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1151,(R Z7536 u94 94),Z1151,Z1151⟩,(R u43 Z2250 43),Z3318⟩,⟨⟨Z300,Z6434,Z300,Z300⟩,⟨(R u92 (R u90 Z1347 90) 92),Z7674,(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,(R u113 Z2519 113),Z3633⟩,⟨⟨(R u78 Z492 78),(R Z6830 u94 94),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u43 Z1789 43),Z7828,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R (R Z2784 u102 102) u120 120),Z3877⟩,⟨⟨Z962,(R Z7229 u94 94),Z962,Z962⟩,Z2051,(R u127 (R u107 Z3037 107) 127),(R Z4876 u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5758 u32 32) u96 96) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1176,Z7584,Z1176,Z1176⟩,(R u109 Z2324 109),Z3385⟩,⟨⟨Z336,(R Z6586 u94 94),Z336,Z336⟩,⟨Z1477,Z7708,Z1477,Z1477⟩,(R u113 Z2553 113),Z3684⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z6865,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1862,Z7851,Z1862,Z1862⟩,(R u56 Z2842 56),(R (R Z4216 u32 32) u96 96)⟩,⟨⟨(R u92 (R u84 Z1030 84) 92),Z7291,(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,Z2082,(R u109 Z3141 109),(R (R (R Z4994 u76 76) u91 91) u102 102)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5786 u32 32) u96 96) u124 124),Z141,Z141⟩,⟨Z1192,Z7614,Z1192,Z1192⟩,(R u109 (R u78 Z2365 78) 109),Z3498⟩,⟨⟨Z360,Z6741,Z360,Z360⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z7779 u94 94),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,(R u113 Z2617 113),Z3760⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z7076,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,Z1888,(R u56 Z2860 56),(R (R (R Z4558 u32 32) u96 96) u102 102)⟩,⟨⟨Z1071,Z7429,Z1071,Z1071⟩,Z2177,Z3186,(R (R Z5044 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5468 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1113,Z7483,Z1113,Z1113⟩,(R u107 Z2238 107),(R u127 (R Z3258 u111 111) 127)⟩,⟨⟨(R u65 Z231 65),Z6334,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1276 u26 26),(R Z7657 u94 94),(R Z1276 u26 26),(R Z1276 u26 26)⟩,(R u113 Z2506 113),Z3574⟩,⟨⟨(R u65 Z434 65),Z6811,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1748,Z7803,Z1748,Z1748⟩,(R u113 Z2726 113),Z3858⟩,⟨⟨(R Z906 u20 20),Z7162,(R Z906 u20 20),(R Z906 u20 20)⟩,Z2025,(R Z2971 u26 26),(R (R (R Z4839 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5667 u32 32) u91 91) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1155,Z7558,Z1155,Z1155⟩,(R u107 Z2270 107),Z3326⟩,⟨⟨Z320,(R Z6458 u94 94),Z320,Z320⟩,⟨(R (R u90 Z1358 90) u94 94),Z7678,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,(R u49 Z2524 49),Z3652⟩,⟨⟨(R u90 Z505 90),(R Z6850 u94 94),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u107 Z1819 107),Z7836,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u56 Z2790 56),(R (R Z4010 u32 32) u96 96)⟩,⟨⟨(R Z988 u91 91),(R Z7258 u94 94),(R Z988 u91 91),(R Z988 u91 91)⟩,(R u56 Z2057 56),Z3073,(R Z4928 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5763 u32 32) u96 96) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1180,(R Z7599 u94 94),Z1180,Z1180⟩,(R (R u109 Z2328 109) u111 111),Z3413⟩,⟨⟨Z343,Z6630,Z343,Z343⟩,⟨Z1506,Z7718,Z1506,Z1506⟩,(R u113 Z2558 113),Z3708⟩,⟨⟨(R u109 Z659 109),Z6872,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1869,(R u56 Z2846 56),(R Z4244 u124 124)⟩,⟨⟨(R u84 Z1034 84),(R Z7414 u94 94),(R u84 Z1034 84),(R u84 Z1034 84)⟩,(R (R Z2098 u102 102) u120 120),(R u109 Z3150 109),(R Z5006 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5818 u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1196,Z7621,Z1196,Z1196⟩,Z2435,Z3505⟩,⟨⟨(R u16 Z370 16),Z6747,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1584,(R Z7783 u94 94),Z1584,Z1584⟩,(R Z2652 u20 20),Z3765⟩,⟨⟨(R Z776 u111 111),(R Z7098 u94 94),(R Z776 u111 111),(R Z776 u111 111)⟩,(R u45 Z1899 45),(R u56 Z2865 56),(R (R Z4569 u32 32) u96 96)⟩,⟨⟨Z1083,(R Z7453 u94 94),Z1083,Z1083⟩,Z2203,Z3198,(R (R (R Z5248 u32 32) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5522 u32 32) u91 91) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1128,Z7493,Z1128,Z1128⟩,Z2242,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u65 Z239 65),(R Z6366 u94 94),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1287 90),Z7663,(R u90 Z1287 90),(R u90 Z1287 90)⟩,(R u113 Z2510 113),Z3591⟩,⟨⟨Z459,(R Z6820 u94 94),Z459,Z459⟩,⟨Z1772,Z7811,Z1772,Z1772⟩,(R u56 Z2749 56),Z3862⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R Z7193 u94 94),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,Z2038,Z2989,(R (R Z4861 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5711 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1160,(R Z7569 u94 94),Z1160,Z1160⟩,(R u45 Z2309 45),Z3337⟩,⟨⟨Z328,Z6482,Z328,Z328⟩,⟨(R Z1385 u28 28),Z7682,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u49 Z2529 49),Z3671⟩,⟨⟨(R u107 Z551 107),(R Z6854 u94 94),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1833,Z7843,Z1833,Z1833⟩,(R Z2813 u63 63),(R (R (R Z4082 u32 32) u76 76) u96 96)⟩,⟨⟨(R u84 Z1021 84),(R Z7262 u94 94),(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R u56 Z2061 56),(R Z3077 u28 28),(R (R (R Z4956 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5769 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1184,(R Z7603 u94 94),Z1184,Z1184⟩,(R u45 Z2334 45),Z3460⟩,⟨⟨Z347,Z6674,Z347,Z347⟩,⟨(R Z1513 u94 94),Z7729,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u49 Z2588 49),Z3716⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z6879,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,Z1876,(R u56 Z2851 56),(R (R Z4331 u32 32) u96 96)⟩,⟨⟨Z1044,Z7418,Z1044,Z1044⟩,(R u109 (R u107 Z2129 107) 109),Z3171,(R (R (R Z5015 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z5986,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1200,Z7626,Z1200,Z1200⟩,(R Z2482 u111 111),Z3521⟩,⟨⟨(R Z376 u6 6),Z6781,(R Z376 u6 6),(R Z376 u6 6)⟩,⟨Z1612,(R Z7787 u94 94),Z1612,Z1612⟩,Z2681,Z3794⟩,⟨⟨(R u16 Z795 16),Z7114,(R u16 Z795 16),(R u16 Z795 16)⟩,Z1955,(R u113 Z2921 113),(R (R (R Z4578 u32 32) u96 96) u124 124)⟩,⟨⟨Z1093,(R Z7457 u94 94),Z1093,Z1093⟩,(R u43 Z2216 43),(R Z3208 u94 94),(R (R Z5270 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5546 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1140 70),Z7508,(R u70 Z1140 70),(R u70 Z1140 70)⟩,(R u43 Z2246 43),(R u56 Z3278 56)⟩,⟨⟨(R u70 Z285 70),Z6422,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R u92 (R u90 Z1337 90) 92),Z7668,(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,(R u113 Z2515 113),Z3606⟩,⟨⟨(R Z483 u26 26),Z6825,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1780 u102 102),Z7819,(R Z1780 u102 102),(R Z1780 u102 102)⟩,Z2778,Z3873⟩,⟨⟨(R Z957 u20 20),Z7215,(R Z957 u20 20),(R Z957 u20 20)⟩,(R Z2047 u111 111),(R Z2993 u124 124),(R (R Z4866 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z5753 u32 32) u96 96) u102 102),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1166,Z7573,Z1166,Z1166⟩,(R u109 Z2316 109),Z3357⟩,⟨⟨Z332,(R Z6574 u94 94),Z332,Z332⟩,⟨Z1469,Z7687,Z1469,Z1469⟩,(R u113 Z2549 113),Z3677⟩,⟨⟨(R Z589 u28 28),Z6858,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1853,Z7847,Z1853,Z1853⟩,(R u127 Z2831 127),(R Z4206 u91 91)⟩,⟨⟨(R u84 Z1025 84),Z7283,(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R u56 Z2066 56),(R u45 Z3115 45),(R Z4972 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5776 u32 32) u96 96) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1188,Z7610,Z1188,Z1188⟩,(R u109 Z2358 109),Z3491⟩,⟨⟨Z351,Z6690,Z351,Z351⟩,⟨(R Z1517 u94 94),(R Z7775 u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u113 Z2604 113),Z3735⟩,⟨⟨(R u16 Z727 16),(R Z7044 u94 94),(R u16 Z727 16),(R u16 Z727 16)⟩,Z1884,(R u56 Z2856 56),(R (R Z4514 u32 32) u96 96)⟩,⟨⟨Z1064,(R Z7425 u94 94),Z1064,Z1064⟩,Z2155,Z3180,(R (R Z5030 u76 76) u102 102)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z6007,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u56 Z1217 56),(R Z7634 u94 94),(R u56 Z1217 56),(R u56 Z1217 56)⟩,(R (R Z2486 u80 80) u111 111),Z3546⟩,⟨⟨Z389,Z6788,Z389,Z389⟩,⟨(R (R Z1619 u91 91) u96 96),(R Z7791 u94 94),(R (R Z1619 u91 91) u96 96),(R (R Z1619 u91 91) u96 96)⟩,(R u113 Z2708 113),Z3827⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7139 u94 94),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z1967 u6 6),Z2942,(R Z4632 u102 102)⟩,⟨⟨Z1097,Z7468,Z1097,Z1097⟩,(R u43 Z2225 43),(R u127 Z3239 127),(R (R Z5275 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5465 u32 32) u96 96) u102 102),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1106,Z7478,Z1106,Z1106⟩,(R u107 Z2232 107),(R u127 Z3250 127)⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z6302,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u84 Z1239 84),(R Z7654 u94 94),(R u84 Z1239 84),(R u84 Z1239 84)⟩,(R u49 Z2496 49),Z3557⟩,⟨⟨(R Z404 u80 80),Z6806,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1731,(R Z7796 u94 94),Z1731,Z1731⟩,(R u113 Z2719 113),Z3847⟩,⟨⟨Z883,Z7152,Z883,Z883⟩,Z2018,Z2958,(R (R Z4803 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z5664 u32 32) u91 91) u96 96) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1152,(R Z7537 u94 94),Z1152,Z1152⟩,(R u43 Z2251 43),Z3320⟩,⟨⟨Z308,Z6438,Z308,Z308⟩,⟨(R u92 (R u90 Z1348 90) 92),Z7675,(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,(R u113 Z2520 113),Z3637⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z6833,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1807,Z7829,Z1807,Z1807⟩,(R Z2785 u102 102),Z3878⟩,⟨⟨(R u84 Z968 84),Z7232,(R u84 Z968 84),(R u84 Z968 84)⟩,(R u56 Z2052 56),(R u127 (R u107 Z3042 107) 127),(R Z4878 u102 102)⟩⟩,⟨⟨⟨Z88,(R (R Z5759 u32 32) u96 96),Z88,Z88⟩,⟨Z1177,Z7587,Z1177,Z1177⟩,(R u109 Z2325 109),Z3388⟩,⟨⟨Z340,(R Z6590 u94 94),Z340,Z340⟩,⟨Z1489,Z7711,Z1489,Z1489⟩,(R u113 Z2554 113),Z3686⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z6869,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1863,Z7852,Z1863,Z1863⟩,(R u56 Z2843 56),Z4220⟩,⟨⟨(R u84 Z1031 84),Z7399,(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z2084,(R u127 (R u109 Z3143 109) 127),(R (R Z5000 u76 76) u91 91)⟩⟩,⟨⟨⟨Z159,(R Z5789 u102 102),Z159,Z159⟩,⟨Z1193,Z7618,Z1193,Z1193⟩,(R u45 (R u43 Z2383 43) 45),Z3500⟩,⟨⟨(R u16 Z361 16),Z6742,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u32 32),(R Z7780 u94 94),(R (R (R Z1545 u14 14) u26 26) u32 32),(R (R (R Z1545 u14 14) u26 26) u32 32)⟩,Z2626,Z3761⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z7078,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,Z1889,(R u56 Z2861 56),(R (R (R Z4560 u32 32) u96 96) u102 102)⟩,⟨⟨Z1072,Z7430,Z1072,Z1072⟩,Z2178,Z3189,(R (R Z5048 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5470 u32 32) u96 96) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u70 Z1124 70),Z7485,(R u70 Z1124 70),(R u70 Z1124 70)⟩,(R u107 Z2239 107),(R u127 (R Z3260 u111 111) 127)⟩,⟨⟨(R u65 Z232 65),Z6338,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1278 u26 26),(R Z7658 u94 94),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u113 Z2507 113),Z3575⟩,⟨⟨(R u65 Z440 65),Z6812,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1754,Z7807,Z1754,Z1754⟩,Z2731,Z3859⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z7167,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,Z2026,Z2978,(R (R Z4849 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5708 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1156,Z7560,Z1156,Z1156⟩,(R u107 Z2273 107),Z3327⟩,⟨⟨Z321,Z6470,Z321,Z321⟩,⟨Z1371,Z7679,Z1371,Z1371⟩,(R u49 Z2525 49),Z3653⟩,⟨⟨(R u43 Z519 43),(R Z6851 u94 94),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u107 Z1827 107),Z7837,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u56 Z2791 56),(R (R Z4012 u32 32) u96 96)⟩,⟨⟨(R u84 Z1016 84),(R Z7259 u94 94),(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z2058,(R Z3074 u28 28),(R (R Z4929 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R (R Z5765 u32 32) u96 96) u102 102) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1181,(R Z7600 u94 94),Z1181,Z1181⟩,(R u45 Z2330 45),Z3417⟩,⟨⟨Z344,Z6658,Z344,Z344⟩,⟨Z1507,Z7719,Z1507,Z1507⟩,(R u49 Z2576 49),Z3710⟩,⟨⟨(R u109 Z660 109),Z6873,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1870,(R u56 Z2847 56),Z4248⟩,⟨⟨(R u92 (R u84 Z1035 84) 92),Z7415,(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,(R (R Z2099 u102 102) u120 120),(R u109 Z3151 109),(R (R (R Z5012 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5830 u102 102),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1197,Z7622,Z1197,Z1197⟩,Z2456,Z3506⟩,⟨⟨(R u16 Z371 16),(R Z6755 u94 94),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1586,(R Z7784 u94 94),Z1586,Z1586⟩,(R u84 Z2664 84),Z3771⟩,⟨⟨(R u16 Z782 16),Z7103,(R u16 Z782 16),(R u16 Z782 16)⟩,(R u109 Z1930 109),(R u56 Z2866 56),(R (R Z4570 u32 32) u96 96)⟩,⟨⟨Z1089,(R Z7454 u94 94),Z1089,Z1089⟩,Z2204,Z3205,(R (R Z5258 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5532 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u70 Z1131 70),(R Z7503 u94 94),(R u70 Z1131 70),(R u70 Z1131 70)⟩,(R u43 Z2243 43),Z3264⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z6382,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R Z1306 u91 91),Z7664,(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u113 Z2511 113),Z3596⟩,⟨⟨Z463,Z6822,Z463,Z463⟩,⟨Z1773,Z7812,Z1773,Z1773⟩,(R u56 Z2750 56),Z3863⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z7198,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,(R Z2043 u111 111),(R u90 Z2990 90),(R (R Z4862 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5712 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1161,Z7570,Z1161,Z1161⟩,(R u45 Z2312 45),Z3351⟩,⟨⟨Z329,Z6513,Z329,Z329⟩,⟨Z1466,Z7683,Z1466,Z1466⟩,(R u49 Z2530 49),Z3672⟩,⟨⟨(R u107 Z556 107),(R Z6855 u94 94),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1837,Z7844,Z1837,Z1837⟩,(R u127 Z2827 127),(R (R (R Z4083 u32 32) u76 76) u96 96)⟩,⟨⟨(R u84 Z1022 84),(R Z7264 u94 94),(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z2062,(R Z3078 u28 28),(R (R Z4958 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5771 u32 32) u96 96) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1185,(R Z7604 u94 94),Z1185,Z1185⟩,(R u45 Z2335 45),Z3464⟩,⟨⟨Z348,Z6677,Z348,Z348⟩,⟨(R Z1514 u94 94),(R Z7771 u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u49 Z2591 49),Z3719⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z6880,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,Z1879,(R u56 Z2852 56),(R (R Z4332 u32 32) u96 96)⟩,⟨⟨Z1051,Z7419,Z1051,Z1051⟩,(R u109 (R u107 Z2139 107) 109),Z3173,(R (R (R Z5016 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5994 u94 94),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1201,Z7627,Z1201,Z1201⟩,(R (R Z2483 u80 80) u111 111),Z3522⟩,⟨⟨(R u70 Z380 70),(R Z6784 u94 94),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u127 Z1613 127),(R Z7788 u94 94),(R u127 Z1613 127),(R u127 Z1613 127)⟩,(R u49 Z2688 49),Z3818⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7116,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1964,(R u113 Z2924 113),(R (R (R Z4580 u32 32) u96 96) u124 124)⟩,⟨⟨Z1094,(R Z7458 u94 94),Z1094,Z1094⟩,(R u43 Z2217 43),(R Z3209 u94 94),(R (R Z5271 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5548 u32 32) u96 96) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1143 u94 94),(R Z7532 u94 94),(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u43 Z2247 43),(R u56 Z3281 56)⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z6426,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u90 Z1341 90),Z7669,(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u113 Z2516 113),Z3610⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z6826,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1781,Z7822,Z1781,Z1781⟩,(R (R Z2781 u102 102) u120 120),Z3874⟩,⟨⟨(R Z958 u20 20),(R Z7218 u94 94),(R Z958 u20 20),(R Z958 u20 20)⟩,(R Z2048 u111 111),Z2999,(R Z4868 u102 102)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z5754 u32 32) u96 96),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1167,Z7574,Z1167,Z1167⟩,(R u109 Z2317 109),Z3359⟩,⟨⟨Z333,(R Z6578 u94 94),Z333,Z333⟩,⟨Z1471,(R Z7701 u94 94),Z1471,Z1471⟩,(R u113 Z2550 113),Z3680⟩,⟨⟨Z618,Z6859,Z618,Z618⟩,⟨Z1856,Z7848,Z1856,Z1856⟩,(R u127 Z2833 127),(R Z4208 u91 91)⟩,⟨⟨(R u92 (R u84 Z1026 84) 92),Z7286,(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,(R u56 Z2068 56),(R u127 (R u109 Z3134 109) 127),(R (R Z4991 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5777 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1189,Z7611,Z1189,Z1189⟩,(R u109 (R u78 Z2359 78) 109),Z3493⟩,⟨⟨Z353,Z6702,Z353,Z353⟩,⟨Z1518,(R Z7776 u94 94),Z1518,Z1518⟩,(R u113 Z2605 113),Z3756⟩,⟨⟨(R u16 Z732 16),Z7069,(R u16 Z732 16),(R u16 Z732 16)⟩,Z1885,(R u56 Z2857 56),(R (R Z4516 u32 32) u96 96)⟩,⟨⟨Z1065,Z7426,Z1065,Z1065⟩,Z2174,Z3181,(R (R Z5031 u76 76) u102 102)⟩⟩,⟨⟨⟨Z194,Z6018,Z194,Z194⟩,⟨(R (R Z1222 u20 20) u32 32),Z7638,(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,(R u49 Z2490 49),Z3547⟩,⟨⟨(R u70 Z391 70),Z6789,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7792 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2712 113),Z3828⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7140 u94 94),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1969 u6 6),Z2946,(R Z4700 u124 124)⟩,⟨⟨Z1099,Z7469,Z1099,Z1099⟩,(R u107 Z2226 107),(R u127 Z3241 127),(R Z5290 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20827 ok20827)
