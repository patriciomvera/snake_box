import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s33691 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 204071) (lf 8601227433662506) (lf 3589)) (node (lf 5372024290913567754) (lf 34132786206) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 5840189336935760900) (lf 7473266470984750) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 61196965) (lf 14311925774344) (lf 61196965) (lf 61196965))) (node (node (lf 26887656068) (lf 217429) (lf 16242520913976) (lf 26887656068)) (node (lf 32123999911) (lf 28502960186) (lf 32123999911) (lf 32123999911)) (node (lf 11688645606021700) (lf 8952248670928954) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 31871060172) (lf 16786641680398) (lf 31871060172) (lf 31871060172))) (node (node (lf 77335) (lf 44123688) (lf 17624163474494) (lf 77335)) (node (lf 5552520258781471780) (lf 7259959066123294) (lf 5552520258781471780) (lf 5552520258781471780)) (node (lf 6128983214411523140) (lf 15972892200996) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 16808995413) (lf 12116655890468) (lf 16808995413) (lf 16808995413))) (node (node (lf 31050257063) (lf 15417633194038) (lf 31050257063) (lf 31050257063)) (node (lf 16793237037) (lf 6556822717099048) (lf 16793237037) (lf 16793237037)) (node (lf 25475669) (lf 16799551514734) (lf 25475669) (lf 25475669)) (node (lf 34560931575) (lf 8316178505166886) (lf 34560931575) (lf 34560931575)))) (node (node (node (lf 83591) (lf 214325) (lf 15966568216624) (lf 83591)) (node (lf 8200149547) (lf 45115436) (lf 8200149547) (lf 8200149547)) (node (lf 54365831) (lf 14593515615284) (lf 54365831) (lf 54365831)) (node (lf 61198023) (lf 8317823746088968) (lf 61198023) (lf 61198023))) (node (node (lf 88709) (lf 220075) (lf 9023166903013432) (lf 88709)) (node (lf 25133) (lf 52490312) (lf 25133) (lf 25133)) (node (lf 6020121941324106766) (lf 17480549986368) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34288293551) (lf 8601223675566094) (lf 34288293551) (lf 34288293551))) (node (node (lf 49100435) (lf 55674452) (lf 8601232533936208) (lf 49100435)) (node (lf 24878337687) (lf 6767927609027614) (lf 24878337687) (lf 24878337687)) (node (lf 60999) (lf 29975148586) (lf 60999) (lf 60999)) (node (lf 33353331) (lf 8175440747327524) (lf 33353331) (lf 33353331))) (node (node (lf 14103629349) (lf 15419385626688) (lf 14103629349) (lf 14103629349)) (node (lf 17062723127) (lf 8950596987555880) (lf 17062723127) (lf 17062723127)) (node (lf 115423) (lf 6485212726839304) (lf 115423) (lf 115423)) (node (lf 17347441217) (lf 9021515219640358) (lf 17347441217) (lf 17347441217)))) (node (node (node (lf 39129733) (lf 203069) (lf 8599304093605936) (lf 39129733)) (node (lf 31856089765) (lf 27426068526) (lf 31856089765) (lf 31856089765)) (node (lf 28104298121) (lf 27681397812) (lf 28104298121) (lf 28104298121)) (node (lf 6489412817325690920) (lf 11289068849166) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 14177456166022) (lf 216433) (lf 16381571008572) (lf 14177456166022)) (node (lf 5514450355327091730) (lf 34146942036) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 21274189) (lf 27412983884) (lf 21274189) (lf 21274189)) (node (lf 33873489) (lf 12251947361300) (lf 33873489) (lf 33873489))) (node (node (lf 38679904286) (lf 14044987168798) (lf 38679904286) (lf 38679904286)) (node (lf 16257413673) (lf 13215377424414) (lf 16257413673) (lf 16257413673)) (node (lf 8670640303869078) (lf 16246162642992) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 6777925770117435448) (lf 7331840444631076) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 14107824649) (lf 15420594372684) (lf 14107824649) (lf 14107824649)) (node (lf 5733016363414871070) (lf 23116933164) (lf 5733016363414871070) (lf 5733016363414871070)) (node (lf 58983) (lf 8314937528044552) (lf 58983) (lf 58983)) (node (lf 34560655552) (lf 12667216490538) (lf 34560655552) (lf 34560655552)))) (node (node (node (lf 52236935) (lf 213321) (lf 16241715607602) (lf 52236935)) (node (lf 8468059663) (lf 63540) (lf 8468059663) (lf 8468059663)) (node (lf 8177645701662856) (lf 14180672379958) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 65919723) (lf 7330463102296078) (lf 65919723) (lf 65919723))) (node (node (lf 13380115) (lf 201607) (lf 17624163474492) (lf 13380115)) (node (lf 8201201189) (lf 11566109970462) (lf 8201201189) (lf 8201201189)) (node (lf 28105874121) (lf 16246152157192) (lf 28105874121) (lf 28105874121)) (node (lf 12956659544530992) (lf 11429460593700) (lf 12956659544530992) (lf 12956659544530992))) (node (node (lf 5263726381305709572) (lf 14044990838828) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 8471209515) (lf 8952244912832542) (lf 8471209515) (lf 8471209515)) (node (lf 6237280849675981850) (lf 34393341500) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 17346914925) (lf 6485629070234662) (lf 17346914925) (lf 17346914925))) (node (node (lf 31317117577) (lf 34142485624) (lf 31317117577) (lf 31317117577)) (node (lf 5769115597764849712) (lf 23386417198) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 124579) (lf 8315624722817032) (lf 124579) (lf 124579)) (node (lf 216337) (lf 13491852311594) (lf 216337) (lf 216337))))) (node (node (node (node (lf 9735) (lf 199979) (lf 12255704933424) (lf 9735)) (node (lf 31587130027) (lf 24471694376) (lf 31587130027) (lf 31587130027)) (node (lf 28641168005) (lf 8951422426589230) (lf 28641168005) (lf 28641168005)) (node (lf 64342725) (lf 16785836374024) (lf 64342725) (lf 64342725))) (node (node (lf 11286027) (lf 214359) (lf 15967641959480) (lf 11286027)) (node (lf 16378903745702) (lf 34140126266) (lf 16378903745702) (lf 16378903745702)) (node (lf 62233291) (lf 13769696645184) (lf 62233291) (lf 62233291)) (node (lf 16317982808236) (lf 17611278547982) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 41758343) (lf 51207214) (lf 9021519246172228) (lf 41758343)) (node (lf 8470687283) (lf 11978427882526) (lf 8470687283) (lf 8470687283)) (node (lf 32940337813) (lf 17622159654948) (lf 32940337813) (lf 32940337813)) (node (lf 6705727369736931380) (lf 8315628480913444) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 31052357287) (lf 13770116599866) (lf 31052357287) (lf 31052357287)) (node (lf 16793233965) (lf 7471891276133416) (lf 16793233965) (lf 16793233965)) (node (lf 32815701) (lf 9776435043336) (lf 32815701) (lf 32815701)) (node (lf 9024756340350174) (lf 14315952306214) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 99979) (lf 214327) (lf 17615841949744) (lf 99979)) (node (lf 14645746219) (lf 26888671276) (lf 14645746219) (lf 14645746219)) (node (lf 14112034313) (lf 14182002491444) (lf 14112034313) (lf 14112034313)) (node (lf 64868007) (lf 8319473013542920) (lf 64868007) (lf 64868007))) (node (node (lf 73231) (lf 207203) (lf 9023579219876920) (lf 73231)) (node (lf 23802501801) (lf 28507678796) (lf 23802501801) (lf 23802501801)) (node (lf 32132931275) (lf 14045648296008) (lf 32132931275) (lf 32132931275)) (node (lf 17486886587598) (lf 6485214337452052) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 57750676) (lf 83576) (lf 8390129521055848) (lf 57750676)) (node (lf 12668992310422) (lf 12528183700510) (lf 12668992310422) (lf 12668992310422)) (node (lf 114393) (lf 15971283161130) (lf 114393) (lf 114393)) (node (lf 66973427) (lf 9019865683750948) (lf 66973427) (lf 66973427))) (node (node (lf 7661178377) (lf 17480549959232) (lf 7661178377) (lf 7661178377)) (node (lf 8471211567) (lf 14178792283176) (lf 8471211567) (lf 8471211567)) (node (lf 115297) (lf 8174062599686152) (lf 115297) (lf 115297)) (node (lf 17346916961) (lf 6486041923969066) (lf 17346916961) (lf 17346916961)))) (node (node (node (lf 84613) (lf 203071) (lf 9023165829271600) (lf 84613)) (node (lf 89647) (lf 45674542) (lf 89647) (lf 89647)) (node (lf 28104297097) (lf 17484844941364) (lf 28104297097) (lf 28104297097)) (node (lf 31333140648) (lf 8385169639098382) (lf 31333140648) (lf 31333140648))) (node (node (lf 7689) (lf 199029) (lf 16245742149692) (lf 7689)) (node (lf 25146779283) (lf 63608) (lf 25146779283) (lf 25146779283)) (node (lf 25469519) (lf 15421649502292) (lf 25469519) (lf 25469519)) (node (lf 28627537) (lf 19880507412) (lf 28627537) (lf 28627537))) (node (node (lf 26147) (lf 26213939230) (lf 26147) (lf 26147)) (node (lf 10985779033828392) (lf 8950595645378590) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 31765077) (lf 17622162800688) (lf 31765077) (lf 31765077)) (node (lf 6777925769845846072) (lf 8599302482993188) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 31317118629) (lf 15420854419534) (lf 31317118629) (lf 31317118629)) (node (lf 17071677) (lf 12530061700140) (lf 17071677) (lf 17071677)) (node (lf 120549) (lf 11700580930568) (lf 120549) (lf 120549)) (node (lf 199555) (lf 8175441552633898) (lf 199555) (lf 199555)))) (node (node (node (lf 43855495) (lf 212301) (lf 16379155086386) (lf 43855495)) (node (lf 14914706983) (lf 26891292726) (lf 14914706983) (lf 14914706983)) (node (lf 20223499) (lf 15417622970422) (lf 20223499) (lf 20223499)) (node (lf 62772939) (lf 9019312975142926) (lf 62772939) (lf 62772939))) (node (node (lf 47003283) (lf 215421) (lf 16244131530814) (lf 47003283)) (node (lf 15717393957) (lf 11840970053662) (lf 15717393957) (lf 15717393957)) (node (lf 28105611464) (lf 29967808526) (lf 28105611464) (lf 28105611464)) (node (lf 64875251) (lf 8314941286140964) (lf 64875251) (lf 64875251))) (node (node (lf 8033879178167428) (lf 13426113413166) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 33737762475) (lf 11842312230952) (lf 33737762475) (lf 33737762475)) (node (lf 128733) (lf 31999188030) (lf 128733) (lf 128733)) (node (lf 6849983639570143324) (lf 8315216432485414) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 31321313929) (lf 23395327006) (lf 31321313929) (lf 31321313929)) (node (lf 67207864) (lf 7893829671742510) (lf 67207864) (lf 67207864)) (node (lf 28627557) (lf 7330599735944200) (lf 28627557) (lf 28627557)) (node (lf 210207) (lf 7331841249937450) (lf 210207) (lf 210207))))) (node (node (node (node (lf 4650039322884967428) (lf 216367) (lf 7331017421516848) (lf 4650039322884967428)) (node (lf 31590276779) (lf 27424495656) (lf 31590276779) (lf 31590276779)) (node (lf 7473132551373956) (lf 23386452014) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 118375) (lf 15961199508488) (lf 118375) (lf 118375))) (node (node (lf 87691) (lf 215387) (lf 9020693001832504) (lf 87691)) (node (lf 16378768215182) (lf 28504533056) (lf 16378768215182) (lf 16378768215182)) (node (lf 62235341) (lf 8951012525644864) (lf 62235341) (lf 62235341)) (node (lf 29152815) (lf 8388193296097294) (lf 29152815) (lf 29152815))) (node (node (lf 15482395) (lf 48842298) (lf 8601230923323460) (lf 15482395)) (node (lf 15986880039) (lf 13215362738206) (lf 15986880039) (lf 15986880039)) (node (lf 7755433910044820) (lf 14527770435622) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 32946899156) (lf 6486178557617188) (lf 32946899156) (lf 32946899156))) (node (node (lf 8104935923207842) (lf 25007288378) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 11126790997698604) (lf 7472303592996904) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 115421) (lf 8594763239398408) (lf 115421) (lf 115421)) (node (lf 17557085609182) (lf 16789862905894) (lf 17557085609182) (lf 17557085609182)))) (node (node (node (lf 68101) (lf 201017) (lf 16791205084208) (lf 68101)) (node (lf 14645746213) (lf 30109909036) (lf 14645746213) (lf 14645746213)) (node (lf 14114132489) (lf 17480549957684) (lf 14114132489) (lf 14114132489)) (node (lf 31773287) (lf 8601222870259720) (lf 31773287) (lf 31773287))) (node (node (lf 23529856651) (lf 207209) (lf 31165807676) (lf 23529856651)) (node (lf 13217941772456) (lf 34144844876) (lf 13217941772456) (lf 13217941772456)) (node (lf 32132404879) (lf 8951013599386696) (lf 32132404879) (lf 32132404879)) (node (lf 17486885526702) (lf 9018489146722324) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 29838095510) (lf 99964) (lf 9023585662327912) (lf 29838095510)) (node (lf 16929599868054) (lf 7471889933956126) (lf 16929599868054) (lf 16929599868054)) (node (lf 108231) (lf 17620550615082) (lf 108231) (lf 108231)) (node (lf 64868023) (lf 15964957603876) (lf 64868023) (lf 64868023))) (node (node (lf 6587435529) (lf 15420057501768) (lf 6587435529) (lf 6587435529)) (node (lf 17062196783) (lf 8952246255009832) (lf 17062196783) (lf 17062196783)) (node (lf 9022690991124688) (lf 9018487536109576) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 17346904641) (lf 7330466860392490) (lf 17346904641) (lf 17346904641)))) (node (node (node (lf 51726981) (lf 215361) (lf 9023578146135088) (lf 51726981)) (node (lf 14911036971) (lf 48788532) (lf 14911036971) (lf 14911036971)) (node (lf 29180138121) (lf 6768205708162102) (lf 29180138121) (lf 29180138121)) (node (lf 31332602024) (lf 6204150870201358) (lf 31332602024) (lf 31332602024))) (node (node (lf 41487) (lf 203659) (lf 16248963387452) (lf 41487)) (node (lf 16655125669538) (lf 6415121812836382) (lf 16655125669538) (lf 16655125669538)) (node (lf 21273161) (lf 15346490689544) (lf 21273161) (lf 21273161)) (node (lf 28615217) (lf 16787446986772) (lf 28615217) (lf 28615217))) (node (node (lf 91811) (lf 13770111881256) (lf 91811) (lf 91811)) (node (lf 25818393768) (lf 14177450105886) (lf 25818393768) (lf 25818393768)) (node (lf 59093717) (lf 28374507580) (lf 59093717) (lf 59093717)) (node (lf 32831035) (lf 8600951750447140) (lf 32831035) (lf 32831035))) (node (node (lf 24874667657) (lf 28505339988) (lf 24874667657) (lf 24874667657)) (node (lf 17331158577) (lf 14179329154092) (lf 17331158577) (lf 17331158577)) (node (lf 120551) (lf 8315212405953544) (lf 120551) (lf 120551)) (node (lf 205711) (lf 22833297450) (lf 205711) (lf 205711)))) (node (node (node (lf 19157513) (lf 210255) (lf 9021516830253106) (lf 19157513)) (node (lf 5444222897855679502) (lf 30112530486) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 54367883) (lf 7190831030108218) (lf 54367883) (lf 54367883)) (node (lf 121453) (lf 8175437794537486) (lf 121453) (lf 121453))) (node (node (lf 11422411269) (lf 211867) (lf 17620136927294) (lf 11422411269)) (node (lf 15719494197) (lf 11840987879454) (lf 15719494197) (lf 15719494197)) (node (lf 43603) (lf 14522669618212) (lf 43603) (lf 43603)) (node (lf 65922739) (lf 11704339026980) (lf 65922739) (lf 65922739))) (node (node (lf 7394316839) (lf 27691621428) (lf 7394316839) (lf 7394316839)) (node (lf 33603540122) (lf 7259960408300584) (lf 33603540122) (lf 33603540122)) (node (lf 114331) (lf 15972903735376) (lf 114331) (lf 114331)) (node (lf 6849877879488034876) (lf 8174891259944998) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 8175441434724488) (lf 25811255326) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 35395) (lf 8949635720180782) (lf 35395) (lf 35395)) (node (lf 28625477) (lf 12662653612040) (lf 28625477) (lf 28625477)) (node (lf 199973) (lf 8177090820087850) (lf 199973) (lf 199973))))) (node (node (node (node (lf 83589) (lf 202035) (lf 9019867294363696) (lf 83589)) (node (lf 8245948021818506) (lf 44101672) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 20746823) (lf 14592978742324) (lf 20746823) (lf 20746823)) (node (lf 31247911) (lf 8176261622958088) (lf 31247911) (lf 31247911))) (node (node (lf 44906123) (lf 213345) (lf 9021517635559480) (lf 44906123)) (node (lf 17064495) (lf 34141699136) (lf 17064495) (lf 17064495)) (node (lf 62241485) (lf 15418964099136) (lf 62241485) (lf 62241485)) (node (lf 33349167) (lf 8389842563551246) (lf 33349167) (lf 33349167))) (node (node (lf 95899) (lf 52528712) (lf 8389851421921360) (lf 95899)) (node (lf 5588619561984091158) (lf 21237884958) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 45639) (lf 15348110221354) (lf 45639) (lf 45639)) (node (lf 32946899156) (lf 8597240898675748) (lf 32946899156) (lf 32946899156))) (node (node (lf 86569) (lf 13770118172736) (lf 86569) (lf 86569)) (node (lf 8740697631) (lf 7191378370007080) (lf 8740697631) (lf 8740697631)) (node (lf 49759) (lf 5851894024521736) (lf 49759) (lf 49759)) (node (lf 17347443297) (lf 7331840713066534) (lf 17347443297) (lf 17347443297)))) (node (node (node (lf 9710085) (lf 212283) (lf 8317004481071152) (lf 9710085)) (node (lf 45438629) (lf 45639726) (lf 45438629) (lf 45438629)) (node (lf 28104298181) (lf 27411912756) (lf 28104298181) (lf 28104298181)) (node (lf 31773257) (lf 8595176361568270) (lf 31773257) (lf 31773257))) (node (node (lf 27824823943) (lf 205711) (lf 34393324604) (lf 27824823943)) (node (lf 25816291496) (lf 34145369166) (lf 25816291496) (lf 25816291496)) (node (lf 8389164252630158) (lf 7895482965728332) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 29153841) (lf 7330463907602452) (lf 29153841) (lf 29153841))) (node (node (lf 33311) (lf 26213902366) (lf 9023998516062316) (lf 33311)) (node (lf 16257413687) (lf 7050089782607902) (lf 16257413687) (lf 16257413687)) (node (lf 126687) (lf 14527773057072) (lf 126687) (lf 126687)) (node (lf 17345866297) (lf 17614231336996) (lf 17345866297) (lf 17345866297))) (node (node (lf 14103628297) (lf 14183643782220) (lf 14103628297) (lf 14103628297)) (node (lf 17062194719) (lf 12530044397612) (lf 17062194719) (lf 17062194719)) (node (lf 52837) (lf 11425702497288) (lf 52837) (lf 52837)) (node (lf 33866305) (lf 8597104265027626) (lf 33866305) (lf 33866305)))) (node (node (node (lf 18632199) (lf 202053) (lf 8597655094587442) (lf 18632199)) (node (lf 8468585999) (lf 54041652) (lf 8468585999) (lf 8468585999)) (node (lf 7614145052117128) (lf 7894517940256822) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 28628523) (lf 8174475721856014) (lf 28628523) (lf 28628523))) (node (node (lf 21258761) (lf 215971) (lf 16386939738172) (lf 21258761)) (node (lf 8202250803) (lf 7189178004557854) (lf 8202250803) (lf 8202250803)) (node (lf 25469513) (lf 29966235656) (lf 25469513) (lf 25469513)) (node (lf 33858097) (lf 9023986704902164) (lf 33858097) (lf 33858097))) (node (node (lf 5262036981152760836) (lf 26216558632) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 95803) (lf 14589768017950) (lf 95803) (lf 95803)) (node (lf 47691) (lf 31999188028) (lf 47691) (lf 47691)) (node (lf 66975419) (lf 9023439096567844) (lf 66975419) (lf 66975419))) (node (node (lf 23800924809) (lf 30107564128) (lf 23800924809) (lf 23800924809)) (node (lf 17331157561) (lf 17477865633836) (lf 17331157561) (lf 17331157561)) (node (lf 124651) (lf 12112897269768) (lf 124651) (lf 124651)) (node (lf 220075) (lf 16240641865770) (lf 220075) (lf 220075)))) (node (node (node (lf 22584560772) (lf 221519) (lf 24712345656) (lf 22584560772)) (node (lf 23802498703) (lf 25818595386) (lf 23802498703) (lf 23802498703)) (node (lf 14651005509) (lf 13768892387386) (lf 14651005509) (lf 14651005509)) (node (lf 16805829165) (lf 14312731080718) (lf 16805829165) (lf 16805829165))) (node (node (lf 18977863510532) (lf 219519) (lf 17623358165054) (lf 18977863510532)) (node (lf 8201194005) (lf 6415534129699870) (lf 8201194005) (lf 8201194005)) (node (lf 124627) (lf 28362962980) (lf 124627) (lf 124627)) (node (lf 16271074901) (lf 8385584908751908) (lf 16271074901) (lf 16271074901))) (node (node (lf 5299825683971458054) (lf 42790964) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8740173357) (lf 14591099693096) (lf 8740173357) (lf 8740173357)) (node (lf 128715) (lf 16386966215788) (lf 128715) (lf 128715)) (node (lf 6886012574028586078) (lf 12254363280422) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 14376786475) (lf 28495620126) (lf 14376786475) (lf 14376786475)) (node (lf 100933) (lf 13217524908078) (lf 100933) (lf 100933)) (node (lf 26511909) (lf 8597649457442824) (lf 26511909) (lf 26511909)) (node (lf 208165) (lf 8389846321647658) (lf 208165) (lf 208165)))))) (node (node (node (node (node (lf 5637) (lf 207143) (lf 9023439901874218) (lf 5637)) (node (lf 5372024291182003210) (lf 23129511976) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 28642218693) (lf 14179597589550) (lf 28642218693) (lf 28642218693)) (node (lf 64346853) (lf 15961199507464) (lf 64346853) (lf 64346853))) (node (node (lf 71179) (lf 218453) (lf 16379960391736) (lf 71179)) (node (lf 32123999887) (lf 30113579066) (lf 32123999887) (lf 32123999887)) (node (lf 54893259) (lf 24997064762) (lf 54893259) (lf 54893259)) (node (lf 31871060140) (lf 17611278546958) (lf 31871060140) (lf 31871060140))) (node (node (lf 14433815) (lf 51204136) (lf 17624968783934) (lf 14433815)) (node (lf 5552520258781471764) (lf 7471065300229150) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 6128138514200037396) (lf 16246159497252) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 16808995381) (lf 6908253586874404) (lf 16808995381) (lf 16808995381))) (node (node (lf 24606232199) (lf 24470417462) (lf 24606232199) (lf 24606232199)) (node (lf 8740170285) (lf 7893828866436136) (lf 8740170285) (lf 8740170285)) (node (lf 25475661) (lf 17624188387438) (lf 25475661) (lf 25475661)) (node (lf 34560931567) (lf 8597653483974694) (lf 34560931567) (lf 34560931567)))) (node (node (node (lf 99975) (lf 220469) (lf 16241447172144) (lf 99975)) (node (lf 14642600491) (lf 24472742956) (lf 14642600491) (lf 14642600491)) (node (lf 60657287) (lf 15418152481844) (lf 60657287) (lf 60657287)) (node (lf 61197991) (lf 8388192490790920) (lf 61197991) (lf 61197991))) (node (node (lf 105093) (lf 197987) (lf 8390123078604856) (lf 105093)) (node (lf 17064489) (lf 52492360) (lf 17064489) (lf 17064489)) (node (lf 6020685853485732878) (lf 17480549988416) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 34288291535) (lf 9023436143777806) (lf 34288291535) (lf 34288291535))) (node (node (lf 49100427) (lf 58803808) (lf 9023445002147920) (lf 49100427)) (node (lf 33200369319) (lf 7471615056047134) (lf 33200369319) (lf 33200369319)) (node (lf 60951) (lf 28364536874) (lf 60951) (lf 60951)) (node (lf 31254071) (lf 8316178236731428) (lf 31254071) (lf 31254071))) (node (node (lf 7663276583) (lf 26222850112) (lf 7663276583) (lf 7663276583)) (node (lf 8740691487) (lf 7262021992618024) (lf 8740691487) (lf 8740691487)) (node (lf 114383) (lf 11288263542792) (lf 114383) (lf 114383)) (node (lf 33881697) (lf 8319477040074790) (lf 33881697) (lf 33881697)))) (node (node (node (lf 43324037) (lf 205117) (lf 9021516561817648) (lf 43324037)) (node (lf 62218925) (lf 27694505006) (lf 62218925) (lf 62218925)) (node (lf 31325523593) (lf 15421642156084) (lf 31325523593) (lf 31325523593)) (node (lf 31333388969) (lf 7329638468569102) (lf 31333388969) (lf 31333388969))) (node (node (lf 14179603649670) (lf 218023) (lf 16793889441852) (lf 14179603649670)) (node (lf 5516420955310679586) (lf 58781792) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 21274189) (lf 17482160601164) (lf 21274189) (lf 21274189)) (node (lf 33873457) (lf 8597238751192084) (lf 33873457) (lf 33873457))) (node (node (lf 18979) (lf 14594742986782) (lf 18979) (lf 18979)) (node (lf 10981929802819624) (lf 13215378472990) (lf 10981929802819624) (lf 10981929802819624)) (node (lf 111193) (lf 16247773255728) (lf 111193) (lf 111193)) (node (lf 6777925770117427256) (lf 9020690317477924) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 23800925861) (lf 27431596108) (lf 23800925861) (lf 23800925861)) (node (lf 98881) (lf 23117981740) (lf 98881) (lf 98881)) (node (lf 58987) (lf 6204150064894984) (lf 58987) (lf 58987)) (node (lf 34560655552) (lf 12667217014826) (lf 34560655552) (lf 34560655552)))) (node (node (node (lf 39657095) (lf 214345) (lf 16791473518642) (lf 39657095)) (node (lf 14914706987) (lf 66649140) (lf 14914706987) (lf 14914706987)) (node (lf 104011) (lf 7895892329801782) (lf 104011) (lf 104011)) (node (lf 62248651) (lf 8174888038719502) (lf 62248651) (lf 62248651))) (node (node (lf 39660179) (lf 211325) (lf 17624968783932) (lf 39660179)) (node (lf 8201201173) (lf 11566111019038) (lf 8201201173) (lf 8201201173)) (node (lf 30253883085) (lf 14521858541582) (lf 30253883085) (lf 30253883085)) (node (lf 124531) (lf 11429461117988) (lf 124531) (lf 124531))) (node (node (lf 30781297317) (lf 14182429793324) (lf 30781297317) (lf 30781297317)) (node (lf 16525325867) (lf 21238968350) (lf 16525325867) (lf 16525325867)) (node (lf 114397) (lf 34418262076) (lf 114397) (lf 114397)) (node (lf 17346914877) (lf 11704606938150) (lf 17346914877) (lf 17346914877))) (node (node (lf 24876765833) (lf 34142485628) (lf 24876765833) (lf 24876765833)) (node (lf 34544644785) (lf 6556823522405422) (lf 34544644785) (lf 34544644785)) (node (lf 100003) (lf 9019312169836552) (lf 100003) (lf 100003)) (node (lf 198933) (lf 14316489178154) (lf 198933) (lf 198933))))) (node (node (node (node (lf 34311) (lf 203051) (lf 8315767530480688) (lf 34311)) (node (lf 25144153739) (lf 25008567336) (lf 25144153739) (lf 25144153739)) (node (lf 30788651653) (lf 15416548180014) (lf 30788651653) (lf 30788651653)) (node (lf 64342693) (lf 17610473240584) (lf 64342693) (lf 64342693))) (node (node (lf 19682827) (lf 218455) (lf 16242520915000) (lf 19682827)) (node (lf 8385998717799566) (lf 26893914176) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 31864494789) (lf 7895343916161088) (lf 31864494789) (lf 31864494789)) (node (lf 31869474988) (lf 7331837491841038) (lf 31869474988) (lf 31869474988))) (node (node (lf 48053911) (lf 83508) (lf 8319481066606660) (lf 48053911)) (node (lf 7664854567) (lf 8948808938970142) (lf 7664854567) (lf 7664854567)) (node (lf 32941386389) (lf 14522670142502) (lf 32941386389) (lf 32941386389)) (node (lf 6705586425683814452) (lf 8385997225615396) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 31050256007) (lf 14044994508858) (lf 31050256007) (lf 31050256007)) (node (lf 11122667829094444) (lf 7894103744345128) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 32815693) (lf 7328125834763272) (lf 32815693) (lf 32815693)) (node (lf 17626477227230) (lf 15965226039334) (lf 17626477227230) (lf 17626477227230)))) (node (node (node (lf 83603) (lf 219447) (lf 15966568217648) (lf 83603)) (node (lf 8200149541) (lf 27425544236) (lf 8200149541) (lf 8200149541)) (node (lf 14114132549) (lf 14594320924724) (lf 14114132549) (lf 14114132549)) (node (lf 60657319) (lf 8600947992350728) (lf 60657319) (lf 60657319))) (node (node (lf 12336655) (lf 209251) (lf 9023991536740408) (lf 12336655)) (node (lf 25950510765) (lf 30118297676) (lf 25950510765) (lf 25950510765)) (node (lf 28105873039) (lf 14045649344584) (lf 28105873039) (lf 28105873039)) (node (lf 17486886587566) (lf 11289874155540) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 81439) (lf 61507) (lf 8601235755161704) (lf 81439)) (node (lf 16929735402662) (lf 8949358694788126) (lf 16929735402662) (lf 16929735402662)) (node (lf 111303) (lf 16246161070122) (lf 111303) (lf 111303)) (node (lf 64874167) (lf 22027991076) (lf 64874167) (lf 64874167))) (node (node (lf 14107824679) (lf 14045667956808) (lf 14107824679) (lf 14107824679)) (node (lf 8471211551) (lf 8951009304419368) (lf 8471211551) (lf 8471211551)) (node (lf 6345578553394901072) (lf 8314800089090056) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 17346916929) (lf 12117460672554) (lf 17346916929) (lf 17346916929)))) (node (node (node (lf 100997) (lf 205119) (lf 8390122004863024) (lf 100997)) (node (lf 6589011495) (lf 45676590) (lf 6589011495) (lf 6589011495)) (node (lf 31329718981) (lf 32567348) (lf 31329718981) (lf 31329718981)) (node (lf 16042568028328) (lf 8596275873204238) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 12852745) (lf 200053) (lf 16383181627452) (lf 12852745)) (node (lf 32664022707) (lf 66649208) (lf 32664022707) (lf 32664022707)) (node (lf 25469519) (lf 30097338464) (lf 25469519) (lf 25469519)) (node (lf 28627505) (lf 14313536387092) (lf 28627505) (lf 28627505))) (node (node (lf 84643) (lf 17480961031198) (lf 84643) (lf 84643)) (node (lf 10985779033827368) (lf 7473126884546590) (lf 10985779033827368) (lf 10985779033827368)) (node (lf 25473609) (lf 15971286831160) (lf 25473609) (lf 25473609)) (node (lf 128635) (lf 9021514951204900) (lf 128635) (lf 128635))) (node (node (lf 24876765863) (lf 27700031566) (lf 24876765863) (lf 24876765863)) (node (lf 8740696625) (lf 12530062748716) (lf 8740696625) (lf 8740696625)) (node (lf 124645) (lf 6907837511914504) (lf 124645) (lf 124645)) (node (lf 201607) (lf 8316179042037802) (lf 201607) (lf 201607)))) (node (node (node (lf 52252295) (lf 215373) (lf 16791473519666) (lf 52252295)) (node (lf 14910508559) (lf 27428165686) (lf 14910508559) (lf 14910508559)) (node (lf 54368971) (lf 8952248134058038) (lf 54368971) (lf 54368971)) (node (lf 62772907) (lf 12251141530638) (lf 62772907) (lf 62772907))) (node (node (lf 7400970914441363) (lf 217469) (lf 15970863194174) (lf 7400970914441363)) (node (lf 15717393941) (lf 7189452882466846) (lf 15717393941) (lf 15717393941)) (node (lf 30119664844) (lf 16246153730062) (lf 30119664844) (lf 30119664844)) (node (lf 65923827) (lf 6204153822991396) (lf 65923827) (lf 65923827))) (node (node (lf 15690632610948) (lf 23396675630) (lf 15690632610948) (lf 15690632610948)) (node (lf 25145463962) (lf 11979751185448) (lf 25145463962) (lf 25145463962)) (node (lf 113307) (lf 14527778299972) (lf 113307) (lf 113307)) (node (lf 6849983639570143292) (lf 8596691411293222) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 6486041818646664) (lf 41445406) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 67207856) (lf 6768204634420270) (lf 67207856) (lf 67207856)) (node (lf 30724709) (lf 8175024672367624) (lf 30724709) (lf 30724709)) (node (lf 218399) (lf 8176266186360874) (lf 218399) (lf 218399))))) (node (node (node (node (lf 69253) (lf 220463) (lf 8175442357940272) (lf 69253)) (node (lf 6556273527833738) (lf 27692932136) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 8036082504795268) (lf 17478134067246) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 29151847) (lf 16236078464008) (lf 29151847) (lf 29151847))) (node (node (lf 104075) (lf 218459) (lf 8177092699136056) (lf 104075)) (node (lf 90673) (lf 30115151936) (lf 90673) (lf 90673)) (node (lf 31867640517) (lf 7895893671979072) (lf 31867640517) (lf 31867640517)) (node (lf 33349223) (lf 8599299530203150) (lf 33349223) (lf 33349223))) (node (node (lf 81563) (lf 51213370) (lf 9023443391535172) (lf 81563)) (node (lf 8470160935) (lf 14177439082526) (lf 8470160935) (lf 8470160935)) (node (lf 8600134121530516) (lf 15352404156454) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 64349412) (lf 12254094320676) (lf 64349412) (lf 64349412))) (node (node (lf 8104385361822854) (lf 26221277242) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 11126791401138220) (lf 7894516061208616) (lf 11126791401138220) (lf 11126791401138220)) (node (lf 58043085) (lf 9016975707610120) (lf 58043085) (lf 58043085)) (node (lf 131713) (lf 17614499772454) (lf 131713) (lf 131713)))) (node (node (node (lf 5509637) (lf 205113) (lf 17615841950768) (lf 5509637)) (node (lf 23801976485) (lf 45150252) (lf 23801976485) (lf 23801976485)) (node (lf 5912387943877872708) (lf 26875039796) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 27577929) (lf 9023435338471432) (lf 27577929) (lf 27577929))) (node (node (lf 27824823947) (lf 209257) (lf 31703727164) (lf 27824823947)) (node (lf 23802239144) (lf 28508203086) (lf 23802239144) (lf 23802239144)) (node (lf 8389164252632262) (lf 7895894745720904) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 29153897) (lf 11702191019028) (lf 29153897) (lf 29153897))) (node (node (lf 29838095502) (lf 66668158) (lf 9023997979191400) (lf 29838095502)) (node (lf 94777) (lf 7894102402167838) (lf 94777) (lf 94777)) (node (lf 126675) (lf 28366108720) (lf 126675) (lf 126675)) (node (lf 17487962426550) (lf 16239836559396) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 14105727525) (lf 26894725192) (lf 14105727525) (lf 14105727525)) (node (lf 17062196767) (lf 22581145640) (lf 17062196767) (lf 17062196767)) (node (lf 15491736383696) (lf 5992768952880136) (lf 15491736383696) (lf 15491736383696)) (node (lf 33878625) (lf 8174891796815914) (lf 33878625) (lf 33878625)))) (node (node (node (lf 69127) (lf 222127) (lf 9023990462998576) (lf 69127)) (node (lf 8468586023) (lf 50364468) (lf 8468586023) (lf 8468586023)) (node (lf 31327621769) (lf 7894105623393334) (lf 31327621769) (lf 31327621769)) (node (lf 120427) (lf 6485625849009166) (lf 120427) (lf 120427))) (node (node (lf 21258767) (lf 211321) (lf 16386402865212) (lf 21258767)) (node (lf 16654588003474) (lf 6555859302240286) (lf 16654588003474) (lf 16654588003474)) (node (lf 25469517) (lf 14522662278152) (lf 25469517) (lf 25469517)) (node (lf 33870417) (lf 17612083853332) (lf 33870417) (lf 33870417))) (node (node (lf 84517) (lf 14044989790248) (lf 84517) (lf 84517)) (node (lf 50426550) (lf 14177451154462) (lf 50426550) (lf 50426550)) (node (lf 56994505) (lf 29985120316) (lf 56994505) (lf 56994505)) (node (lf 33355323) (lf 9023164218658852) (lf 33355323) (lf 33355323))) (node (node (lf 31321313959) (lf 17483252431956) (lf 31321313959) (lf 31321313959)) (node (lf 33849919) (lf 14179330202668) (lf 33849919) (lf 33849919)) (node (lf 124647) (lf 8385581150655496) (lf 124647) (lf 124647)) (node (lf 206083) (lf 13491852310570) (lf 206083) (lf 206083)))) (node (node (node (lf 9293627404848132) (lf 215375) (lf 8601228507404338) (lf 9293627404848132)) (node (lf 23802500775) (lf 47771702) (lf 23802500775) (lf 23802500775)) (node (lf 8247326714725514) (lf 13219136569402) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 32823885) (lf 8316175283941390) (lf 32823885) (lf 32823885))) (node (node (lf 18973560415236) (lf 213375) (lf 16248963387454) (lf 18973560415236)) (node (lf 7664323093) (lf 11840988928030) (lf 7664323093) (lf 7664323093)) (node (lf 58963) (lf 15347303339044) (lf 58963) (lf 58963)) (node (lf 8813030826419378) (lf 7330053738222628) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 5298136284355380230) (lf 27700010036) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 17205014647962) (lf 8948810281147432) (lf 17205014647962) (lf 17205014647962)) (node (lf 108235) (lf 17622171189328) (lf 108235) (lf 108235)) (node (lf 6849983638762731580) (lf 8315628749348902) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 8175442375036040) (lf 26885001246) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 101059) (lf 7190829419495470) (lf 101059) (lf 101059)) (node (lf 28625445) (lf 7331012052807688) (lf 28625445) (lf 28625445)) (node (lf 202021) (lf 8317828309491754) (lf 202021) (lf 202021))))) (node (node (node (node (lf 99973) (lf 205107) (lf 23638603824) (lf 99973)) (node (lf 8245948290253962) (lf 44103720) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 54366919) (lf 24460160052) (lf 54366919) (lf 54366919)) (node (lf 27037223) (lf 8316999112361992) (lf 27037223) (lf 27037223))) (node (node (lf 53302923) (lf 215393) (lf 8319479455993912) (lf 53302923)) (node (lf 25135) (lf 27432884296) (lf 25135) (lf 25135)) (node (lf 8318658068976836) (lf 15418965147712) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 29138479) (lf 8600948797657102) (lf 29138479) (lf 29138479))) (node (node (lf 41760403) (lf 53560908) (lf 8600957656027216) (lf 41760403)) (node (lf 24878343847) (lf 21238933534) (lf 24878343847) (lf 24878343847)) (node (lf 61017) (lf 14523744937002) (lf 61017) (lf 61017)) (node (lf 64342228) (lf 9019453366887460) (lf 64342228) (lf 64342228))) (node (node (lf 6587436581) (lf 14044996081728) (lf 6587436581) (lf 6587436581)) (node (lf 17062723131) (lf 7895065817026600) (lf 17062723131) (lf 17062723131)) (node (lf 48719) (lf 5992631513925640) (lf 48719) (lf 48719)) (node (lf 17347443265) (lf 8317003138893862) (lf 17347443265) (lf 17347443265)))) (node (node (node (lf 18098693) (lf 215355) (lf 8177091625394224) (lf 18098693)) (node (lf 31855040165) (lf 25010140206) (lf 31855040165) (lf 31855040165)) (node (lf 31325523653) (lf 27412961332) (lf 31325523653) (lf 31325523653)) (node (lf 31773225) (lf 5851894829828110) (lf 31773225) (lf 31773225))) (node (node (lf 27829018247) (lf 211313) (lf 14319978842172) (lf 27829018247)) (node (lf 91699) (lf 30120394836) (lf 91699) (lf 91699)) (node (lf 8389164117101710) (lf 14183625169996) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 33873513) (lf 8315626333429780) (lf 33873513) (lf 33873513))) (node (node (lf 49695) (lf 13215362729502) (lf 9023998784497774) (lf 49695)) (node (lf 16255315497) (lf 7190827272011806) (lf 16255315497) (lf 16255315497)) (node (lf 126663) (lf 15352406777904) (lf 126663) (lf 126663)) (node (lf 16271069753) (lf 15964957604900) (lf 16271069753) (lf 16271069753))) (node (node (lf 7663276553) (lf 14595952257100) (lf 7663276553) (lf 7663276553)) (node (lf 17062190623) (lf 12804923353132) (lf 17062190623) (lf 17062190623)) (node (lf 54885) (lf 11425703021576) (lf 54885) (lf 54885)) (node (lf 34560918209) (lf 9019316733239338) (lf 34560918209) (lf 34560918209)))) (node (node (node (lf 37556871) (lf 206149) (lf 23907039282) (lf 37556871)) (node (lf 8468059687) (lf 55617588) (lf 8468059687) (lf 8468059687)) (node (lf 8177095005538440) (lf 13218599698486) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 29152811) (lf 8315213211259918) (lf 29152811) (lf 29152811))) (node (node (lf 41521) (lf 217465) (lf 16799258171452) (lf 41521)) (node (lf 7664330277) (lf 7259546749259806) (lf 7664330277) (lf 7664330277)) (node (lf 25469513) (lf 14527762571272) (lf 25469513) (lf 25469513)) (node (lf 12956659814027344) (lf 5992772710976548) (lf 12956659814027344) (lf 12956659814027344))) (node (node (lf 5263726381306497570) (lf 26216560680) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 8471737907) (lf 8951420279105566) (lf 8471737907) (lf 8471737907)) (node (lf 63069) (lf 32002333756) (lf 63069) (lf 63069)) (node (lf 65922747) (lf 9023576535522340) (lf 65922747) (lf 65922747))) (node (node (lf 31319216805) (lf 30115952736) (lf 31319216805) (lf 31319216805)) (node (lf 17070641) (lf 12530312833070) (lf 17070641) (lf 17070641)) (node (lf 120515) (lf 6908249828777992) (lf 120515) (lf 120515)) (node (lf 198921) (lf 16378081343530) (lf 198921) (lf 198921)))) (node (node (node (lf 26879528068) (lf 211285) (lf 13493731358776) (lf 26879528068)) (node (lf 32124526247) (lf 26892341306) (lf 32124526247) (lf 32124526247)) (node (lf 5984586550283113540) (lf 7895892866672698) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 6561611424266754092) (lf 15962004813838) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 55913107) (lf 221567) (lf 16386939738174) (lf 55913107)) (node (lf 15719492133) (lf 6556271619103774) (lf 15719492133) (lf 15719492133)) (node (lf 108179) (lf 29973575716) (lf 108179) (lf 108179)) (node (lf 16271074869) (lf 9018903611069476) (lf 16271074869) (lf 16271074869))) (node (node (lf 5299825684776764422) (lf 51179572) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 16794286651) (lf 22580062248) (lf 16794286651) (lf 16794286651)) (node (lf 104091) (lf 16799283079276) (lf 104091) (lf 104091)) (node (lf 6886012574028577854) (lf 12666679619622) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 5370334616419582986) (lf 30106239006) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 11428729413) (lf 13217525956654) (lf 11428729413) (lf 11428729413)) (node (lf 62247653) (lf 9019861925654536) (lf 62247653) (lf 62247653)) (node (lf 197927) (lf 8600952555753514) (lf 197927) (lf 197927)))))) (node (node (node (node (node (lf 9733) (lf 208167) (lf 9023989657692202) (lf 9733)) (node (lf 25144679083) (lf 23397948456) (lf 25144679083) (lf 25144679083)) (node (lf 30789702341) (lf 14179598638126) (lf 30789702341) (lf 30789702341)) (node (lf 62245573) (lf 16236078462984) (lf 62245573) (lf 62245573))) (node (node (lf 11279883) (lf 221525) (lf 16792278825016) (lf 11279883)) (node (lf 32123997839) (lf 48820282) (lf 32123997839) (lf 32123997839)) (node (lf 31863445189) (lf 17479744682042) (lf 31863445189) (lf 31863445189)) (node (lf 16317982808236) (lf 16374323248142) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 41758355) (lf 45172268) (lf 8317831799152708) (lf 41758355)) (node (lf 5552520258781464596) (lf 7893277768440862) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 6128983214411523092) (lf 16247770109988) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 16271059509) (lf 7330466055086116) (lf 16271059509) (lf 16271059509))) (node (node (lf 31048683143) (lf 13426116558906) (lf 31048683143) (lf 31048683143)) (node (lf 16794286645) (lf 12529525877800) (lf 16794286645) (lf 16794286645)) (node (lf 32817757) (lf 5780013451320328) (lf 32817757) (lf 32817757)) (node (lf 34560929519) (lf 22296426534) (lf 34560929519) (lf 34560929519)))) (node (node (node (lf 75403) (lf 210231) (lf 16378886649904) (lf 75403)) (node (lf 8199099941) (lf 25009615916) (lf 8199099941) (lf 8199099941)) (node (lf 102985) (lf 24997033012) (lf 102985) (lf 102985)) (node (lf 64872167) (lf 8599298724896776) (lf 64872167) (lf 64872167))) (node (node (lf 105133) (lf 200035) (lf 8601229312710712) (lf 105133)) (node (lf 25129) (lf 34143796296) (lf 25129) (lf 25129)) (node (lf 6020685853485730830) (lf 7262026287585352) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34288291503) (lf 8601361114520590) (lf 34288291503) (lf 34288291503))) (node (node (lf 79509) (lf 58820192) (lf 9023582441102416) (lf 79509)) (node (lf 24608853655) (lf 7893827524258846) (lf 24608853655) (lf 24608853655)) (node (lf 6165082517612825622) (lf 14526160865322) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 33353271) (lf 8386546981433380) (lf 33353271) (lf 33353271))) (node (node (lf 6587436553) (lf 26222852160) (lf 6587436553) (lf 6587436553)) (node (lf 17062723119) (lf 7895340694935592) (lf 17062723119) (lf 17062723119)) (node (lf 130783) (lf 11288264067080) (lf 130783) (lf 130783)) (node (lf 33881665) (lf 8601226896791590) (lf 33881665) (lf 33881665)))) (node (node (node (lf 51712645) (lf 197951) (lf 8319478382252080) (lf 51712645)) (node (lf 62216869) (lf 28499814446) (lf 62216869) (lf 62216869)) (node (lf 29180138181) (lf 30096277556) (lf 29180138181) (lf 29180138181)) (node (lf 31332864681) (lf 8174063404992526) (lf 31332864681) (lf 31332864681))) (node (node (lf 14179607584394) (lf 219505) (lf 17618526308412) (lf 14179607584394)) (node (lf 5516420680164066322) (lf 58783840) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 21274185) (lf 8951426721556558) (lf 21274185) (lf 21274185)) (node (lf 29139505) (lf 12664263700500) (lf 29139505) (lf 29139505))) (node (node (lf 20003) (lf 15415081746462) (lf 20003) (lf 20003)) (node (lf 5624718865320142888) (lf 8950045889560606) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 25473621) (lf 16383601597488) (lf 25473621) (lf 25473621)) (node (lf 6777679273082794040) (lf 8177090014781476) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 24874667685) (lf 27431598156) (lf 24874667685) (lf 24874667685)) (node (lf 8740698681) (lf 17477865596972) (lf 8740698681) (lf 8740698681)) (node (lf 6381115388755739682) (lf 6485625043702792) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 34560655552) (lf 6908804147998762) (lf 34560655552) (lf 34560655552)))) (node (node (node (lf 43851399) (lf 216393) (lf 17616110385202) (lf 43851399)) (node (lf 14910510607) (lf 25012237366) (lf 14910510607) (lf 14910510607)) (node (lf 20748875) (lf 14592989243446) (lf 20748875) (lf 20748875)) (node (lf 62248619) (lf 8315625528123406) (lf 62248619) (lf 62248619))) (node (node (lf 47000211) (lf 212349) (lf 14319978842174) (lf 47000211)) (node (lf 15719492147) (lf 8948396622106654) (lf 15719492147) (lf 15719492147)) (node (lf 30253883081) (lf 14522663851022) (lf 30253883081) (lf 30253883081)) (node (lf 30729779) (lf 7329778860313636) (lf 30729779) (lf 30729779))) (node (node (lf 11842341913732) (lf 23128242220) (lf 11842341913732) (lf 11842341913732)) (node (lf 5660817894048293914) (lf 17475986583582) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 113363) (lf 31193878590) (lf 113363) (lf 113363)) (node (lf 17346910781) (lf 6907841538446374) (lf 17346910781) (lf 17346910781))) (node (node (lf 31321318057) (lf 22590017566) (lf 31321318057) (lf 31321318057)) (node (lf 50688176) (lf 6767929756511278) (lf 50688176) (lf 50688176)) (node (lf 8530729332999330) (lf 6486174799520776) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 205077) (lf 15965762911274) (lf 205077) (lf 205077))))) (node (node (node (node (lf 9739) (lf 204075) (lf 8597242509288496) (lf 9739)) (node (lf 31590275755) (lf 25813876776) (lf 31590275755) (lf 31590275755)) (node (lf 30791801541) (lf 15416549228590) (lf 30791801541) (lf 30791801541)) (node (lf 60132005) (lf 13487288908808) (lf 60132005) (lf 60132005))) (node (node (lf 73355) (lf 210267) (lf 16379960392760) (lf 73355)) (node (lf 16378903745678) (lf 27430787136) (lf 16378903745678) (lf 16378903745678)) (node (lf 54893253) (lf 14044575602752) (lf 54893253) (lf 54893253)) (node (lf 122479) (lf 8177087061991438) (lf 122479) (lf 122479))) (node (node (lf 48049799) (lf 99892) (lf 8600956045414468) (lf 48049799)) (node (lf 8470687271) (lf 12528165349406) (lf 8470687271) (lf 8470687271)) (node (lf 32939281045) (lf 15348109172774) (lf 32939281045) (lf 32939281045)) (node (lf 6705727163172169780) (lf 8597103459721252) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 31052353159) (lf 14594750326842) (lf 31052353159) (lf 31052353159)) (node (lf 5696917197384345644) (lf 12804403786792) (lf 5696917197384345644) (lf 5696917197384345644)) (node (lf 59095765) (lf 8313288260590600) (lf 59095765) (lf 59095765)) (node (lf 17626477223134) (lf 16240104994854) (lf 17626477223134) (lf 17626477223134)))) (node (node (node (lf 99987) (lf 220471) (lf 16241447173168) (lf 99987)) (node (lf 14642600485) (lf 27693980716) (lf 14642600485) (lf 14642600485)) (node (lf 10890807817) (lf 25801293876) (lf 10890807817) (lf 10890807817)) (node (lf 8671741968485542) (lf 9023160460562440) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 20725263) (lf 201065) (lf 26324532284) (lf 20725263)) (node (lf 25950510761) (lf 53538892) (lf 25950510761) (lf 25950510761)) (node (lf 28105870991) (lf 14183087250504) (lf 28105870991) (lf 28105870991)) (node (lf 16455422287022) (lf 11289874679828) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 16530959) (lf 99960) (lf 9023448223373416) (lf 16530959)) (node (lf 16929735402646) (lf 6768202486936606) (lf 16929735402646) (lf 16929735402646)) (node (lf 126681) (lf 16383600024618) (lf 126681) (lf 126681)) (node (lf 66973415) (lf 13491047004196) (lf 66973415) (lf 66973415))) (node (node (lf 14103629321) (lf 14183106911304) (lf 14103629321) (lf 14103629321)) (node (lf 17062196791) (lf 15415742873640) (lf 17062196791) (lf 17062196791)) (node (lf 34553051857) (lf 8385168833792008) (lf 34553051857) (lf 34553051857)) (node (lf 33880673) (lf 12117461196842) (lf 33880673) (lf 33880673)))) (node (node (node (lf 43330181) (lf 209815) (lf 8601228238968880) (lf 43330181)) (node (lf 8468586027) (lf 34136980526) (lf 8468586027) (lf 8468586027)) (node (lf 31325522569) (lf 34124394548) (lf 31325522569) (lf 31325522569)) (node (lf 16042568028328) (lf 11426507803662) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 21241353) (lf 205173) (lf 16795500060732) (lf 21241353)) (node (lf 32662972051) (lf 66649212) (lf 32662972051) (lf 32662972051)) (node (lf 41551) (lf 17484844953696) (lf 41551) (lf 41551)) (node (lf 33872465) (lf 15962810120212) (lf 33872465) (lf 33872465))) (node (node (lf 85667) (lf 22562230307) (lf 85667) (lf 85667)) (node (lf 25952612009) (lf 14040011151390) (lf 25952612009) (lf 25952612009)) (node (lf 31769177) (lf 16246164740152) (lf 31769177) (lf 31769177)) (node (lf 33356411) (lf 8319476771639332) (lf 33356411) (lf 33356411))) (node (node (lf 23800925833) (lf 15421668114516) (lf 23800925833) (lf 23800925833)) (node (lf 17071673) (lf 12804940657708) (lf 17071673) (lf 17071673)) (node (lf 117443) (lf 7330049980126216) (lf 117443) (lf 117443)) (node (lf 201987) (lf 8386547786739754) (lf 201987) (lf 201987)))) (node (node (node (lf 6977933276680327) (lf 216397) (lf 7331842323679282) (lf 6977933276680327)) (node (lf 14914706959) (lf 27696602166) (lf 14914706959) (lf 14914706959)) (node (lf 61709003) (lf 24460193846) (lf 61709003) (lf 61709003)) (node (lf 65918635) (lf 12663458394126) (lf 65918635) (lf 65918635))) (node (node (lf 76309) (lf 219517) (lf 16245742149694) (lf 76309)) (node (lf 8202250789) (lf 7259821627168798) (lf 8202250789) (lf 8202250789)) (node (lf 30119664840) (lf 14522665423892) (lf 30119664840) (lf 30119664840)) (node (lf 64349875) (lf 6485628801799204) (lf 64349875) (lf 64349875))) (node (node (lf 15691169481860) (lf 25007256628) (lf 15691169481860) (lf 15691169481860)) (node (lf 33603544234) (lf 6556272961281064) (lf 33603544234) (lf 33603544234)) (node (lf 114379) (lf 15352412020804) (lf 114379) (lf 114379)) (node (lf 6849983639570135100) (lf 12116923801638) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 8175442375036068) (lf 24469072926) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 34410426544) (lf 7894104549651502) (lf 34410426544) (lf 34410426544)) (node (lf 27576901) (lf 8597237140579336) (lf 27576901) (lf 27576901)) (node (lf 198945) (lf 8317003675764778) (lf 198945) (lf 198945))))) (node (node (node (node (lf 71301) (lf 197939) (lf 8316179847344176) (lf 71301)) (node (lf 8245948290520738) (lf 28498241576) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 8036632260609156) (lf 17478134069294) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 27577895) (lf 16785836375048) (lf 27577895) (lf 27577895))) (node (node (lf 44899979) (lf 207763) (lf 8317830188539960) (lf 44899979)) (node (lf 12869165) (lf 50393152) (lf 12869165) (lf 12869165)) (node (lf 58038981) (lf 14594330372160) (lf 58038981) (lf 58038981)) (node (lf 29150767) (lf 9021511998414862) (lf 29150767) (lf 29150767))) (node (node (lf 79507) (lf 50415168) (lf 9023993147353156) (lf 79507)) (node (lf 8470154775) (lf 14589757515806) (lf 8470154775) (lf 8470154775)) (node (lf 8599858840176788) (lf 15972892725286) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 64349396) (lf 12254094844964) (lf 64349396) (lf 64349396))) (node (node (lf 8104935117636742) (lf 25007290426) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8740697655) (lf 13216719601704) (lf 8740697655) (lf 8740697655)) (node (lf 113365) (lf 10188751906824) (lf 113365) (lf 113365)) (node (lf 17347443321) (lf 15965226040358) (lf 17347443321) (lf 17347443321)))) (node (node (node (lf 9703941) (lf 207161) (lf 7331842055243824) (lf 9703941)) (node (lf 46488235) (lf 45152300) (lf 46488235) (lf 46488235)) (node (lf 5912387943877872648) (lf 26876088372) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 31773285) (lf 9023985094289416) (lf 31773285) (lf 31773285))) (node (node (lf 27829018251) (lf 203117) (lf 31972686908) (lf 27829018251)) (node (lf 25816292524) (lf 54063182) (lf 25816292524) (lf 25816292524)) (node (lf 7825252091006094) (lf 26876112968) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 33873517) (lf 6907839122527252) (lf 33873517) (lf 33873517))) (node (node (lf 29838093454) (lf 66684542) (lf 8601373730987116) (lf 29838093454)) (node (lf 8739122741) (lf 12803061609502) (lf 8739122741) (lf 8739122741)) (node (lf 108183) (lf 29976721456) (lf 108183) (lf 108183)) (node (lf 16271594041) (lf 16377276037156) (lf 16271594041) (lf 16271594041))) (node (node (lf 7661177353) (lf 26894727240) (lf 7661177353) (lf 7661177353)) (node (lf 8470158879) (lf 11980288056364) (lf 8470158879) (lf 8470158879)) (node (lf 17622443342040) (lf 6203875186985992) (lf 17622443342040) (lf 17622443342040)) (node (lf 33878593) (lf 8315629286219818) (lf 33878593) (lf 33878593)))) (node (node (node (lf 10228231) (lf 198981) (lf 12668290232370) (lf 10228231)) (node (lf 6589009423) (lf 52465716) (lf 6589009423) (lf 6589009423)) (node (lf 31329718921) (lf 8949636793922614) (lf 31329718921) (lf 31329718921)) (node (lf 29153899) (lf 11701385712654) (lf 29153899) (lf 29153899))) (node (node (lf 25097) (lf 213369) (lf 16798721298492) (lf 25097)) (node (lf 16655124874386) (lf 6766965536346142) (lf 16655124874386) (lf 16655124874386)) (node (lf 25469517) (lf 15348101308424) (lf 25469517) (lf 25469517)) (node (lf 33870385) (lf 8601224480872468) (lf 33870385) (lf 33870385))) (node (node (lf 7125357093) (lf 14178781253667) (lf 7125357093) (lf 7125357093)) (node (lf 48589992) (lf 7895889108576286) (lf 48589992) (lf 48589992)) (node (lf 59093705) (lf 31730751548) (lf 59093705) (lf 59093705)) (node (lf 66975475) (lf 8390120394250276) (lf 66975475) (lf 66975475))) (node (node (lf 31317118601) (lf 30107562080) (lf 31317118601) (lf 31317118601)) (node (lf 8740172337) (lf 23118016556) (lf 8740172337) (lf 8740172337)) (node (lf 118467) (lf 8596687384761352) (lf 118467) (lf 118467)) (node (lf 207763) (lf 14316489177130) (lf 207763) (lf 207763)))) (node (node (node (lf 27022135943) (lf 216399) (lf 9023440975616050) (lf 27022135943)) (node (lf 23802500751) (lf 47773750) (lf 23802500751) (lf 23802500751)) (node (lf 105037) (lf 8950049647657018) (lf 105037) (lf 105037)) (node (lf 32823853) (lf 19075201038) (lf 32823853) (lf 32823853))) (node (node (lf 9716666117399556) (lf 215423) (lf 16386402865214) (lf 9716666117399556)) (node (lf 15718443557) (lf 8948671500015646) (lf 15718443557) (lf 15718443557)) (node (lf 109267) (lf 14523474927652) (lf 109267) (lf 109267)) (node (lf 125557) (lf 8174478674646052) (lf 125557) (lf 125557))) (node (node (lf 5299825684777029154) (lf 28505319476) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17205014647962) (lf 13766462826536) (lf 17205014647962) (lf 17205014647962)) (node (lf 128723) (lf 16248990390376) (lf 128723) (lf 128723)) (node (lf 130687) (lf 9019316196368422) (lf 130687) (lf 130687))) (node (node (lf 8175442375035016) (lf 27421874206) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 102083) (lf 7261198164197422) (lf 102083) (lf 102083)) (node (lf 30722629) (lf 8175436989231112) (lf 30722629) (lf 30722629)) (node (lf 204069) (lf 9021515756511274) (lf 204069) (lf 204069))))) (node (node (node (node (lf 71303) (lf 211253) (lf 13492657616944) (lf 71303)) (node (lf 88621) (lf 34135407656) (lf 88621) (lf 88621)) (node (lf 60658375) (lf 17479207775284) (lf 60658375) (lf 60658375)) (node (lf 62771943) (lf 8387367857063944) (lf 62771943) (lf 62771943))) (node (node (lf 88715) (lf 217441) (lf 8389848200695864) (lf 88715)) (node (lf 12868137) (lf 28506630216) (lf 12868137) (lf 12868137)) (node (lf 14919441935) (lf 8952249476235328) (lf 14919441935) (lf 14919441935)) (node (lf 17074789935) (lf 9023161265868814) (lf 17074789935) (lf 17074789935))) (node (node (lf 41760395) (lf 53577292) (lf 9023170124238928) (lf 41760395)) (node (lf 24878343831) (lf 17475986548766) (lf 24878343831) (lf 24878343831)) (node (lf 45591) (lf 14524550246442) (lf 45591) (lf 45591)) (node (lf 33354359) (lf 12666411184164) (lf 33354359) (lf 33354359))) (node (node (lf 7661178405) (lf 14594751899712) (lf 7661178405) (lf 7661178405)) (node (lf 8740695599) (lf 13766475419688) (lf 8740695599) (lf 8740695599)) (node (lf 65119) (lf 6203737748031496) (lf 65119) (lf 65119)) (node (lf 33881721) (lf 8177090283216934) (lf 33881721) (lf 33881721)))) (node (node (node (lf 18106885) (lf 219451) (lf 8317829114798128) (lf 18106885)) (node (lf 62216875) (lf 25815449646) (lf 62216875) (lf 62216875)) (node (lf 27030030985) (lf 17482160576564) (lf 27030030985) (lf 27030030985)) (node (lf 27562537) (lf 5992632319232014) (lf 27562537) (lf 27562537))) (node (node (lf 27829026447) (lf 213361) (lf 15969252575292) (lf 27829026447)) (node (lf 7933291059) (lf 55636052) (lf 7933291059) (lf 7933291059)) (node (lf 107089) (lf 14595940984908) (lf 107089) (lf 107089)) (node (lf 29151825) (lf 6486176410133524) (lf 29151825) (lf 29151825))) (node (node (lf 25461279) (lf 13215363530782) (lf 25461279) (lf 25461279)) (node (lf 16257413685) (lf 7261196016713758) (lf 16257413685) (lf 16257413685)) (node (lf 102039) (lf 15971284734000) (lf 102039) (lf 102039)) (node (lf 17345860153) (lf 16239836560420) (lf 17345860153) (lf 17345860153))) (node (node (lf 14107828777) (lf 14595960645708) (lf 14107828777) (lf 14107828777)) (node (lf 5730834862954798110) (lf 13217241786412) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 58981) (lf 7329775102217224) (lf 58981) (lf 58981)) (node (lf 67501280) (lf 12254899627050) (lf 67501280) (lf 67501280)))) (node (node (node (lf 39654023) (lf 209221) (lf 13492926052402) (lf 39654023)) (node (lf 6319525391) (lf 58769460) (lf 6319525391) (lf 6319525391)) (node (lf 8177644761352328) (lf 8950049110786102) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 28087851) (lf 8385581955961870) (lf 28087851) (lf 28087851))) (node (node (lf 18702447680520) (lf 219513) (lf 17623895038012) (lf 18702447680520)) (node (lf 7664330261) (lf 7470652983365662) (lf 7664330261) (lf 7664330261)) (node (lf 41545) (lf 15352396292104) (lf 41545) (lf 41545)) (node (lf 12956659814015024) (lf 6203878945082404) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 5263725831013024772) (lf 17480963652648) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8471737899) (lf 15414400696350) (lf 8471737899) (lf 8471737899)) (node (lf 47643) (lf 34393335356) (lf 47643) (lf 47643)) (node (lf 65918651) (lf 9023988852385828) (lf 65918651) (lf 65918651))) (node (node (lf 24874666633) (lf 17484854656096) (lf 24874666633) (lf 24874666633)) (node (lf 17068593) (lf 14179586566190) (lf 17068593) (lf 17068593)) (node (lf 120483) (lf 7330462296989704) (lf 120483) (lf 120483)) (node (lf 206089) (lf 16790399776810) (lf 206089) (lf 206089)))) (node (node (node (lf 13766479907972) (lf 212309) (lf 14318368225336) (lf 13766479907972)) (node (lf 32124526223) (lf 27429214266) (lf 32124526223) (lf 32124526223)) (node (lf 11688643994620996) (lf 15418158792762) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 31871310509) (lf 16236883769358) (lf 31871310509) (lf 31871310509))) (node (node (lf 55913093) (lf 42810398) (lf 16799258171454) (lf 55913093)) (node (lf 15719492117) (lf 6767377853209630) (lf 15719492117) (lf 15719492117)) (node (lf 109141) (lf 14527769911332) (lf 109141) (lf 109141)) (node (lf 15733664309) (lf 6486041118662692) (lf 15733664309) (lf 15733664309))) (node (node (lf 24607806119) (lf 42793012) (lf 24607806119) (lf 24607806119)) (node (lf 8202775085) (lf 22581110824) (lf 8202775085) (lf 8202775085)) (node (lf 128667) (lf 17623916806252) (lf 128667) (lf 128667)) (node (lf 6886012574026480702) (lf 12666680143910) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 5372024291182269986) (lf 41480222) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 5840188786643076100) (lf 8950048037044270) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64344805) (lf 18269894664) (lf 64344805) (lf 64344805)) (node (lf 200999) (lf 9023165023965226) (lf 200999) (lf 200999)))))) (node (node (node (node (node (lf 5639) (lf 197931) (lf 6486180168229936) (lf 5639)) (node (lf 23533541003) (lf 44066856) (lf 23533541003) (lf 23533541003)) (node (lf 30791799493) (lf 14591915501614) (lf 30791799493) (lf 30791799493)) (node (lf 62245541) (lf 16373517940744) (lf 62245541) (lf 62245541))) (node (node (lf 19668491) (lf 210263) (lf 17616915691576) (lf 19668491)) (node (lf 12118160657550) (lf 48822330) (lf 12118160657550) (lf 12118160657550)) (node (lf 53843653) (lf 7895069038252096) (lf 53843653) (lf 53843653)) (node (lf 31871047852) (lf 16786641681422) (lf 31871047852) (lf 31871047852))) (node (node (lf 48049811) (lf 51206188) (lf 8599306777960516) (lf 48049811)) (node (lf 93751) (lf 11978426833950) (lf 93751) (lf 93751)) (node (lf 6128983214008076308) (lf 17620549042212) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 16807930421) (lf 8174890991509540) (lf 16807930421) (lf 16807930421))) (node (node (lf 24607805063) (lf 13768902611002) (lf 24607805063) (lf 24607805063)) (node (lf 16794286637) (lf 8949360036965416) (lf 16794286637) (lf 16794286637)) (node (lf 24422989) (lf 5991119685426184) (lf 24422989) (lf 24422989)) (node (lf 34291445487) (lf 13491315439654) (lf 34291445487) (lf 34291445487)))) (node (node (node (lf 83595) (lf 213303) (lf 16791205083184) (lf 83595)) (node (lf 14641550885) (lf 25814925356) (lf 14641550885) (lf 14641550885)) (node (lf 10890808901) (lf 14044563013684) (lf 10890808901) (lf 10890808901)) (node (lf 62770855) (lf 9021511193108488) (lf 62770855) (lf 62770855))) (node (node (lf 27425576068) (lf 202083) (lf 9023441780922424) (lf 27425576068)) (node (lf 33329) (lf 27702369356) (lf 33329) (lf 33329)) (node (lf 28105873095) (lf 7895344989902920) (lf 28105873095) (lf 28105873095)) (node (lf 34288279215) (lf 6274108103346196) (lf 34288279215) (lf 34288279215))) (node (node (lf 113301) (lf 61475) (lf 9023994757965904) (lf 113301)) (node (lf 33199842983) (lf 12528182651934) (lf 33199842983) (lf 33199842983)) (node (lf 111315) (lf 14527771484202) (lf 111315) (lf 111315)) (node (lf 31247927) (lf 8597653215539236) (lf 31247927) (lf 31247927))) (node (node (lf 14105727527) (lf 17480549957667) (lf 14105727527) (lf 14105727527)) (node (lf 17062723103) (lf 14041354377256) (lf 17062723103) (lf 17062723103)) (node (lf 114335) (lf 7329637663262728) (lf 114335) (lf 114335)) (node (lf 33880697) (lf 9023439365003302) (lf 33880697) (lf 33880697)))) (node (node (node (lf 76421) (lf 201023) (lf 8389847126954032) (lf 76421)) (node (lf 16241464267940) (lf 30110433326) (lf 16241464267940) (lf 16241464267940)) (node (lf 31327621829) (lf 30097326132) (lf 31327621829) (lf 31327621829)) (node (lf 31333140680) (lf 8314800894396430) (lf 31333140680) (lf 31333140680))) (node (node (lf 14179607584390) (lf 210291) (lf 15970863194172) (lf 14179607584390)) (node (lf 5516420955041973266) (lf 34150087776) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 21274185) (lf 17482429036622) (lf 21274185) (lf 21274185)) (node (lf 33872489) (lf 8597651068055572) (lf 33872489) (lf 33872489))) (node (node (lf 22051) (lf 15419376713758) (lf 22051) (lf 22051)) (node (lf 10985778093516840) (lf 13765133242398) (lf 10985778093516840) (lf 10985778093516840)) (node (lf 23374409) (lf 17620552187952) (lf 23374409) (lf 23374409)) (node (lf 6777925770114281528) (lf 8317827504185380) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 22726658697) (lf 17482178690124) (lf 22726658697) (lf 22726658697)) (node (lf 8740698673) (lf 6556823253969964) (lf 8740698673) (lf 8740698673)) (node (lf 118501) (lf 11700580406280) (lf 118501) (lf 118501)) (node (lf 67485888) (lf 7331016616210474) (lf 67485888) (lf 67485888)))) (node (node (node (lf 52240007) (lf 211277) (lf 16241715608626) (lf 52240007)) (node (lf 8468057615) (lf 25817546806) (lf 8468057615) (lf 8468057615)) (node (lf 28088907) (lf 15417621921846) (lf 28088907) (lf 28088907)) (node (lf 65920747) (lf 8597100506931214) (lf 65920747) (lf 65920747))) (node (node (lf 47001235) (lf 213919) (lf 15969252575294) (lf 47001235)) (node (lf 7126927893) (lf 6133921711937566) (lf 7126927893) (lf 7126927893)) (node (lf 30253882057) (lf 28357195790) (lf 30253882057) (lf 30253882057)) (node (lf 6669628066400871474) (lf 8174203796737060) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 15691170269858) (lf 26217609260) (lf 15691170269858) (lf 15691170269858)) (node (lf 25145726619) (lf 17475986585630) (lf 25145726619) (lf 25145726619)) (node (lf 113355) (lf 31730751550) (lf 113355) (lf 113355)) (node (lf 16807942717) (lf 8174478943081510) (lf 16807942717) (lf 16807942717))) (node (node (lf 31319216777) (lf 23126890526) (lf 31319216777) (lf 31319216777)) (node (lf 34410426544) (lf 7471617203530798) (lf 34410426544) (lf 34410426544)) (node (lf 117349) (lf 12250336224264) (lf 117349) (lf 117349)) (node (lf 206101) (lf 16240641866794) (lf 206101) (lf 206101))))) (node (node (node (node (lf 34323) (lf 208171) (lf 12668021796912) (lf 34323)) (node (lf 25144678027) (lf 26887622696) (lf 25144678027) (lf 25144678027)) (node (lf 8036632798268098) (lf 8952247060316206) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 8601235784829092) (lf 14311925775368) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 79499) (lf 212315) (lf 8317005554812984) (lf 79499)) (node (lf 16378903743630) (lf 27699223616) (lf 16378903743630) (lf 16378903743630)) (node (lf 58041037) (lf 14182014557248) (lf 58041037) (lf 58041037)) (node (lf 33349227) (lf 8317824551395342) (lf 33349227) (lf 33349227))) (node (node (lf 12528190825606) (lf 51211318) (lf 9023168513626180) (lf 12528190825606)) (node (lf 7664848407) (lf 12803044304926) (lf 7664848407) (lf 7664848407)) (node (lf 8600134121530564) (lf 29974100006) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 6705727369733253172) (lf 9019315927932964) (lf 6705727369733253172) (lf 6705727369733253172))) (node (node (lf 6415535501558918) (lf 15418170064954) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 11126791401141292) (lf 8949634914874408) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 59095757) (lf 8383657005292552) (lf 59095757) (lf 59095757)) (node (lf 17626476174558) (lf 16377544472614) (lf 17626476174558) (lf 17626476174558)))) (node (node (node (lf 6836920372497540) (lf 198969) (lf 16378886650928) (lf 6836920372497540)) (node (lf 14645748269) (lf 28499290156) (lf 14645748269) (lf 14645748269)) (node (lf 14112033289) (lf 25802342452) (lf 14112033289) (lf 14112033289)) (node (lf 119401) (lf 8390116636153864) (lf 119401) (lf 119401))) (node (node (lf 20733455) (lf 204137) (lf 27938290748) (lf 20733455)) (node (lf 25950509737) (lf 53540940) (lf 25950509737) (lf 25950509737)) (node (lf 32132931215) (lf 14183088299080) (lf 32132931215) (lf 32132931215)) (node (lf 17486886575278) (lf 8596276678510612) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 5155429569463331854) (lf 83580) (lf 8601373194116200) (lf 5155429569463331854)) (node (lf 16929735396502) (lf 7260783699850270) (lf 16929735396502) (lf 16929735396502)) (node (lf 111255) (lf 16795916888106) (lf 111255) (lf 111255)) (node (lf 66973367) (lf 14315683870756) (lf 66973367) (lf 66973367))) (node (node (lf 7663276581) (lf 14595423774792) (lf 7663276581) (lf 7663276581)) (node (lf 8471207455) (lf 15415743922216) (lf 8471207455) (lf 8471207455)) (node (lf 34553049809) (lf 8596275067897864) (lf 34553049809) (lf 34553049809)) (node (lf 33880641) (lf 6908254392180778) (lf 33880641) (lf 33880641)))) (node (node (node (lf 51718789) (lf 211265) (lf 9023440707180592) (lf 51718789)) (node (lf 6589011471) (lf 47737908) (lf 6589011471) (lf 6589011471)) (node (lf 31329723081) (lf 34124396596) (lf 31329723081) (lf 31329723081)) (node (lf 31333126312) (lf 8314938333350926) (lf 31333126312) (lf 31333126312))) (node (node (lf 25103) (lf 207221) (lf 17620136927292) (lf 25103)) (node (lf 12806297306258) (lf 6133646834028574) (lf 12806297306258) (lf 12806297306258)) (node (lf 21273161) (lf 34124396664) (lf 21273161) (lf 21273161)) (node (lf 33872433) (lf 16237689075732) (lf 33872433) (lf 33872433))) (node (node (lf 87715) (lf 13766462820387) (lf 87715) (lf 87715)) (node (lf 25818393768) (lf 14040012199966) (lf 25818393768) (lf 25818393768)) (node (lf 31765065) (lf 16383603694648) (lf 31765065) (lf 31765065)) (node (lf 32831091) (lf 8389845516341284) (lf 32831091) (lf 32831091))) (node (node (lf 31319216807) (lf 28505337940) (lf 31319216807) (lf 31319216807)) (node (lf 17071665) (lf 7895341231806508) (lf 17071665) (lf 17071665)) (node (lf 117411) (lf 8174474916549640) (lf 117411) (lf 117411)) (node (lf 203659) (lf 9019866489057322) (lf 203659) (lf 203659)))) (node (node (node (lf 70153) (lf 218445) (lf 8177091893829682) (lf 70153)) (node (lf 5444222897855681550) (lf 28501911606) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 53843595) (lf 17479207811126) (lf 53843595) (lf 53843595)) (node (lf 61707947) (lf 12663458918414) (lf 61707947) (lf 61707947))) (node (node (lf 11422411283) (lf 210303) (lf 16383181627454) (lf 11422411283)) (node (lf 8202250773) (lf 7470927861274654) (lf 8202250773) (lf 8202250773)) (node (lf 30119663816) (lf 15346766466084) (lf 30119663816) (lf 30119663816)) (node (lf 64874163) (lf 11704338502692) (lf 64874163) (lf 64874163))) (node (node (lf 85543) (lf 25812566068) (lf 85543) (lf 85543)) (node (lf 33603544218) (lf 7048854174194728) (lf 33603544218) (lf 33603544218)) (node (lf 128735) (lf 15971293122640) (lf 128735) (lf 128735)) (node (lf 6849983639568037948) (lf 7330466323521574) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 8174891678910600) (lf 25005945886) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 34410426544) (lf 12805209093166) (lf 34410426544) (lf 34410426544)) (node (lf 27576869) (lf 12662653087752) (lf 27576869) (lf 27576869)) (node (lf 198949) (lf 8598478654572586) (lf 198949) (lf 198949))))) (node (node (node (node (lf 75397) (lf 199987) (lf 8386548592046128) (lf 75397)) (node (lf 8245123388097674) (lf 30108860456) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 8036632797480068) (lf 12806265531444) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 29150759) (lf 7331836686534664) (lf 29150759) (lf 29150759))) (node (node (lf 53288587) (lf 211297) (lf 8599305167347768) (lf 53288587)) (node (lf 12869161) (lf 50395200) (lf 12869161) (lf 12869161)) (node (lf 62233285) (lf 14594331420736) (lf 62233285) (lf 62233285)) (node (lf 33349199) (lf 8319473818849294) (lf 33349199) (lf 33349199))) (node (node (lf 79499) (lf 51216448) (lf 8319482677219408) (lf 79499)) (node (lf 5586648824694721558) (lf 15414394382366) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 8600133718083732) (lf 14523476500522) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 32946899156) (lf 8315765919867940) (lf 32946899156) (lf 32946899156))) (node (node (lf 8104935922943110) (lf 26221279290) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8740697647) (lf 13216720650280) (lf 8740697647) (lf 8740697647)) (node (lf 113357) (lf 7328538151626760) (lf 113357) (lf 113357)) (node (lf 33881725) (lf 16377544473638) (lf 33881725) (lf 33881725)))) (node (node (node (lf 18092549) (lf 210235) (lf 8176266991667248) (lf 18092549)) (node (lf 31856089771) (lf 34136456236) (lf 31856089771) (lf 31856089771)) (node (lf 5912387943877871624) (lf 15420568410164) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 27576905) (lf 10189557213198) (lf 27576905) (lf 27576905))) (node (node (lf 23529856647) (lf 209261) (lf 32779566140) (lf 23529856647)) (node (lf 25816292520) (lf 54065230) (lf 25816292520) (lf 25816292520)) (node (lf 8389164252632206) (lf 17481623728200) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 29153873) (lf 12114507882516) (lf 29153873) (lf 29153873))) (node (node (lf 15277104901262) (lf 21918935070) (lf 9023586199198828) (lf 15277104901262)) (node (lf 16255315509) (lf 8949633572697118) (lf 16255315509) (lf 16255315509)) (node (lf 114375) (lf 28366109744) (lf 114375) (lf 114375)) (node (lf 17345866345) (lf 16789594470436) (lf 17345866345) (lf 17345866345))) (node (node (lf 14107824677) (lf 17481641819208) (lf 14107824677) (lf 14107824677)) (node (lf 17062194735) (lf 8948810818018348) (lf 17062194735) (lf 17062194735)) (node (lf 17622443342032) (lf 6485350165793800) (lf 17622443342032) (lf 17622443342032)) (node (lf 17345856065) (lf 8385998030921770) (lf 17345856065) (lf 17345856065)))) (node (node (node (lf 10231303) (lf 200005) (lf 8316180115779634) (lf 10231303)) (node (lf 14911036967) (lf 53516340) (lf 14911036967) (lf 14911036967)) (node (lf 8177645701663940) (lf 7261199237939254) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 28628555) (lf 7330050785432590) (lf 28628555) (lf 28628555))) (node (node (lf 41481) (lf 214393) (lf 17623358165052) (lf 41481)) (node (lf 8527424342803602) (lf 7048440515153950) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 41549) (lf 28355622920) (lf 41549) (lf 41549)) (node (lf 27566641) (lf 9023436949084180) (lf 27566641) (lf 27566641))) (node (node (lf 13569905189) (lf 14594745608232) (lf 13569905189) (lf 13569905189)) (node (lf 50426536) (lf 14589766969374) (lf 50426536) (lf 50426536)) (node (lf 48733) (lf 31733897276) (lf 48733) (lf 48733)) (node (lf 66975467) (lf 8601226628356132) (lf 66975467) (lf 66975467))) (node (node (lf 24876765861) (lf 30115950688) (lf 24876765861) (lf 24876765861)) (node (lf 17070649) (lf 17477865631788) (lf 17070649) (lf 17070649)) (node (lf 118435) (lf 6486037360566280) (lf 118435) (lf 118435)) (node (lf 209815) (lf 15965762910250) (lf 209815) (lf 209815)))) (node (node (node (lf 27022135941) (lf 218447) (lf 9023990731434034) (lf 27022135941)) (node (lf 32124526251) (lf 34139077686) (lf 32124526251) (lf 32124526251)) (node (lf 14649955909) (lf 7895068232945722) (lf 14649955909) (lf 14649955909)) (node (lf 28613165) (lf 13488094214158) (lf 28613165) (lf 28613165))) (node (node (lf 9716666117399556) (lf 217471) (lf 16798721298494) (lf 9716666117399556)) (node (lf 15718443541) (lf 11978409008158) (lf 15718443541) (lf 15718443541)) (node (lf 108227) (lf 15348108648484) (lf 108227) (lf 108227)) (node (lf 16808995443) (lf 8315216164049956) (lf 16808995443) (lf 16808995443))) (node (node (lf 5299825134215644166) (lf 30107549748) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8740173365) (lf 14178781259816) (lf 8740173365) (lf 8740173365)) (node (lf 108187) (lf 16386429344872) (lf 108187) (lf 108187)) (node (lf 17347436095) (lf 12254362756134) (lf 17347436095) (lf 17347436095))) (node (node (lf 87595) (lf 27690310686) (lf 87595) (lf 87595)) (node (lf 104131) (lf 7894516866514990) (lf 104131) (lf 104131)) (node (lf 30722597) (lf 8316174478635016) (lf 30722597) (lf 30722597)) (node (lf 207141) (lf 8319477576945706) (lf 207141) (lf 207141))))) (node (node (node (node (lf 75399) (lf 212277) (lf 14317294483504) (lf 75399)) (node (lf 6588487205) (lf 23398997036) (lf 6588487205) (lf 6588487205)) (node (lf 52792967) (lf 13219120837684) (lf 52792967) (lf 52792967)) (node (lf 64869095) (lf 8177086256685064) (lf 64869095) (lf 64869095))) (node (node (lf 105099) (lf 218465) (lf 8600954434801720) (lf 105099)) (node (lf 17064493) (lf 30117249096) (lf 17064493) (lf 17064493)) (node (lf 6020685853485732934) (lf 25802371136) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34288293583) (lf 8390117441460238) (lf 34288293583) (lf 34288293583))) (node (node (lf 49102491) (lf 54101582) (lf 8390126299830352) (lf 49102491)) (node (lf 33200369331) (lf 6556821374921758) (lf 33200369331) (lf 33200369331)) (node (lf 42567) (lf 28364535850) (lf 42567) (lf 42567)) (node (lf 31780407) (lf 7331015810904100) (lf 31780407) (lf 31780407))) (node (node (lf 5513169417) (lf 15418975371328) (lf 5513169417) (lf 5513169417)) (node (lf 8740695583) (lf 13766476468264) (lf 8740695583) (lf 8740695583)) (node (lf 48671) (lf 6274106492733448) (lf 48671) (lf 48671)) (node (lf 17347441249) (lf 8317827772620838) (lf 17347441249) (lf 17347441249)))) (node (node (node (lf 70277) (lf 198973) (lf 8388197859500080) (lf 70277)) (node (lf 46488229) (lf 26889195566) (lf 46488229) (lf 46488229)) (node (lf 31327621831) (lf 14596199980084) (lf 31327621831) (lf 31327621831)) (node (lf 16267907625) (lf 6485213532145678) (lf 16267907625) (lf 16267907625))) (node (node (lf 11978432910470) (lf 215409) (lf 16244131530812) (lf 11978432910470)) (node (lf 15449483827) (lf 55638100) (lf 15449483827) (lf 15449483827)) (node (lf 13040393805) (lf 15420575760460) (lf 13040393805) (lf 13040393805)) (node (lf 29151793) (lf 12251946837012) (lf 29151793) (lf 29151793))) (node (node (lf 49729) (lf 13770109259806) (lf 49729) (lf 49729)) (node (lf 16255314473) (lf 7472302250819614) (lf 16255314473) (lf 16255314473)) (node (lf 126615) (lf 15972895346736) (lf 126615) (lf 126615)) (node (lf 6777925770117435480) (lf 16789594471460) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 14105727497) (lf 15420585984076) (lf 14105727497) (lf 14105727497)) (node (lf 5733016363415923758) (lf 14041878652972) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 54887) (lf 8174200038640648) (lf 54887) (lf 54887)) (node (lf 67501248) (lf 8315766725174314) (lf 67501248) (lf 67501248)))) (node (node (node (lf 43848327) (lf 211273) (lf 15966836652082) (lf 43848327)) (node (lf 14910510631) (lf 61492) (lf 14910510631) (lf 14910510631)) (node (lf 8177645701663880) (lf 7895067696074806) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62773995) (lf 12113702576142) (lf 62773995) (lf 62773995))) (node (node (lf 75283) (lf 199555) (lf 16799526607932) (lf 75283)) (node (lf 15718443571) (lf 7892865451577374) (lf 15718443571) (lf 15718443571)) (node (lf 49745) (lf 15972884860936) (lf 49745) (lf 49745)) (node (lf 12956659812966448) (lf 6485353923890212) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 5263726380768838660) (lf 13770112929836) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 8202774059) (lf 15414401744926) (lf 8202774059) (lf 8202774059)) (node (lf 63051) (lf 34415116348) (lf 63051) (lf 63051)) (node (lf 17488499299514) (lf 6204154091426854) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 31321313957) (lf 51181688) (lf 31321313957) (lf 31321313957)) (node (lf 17331155505) (lf 14591904999470) (lf 17331155505) (lf 17331155505)) (node (lf 124611) (lf 8174887233413128) (lf 124611) (lf 124611)) (node (lf 208137) (lf 17615036643370) (lf 208137) (lf 208137)))) (node (node (node (lf 26887656070) (lf 214357) (lf 15967641958456) (lf 26887656070)) (node (lf 23533014671) (lf 27697650746) (lf 23533014671) (lf 23533014671)) (node (lf 11688645606021706) (lf 15418159841338) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 31869737645) (lf 16374323247118) (lf 31869737645) (lf 31869737645))) (node (node (lf 28493292676) (lf 51199006) (lf 17623895038014) (lf 28493292676)) (node (lf 15717386773) (lf 7189590321421342) (lf 15717386773) (lf 15717386773)) (node (lf 15725791765) (lf 15352403632164) (lf 15725791765) (lf 15725791765)) (node (lf 16808995429) (lf 12116655366180) (lf 16808995429) (lf 16808995429))) (node (node (lf 23532490375) (lf 51181620) (lf 23532490375) (lf 23532490375)) (node (lf 16793237045) (lf 17477328726056) (lf 16793237045) (lf 16793237045)) (node (lf 8811378329097370) (lf 17623919951980) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 6886012573489609790) (lf 8175441015762982) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 5372023466279846922) (lf 41482270) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 5840189336398889988) (lf 14042159683630) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61196997) (lf 13487288907784) (lf 61196997) (lf 61196997)) (node (lf 202023) (lf 8390121199556650) (lf 202023) (lf 202023)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8cdc0920b54bd330e8c91005e3366f4a3aa8fa8472005457f0bb80ae6c540178faa3e20ef9c3e0e29b7a30aa3de8cd9bd20cc9b9a8e9a3a215f90123e58ffa0bb80168fb9c422f4a3e58fbc48a8fac0928cd9bd20a582da3059c4a1729c013e7cf9e3ff63e78f18cb240791572e28fae45563e310ea3b18f7e3366f481ea8f79c3a0e2a3ab8ea9be58f7c49207a9bba0a5a3aa6f9838a6de84ae12a9c466c58cd604aa3bf11c842d8eac5b2700633707a9bba0a5a3aa6cb809a8ef82da3008c0e8cd9c3d8f6c45e70063c732c83f98efe3aa6cb81ca026833207a82968ef9b9a8f1a3da6f9838a0efa3a66de9c3a70f860e8e88c2a89f90122ef8eb63e58ffa0bb80a601782461b863db8ea9b2e0a5a3da89f8dda8dfe37e71263db8f182c61659c021788e2671263d7340a3d33308cc62bf63cf3df9c4d8e8c43a8e863cb32f8d558f1e3be8ea9b2e07282968d7859e712860e8e9a37e6f963a76e6843a0cc81ea8e963bf8ea9b2e07281ea6ee829611d9c02710a3be8d7859e71285e23b39be61a69c1e1e398e58efc4767109c020b181ea6ee86d21b3840a105841a8ef8dda71285e26f983be8f0cd9670f63bf07a9bba7009c1e1e39c420a5a27e2119c4a1788ece6f9838a1a69b7a12997f5211c29689f9c1e072809a66d99ba211831a1fb8afe2858e310c6cbca017831a2f2805e398a3bb086865d211c29689f81ca02681ea6ee99b666e838a1a6863a18f9b7a07f84a628492d22a08bca211805d8eae3aa8edd06a3059c4a17e9c018ecc3be70f81ea6eea33b8ce90698ebc2963058dda0b6802e16963ab0b19c0217ea3598e9c38a0ef9b7a70e9c3e30a82ea3fe8f96404a3a30fe8cb28ddc48a710635b712a3433768e2507ac29611fa35a6f9a3766cb81ea17ba3418e7cffa8e6d1c240441eb07aa3930e1a3918e5c4e610a639311fa38f0a582cb02482c98d0dc4a3058fcd8bec1c2160519712d91966e655c308c86dd465c49213484ce8d051933059069457c2960b641eb07a9c4a305847e41ac2963f3c0920b641eb6de81ea11fa35a6f98fa31869c1d387c7e60288c1a20945631f980a2306882907adb7a8dd9b2e11fa35a6f981ea0cc83b670f8bd639d8c2a15889fa27f9c2e1f980a2306882a2128c824578fa24199069158db7a11f82961589c2e028a2f9158e3766cb80761fc87e207a83b670f8c2a11fa35a6f98e762f583320a285623e48ff60ba906a4188f9642b91961ff8fce387506b1a39be53f3c47e8d69be639d8fce7108cea5e04fcf3038d0632f8cca57045631f88bd642a9192200856238741eb8dd9b2e11fa35a6f9a35270b87e22fa807627fa38e70f8e768e48e1e07a8ff63e490aa200856323a8ce63439c4107adbe60d58c2a0a282ea23084920049b2e6f985621e1868a41a81ea3eacfaa3f363930d58c2a0a291924658f923e58ff641882ea1a284921e185618e3c47e8e2c29630082cd8e1d1be403637711f8296026a3767108c0e0b663833fea37b470902d8ddc09a11fa35a6f982960b68c16712a3766e6a37a8dfc5e2700637b7129c023b384525e1637711f829602682da3009c3e8a2812210b84ee8dccd66711636f00e842d8daca5e19763672a9a3632ca8a2542cd1a242c635f37685a98d6c0920eba3570a582c98d4c2960288c1a0b4634f4688fe58d2ccde04d84318d1cf9e4538b898d0db16711812a8cfccd610b633b303a3373659c418ccc59e168802e2e582d9345cb1a2a88b65343cd0e2e48d153f4c28e02b84ba0bb418f4788fd1062c18a00e818d8cadb4e70085f26cb594b26e89ae266994989ae26a8ca632f0a8822a08c85a989ae26a8958d6a899632b89aa25d8c9c99e31ca22d89dc0aa30a82ed89ae26a3638d6689d626b89a8d7689c568f04d8afd56bcbfa38850a346b91b24284ca332895ae31d968d8c8d1b6432d1864325c3b6de9bba1259b99570d5c212f9c462159c39570db9a2159b95328cc7a31c95c1327cca22e38c9d8c7cb4227a8aa22a0631b0d383366d462c72d089c62358969225cb468b1487722588762a063173358d598c4ccda10b630f8c38dae368a1358c3e026364a0298c2ceba3ad8bc98c1c23a01748c330a82f122dc8c229588b58c0c7e62868c1220b62ff0a5a2fb30682d98bdc492055a2ed8bcccd23338afd8bbd3d205793ed8bac22a08b805d8b9d1328b8d1ce43e62df47391318b6c8e225d62d70a5829a0f850ef2d28a823c08afd3eccfb243b62d32d1883623589c225a62cf102855214662cb2d089ca8b1c83625c62c320d8b4227289698afceb23c662bb2d089ce2c78b61358ccd610d4d5f3588ba235746db109842e08c8cda3378afd1b5c6da2be86d58adc20a08d826d8accd3e35081858abc50a0cb62ab2fe8c8d8a9c23e09862a315e86318a7cd7a35ba1a18a6c226098629754a94e619a94bd8a4dc467108d726ee411f04781262bf628f01e806e6d5628b2ee8b928a1c09a0b662830a384c61ae83f989fc1ca169627b0a182b9) (ReplayFast.packedGroup 6 0x6d38ba63138c467119c3e2f7a44d90fc6b2032a43e6c564176ee916e8ec84b21409c468a48d7e70fa3ef2fd83a68fb44b318d82a212ca4460c7832e0e98c4e9059c3d913c2a20059b4e0a1843e1288cb60fe90164688fe60ae807289f9b2d911c6360a8803e16944b31ac86360a899ba2e9832e03480ca6c5a43e6e686ce3e59c1e09b84b209695ed90fc0166d38286127843e04283f640591a23f9a43d8ecd16e18d82a2911a44e2e9a3b20cb644f0a88636168644745b86360a8a44e8eca445913d16e18d82a22e985a1911dbba45b863690c82a20ca83a69139b9a8e8dc020059b4e10f86360a8a3a23f791be403a4460429b168ab9c46707a28332da281913dc3e6ee916e912c50290564470059b4e3eba42990cc2a2124a43200e804a0cb8ba616b643312482a2911832e00f80ca16b9b162ec849e90c64471248ba2313843671184a26e6516f6ee9b7a45b84a6707516f6ee916e46f8fde90fdc028e8c0166d38286115a3da7128dda8e89c422f982b60aea32a01e9c2e3048a1a38b63a30a88dda8e880166d3828666d99ba301a3ea0ac82ba8ca8bf22f7a27e70b9c3e18f87e60278a1a21d88298facc060059b4e018807a01c9c2e6cb87e6286a3e98f6c2862fb85f60ad516f6de9bba45b908a4038ff60a880166d38286183a3da0b98c222df8c2e707800e02b9c466c5a3a60ff9b9a335850604a84361ac9c021e3877e3ba8d558e9c0169109b4d45bdb7a6ee82a20059b4e45b859e1698b962ec8dda712a4420059b4e2fb86b20a1a43e6e69c0217d82b63f991a2420a3a6710847a341643f4038ff60fe83f62df800e0bb63a71ac9c1e700878e3b3871945bdbba0a880166d38286012802e01681be07481ca6cb807245ba43e1688b962ec8dc63788dda7128bee17f82be3f98fea468917245a8fca466a44670080166d385fe2fba44a7108ece8e98cf5912c0166d385fe01c99b666e81ee27e89fe70b890a20b64470059b4e10e843e10c9b9990fc0166d3a43e910c456700643f1ac80166d39b2e01c82867079c028ca878e90e82b145bc0166d381ca6cb80724038ff66de9bba0a18b762df82ee00380ae6c5916e1ac9c1e700a32a115878e0afa43b3f991a290dd0821c5642b0a1843e0fd516f0129bba0a8a42a45b9c4190acca632ca42a90cc4366e6516f0059b4e0a18ca690b9b9a10f916e0fd642f11e843190accb232a9b9a1419c458f6c0166d3828618386366de83360ba63b300f859d8e8c63a07385a58ddcbfa8d0635b2a98a818cec0166d38bce2fba3598c0cc460059b4e0a182c20ac8bce61ac332324506b2868e35417c0d60ca4fcf027a3013e5c29a0059b4e700a32a17085f66f49c4a18d81eb376a27d005c1ea6ee986a005839270f8f96365a375091c11a05f424309182420174f9707a9bba61a80160e4a33a70f42db32f8d05005d86a07a80160ef9c3e6ee8d96710848a61aa3b2005c0166f98fce07a9c3a6de9b9a0a3986a0cc9c1e18682ea3fe8f9640482da8e886ba7004fa330090693e4c00e0ff40176f99b7a3e8986a0b69b7a07a8fce70e9b9a0a38332005800e0b98ffa3e59c024048fae8e840177078fce07a9c3a6e6828e61a83328f68b7e0ff900e3e4905e6f980166ee87961a142db02481ea61a82960f98c020b664272928e8644391e246964234058f9e3f4641f32d9c45904cbb2355577313f80ca10b8ba20cb4fcf11c82965dc8c023f357833328d055dce41e11ca4126f9a3da61a801607a9c3e0f982fa70797721849bd28eb9c4a39d9781907c47207a8296048842e3328cd68a4641b3769c49904d86a90483be70f81ea6eea41735f9c45904d86a0ef9c3e07a9bba33584723659c42903cc0e34163bf335829604a85068ef63db07a9bba9018c0e8f69c41902c4920a2861a0ba82e630b80ae71185066c5640710e9069900c19e6c563ff27e89fe70ba3fb1f9a3eb24b882d8a1c7e22fa89fe20049270a5a285242c9262428afd61ac09261a519f46f90293eac6ba1c54e1b38681ee3ea919d8e9ce1a23aa3e90b5c29630082d561adc028e99c4a00582968ea82d63008c0e70f88b67108ece5be986a31f98958fdc2960b563f34038f9241f87158fbcc4632463eb27e89fe20b9c2d8f9c0ce2a063e31f9882d8f7cc3a32563c345c91998edc0ca0c9637f04a8d618cdcc4670f441730582cf0a582cd005e336464a33610580167129c023eb85fa6e69b2e8a2841600586b20a5812210c63330a5a3318cdc41600584726e6916f7008faf1ae9c1d211c1ca8d747ab3eb916d106d1be3fd441707a9bba0a5828a0a382926de9b9a6f4a3360e29be68df82c670085de17887aa6cb9c4a072a35e3768416106840a1b486ce211637f0a29b7a8cd838a6f982968ed9b2e02682da305a37d8cdc28e8cd9b990b2c2960b2633711ca38d0b2c43a0b2401700582968cd8c0e0b5809a7009b2e17e85c6712a3426f4633700582968cd9c4207a9bba300a3c18eac2960288c1a0b563a70a58c16)) (q (ReplayFast.packedGroup 6 0x8a987c6713863e1b48f16916825a6c584ea8ca976e335a339916d5ce57a84ee8ceceee711632b04aa4595dadc0215f80166d399b666e843a118844a7109b9a1b386d23e5d16a343490b700872218d9b7a707857e18384b20a880166d3828666d99ba2429b2e8ca807291a9b9a1b386d25da8f9610e84624659c42048916a332842e13b84ea7119b1630b8d0a02b8bf60bd9c3e3fd834246f8fde0af4f9791a9b9a3e58fde46f8ff60059b4e0a1a33a70f834230a82ea11a91955dac0166d38bde5da4f970059b4e6cb80723e5646b0059b4e6cb80727008286112a48646f8fde3e5490b12ca472121a472700857e0059b4e66d99ba91e9c2e2429b9a11299ba66d84b215fa47291e9c2e2429b9a0a8872218d9b7a7079196700860e1ac80166d3828692191be3f7a46a3e5cf965da646b0059b4e0a180060fd901224b91c2423a469242cc0a1b386d2332890a344647b91c9c021c886366de9c1e15f859618380166d382861fc8bf201ea47e6e6844a91e8fde46fa4873fd900e8ec647b70080166d382860b082ba3e585f60cc9c3e7128bf691e64830059b4e11282868a083f6711810a13e9b1591fe47215f99b666e86ce1b4916a023a46d91ce47271064772df82f591cdc020059b4e118872218d9b7a707857e1ac84b20a1a476468901691c846a6e684b68f1647b38b8c923278a1231088b191dc72218d9b7a15f859612c8ffe70080166d38462707860e1ac828666ea47211a9b9a8ec900e46f907e08c86e23ac87921c5871e17d8eca7129c4e3e08d1638a64730059b4e1189c1e1e4944d91bc122053646b023814e0469b161e4a45709687795dae33a70f47230059b4e5da9c421c88e171189c011c8d76a71080166d38e169199c4a2fb857e1ac8286700a4563b387225da9c4212ca46a11a9b9a32c8e169199c4a7008ece91580166d38bee15f86b20a18006100901640391a246f8fe641f82b61c683321e186a191ad76a7108e169199c4a700a4563b39785918e3863f7576b15fa46208c9769919c2a237685a5918ce16917c2a237885a55dad9b666e916a5da50b744a90b5916c4ea10b576b12c84865da64570a880166d385f690685a5914cbf6340644f1068fdd3e5c0166d38bde0a18f958dfc2a22e585a51c8c2c23f991a242087213e5c2c20ae8f9620b576b38582a21698b962ec8d11385c04a00b81d23859c0210e857e0059b4e66d99ba11284626e69c421b4814e45ac91224c8afd385c1ca005a32a12c82a21a986aa0e5855a1579c1e6de91965da482f0d09b791c9cc06389457f91384b20059b4e15f87861f19c02713882e70f83ca385863a18fa37671285f61c94e1b2fe8e251c9c0166d3828666d99ba2fb8ec61c990824688fe60b0807a327887670b4e1770082a20059b4e168859e3718dda06f81d20729c4a6cba32a2fb8ec601c916a386482f12c857e1f19c4e700a44e0a8801620b85a21678dda0729c4a6cba32a39b8e1520bc0166d38bde7009c1e91382a20a1860e18d9b7a30a834220b8fde46f8ff6403a37e0bca3b202b9b9a04a9b1520bc0166d382860ad882e0ae637f0059b4e0a18ff640382ea8ec84921349b9a3589c4515fe44e0a880166d382861a9860e18d9c1e6de857e20ba45270f8bde30a83420ae8fde46f8ff60bc82ea02b849212d84d26c59b9a8df9c45914c4b28cec3ca1ab482f0a880166d380726cb81ca8d79c0217d9c4915fc6a618d9b7a707863e18e860e91384b20a880166d3828666d99ba15f85aa8d78b962ef8de27128bee20b82c20ad806201e80720d09c2e6cb9c3e21d824e0928826230c90e2bf482f2ec80166d382863f791be3fd882e70f8c2a0d088c20ba80ae12484b66c59b9a04a843520bcba62e583ca324457f1a986366de9c1e18f863a183a44e12c80166d3828600b805a06f81ca1669b2e01c882e712857e38c89fa07b8fca45c8fea8ce82c115fc0166d382862e48bce2fe82c270f8fde30a834246f8ff615f482f0059b4e01c82a20a18bee0b08fde3fa91be45c8ff63f281ee27e89fe70b882e2e48bfe70f8c2a0d0857f15f82ea12d9b9920bc0166d3828666d99ba20b882a21d9c3e30a83420ba814a465644f12c82a20059b4e9059b9a911c44a700641770080166d38462905643f11284626e6a417710812233291998ffc0ae0bd63b312d86ba0fe83f62df800e0bd516b016802e01299b666e89fa27f9c2e8ec916a6e663b311a919a8d28b92336882e24a8afd45ac9fe70b80166d382862fb80720b08fe6468908245aa3b23029c423b38fae1c863b327f9c2e27e805a00b80166d38bee20ba3fe23a9c423b3a3a332c8cf515fc2a20059b4e0a1857e10d804a04a85ae6c5860e02b82f115fc0166d3828612484ea15f519b11a8431385cdc62ec8b960059b4e0a18bee01c82c23fa91724668e123858ece27f9c4270b892e340516f1f889fe1ff44b36ee80166d384b20cd9b7a0cc86361aa44b36ee916e18da3b21ac84b2124a4166e6a43e8e88016) (ReplayFast.packedGroup 6 0x7114e1770784920419bd20059b4e0a184ee13d84fa6e69b7a6c5919618980ae4058f9e0bd4d632429c4270784920419bd20059b4e35891c23f8901240b91966e68e16574c6b67004e170059b4e38581066f49c1e1399b7a18980166d395d25b4c5c270055d30a1858200282c1465c2861b0844e8f14d633fe9c1e0059b4e3589c3e2fe91966f9857e8cd9b79465cbfa3e5c3ca3e4cc923bbcba63894d632428d66710490b8fa9c1e12481066f480166d3828670086b6170890a1129b9a13a84e66c59b7a02b86260bd8ff63ff91be4688fde424843a0af96d20cc8571242c1066f480166d385c270786b612482860b08fde46f8ff640383fa5749b9a6de84ea189a3fe6c544b32ec8e2507ac2f60038405041dc1e35884923e59b7a07a890a8a08eee3f791be4038ff612c9be60059b4e0419bba0d78286186a40a0ba82e66e68b7e3e44d6312c9be60059b4e0419bba0d78f960f58d6270e81ea24296d53e5dc1e12c9be60059b4e0419bba0d781ea465860e90ca28224282a25de96d60fa8f969006283041a3a66ee577b04181ea2428eee3f791be403a2826e6a2926c5850a5de6293041819e6ee628307a81060a8a291465c10607a82a2465a2826e6a293140a2928acccca048a42d8a0d1960419bba07a890a0059b4e10f8eee3f791be403977a142a4015dedbba0059b4e10f9c468a09c01465c1066ee8d626e684b26f987960059b4e10f835e07a890a3bb907f3f891c24188685358c12207a81060a88d6210d8cca8a441eb12c9be60059b4e0419bba1ac9c1e1e59c02176845690e81e915fc61a30b857d3e5cc468f34eef12c9be60059b4e0419bba0d79b2d07ac4b26f980166d381066ee835e176907d04cc1322bf41073bb81ea04180166d399b666e91966e686ce1b49c021188f96710519707a80169119b4d07ac4b26f980166d3919607a56d31e1a455574c492139a4826e641eb3bb81ea5de87861ac9c1e04184b26f982a20059b4e66e8232700871642091a23f99b2e0ce836e6de9c3e192976e6c5826e09695d107ad77a3bb96d20cc87861ac81ea6cb8fe6468a43670041eb12c9be60a8801607a9b4d5b4c1068ac84b26f982a20059b4e07a96d18acc4b26f982a20059b4e0ce836e6de9c3e311832a00f85a62e58c916cbd07e70041eb17985ea07a9b2d5dec0166d39c1e04184b26f9879a5de91971769c013eacc4e335a36e0cb4eef707a2b2700890a0cc82a28ec907e3f991a242084b26f9878a00591960f881063bb9c428fc8faa6e64eef24283320a8a3b241f8fe646890828dc9b9a1ae8eed8dcc4b200591960f89c3e04182a28e58cd68dc63f3332a395465c3320e79b7a70082a2041919612c9be6186890a0059b4e0a1a3b241f8fde46f8ff692182ea6e68c2e9029c4633584298acdc1e04182a28fca2b26e69c028ec86ba512641b2ec8d058fcc90a50362b304184b26f982a20059b4e0ce836e6de9c3e311a2b18f3c0ca0cb63b3005a43e6d3633b2fda337311a3030e78c918acc4e6109803a0c9490b12c9be60059b4e17985ea6cb9c4a211c2a2211440332d84ca04283fd041c4026de810603284f2242846a6e6843a12c9be60059b4e70085da41f8fe64689082707878a3ea576f13c8c460e7a3b5242c4b26f982a20059b4e0cc836e8cd8325041c46a6e69b1604184c2707410711a9b9a04284b26f980166d39c021768106242507f0059b4e0a1976d242c43a0059b4e0a19c1e1ae83f640591a23f982b62f98486710410712c9be60059b4e70085da1009b7a041846a6e6843a0a882860db9c3e3119c1e1e286ba0fd901640391a246f8fe641f890a1c6807a1219c2e71087e62ff8ece9068bc9100c46a6e684b21009be52ddc0ae12e82862dd82ee2dc8b7e0ada4623eb4b770a18ff63fe91be4708fde40482b62dd8fad100c0166d3833a10e84015dbc2b68f682b22f99c4a8fa9c415dac17e0318a8107ac1ea712508745c9085423c1ca167c2a21674faf04284ba0ff410710e846a6e681066de84b26f980166d3833a100c2861219c422f99c0217682b63f791be3fd900e1009c1d3bbc4b26f987ae0059b4e1768715100c61a8ec410712c9be60059b4e70085da1219c422f98ca611a9b9a10e828604182c20019c1e1e286ba8fc8401041dc0210e8fde46f900e3bb8fe646890823f791be40384b26f980166d39c0217684867108ba210e82a2041810a6c580ca13c83261579c1e1e2a2821ae871a7118eca8aca3cd3bbcca60059b4e0a18fae100490b10e84b26f980166d382860b082b22f7833a70fa3026de47232c68a251c7c876323457f0a1833a13482e912cc4b22428eee5da872215f87c6713878670086366de860e1ac871e11a9b991c7dc1e0059b4e0a1a48646f907e1219c423b2871d3bbd76a1c8857e12c890a1f19c4e1e19c0218d9b7a707860e1ac82a2465976e6e6943e9209012470908e1de877e0968eee6c584fa711576f0a8872218d9b7a70791965da99ba15f863a12c890a))) (q (q (ReplayFast.packedGroup 6 0x91262b30a7a2b15dbc29a5db634b0a7a3498aecaaa8ae62b72d3a2b5923cb222dacb422aa8b69922c0b603c802a0606487089821609bcb4e09b629b2d3a299920cad2094647f00f81fd91ec23e099cb4e09964778a48e858d8cb4a8d8647301f80f191acba63244e173968e15918c5ee17f9e39912cb42912645b47690df45090dd441d10647664573008c95912cb1e2738b6590fca9a3d4a43d911cb1e910c9c624d643f8ec8ed9428d0a21f050c746c90c590ecea62ce875a3928ef590dc9f62a0643319d8e3e3a341d32d381d1281c9e2281642f2d08b69887c7f68874fa7008912a3e941eb2d281e96d8c3826d8642b26ea075441d14244150e347890e1907cc3a35464172ce8e3a90550370a79035905cd3236f8efe902d03245d4a1f27a8a1d1e5c9ea1e5640331f8a9e03888322638869460d18646050274299025408d1ee46190218ecce86472e3b247263ff8d98e858fcc8d62bf63eb2318afd8f3cb1243e63b347391a9195c4e6194c65229f865543ece9a38e89e22a48e0243e63a73a88e068e5c6fe3b663832b48ad61b763732788e022824fe72d38fe58dbc95e06250fb28290fa44191ce45091aa47991da39f8ef23598ed18d9e2e246a6363085a2998cfc9ea8d9633718c904f1b2904e41cd1ce41c62df3a690298a9c07e053504b4789049350cd428a062a3046805d8a4d032469510f478910e29262833948e5a2f25e3727aa361712d1ee43ad18643a5c4738f866e8a85c3b31c8ce68685c2f2a78c723a3501b8c290196f9c22641a5bd32a589b22d5501b1b786e216590196decc463255b2f058805d6c5cb4e8a959bb29c8a7e8a9472327a872166dc5f678d505346c905161acce689c57832d28f162be82615b5cb4a8a656d33ab8eaa2f255d32d28eb23c84a2727a8a25287c80628751df2fd8d05453c9ea287513f450913d040c83e2a040ff03f802604050ff2fd8c95430cd423528bc941fcea21bd8ed941acb4e0858261417cb22094505b42990593f5cfd643e5037332842d40cd1e2477502f08f8b4e8a986de0828216169502b2ce8e4a1dc8ef5406c4222f250130c48661403c83622f4fff47391c9181c57a181486f21b90fa47390c13fdd1b243f4fe7085a2a52e1cb3a3a68f362e18ef64728fd747391e5385cc3a3c44d178b791c9315d1423f54c2344f914246e4b873cd8b7b3a68ed9242cb4234542bb01e82b921dcaa62ca8a211e5cb262018a21163c122140a33d162cc563148a810feccd635541eb3ac81d33978f15041c29a315905d007cbb22ee81d216a400b0059b4e0029bba910801e0029bba12481066f480166d3828624288766de81ea70f83666cb8fde46f900e40a83fa163801a90a85890fec90a0029bba0059b4e07a9c3e0d99b2e3f791be40388766de801e12482862e183fa9129b99162db9a13fa40107ac90a0029bba70781066f480166d381ea6f986120d7879641f9b2d07ac1066f48c227128dca0059b4e2fb890a21d9b7a0e98c460a6801e0029bba2de83a631181066f480166d3828666d99ba1838642191858607a903670b917201e8589308c90a21d9b7a0e98c463584b7b0ca80ca900490b0419bd200596d26d348770029bba0059b4e0cd81066f49c1e189801e12482866cb8fde46f8ff640a82e60048581162cfea0b0446f30490690fdcc460abcbf632441eb2ff8876326401f0419bd25749c1d002dc1e12481066f480166d382860ab9c4a1748bee372801e1ac86c26e6829e13a84e613b9b166de9c4602b862630b82f63fd8ffa46f91c23f7902e162800a90582c1007c1066f482ae7128dca0059b4e2fb85d212482860fd9b9a07a9b7a13d84f23089c466c5810a10190164688fe640c914e163800a00782c22e2844e3099c428ce9c3d07ac3f66e681066f482ae7128dca0059b4e1749c1e1248286189858640d9172400901a11b9b1613e9c4632d8c2e07a446f04280ae91d84050fdc1066f482ae7128dca0059b4e1749c1e124828613a84e613b9b166de9c4618980ae30b85868e082f50abc0166d383f62428bce2f99c420ab846e5e042af0fd890a70784920419bd20059b4e6e686c23859b1613c9b7a2de862640591a20ab4b7b70781066f486c2124a48270042af2de8b720a18ffe40c82ea0ab8585385ce160059b4e0fd890a2f79c3e2f99c42054a33a1484e170fd890a2dc9c1e12481066f480166d3828613b84f613e9b9a6de9b161b0862602b810a0bda39e10143f770784920419bd20059b4e0a18ca62df8c226de86265b59c4613b84fa3859b9a6c59c421b080ae0428c060bd8ffa47090120fd977b10e8d055b5cca632d8caa6e69c4211b91973018d05308c4e613da41e6e6490b70781066f4890a308919618986126de9be613d83967118c263589c3d465cc2270784920419bd20059b4e0a1919671184ee13d84fa6e69b7a6c586c230a80ae0429c3e1018bfa40591a23ff986a0b951973088c2e3099b7a70f839e358cbfa324490b2429c423858d62) (ReplayFast.packedGroup 6 0x1dc87765f36623157855a8c464773818e9a91d8ef5985ca92985a61298366172a4a62238fa615988ca9260d98de3828e3a8ff661f44f8b55986ce863088b55985e3fe9838e0a530661338e8e3e53b660f380a3fd982e5a2072a5e1981d3fa09d9585980cdde89f65ff376a27d97ecf2608c87d6157855a02381fe01281ca97dc6de8c486d5733c71233ca1b56c8dcce06a9b2197cc47a40d65ef170a0ed976c40a1b851f752f95924238e2a55e8e0e976505b41691f597aca923808b128ff65e7082a5e302381fd40ec60690e903240e583b5608a923808b128ff8a0a38f8ff660e98aa474a3a5977c75a71146071bf8605976e5da52f64833828e0655f4e8b2bea481214c8523a265d753a9592566950e38f8a92382a5d5976e5da54263b38eca3a5976d596539875a15ea0d5975e47690e65a308ca5a121dc81207e887596ce5b222b65d33808e85973d0ae41865cb14d8d3236f65c714d876e818514b04a9149970cce623f65bf2e290a9903ccca90365bb048842d96dc0be91c65b3022a3e196bc7ee2bf65ab383a3973a8a395448d12242d87f9969ce5e351a591968ceb21b7659f3a68e3a3b48e7e3598ef1966c4f635665972cb8afd964d6d23c5658f0098329962c2c2961d0ba3fc4d3f3518d3e2f24e8b38f866e3a2423b08e816609b65832c8a42d95fca0292a890147cd0de47c6367280a36639f51173a8911595ecbfa3bba2a995dcdd6389657319b8e8595bc836259656b31d867e3a4650f339a50e23d6567141a315958c096208655f3048829956c16205b805d2cdc0ca2cd65572cba2ea0944de71658de5926ce4a92665532358975953cc1a8f8654b2b28251951cabe23f65432998afd94fc836275653b02f83d994dc7f237a914d94cca7625d486f1fd8b0e21b8a058ffe3fe282652f297826194ac0962096527378a27d948d1063b464d393491ed947c11a053651b29f82613e9cb222aa8b6532bccae3e96517339a51323fa50f2af8ed1942c08a03d65073978f21940c0b603d64ef3d38e9a38ea4ed93fceb23c564fb031810193dc92205364f33a68ef1291ca463a164ef34b8ef193ac9360258829939c93e938cabe3bc64df10786e1936c11e05364d703b881222c51a32a891a1934d0ea25164cf3a68e3a3bc64cb1b48afd931c23e09b64c302080f592fc07e053803a03d49638bc896223964bb20d896992dc8da2bf64b329e8969466c21a46664af43488fd92ad0da44064a74129c453eccfb246264a3082805d927ce3a926ce9a3bd64633398db990fcc122096417235896538dc8322524e2b38d8b9638a63cf2c88b658f1cbde89e62e72c08f523808b568b98a098eec20a075631b8bc8d593e9cfa644862ff3a98ef58bece5e3c562af2ff882589dc3068ee577339f8a4221951e3232893d473c09e20951c334c876e3bf51bf020808a28851b308691af0308a81468cb1a2d8519b083805d463cb0a90f51873cea41543ecf3a43e46db0a786d945ccf3a8f35167024a2fd454c5fa91842bb2fc82b9452c29e5dc51470a791993ebc28a3eb4fab0a78fa9450c34a8c642930a4a2f944ac35a89d50a70a3a3c50b9c28a0b94b370a6a2ad161c29216145830a485810bbc28a0bb42f70a282f50bac28a0ba43ff0a383fd101c28e10147fb1f887f91ffc7e21ff48031f888010adc2860ad42c30a182c1250cb362504a0b2788a09280c9e22804a0f2788a0d2d5cb322d54ef72ce8ef5097cb3e0974efb2ce8ef93bccb3a3bc494b2cd894924fcb3624f49472cd89450afc2860af42b30a182b1411d0a6411511b45091193e6d1423e640234688021447d1c244750af47090ad3f8d1c23f850db46190d93f0d1863f04a4b46c8a49449d1b246b504346c9041444d1ce44450d347390d140fd1ce40f4dcf4788dcd445d1e2445506f478906d426d09a45950bb42690b93eed12a3ee509745c9095419d1724194fcb45c8fc92e2d1be2e2508b46f9089373d18e3734b8b4518b89448d1522e2511f4528b892b0d1222b0511b4498ac1445d11a2b051134478ac1292d1122924f9b4458a49008cf9a008649730a82f30a282f16f4cb326f4649337681ce18e85a5287caa62c98a1d3bfcb3a3bf4e172d28e1521dc9ea21d628701da285100c28e100632b0a7a3298edc29a8ed458f0a7858d8d7c2a28d763130a7a3118afcb4a8af62db2d1a2d9207c7e6207482b1f98829379c9f237941d727d81d50b4c2960b4432b0a683290cbc29a0cb44270a784252dbcb422db4b672d08b652d8cb422d843270a683250c8c29a0c8431f0a6831d28bc9ea28b4a2327a8a2128ac9ea28a48e71fb88e5208c7e620848271f9882525acb4625a44370a7843510ac29e10a44330a7843110bc29e10b496f2d1896d259cb4625949732d1897125dcb4625d4f232d28f213c4cb4a3c44f1b2d28f196d3c0166d345ab0a885a916bc2a216b45a70a885a5168c2a2168627f0a8a27d09acb4e09a42632d382613c5cb4a3c54f1f2d28f1d912caaa)) (q (ReplayFast.packedGroup 6 0x3a88ce63b7460705e8265180c8521998e361808e3e1818a9232b862e2ab8f263dd8e4e4698e463a14e4f40ca43a5314aaf2148e36180860618b8aae38a8b222da88ea9588b222db897a2da8a9252a94c21fd8e02861a22a3b290452abccae2a48e3e1998aae3c98f765308b123808ea23a191a646a90323ffa43a3b4987a33a814a5e24aaf44293d62ab8e4738094c12abc2062cf8b222db8a922788e3e1998aae53094ae27194b23d388329094aaf2da94a918bc69a2148e3618086063828cae2a48e3e4428b22441866638a8e462ab8b0e39387f628090f6412862e410d3fe3b8c20658b462f15e910618b4aaf2c88b6e2a489e238f910a19990422ab8ee238f93fe5578b3e41b4aaf2a489e238f8aae2c493fe557906f08187562719c4655b905620c8f99391cf263dd8e462c4a5d5410ca922da95462c48ee33d3a3b1393c57a3828e3e2c891062c38e462da954618bc6fe18b4e472a48f263dda3b29754caf4428b2244186665288a922788e3e382950e4f78b3e0818f4e3a191a646a9032443a2e28b795123dd8b6e2da94f632b883227194fd32bcb1228094f61fd94f918bc252831822a1674607214910a4fc8e362148b22441869a55f825208a859e54094b615e87561bfa0b5180d57a2148e3652f910a2c89106199810d078c59e08a8251043c9e266d9256493950a4fe959215e82221d58b3e2c48e0e3a886fe1b2907641e906e4109052315911a4718606180862e18c825e3b881e20778e46393810e02b8be632b4e371a694e638d869a537510b2c882260944e372148b22441869a38d949d441c23209450472c387f695f4e37214869a38a94ea1a694ca38286fe38d90461f18f4e87150471bf8b221a68252813822a167a0c606a85ce70483ba79b4e373829da1214c8521a691069798e36537989207694e25278b023828a0a3fd91d253a8b023d4a3a65324e37979989260e8e2a1a6910642381da1998e3e38d904644294b655f8f522c2a3b2540510b621999263d98c63819841411ce3e199966297a8f5252e866638f8e022c48a0a442904697a8f521819505598d66262398fe382a1fd598d4c22c082063828a0a43d904a543962f1d59c4538dce3e624962e38d93fd58bd6b258a96aa59891f73d48b0a8ec4e3738f8b12380a5ea2828f52442966658b9046181485338da5e698e983a38a869a441908e21493da381a63e4f7485338da5e698e8e0647d8f762c8a42e2a19106076869a21494de5328b122828ff64748f4e8e948532cf820691f8b2247d8f762daa4c238da5e698e8e0690b8a8638a869a441908e07688523d39c69214ce3e381a63e54094f62788b1228290f68b8910e46a885198fc6fe15ea0c598ece3660ea5e638a869a441908e4ff950e53aa48287fc57a610c7568354e37530a1fe47d8f762c8a42e2959d0e38da2c61f5855e023814d38dd10674391f63dd8b2290b8a5a3c7a63a3468a862db897a2da983a97981da1a686661f5855e023814e510892238d984260c4e372c48e0228290f64388e35610cf4e6104e3752a94b251ca2f638d663b47d8f7698dc55a1f561ff47d8f762c8a42e2968b6e60ea47e7438f1e2578181610ce3e97a984258a875633aa1fd98cce3e97a58c763d857a63165e71a694e6441950a979857a52f65e75648e2a1a69106423983a52f957a383a0d61d593f960ed1f697996d547dd1061a691f660e8f4e5668f3a60ec69a441866660e957e97594c160ed106076869a199983a38ea5ea98c94de52d8e0640e63b3381a3b198cc6660768e3a97a9106540662f3818e02621662b98a958a3cf959998acf2a3d4958d989df727dd8e6e7d9662310f845a1159fb1985c44a113a045087c1c6087647f009a47d983c09a982cc1645765fb97e87761d8963d97ed5f21d997c5971e5c61d6877257d62033ce8d3288065ef31c9185971c76a1d4876e59b63ff31c94a9743c02a01281fd624ca9a62459b708193f9624ca9255d57cf227887e2a04c433108c3e2a056b70a3843e0ae569711284567dd564f593969666da0c95a5c5ca1749e71593deba97ba1c5591cc0e122915d581cf663ce9891441c08e07f81c66c581ca012a60a97e8232076869a19986de1b58ade98896061029645281c7f62814b7b4418b79591ce2a5919596564964e5ab96325788e0e5f3564f38a957a52f94e65198e0e1dc871285b56475ad964e55f9696591564f985964d5add6b62c4964f593962a5778e065f3c5421c4a04d593d4de56094b65178772381964d5add57e4ff969756694c253a946a3828772593c542818560738a808e07f89f6012803e09381da1b6814a05f960659396965ad8b0e55756b75f396b15a5cb122c597ce5a5564f5648b122c59979581ce2a5819592565957a5ad964e58c960e383a5c55add4be5399492383877274356079859605591d64638e8e3e59556472a4a60e8ff8e0a58d56075f396b258a96b65919606381a5c5743c53681857cf56097ce52da482522815674357cf) (ReplayFast.packedGroup 6 0x3358429725c35a76e58cf0eca355589d88a63e857a6334e8f30382cd2cdcc4e2cd4b332c68aa290b4abf30f8e65287d50a381950d059ce8e2af8f7a3a396264f582363c9869a52794be38f8abe52e8a9a486921604386665308b0a2878b322b48ad62c9912e44d826609894ae43891260548a5e29e8a7e08489a670b8f2252a8d1a43d94b2059895e935805d3a3d6264f58e8e5318aae2af94ba53094be1a6949e38f810e1998a1f2c28f522a68b3244c913643491263a19c2e37a94aa2a98a1e45394ae1fc89a633989013a3d4be2af94ba5308f521a6949e38f8a9a58993d61998e9a725912e44d9032449a43a3bc8ef63a394a2346876e51c855a93b9c2e35e8d7e35994b252aa08682789c205ea2ce3435c975308abe52e8b0a52f8f522a68b3171cce3a8bf5c472c18b5570acb9e2f08e256cbcb062698b556c8c172059805d66dc09a28b4a2b2b5a52e28a599302680a228858772ea8bb635657bb2e48d595e1cb2a453577f5e18cea339977d5e1d87633b9785589cabe09d94b94b9cb2a44152db0a8829e1b592d92afc10e2a88b1a90b8f765318abe52f52e308da29a08981fa084a2a20994abf530810e24286661a6949e2af89c652b8ce62c58e9a043890a1998b1a2a8a42e1a6949e2af89ca3c9897a4b891aa4348ffe5898ed14b8ce4a2a88b1a90b8f2670b94a92afcaa22c6a42e3c9890a25e8b422af94aa91292e24b994b1589cdea45387f224052e752b88f72c588f54b8c9ea4bf92fa620987621d8d2e23292e247b90ea2518152056925258d52e3392a43a3bc8efe6128e961db82321b88afe5f0841e10888e52afce4a70b91a643890324b8988234b8832939493f2af893d4b8ce4a3a6a4ee8b78ef64b892e6589876e63197b9662c26a2bd8a7a25d48f73a68ce62a88b1a90b8f26242897a232a4ee47990d23ff88f694d8ed147cc8ca34b88fe47c8ef163dcdda1c958c708d90428a6822609981fa0849b2d624ce263048a21623cad22b586e1621cf2a3a68e868a48ef1610c58a0cb48e3238805d1e5caa61e5583b33188e5604cba23235783023809628856ab1c0988d591c6e294986d5494c23609a8266084a305412e2823c750432caa29a08d822629782120998a220468096017502f02496453e6c11a0614d4326ba5c126ad6d2233cf163508f19213c8fe24088ce96f87fd180c2262cb8251043c10e180869a19994be52e94b652794c26248b0238f8f523808f99167caf224d41cf08f86dd058ca5e29e88b9043c162167810e18098921a6866621381ce1f18f262c08e0a38a89aa38f8f9b3a191ba44f8b3326f8b5526acf2653294ea1bfa39681391da474913e4498b5636b8e91214c2764f741cf058810e3d9869a058810e1809892167884e38a8e0a0738e3e49494c9073cb02382869a1998e86469904a21494ea4959042073a0ed214c6668ec89aa1f5855e512484f21388521a682321f59106157855a2b48b2e8e086e2048842e0538bb200b85a526acf521c4a1c5213c1621678b020438e0a1809892214869a19991062b48b2e8e082a22138f262d5913244d90d23ff91263a18e3e53aa516535484f3c98b0238289e226a8e3e3a191aa8b8884e28049ab26a94d5213cf263a191ba213827626a93e9213c7f225e82321b881222cca29a08d902e297820229e82122ef8f9a017884e01f88b226a953558bcbb238b525338a94ea3d486fe871505b0818d1390e905a977459f058957e2c2810e3d48e061809892214869a19994de38f8e8646e913e2d5859e4418b2e2699551167cb0a3d49892537950238fa3b1043c10e55e423708d820a098410f214860204395923838e2a4418ad22cba6065569592494925a08c9b165e2902e08482662e58bb2046805e0508d12519410f1a6959238a8e0e19994e6043822654294e6098820a167a63d18cc5ca18c416318081625614d133449ccd058c6020589575491e5861fe50573c9855e1f541cf16781ce08d8261413c2368ee416f08886fe3a8904d058c60238296aa541869a538816231593f61d5816e055819e523855a38aa061315c226099416338a869a38296aa18094e2541815205b93f68a6820a167962e49292463158752523855a058a01a1509461315e29a835820a167416f1d58c55058c16e058a29a050a4a1315c2063b882224158c5609756ab180869a538885208c910638a8ad22cb96aa157a5da050813a523978260e981202d80c66c593f61daa06206a9c29604c8521808e2a08c981205582664fd583b180885238a9782523924a491805e5e293f605f8156604db2271c83ba17c9c955e2c20a6c55783523853681356ab555958a518871233c8d0e86d56633a191ca3b9562f538857a541525753a857a54351633ee9161493ceb266e8f15446c95e27550f7232894541ecaf23c6506f084a4a1410d042543504f15e87564138ee1393c5c27604e472a48a9e54e4caf3dd8cad38dd98a34d981132bcaae90b8a5a29797812abcad62b4a51a3c5462f)))) (q (q (q (ReplayFast.packedGroup 6 0xa182b93eac5023ea4b3b2ce91718b9caa28b9635b34b893e3be497338e8ef5238c97225b88422385bd36f489b244e9182370496327aa35904bc9ea2ca8afe04b8961752c7e62ef8b9a2caa70d749dd263d88f524d15d274d28f6e4ef5b7f1bd862d4e8dfe681e844286452ff4bf93a217885f679153a3840a1b617a9e654bfe14a7ab85da86d52eb4e892ea38092fd4e8ce0a38193a14f0e61e47653972c5a5114b0cce633a92c14e3cc8e4d8a2554ddc542811537347992c73ff8ed14afcce647cc98247c50fb2ef8b9a38990fa9c18bb62ea8b224af92626df8ce62da8f763548f76014825601181824d6a7264e593c205692c54d6dd42096a1f94afd2622c88052095804643e81822ed8baa496a7264afa44a2da93723dd815a4e38d5234b9d494b1cd2e74f52bf2e68baa3238052095804643e81829c1a7264dd814a4af815a4d692c631c8cea89552bf7509d3633a8c724af537701482560118182274994a4dc815a74950fb9c18baa2e6a72a323936e4dd938a9cba72643e53772e68baa9ca8c8e1f9a71e6df93be4da93a231c87f68868e0a4bf536f1f987ee91150fb3d387e69c7803601680520118b3e2c8a4424dd93562c48a9231ca2668868f764db8e3a43e8e7e07691a644190324c5876692764431f987ee910672f1f987ee91193856dfc7e69c7a7063399b7e4d9939e1fda22238392f56dfe7266df672b2aa89ca8f367271f9a71e3808e064ba5b7f2e68baa3238ce69c19b7e895672315787c99c7caa22c6914d9c6c7e62ef8b9a2a88b1a9c36717380a2659c4cb1e90b670f389914d9c2cebe2bf67072e68bb69c0cd069bfc14a3406523380a521486cb0a3d68a9644c8ffe8e9921988ce22e81d8d7288c66fb0ec82d19bdc27649262cf34b815a74c5ee32848a81773d25a6dfcc7248c5b6b2c1a2cd450db6a7b8914277383626df5eff7bf9e417b8db6a6ef9e0e0cf9ee19bac3b68e253a79ba8f5a2f293a64ef66f32ca8a219bbd15e157a3f59bacbca4eb93a73d98f4e4ed536f4e3936e1fd93a5451c12245166e79798d023308f1198eca8a2d565232c4a522282646326ba4618b9cb1a2884a1b28688293b9c5426904ed73b58ab63b95a4333a8db967dca9a8b959ef04a8cd698e59e767b99f6690845667959f711099f567bda6a67b844a68c66d3009803a0535a0b9b49a0a11584626a15a0b67b845e68263fb0258c0a8fe57235ca9722380972d9b8c70221462932d18b428a458276098f463ce98159b7cc460e18c020b480260c966db05796a5684dafe6b1846268465f3048a5f19b5c2a20a786e544ac28a44a59a391382bd59fd9a259f59f710f99f59b4daae69a845a67d66cf04884259b2cc460c866c730083c202182d19aec3aa9ae66c33ee8fed69fc3ce15c5a032d28b423e159bf2b88ade97659a366899be0d89a01668c36666859ab22980f90c5cbaa0c5805d59fd9ee66a837269f451702f80b6145567359f87f659c57572d28b4e5d5a6c29a6a6939a496899b0d7562d28b4e59098ba9afc76662866bb31180be0ca66b732c83fd668c37e66866b334b98099abcc4e0c858276098f6660766ab032831d63ac77663a66a705697e9687d9f669a83366875a2b02f831d686cc460c959df686a6a6677836668a66a70d383366805a1b67b9a7e0d09a19973e5ce1a566a391384d5384cbee3728e115d5cb4e5d5a69f1d387421cd963d5d5cb4a2d3975662a873259557572d28b4e1ca873e59b56e35b88d325d5669b1dc875a596669702aa66d9a4c75663a668f31383259a2cdca161668718682e99a0c0aa0bc667f2d18b4e046a65d99eccb60ff44d702b84d699b667712fa66d99cd6da5b98766567666f30b82ed99accfa2f266670468181998c0ae30a82ed997c0b6060665b4f2a65709d942d994cc4e8ed664f17785e679b664b992836e0da9c21992de760e09b496ebc3660dc9bad991c12a13f842d990c06a89e663f2248e1d98ec50610b5d7b98e9d7a17c9e2198ec5c61709d514decd3a3be427b09e95214ddd37a4dd805d82bce3a3ce8ef178be0ae17985ba78b60af79185ce82b65e732f8d01927cf2a92765df2268bfe0228829411ca8e4114a972a5a5d72c28b55970c12210d61270228bfe2268825808e12a8088d96849573731d8c725cd65bf09d93d995fc67e19b941194bd58619b94e1949c556355651b13b842d945defe7909dce0d49b517bfdefe0ce836a6df5eff6fa833e7bf64e72128c8d725cc725ba5b6b6da83660d3837e6cc5b6b72583720d09b69725dc966ce64d79359fae798843e81064d793584421159de9935de0e1129f65928ccd696e642701285a58eec96a35663070968ca18bfc3420ad62cf2a689a68065ffb7fe844a7a962a30d0834e77f53634eb8c724d8629324889d587fcc5e01180361f992b203c88ba31c92a183be0ee87f9e7a1179e5587fc456116a16583bde02816846280d601b3d9a619214c8525415dbb04386a9760c1661aa55ef1d5875257b5ccf) (ReplayFast.packedGroup 6 0x76acdd63af8b9295d48ef78ba62ea0c9daa04386662c882522be91061aaa2fa23b51cb02d80f123bc8ee2cfa85523bcce62c58b3e23b91ca38e8e9a8e5a7fe2a49501472d58250ea7ce2a491ca95a5dab3398b2244188ea76a8f761f7a826a145dab2cf9daaa15ce0623b5dab23aa83676a682b3a6a82976acb3e8529daa86d85de23b685352da2718becf768be684f3dd87d1a12cea23a6971d5b8d1da47590de46088fe36e88ca5b8684784d9e460dc9bed739e1160969ce5a10c482343673b52e867e50b652f94b94b9083c652197820e16a66570c3865d851e02a84d8d7e851662f3399e2e2c588ea9ce810e38aa62ea10a272995a826152a0a5a10e62e38a810e1f1a842826854a995684398b810e343847aa0ea83f199a811a0ed88e441673b3399e2e23aa73a38a87dea09a62e89c673b23a8f7aa0e9106968988e1f2812211a814e910802e9ce683b23a9e2e339a832a0d95765418e0286d86fe52e6837a0987c9a0cde2e38a67d311aa46d916cc12025a3e178bde2e2a88b3224287228b992e63dd897a37a87f2339a35e3a88e9a544635f2c589029168ed178bcb2a4418ce68d788ea2c59e2e9f4a1ba199825621486fe059a656a048c7637aa25a8cf8c9d9f4cb2aa05a80e389a33e9f4682f3978f1d80ce0328548d7e850682b4dca49da09c48634368232948afd78be35e33992e61f79e2e11f84867ac9dae85385e652e681309588529958ea231da7963b4635f2caa35e4b98f7a3398b1623aa812a08a33e28b89de94a8bfe8c9953da08c6660958dea2148ea23b491d24498a3631da656a07c69a059816e538635f8d78f79a06cb4a8d281222bf8eae10c68132caa8163408eaea0468173018c0a28b6813a038e269799e362968f21a03cb962ec8d018d7cb2a0948afa4b98b1652e950605ba3a653891d639791821f28f221498d1a9185e2f2ca825208b822a33988ea343814e024809628ba35e52ea80e78b9d9da03d4621c0950552dce0638094b5445cb3e44559672a48a9e659680b3328429a01cc0e457680305b88519ffe7763a163972c5a3953b5ccf21c48ed59fecc168fd67f79fd87661dd97d99fdd9021d7981d91dce3a91d4e1f2caa33e38767f33018e219fbdfbe7dd845677d67eb21089759f9cb2a2bf58936249e35411ce0241167e305d805d9f7d50e4b9957d9f6cace2bd82519f5c48e05367d394a8a2d94ee53a0fa4a3f02f80f5250ca3e25067ab92094c18e5ce069eaa3959e9e7a647148ef52894b653182223a8876623b91e692767cf531a39654458333808e0660c67cb0a7848d8daca5a8da653b94e80f59dae76a7fb5c731d99c719f1ce029e6669b089a29a099811a9a6653f22ea53e22d67c3296a4fd95cce3e95c67bf0e689e302f80f923bcffe8b88b162a48e0228088ee27867bb3058e259edc63614467b325b897620d89dd9ebceb208c89ea2d28b2a2bf8cde239814e1b697823538a5a57467ab47187669e9d03292767a30aa9e659e7cb4a3ac968e1b848ef23b8ed19e6cffe4348b1633ca511165e57638985961b74e1f3878a2d9e5d1ca28d669f19e94a962ac73e1cc98a9595e69e595966d9e4c70a3818ed99e3cd369518fb236e678b26b8d369518fb2918654734d90f5462c02600a817d151caaa272900d14fc54614f94053bdc9ae51b954a46295712add17645e90324348ef62ada545103d92e3978f22144851e9e2840e05da7862898a22304a5759e2ce5e3c885121478eaa103818200f821a16a86619e1c1f607e805d9d8ce063398ed5462ccee8b0a2ca2318d1a23f918a9d8678326b8cee2408dc2462d0de46263672a78b0e1fd8e0a8d9677f38e8b163a68e06339a77b39fa7774728ed1978e5e20946773784a5c67da676f800a1b61129ead64bceb272d585764b8e06380985564bd85e382992d833c70218b5af36a09aea35f9af172dc2329765c8f73e9c8e1129cb57dfdf7e7f3a0ce1afa1657dfe76e7ec86b67df676f1b086ba830676b7e58e76800676710c8b92457676333b8db99d7c4f63c8675b139865d9d5e03a781846281c43170c583299d4e03a81389fe75b47bb9d487ae1eea0519d4e0321eda10d595c73259548bf22f88b22ffa3e19d3c0b6838c07e03e51133e3a4fd41cdfea83886be8674e8347990721b249e32788b0e4444a373a08a363a44b8738e8b16381870a2e1674b38e8d2e9d1cefe71290f5445c22244565232a4a5219d0c16a8b6673f107840a053562f2e4962d9ced5d29cdce5e39485a59cccaaa2728b65287ca1e528672f09c93fd9c9ca562d9670f09c93cd281cb0e281669b08481c6017664f31d8c7250756571ca8736595663b09c827e4fd630f1fca71d808e30e808588738e988518bcb1618b486f2a3886d0c5c29a0c566171d0a6996ebc36e6eb51c339291c18bfcbde8bf65fb17ba64d971c43e9854dcf97e8eea97149e72798dcd987cb0298e4a1b3048a19946c39a96d644730e82ad087c0ba0876443335a519633c08663342bb)) (q (ReplayFast.packedGroup 6 0x3398b1637aa71e1fc890a25e8902434917a23a8e0605991724a78e7637085261f2529f0598ce623a87ca157814e0469ce545cce6a343a826122929e0fa4b3f23a81fa2428dea9c78e6a2cc8f762ca8e063398b3e5b895022cc8f7645c550331d935a9cc95015b8c8ea2d096df2ca89ea88d55035bf88f65bb535b31d9c952cfc8ea07e890a37aa71e39a8b323dd8e063398166a1b8b3e39d91714a7ce6a98f889294e51738798a1e1d994c539ac88e8ab4b3f23a82562ca81fa059a86e33987ca1569ce6062a73252a882631c8bfe84d494f3068925165c10238194b9040c8ee3398b1623a8102165935a38a91722cf808e39aa2721f1894d39ac23219981da343847a1b88e969488ed2474912628d8c7650a4b3f38a935a2c88b3e3dd8b6a327a64e8994b3f2c581da3398e6a2cf950145cce2a33981da2c58b3e23a96de89c8f764a7808e5b89172a0a877609687ca750811a053855652256e32c882320769582948a5e23a581ca1b7529f3398b162cf929d5b7c8eaa0d529f4a7950345ca82a1d995014d6c8ea023810e743a0e94aac55a1f2529f3398e693bdca928dc4e6b5448ea29489581165c10223b8ce6076859639a8ea254182323bda2723dea5a2072824e9784ef723b81da0408ce639a8ea254182323a588ea9eb8d0d39ae52255d49e708c864b3ac86e1165c10238a45777df8851040c8ee33981fa0408b323dd85761f1a4921928596253e09a87e825a75091ca06a9c61165c6aa199890a25e8aa27528b4207d81fa2ca89ea23a84b29fe89e608c85962e78e6a04e848e466a73e3bd8e961b78afe18f88e6253a31d3bdcce62c58ed247691d2437912623f8a362328c7231d935a50e4e6b1998ce62c588ea95a8e963b491d24498a3631d940691b85429dc49e79fe84b22d088ea76aa62e04e848e0a7a5c2092805e213c30e2bf88e62558952147464b15da4922cc8b2a242897a3dd8b4207e89ea339825623a869a059864a9c7a1b687e87f21bf825a750884e08c96468d7a73e3a5818a2558afd213c7f25448e9a8d7464b15d81661a6a4922cc8aa22428f7675281f607e89ea23a8fce12ca466192813a21382321b586de0a7840a2bc8eb695d805e2e38bfa3558e669f389d2210a31e0318975213cce62c5884ea0a87661dc94c9213c84e85986fe544484f544875653b464b23aa62e91b86d515dc1fa3398ef692485769c7a14a8ea92fe7aba1fa0969d424729c620da940d15de49227a8b2a2cc8f76242897a3bd8ce62c587ca1499e2e08c8576155846a1b88e963b491d64608dba3708c7231d96e29cc96de34c974115dc23214981fa9fe890a25e89ea27e8ce62c588ea95a856691b814e3a5a5761b5964600e811a3b4a35e2f3857603c9ce647191da47587e28a390de46088fe36e8dc22328d1a3098c7231d8e6a14889e6192864e213a31e4a788364aa5e2f149897a3398b1676a9e2e43490da45e91d63708ed231da849924c9ea2ca8b4223aa3278faa71e88dcc0a63b8d02330a12f0928afd83ae72205358ef3028cc63404ef72ca8b323dd890a07e89ea23a897a3398b161f28526157855a053a56a0468e963b491da47590de46088fe37088ca31c8ef64d6e82a1dd947e9cc948504bd4c619b94ed040c8ee07e89fa3398b1623aa12e040812e1aaa83e08c935a89c9737a0987d54d6cfce8faa7fa165a22686e9eb22fea25a31c8c76a19412f07d869a059a81e5cd8232591812e89c8d0ea038476169964d04be3ea919a1ba83a86de170a5763059eb1040e12e19988ee07e8b2a27a8ce62c588ea3de8b4a04098ee1aa8e5ea0482323ac86e29e795d204b814e11e935963bcb4a07e8b2a27a869a059a81e5cd82329688eb21b8a79e89f814e11e8dde87e95d2096812e750573709598ed040c8ee3de8b4a84b866607d81fa2ca89ea3398b1623aa3ea2849d4a8c986aa3979736a048232968a23692481018c9c2561a68166919a5a2a0798efa0098a55cdcb4a3398b1623a97363278a3687991aa46d825a3ff918274b8ed23a58ea23c88d1a04b8db608c899e63b624315787dd84be12e1f46237968a79e0a8805d84bc8ee07e8b2a33988ea84ba73a8c9a2362a9914e20387ca157a6ee34392fe52e623723a89de54f8c72267a242a18a2358c9c8ee84ba73a3dea52e39781fa2ca89ea33988ea3f38a12752a3261f2a53e194865e0a88846376a32e9e7919994fc39a0e7a53d8c9c8ea8fa89de54fa57a8c967af11e86e184bc8ee339a12ea1a8f7a2ca89ea2c588eaa0482323ac86e29e787ca11aa7ada1ac84a23aa86a852a86f9c88d0da1ac33227e88ea3f3a3ea847a102a199e469c8a60da19c07a2fc87fe42d8fee0ae87120af612f23a89dea19a3ea26ba12da19c8ea277a12a267953d3e4cbfa3e468632fd8c8ea17cba2340685b02681fda15c5561f268533b3a259a0cc15672367ff50a867653767cf20f80ea22e662f76a88ea95acb222d0a4d912ccb9212c63eba03872578bcb222d0824a8fa88fd) (ReplayFast.packedGroup 6 0x33989ae2c58b222d089ea06394f208c94a69df95323ac992e2bf947a2318536370a4ae45e418f54b951631c95225138ce626b8b1648a922e09582228d991c6475818e4608db63708d1a149854a14da372506947a54c840e53382061d5819e097440f2a88b220be840d548cce626b85428c3917a370504741195218c3d0d233ca79a9f1859637aa30e54863738e594a58d9e3a6529635f18e8a815efce0638097bd1c8caa21c863272aa883627288b18abd0d23ffa5118a3c9ae14da78d890c7f2165623722f8e9302588b1151c9ca20d8aaa96c8545219d1264318e9294d8865887c13a4664ed73818ed5852c9ae33b88fd844c43e79c568f5a386d93a1ce3e19c8e857bfcbf63234edb3808ed978bc2fe0f75e032ca8e2975ec22e2bf5d432979d493bbcb8e3bb5ce70409526095a6395b8e10a17c9e4d540dd7a78ea0aa1739d8952ddd4a5e0a2e94ddc58a0ca51b72e68baa32451737a6a1360ce9f4543dcb8ea1750eb2ef8bb61fba709268cb9a2ea8c8d21bc0e22688c7e21b4fc32e78bae3244ee3009814d2acc11a2ac4ac311f98cd2acc0b605f41bb197865239585a9040c10206e8ab22c888ea55f8b0e3b88f762da954631c87f63f0946a958905a3278ac1416c10e8904fc3150a7813b8c1022ac8b2223a959a38e8ee29cc956e26b815a34ba74a43d87761d990ea525950e47b82324418ef23a5808e9cf86e13b8c10206e959a38e957e5518c728d994c13aec0a29534ac331ca21d10dccca10d4a4b2928ac1377cb922e88c91287ccee37048ef2298c9d213c22a16b4203026a80506ec10223a89ea2ca81ba37a8ab22d08aa22cc890a9c79e363dd809e23b82324a782021f1884e287848e9cf94c2566949614d877680d85f67804a1f8ea84721a69645213c2320278e6a459814e91b803a1b5964618e863e1a68a8203c887221342032ca88ee08c88ea2cc8b4227a8dea9c7929e242897a3dd87ca149959a5308202157855650d91725254203459820251a48ef5308dea9c78aa278d88ea3778b3223b87c6199890a0278e6a3dd9d4a2d08eba04e8a1e5668e3a1d98ea625c91ea449905270b8ee255194ea224869a416a3aa45094353aeca1e51a86fa33b937523bc90a25e8b323dd87ca14996e2157855628788ee5664ddf37a8aa25409e350c6cb922e58ebd087c1ca16a420333b92fd06ecb2a27a810223a8ab22d08aa22cc890a752820208c910607e831a1f18eba04e81ba0a584729e186d6591821a18f89622a0884227441bb2ca89ea2d08aa22428b3208c910607e87c63ae813a08786aa06e8c9e9cc9d4106ec66650d8c7628d91b63f0890a25e8aa27528b422ca8dde9cc905a45080de55b854a05681b9416c29a1908646258a785377c9ea27480fe450829a19086469e188422a0421f2ca89ea2d08aa22428b323dd823244181fa1f18eba04e9d4a095869a591829e9cfa786416a732087883e7508dde0f7505b25e94ea5669546525877228fcc7228f4ddf034830a8c78e663ad8dde1b74ebb053a46e00e86d6591863e18e86361a68a828d580f250d914221f8c9d0c6cb2a080910607e82322cc8f762a89d4a242825623a87ca9f486e21b596462bc8eb63ae82a2739813a157855611f831a9e18b8e94994b650d8c76416a7320629d425bb505b52d89d241680fe2109e2e032897578bd43631d9efd739c8ea08087ca2ca910607ea7d2a09814e0469ce61569e2e98391669c75ce752d9ce578bd46a78b9495739dce683accee51a5e2f33ba831750cb4227a8e6a9c784b22fe88e695d8afd087caa22d089ea08788922208a829c797433748e262e38e655b7c31e0c880d2162505b39aa57a9c7484f1b5863645094065cf8c7293542032cc8f762a89d4a2428b422ca89ea09588ea5d087c608081fa416869a750813a213a71e8ea96de123829e9e1919a78ba732203887222489621918e6239580da2f284120625e2f274882603f88422e48a82970864605d80d9213c1fa2ca89ea8fa9daa12ca7fa123829e970824a213a785750c8ea343a35651a88ea33b9d42725e1b6725a099750cb2a27a9daa93642032ca8aa223a87228b98252304978208b88268b9890a21c8aa21c88c122cc8f7675289fa3898bc2374a31e080919a530a7de53a9ce33449599725c4567ab58ef2a8872290fa2e55d0c90a25e8b323dd87ca14996e21578556566950e23bd43623b94955bbe1120969ce15b8c8ea343946a566950e5308cee1d986fa859505b53a959a543905a53055032d08b2a27aa32552dd4c219f943545ccc761dd91852acc102562496320f8961240c4567ac48fb87b825a74d431b0a885920c6459723e8ab22404103040859652d4b3f3dda7c290b4a3f14d918523bcc761d99185165c1023818dea23b8ce62c5878623a89ea2ca81fa1658b422cc890a9c78f7625e87f239a8b3e1ac823224090d245e91728ea9502370929e7a6a1a21158716420a34e8f683360d89f46714889228f529f63b8c0a2bf8eba3405173))) (q (q (ReplayFast.packedGroup 6 0x2f5885e27f87fe4568c81a34c0820f191c9a1ccd2ea1ca4ed478cd2e2668e9a9189176290d0e240c91e22908ef1195c7c619568cf023a699852cb1e85252bf2c592bd711ca5a90b4d173459c453a0c57a3a0a43992de4b62f268cb035832547dce3e47d68c786e9e721139fbda30ce9a3cb8ef1a05e62e3ac8e5e1b8a27609051231f8912193ec4fa446895e2d78f9a35789d23c2a4f9908e4223eb4a27a058a2e289892e2a9a529a2fc4fe311a3b59a8c8f221687f95f3d7ce32760c729786428314f333cc8f6a3d98f3a64e60c7041832a0348a81749dd264d093b63d593ad78cde3283198163d597ed831cf623d497f178cd8226068f6e5fd5d879a882bd5dccf525dc45d7175a0c6a2f85f61709d85175e8c278c9e6e1759e2578cc5c617e9e31a30dd4e75585ca75768bf8319d7e1749da1831c5fe17c85ce83168bb00e802a03c68b722a80fda2cc89e32768af2f782bda2ac33a0af68a70bb800e0ff68a32aa8b614decf2e9184eff7129379251d0324388d2e251825a3bf50cf43388fda27c0b63e663a3113a3a1a26c1c2079663b98e93e209d9525a25dc16217a189a24c05200d814d9d2c04e00c814d61dc07a3f890ae0ae8cee1fe56d31428b36313818a61d8d5e35681d22e496d13d2cd7e365a26d3cccf323d28f726664f333cc99315bfceb23de4983260a7495bed6fa5bd96fe2ce96f1986cf4e98668873d9a885a23d5c633995b1a22cf5a5b168873d6976559fd6de0c88c4659f68838eaa3f630088b9986ce069865b6b3819b69a1fd1da44fa61d930c296930a3f5a1ec0860b56877a1da09235ea085a1dcd8a35fa239a1cdc4a252686f2f6912aa1ac7fa9a1d0ae3fe49433ac8b4a25043470d1a685a17ccda10c60b3a179e3283185da82c685fa179e6e16da109a17c5b21709e4da12cb4e089a5ad251d0e240c8945a0fcf762cc68372c892e1a0cc0ae12a82ed548c786548a29510accda10a64e327a89f238c5d8376086a54b8c2265e291064b8a5e1251c94a2518a42938681f3ac8f11763cbfa3bb8c99762c85e1fe5d537629d8e17d9d51337ccde10b51f72a691f5951c23204f814a97d63db5b4a3d994ec042013817d76ecb0a3d6a5396dfddba1a958ab260a545595d8aa59559673d79b7d379ce56379521b2a69965281ca8e28149b326c9219967cf2a96761ff1faa1fd806ca9a8066593397a5916dfcb166df653394c8f1d601c15a0559805877e1de8768d6687568130e7856da00cc02249481b982881a45767e33b485e23b767df3a68edd8d6c9f627c85a53bfcefe290a3593bece9a3be59433d6993d3ccd9423cc993d3d1cf463d6989d9d8e2d213ea761667cf5a3d1999d9f3c8d69fa67c701180521fa817e25a54cf529866e53367c33128e65445c09244567af29786619e7c75e628678f3ac82322d286e25a3a4a229995d18e9cb0a8e957c338297c196bc9ee96b678386d9fba111a04d639c6fa639496f235896d60dcd163b7583360c98ca38298358d9c8d68d9897594ecea233aa5398fccb468fc5f9f843a14e1149f9d137c536055877634c84dd9dfe19e3b3a2450c0c3020f6677b2488912259416b05aa7e1456d0ae4564a1f1508a1d39fce0239f676323589c295b5c3f70f9e8a0cf9f399cfcc726f4518714b9185937c242937805d90ccc7690c66d708ca6d59ced41a19f94a59cac06a2f982bd9c9c6725384a1b0278a199c8c30603664af1cfa4ad9c2c09a8d5468319e868250358ab1d398a99bbc10254d66bf0d2a69598bc2a20a786d5986ca4646a8ffe9d865d33028c064536573381a5713eccd363ec65b33a68e3a9de656b1d797f9953cba2341649f47a912639f4c7f19f8c7d3f5e49e3f58ef594fcbba341653b1c08edd94dc0b6017652f2a4a5d1280ce02280650f2c5a50d949c4ca101652301a82bd944c91a958580b0569809934ce0241f64c32e6805d92bc7465f1481b2068a2d4e5d0d23ff9395924cbf20b0643f032817d8f6d0c29416397397865d3bdcb123bd4c7f31f8a358dce47e93063672988afd8c3c80622d50a34288a355cccc7631c97318a3cb1e271a726905614b2718b65739c81a9c75c2f38a8af22b4a5762068c0624d57732c296632a6a6193eccdbe3ec894954cc3ca327425f28e825d219cc722a791262198a4270b4a032678a01548c67219e949d291c67e29154871dca6bd280cb0e1fd8c7228051d71c2a761250c9422bf511711ca46d440c43a93650db39795d1280ca9e28050cb38f9661063c1560569485040c1020639ce5411c2fa0f74ee72aa89ca2d84a0328091028b890ca46a9771063c2720634ed74498a4731d8a35250ceb29e788c71b8840f33788e5097d126291418f063952e33989ae2c5825e513840e54788ca056a28e51e88c653c992e54ca4ee34ba4d1231e36647190e22509115103e72a063425f26b8b168c3917a3b98d1a097a14a43691d63b594a5097c8c6232951e272a56d063d52e33989ae545904654b951631c95225138a9e) (ReplayFast.packedGroup 6 0x2d3a95a2ed8d521ac822627b8f7a43a9d4a2cb8b9a2ed8d022ef8e2241f47dba569d4a26c8f7a04380520118c561f690a3156818541fd6ae89a49b3a1f924a26c8b222da8f26912922e496827247f926248ea71a6f986f62c58ce649090ca4874a972a9978526cd0a248b923e2ed8bbe2f18baa2e689b24e98a964eb93be4e789925e592f52a5cbbe2f18b9a4288bb62ea922e3e389b24e98e222688a964d893b69c593992a5cbbe2f18b9a4288bb62ea922e3e389b24e98e222688a964da8c725aba2652a5d23e48b90a226c89924868bbe2f18b9a2ed8baa4e98b0a2d591323ff96ae41f49b348f87e61fb8bb62ef8bc62ea8b9a4e989b24eb93664ef89922a58ea21bd8b0a44c8ffe6598ede4e18ce22c989da24d49b3492923226c926174dc22643a50a348b9d366f9a71a8a68a5e9608f26498925a490921e1bd854e7738e0219c872a4285d37011923e01481829c68bbe2e68e22268926249691fe490815a7738e0274d687f09f922da1edfbe814844686e67fb2a99d499b5ce024ce66478b9a60e9c7611b14281857cbdf2e185a119788e0b29919e22a36664782c85e2a3665ab1f987ee2cb893593bceb2937cb422c8823296b64770f0a879648caea2b78a81603ccca99157b3607872e64057af6488d365fe57633d997613e2ce5e3e257ab8f491dd5e9c5ea60357a30eea7f95e5cb0aa1fa5a95e4c4829ba55eb3d38a0139fca8e31c8e7d579dbb2577c19e6c44ee30468ee23e654533caa475455c28a30b91550d2db460d29dc14b3e5f610b8bb216951bf19c946546cd1b246f80f124fc8322628d2e24fa0ad4b2e6d693752bf2bf890693650cf2bd893541dc4fa15a4a433a68b1633989ae2328d2e29090cd23dd45223d9075432c6722a48e024325077482920e91294562aa944ea4d8b229cc8b66516897a1538d0e51a8ce6478946e519a70e8d8944619c8e3e41d945e1a9a02a631856947cc4fa3154983913a64123dd452912945623d8caea4d8b226f9a73247c97b24b292ce5ea97a6a0d9796260815231551f32c59be632ba93633992be5eb97925e88e9a39291f14afccae51ba9365168e3a3a692bd575cb1647c48f72aaa44aa4da96257995d62c8a5822c5a7325788ce63dd95da57a88f693b8e9a57791e638092c5a58e44a2d4a9365158102519695f2c8a42ea56ca5e8a669573c9a42da4de93651969532968f11664d99298251a3468a71e2ff888e325694f22989dda52cba639885aa196694709d93cd762c06e76269433c987d17bcdd526dc42e30b89ef1a4fc9f627a8aee978579b02081fd5e5d7961d69799099c26a0998a7e2be8f15a4ec3229aa831e2ea80264945ef31d49ef1a4dcf4e51a6933023825170cc7f670c692f2c88b6da4acb3204369272468e6994acbfe94a668f13da68d1a3c60e1a353772a086464dd48c302588c293669231ac85ad45bc85e01b8ceea1b407701d916da47c0ba03c691b22480f56dec39e6de691742e8fbf3ef80e58cfc096209a33e8f869130f186ad9bec0869be51633209162039690f21280f5a42cde216a690713ca43da40cbf21ffa58796182b966dc0a266d68ff41a8afa941498f41b8a81252c8322638949a3ecd723659aeda3dc0b691c65333c98b31932c6ce932507b41ea531239ccd223968f3a0f8f766df87d9410e8ce41068ef2578d5da39e8e61d7876257268e756987765c756e75b987621dd876e5699be65c056e75b997625c782761d495ca6f9970d762cbda762464b08f86492e0cb820bc68a730b8cb612fa8a52dfc41a8e18fd22df8fad9e4dfae7c584ba73d64af92b9dca0d69c3d92bc2a60dc9c3d6e6dfd22179b99929cb262018935900e1c27ef84be7c963672d18b2e8d963b305e8f222bc8afa25d8a7a09b63378d6a27e3788afd8c8c23695659433d999418abe34a332813210c404f010804e061605f81796361bd961d817c6ee1c2966958ad63e58a51c727c85a941dcb0e339a52e380a2ae46a4fb38c8a4012aec15e3ec46cb14d97f1097cea2381870a19e857a38f825e2aea7928ec91c628ea4a5097ce3e1b2a336097907514fc53e150944d61fce0261f597b0649bc15f0ce0e65e562b58a96355abd2ea5f0563f58f96c638396ad58fce0638296b157ce8ee328473b92b873a58f872e57c473b1ca873a57d60572d28f06047a8e62bf5953815a05e359a05958ace0258a592b64a87f664457335cc943231e9951a3bc1025cc64af1cca4ad953cb8e953652358b9195615d85664f992a3839859603cbee94857c34e792f638393bd5efd7be5f0980da3ad7d657e87565f257c71b084b618997c5a39e2f225488e5733c1ea10a9cce3c468e3a38a29f8a7a18e359a191a38e1968698d9286c65c7a38a6229719f55a38ddfe7998446777649f38ea49e71c6853a14a265754c36a0d49dc15b8df120ce9e5d454dd5245496e1788c5f678868df172a0b1a36e8da16f85ea78968db78e85d282a581b3d39819a35cb4a3978a822ba8f15456c066)) (q (ReplayFast.packedGroup 6 0x9aba8d635756d332f8d59597da6268f9a563b297f6647815e5b499c9184c00268595da69692a2669836a01a8c4e24e9a3e8e78aee2ba89f227d8d5e3568cbe69186e287f878a0ac8fea419965e18485ae5a9c60e1a1565f2bb8aea2b989ea2b28f76489962e996a606697839e39d9a51576d5da09580026859a46096965e67255db5768d1a2bb8aea2b98a662b28f224899401576da46346893a2bb8aea29a86e209895da1d896a634b96015a9c0026858ae62988976597c11aa4155db34c95f524ec0026858aee2ba8ae62988a6629a84f69d784f225d99ca691826e1b8893a096965e903966d24ec00268584f269199ca096800268589f22bb8aea1b889f668f9a461ad9a3616b830e628855629a84f209b8a622b984f625d893a57687025a9493b628855a29a800268584f22bb826e67284f66968a662baa75e24e9a4e90395ca0db836a69499a6838c8a6838640f0009a1613d8d2e69658a368f80026859a461e28aee2ba8a6a13c826e6728a622b984f625d9a5a299a75e096865b59e8d2e5a24613691878a1998a6629a9a3619686b618498a18ecc84a2178862692a51269363a70009a1635f8196696850a67263a306499c98e7c5da68f4b832fea4e12dcc1aa669458706c9a4d160cbce2fba4e2697400327a80022fc8be669282df8fe9a55000c0023fe8fe2299866629a82de19785860ce89eaa2a82b601e9a4a8fea1fe68f4003299866629a82de1978586691861a0ce89ea160919e3f7800292582f26948b72a2a807a01a9a4a97799a5000c33a27a800202aa8aaa2b99a62fc9a529779a49161c5b68d69a35160da3e691861a299866629a82de197833a2bb8aea27c89f617686e216b9a361ad858216180122e0626b01f89ee27d811a94d625f87f9a0611499e187fc4621129a55846ca4ea0860b32e38b923555da327aa7e5757c046014817d653c9ae26f994d454d152757a5fa75585ea7685e23788a8da82c60c783198963d79859837c03e012817d831cf6a3d3985d7cecf6a6155e23a379e21757d15297e85da1789d5d793ccb612fa6968e783fd4a8c39a4a85df377ca08e363a09577ccd6a35da089602c1566025c432179c414b4c54e14d92d11c6c85e1ff468b1a2871a183a921773c11a25780ca84651e33cb91e174dca7e8315d0b1cea8e9097cf560975ccf01ba86d61dcbf261d56d30a696d1521c53652152eb01e92e9712c07aa405b2f3979ccd67dcbe29a84e131748e11622cf528e951f719b91f55f0cbe68e84f4b36a8f494d7cbf24d7447711da40d5e9c36a5e957a332f91dd2fac3d2a2d40772fa80755e5cf2a93357633748e194e6c7ee4e6563b02197a1581c47e9ba440f1228e8d04dc1361034cdf04d8cdd4dbd36e0585487057a7892c9e5a6a0b481b2c98819287c9ae28753c73d9a73d475cf4e475431f3caa8290c5c3160c7539b9f18161404ce6240446831a0a7394d8c74e521535f01e8801252cef271289494cbc10258e43130c4865d379ceb637952f72cb8b2a8f852eb2fc92460ae52a302fa68d142c50a99452972f9a2794a4de527908e6e793528f790835a76f525b12f84d27e14f473d19606622523f274a712276523b48e923e782834e7a2523f0d0833681d523b7ce9ede0d99dc9489cb4e2bf8a6a098521f26f89ae555402b0a7802a014812a494521b38197c1481cbe699041bb08581b943ac226026829608d8b4e0988a5e07fa69a2ca8b9a1f9a5ae95d914d439cb9691a4f3f353a3b10b8c4920c882e126cc9b24ed499788ea246359a249058c1629bd921a4a3460331d853a36f41630589226180924a49689962978b229379d4a3ac9106076926249a8b3a49049976c591fd25fd0e647a893d180d1fea1f81624899b162979d4a91e8fe61808052011818600d80f62d4925a48f8baa2e6897e15684f21558c9a48190ea27689960b49c3d25fdb7e1f2460349686029fe92e9180e7fa4a38f3e496923e00d9be649892424878b0a38f860248e897e67d9662076866644187ca9f4988d180d26218081da26599f54a3c16248952872979b15428d0a24d7524f66e95d13cfd25a3d481624cb925a3cf8f524f18f2649352831dd9d09290cf2e290527f0de836e6ce52733ac8b4a1fb89ee08ca59548bc9fe767521b9c682322c8805a9784163058925943ed13e6cb49b33809399058c9b29bd816126cc16243e89b143acc7231d92a1428ce024da49937ed9f6e1159df11f6dfaa7d88456779416326c86b227b81622d08b221f68cae74d47db26c81629c6923e2ed8bbe2ea8b9a4a192923888f4e38087da49f89a231ca2663dd8d524a58d2e89747db4a48f4e2c88b6a9128f764a08a424a5416348f81624a389923d98a9a4a48b0a2d591323ffa3a649c416326c8052011a95a7528c56058810e42887c9058cb9a2ea8c921f6a7065b5a95a1ac805a2ef9be616b87e600d804603c8162276a5aa65290ea875a0de1ada18d43acc7687f50cb0528d0541fcf3a5d847db2ea87da2e68c92) (ReplayFast.packedGroup 5 0x693900e6968d660fa50871619a2e42182b1403d9a68e89a52669837224e95da44645876698586669900e06599c9403d00e597884a24e895e276565f669900e1ec9a52212806a0d885823f7841a0009a3a6968e1268583a631190fe35c9a55403d9a60d8806a16081966728fde106893a0009a3a4039a52576911a6968e1235c9a168fb9a55576c2b210e95d9403c36201a858206599ca3f7841a35f9a5a7739a1614d912924ec93a40399a5576c8ea24692ea692500f06a9a2d384c4ae9af493b66982b20009a3a384893a0f28552694900e693908736483e9403c2b21219a562bb8aea2b98aca359819269699ca25792260624e132b28a4e1f1a42d24ed9a615b893a0dc833e6949a165dba3a124ec06a1608fde106868a8e845830ac843a160a2791a2c49213e84f2696a69668543eb1219a550acc3ea0cc868a15c82b10fac3ea01a8072669878e67643eb1a283ea0ac800268e893a694857215a83c60e584926699a1644a8ffa3f8a8ae17d9a3d24ec3ca15c47b327aa3b11e3c9ea27d97991a5c85e733468b0fa82b20009a3a2bb8aea2b98a662b287c66918f161b892266989a3e3b185f658d989e1d998490fada5e27a8e290acda2e0ac9a520d99a3e11589ea0009a3a501810e1ed944d0acda3e115800268e89ea0ac9a160cd9406043944e1e39a450acda3e115800268e8aee2ba83a65018362669a6ba18d9a461b89a3617086b65dd40030009a160ac83ea68b829a1a299ca06aa26a669468b06581a66699a4e184c07e02f83aa66a43eb0ac9a2e0009a160a683ea669a26a06799c90fada520ac9a2e19982a603783ea8e942b38e78002685829a27c89ee5769a5a31392a2669806a0da965e1e182b232f8bca2f38bf630182be6949a5e3fa8e7641986950acd65e1e1800268595da69692a2669836a01a893a68fa39e87f82b23fa9066184839e5a9a6c9184c00268595da69692a2669806a0da965e68fa1fe8e782b23faa3c24219066695878618489f227d9a521ec9a4a4039a5e39d8ece384868a68d500f27a8a4e9168096246900e95747b30009a165769a5a4a899a601aa39e0da9a3e87f82b23fb90b669599f61ec565f68f87ae0009a165769a5a4a899a6313829a27c89ee2988a4e5978cbe2f28bf63018c0a6949a5e69288ba39d885e644565f0009a165769a5a4a899a624e9a56a049a5236487b36939dce8e846130009a165769a5a313893a68f861269887b25b4a1fea4d965e2988a6a293855e))))) (q (q (ReplayFast.packedGroup 4 0x2ba8ae627d8a6229982de68592a2696897616085569d79a46096829291986ea59586590a4da4601c878e6948bde0ac843a0009a3a183863668d85ce0b08fde46782921ad9a3d160c0be0f189f227a87b20c942df07b99ca01c878e694834230a80ae1608fde10682dd1eccb8e38b41ef0049a5e0fa89f227a87b238b41c317c81e5004c2b210e80721e39a522f785fe0b08fde10683ea0009a3a0049a4a0709a1620a83c607b482b1e39a5230a83420fa808a3f7841a27a9a2ea0c99ca1ec882a2248dae69347b32e7a26907bc78e6948c2a0d081ee67280ae0b7c2ee1339a4507bc3ea022878e69489ea02d80fa2249a4e36482dd070c9ee27d83ea022829a02f805e04e82b1004c2b210e80721e39a522f785fe0b08fee42d8fea3f28fde10683ea0009a3a27c89f627f807621280fe0cc83a268581ee00481c29259a3618385a51e3c3ea0ac843a0009a3a27a83d29779a4a01e8bf21e399da2e09a5e17f82c23fb90b616180751e3c78e0fa468b2bba549161c84a03f43eb1619a2e0009a3a0fa83ca24e99a601a8aee2ba8a661ec976e6859a460cf85823f7841a1a2856e1f18f161b896e650247b3672819266943eb6699a521ec9a521619a2e0ac9086) (ReplayFast.packedGroup 3 0x39d894e6948c2a66980aa692806e21791610accfba0394293000a70a67841ef00099e207b9a3a0eb82928e29a510a4d9da00099e207b9a3a0eba35269289fe2988a4e0048c5e22e99a6692885e27a953907bc01266999da019800267889ea07b83320e183b66859a5202a8c2a2f58e764569a4a158884a45841ef00499a600099e22ba8ae627a8a62299a35269289fe50a83520e09a16694a6de5db84f69d79a5a25d958234b9565004c00267898ce000847e678400327a89f60fa80025e699d9000c1ee67280020679a2d000caee29a81ee09b99ca0049a5e0fa82b20009a3a)) (q (ReplayFast.packedGroup 2 0x40b9a5691d8d96694406727a89f6a16401300099e211f800267881ee1058012669800267881ee98399da01983320e183ae0ed9a1668e9a5202a8c2a0a49a4a21780e63ed841a0bc860e185a3ae68d4293000916667841ef00480026789a5e07b82920cc83860eb83b66859a3a6948bd6) (ReplayFast.packedGroup 1 0x2f312983450b7ccbe465429330b82e907bc4a299e40130ef82d5000c01268b8b720049a2e00099e2))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(2,14317174956040),(4,31321311876),(5,14315832778760),(7,31590016667),(8,7154040715702963204),(10,44908171),(19,27694548623),(25,55397013),(29,22280832846357),(63,52514953),(64,8812358572575),(65,26757124263),(67,28504847017),(71,17209723298955),(75,17479207809593),(76,4511425704497862283),(77,27702433451),(88,105667),(89,25952604724),(90,3735818307338051204),(91,4406369501080095),(98,27694546063),(99,27694480911),(110,6556962197683858),(112,9715083556168708),(115,33603544223),(116,17626477194911),(117,12252775786643),(120,15143297181332),(122,34426681015),(123,10492577332614666),(128,31854774933),(131,8672010660048550),(135,32529540757),(141,81555),(142,27824827531),(144,6838640511356036),(145,23395376774),(151,2256061597810978357),(152,41759894),(153,34426666638),(154,41757838),(155,21381065870),(158,14594324342815),(164,10351840515870759),(171,31870799016),(172,14254623869373444),(173,10280715588489253),(174,20075359784997),(175,10280715587439108),(176,10280715588487684),(178,44124717),(179,30646816933),(180,15691170269828),(181,31316855428),(182,32140282028),(183,32946117292),(184,1087826157248697011297833),(185,10347922430381574),(186,10351222040580135),(187,10351220965264902),(188,10351223251427879),(189,10351222040579590),(192,4187480712204341924),(196,8671254477102742),(197,3284542999021292676),(198,34157218490),(199,2292234987869616190),(200,15829952975015),(201,15828877659782),(202,15829951401606),(203,15829952974470),(210,2996169743511343652),(253,31870767271),(254,17486885510315),(255,10492233332577802),(256,20493313791503),(257,10492234943714826),(259,62214309),(262,199463),(265,12805221734026),(266,17273598859435),(267,16103756617354),(268,16105367230090),(269,16311526184586),(283,64326293),(285,62215845),(300,125675),(309,20218434833935),(311,20770339968031),(322,32122162831),(325,8385998717784711),(335,25814978609),(337,4187377981426866377),(349,4259292153343720556),(351,10351841726713381),(353,44110409),(354,8142874722520726),(355,32123213479),(357,22829382801988),(359,8847524773337796),(360,32529542323),(361,32528492178),(362,32529540754),(363,16655125669522),(373,16791486146613),(384,6633810580958370345),(385,27829026458),(388,31327604361),(395,13378874284210235),(396,1465024077460194977409558),(402,34274628767),(404,24744125606),(405,4636503600351501995),(416,25813905977),(418,108180),(419,10990115877054504),(421,3699591022661129),(434,13217524908081),(437,49112234),(438,4006951485453719178),(454,5840366359381545476),(455,2273154984022456765078),(456,32808217236),(457,64349421),(462,6556823548625471),(485,28642218644),(490,208749),(494,17616928309313),(502,3753199043803634218),(510,11406618723912196),(511,11406619797654020),(512,11406619798702596),(518,7508381876430980),(519,15696548434117),(520,14595962014340),(521,15695473642116),(523,1921456566119264700936),(529,32932193941),(531,16655125669531),(532,30113610810),(537,1990149329749390343049784),(539,4263160532193812),(541,55939717),(549,16383207117454),(557,15970888681608),(559,1996074744839839223940),(560,4511425704496552090),(561,4510861654089348234),(563,4620675243831811746),(568,2198916836179791387780),(569,16451657373322),(571,31327604873),(573,30244114476),(574,8600948797657119),(576,2365440418530687476269),(578,59091664),(585,30646815381),(591,13463399520575049),(592,4601426640569988762),(593,14539958832373279),(594,1182883749945193304590),(600,8670639898832007),(601,16383207118022),(602,14321487285390),(603,16383207119502),(604,13449243308651070),(605,16383071587470),(607,28879257640521),(608,10386267629963785),(611,595841864647958121852769412),(612,4293630999095958058),(613,4620076147974144080),(616,61182147),(618,4620673869442277026),(620,7895894081202784),(632,13766487773828),(633,66942634),(640,4512205824629321),(641,23376050819604),(642,11970670340647444),(643,11970670339852308),(646,32935873173),(647,25305974610477),(648,15147331848340),(649,16799419706004),(650,8600202433871508),(651,16797136160916),(653,13238136269230136),(655,4476741068553263),(656,17078459981),(657,13238136269204009),(658,295536007888346133676176406),(677,32805065412),(683,34426698399),(684,23395376777),(685,3405734601147296029246),(686,2309507692090646575),(687,17487962428086),(688,46484105),(713,4620673729184755362),(716,67224277),(717,32125832847),(718,8744182524436),(719,17553723327163),(725,12393708111573072),(728,17622442815696),(729,30256771280),(730,34418833609),(731,34418833616),(733,938299795181423119),(734,6147422235541944380),(735,13689750181400079),(737,2292234982623837237),(738,7011619336587609122),(756,32139233448),(762,31329710729),(776,193377),(784,8213862748890262),(789,81550),(799,6777925769837701673),(807,61182120),(808,13766485398046),(811,34284602015),(823,27291900075),(835,62232748),(836,2310319747458951702),(837,13414054901096525),(847,4602202692574348450),(848,22831667649098),(855,34154060974),(856,32944540840),(883,6556823548657215),(887,61723304),(889,32812922551),(900,20218437193225),(901,17626477220583),(902,64349417),(903,16796194261652),(906,125652),(909,4583130487890435668),(913,28506649177),(915,3211774490565691924),(922,16039743163012),(927,6777926045398510153),(928,605636477998175472085530),(929,6777925769841639991),(930,128660),(931,31854776485),(932,7614145052086405),(942,28507736741),(949,14821433013202985),(950,3507191623460580272700),(952,14183638325391),(953,17622442811081),(955,125671),(956,13449243308649582),(957,23381431069204),(958,13449243309431870),(959,6039335844072684591),(964,17626477227246),(965,34426713334),(966,34426713326),(967,34426711278),(968,34291182830),(972,34150121601),(975,17556538482335),(977,34150089268),(978,17624191783473),(994,17694116118711),(996,64344744),(997,16867604394673),(998,27694538374),(999,203559),(1000,61167781),(1001,59089097),(1002,16448427742887),(1003,10492233063878159),(1004,25923503821353),(1006,207625),(1007,14289808241462276),(1008,61165731),(1010,204565),(1011,32936921749),(1012,10351220562611727),(1013,4477021452532756),(1016,201509),(1017,49114783),(1021,215893),(1023,213885),(1028,15898807721622),(1030,2125489689980095513754),(1032,196399),(1033,221999),(1034,13449243308617247),(1035,121509),(1036,211839),(1037,16309915047562),(1038,605636533941257971198484),(1039,213813),(1040,28639315103),(1041,4185791312452470920),(1042,4620674420012319906),(1043,23932512403),(1044,215863),(1045,25949459073),(1046,17620690885289),(1047,59061396),(1049,204601),(1050,48053914),(1051,6836922120737924),(1052,4619016622739333179),(1053,16449771231375),(1054,17626474061454),(1055,8952246255809064),(1058,199487),(1059,25012299413),(1061,204607),(1062,208745),(1064,7472856982415944),(1065,10492441102145579),(1067,201541),(1068,203589),(1069,207685),(1070,208709),(1072,4602202692570930850),(1073,215881),(1074,31871060173),(1075,8318658068973723),(1076,213837),(1078,34288006839),(1079,219981),(1080,211791),(1081,63820456),(1082,43335317),(1083,1216004116748851499054230),(1085,62246604),(1086,29497860862029),(1087,16317849112744),(1088,4511425704498366509),(1089,57767572),(1090,59063956),(1091,7444104811786046486),(1092,17556542947515),(1093,53565093),(1094,16454074603663),(1095,7083676930625537058),(1096,539329297475363698656260),(1097,215929),(1098,20217631100425),(1103,220001),(1104,8174891275718697),(1105,31455797931),(1106,12530075127439),(1107,16797136956100),(1108,16792291452981),(1109,7335878853892539431),(1111,30646815364),(1113,51730597),(1114,8812409389685402),(1115,1967268544432590345),(1116,2180901626505864466473),(1120,217969),(1121,2292093077306236457),(1122,23395376773),(1123,1155123526658519496760),(1124,64313509),(1125,32945591468),(1126,6838365632402564),(1128,4620287047784311464),(1131,4439367835568378503),(1132,1163753714160276422348937),(1133,61179560),(1135,11828489121324),(1136,26268053302831),(1137,28368791186),(1138,22586135172),(1139,15695473642133),(1141,13378667588911669),(1143,31871062700),(1144,8744171510320),(1148,32124526239),(1149,4406374602403381),(1153,10281332988987913),(1158,7473122464012341),(1159,58824785),(1161,17209450118810),(1163,4256613390003505724),(1166,4186670920545378345),(1167,17621231967432),(1169,10315903189158404),(1171,34288006815),(1172,13353363512452),(1173,12806282832435),(1174,6485621688262183),(1180,34279360187),(1183,3176313734648058376),(1184,4292431768243158542),(1185,56981151),(1187,2143142813759340562441),(1188,2365586930111887994916),(1189,10281332988987908),(1191,2189946124224068679322),(1192,32124522121),(1194,25952345769),(1199,2309849960703845282948),(1200,14044990863981),(1201,7516516384420976732),(1202,4510438269624323204),(1203,1728055325344053929098),(1204,26222877745),(1206,42759220),(1208,15144372225183),(1209,55932564),(1210,2678969353654309),(1213,30659676804),(1215,8601229325293621),(1227,2345587284600158198324),(1238,13766475698740),(1239,22276404709925),(1240,6768205724679711),(1243,31734471363),(1244,6904026835098589276),(1245,1050361397559950229449862),(1246,12956593108326960),(1251,591072403952642679733540960),(1253,7516516383613558861),(1254,27968494750),(1256,4258728515105497133),(1257,4367733418503521409),(1264,13414054902149200),(1265,4264743769510448),(1300,2292234984099442741),(1313,8812890987055),(1325,7755433897440902),(1331,13218598912057),(1344,6486178581737525),(1352,47743545),(1356,31325254321),(1387,32946901716),(1392,65631922),(1396,34290130107),(1397,1182883855774268825165),(1399,9776435061256),(1401,12113722505224),(1402,8606197258825),(1403,6132946891992628),(1404,1885176697069670552160),(1409,61170341),(1417,7894105629704243),(1418,14589767248414),(1419,64345812),(1422,32931924617),(1423,14589766167070),(1425,12875014419605),(1427,9023990740877365),(1429,8949636802314815),(1432,1182775522677467684920),(1436,1958964517782580133918),(1439,523249332865300922278940713),(1443,2309849960699147671194),(1445,4617890167421950501),(1450,7887904620439597),(1451,55674485),(1453,10278584881795109),(1460,16455824940206),(1461,66928278),(1463,4006810749039628455),(1464,3752846776486359593),(1465,2346778278900199611944),(1467,8175437794537503),(1470,8951421601861652),(1471,34559869115),(1480,7472303601647656),(1484,14045660893772),(1485,34421971137),(1488,34156178102),(1493,15350261967935),(1496,64875241),(1498,1163753641890540521332362),(1499,31319215759),(1500,2256065247200976952),(1502,31871060013),(1503,27425561140),(1504,29584632453),(1505,32805857988),(1506,49102483),(1508,31870771877),(1509,26267918594670),(1510,28493292681),(1512,32140284588),(1513,20081805642249),(1514,4277625690750802074),(1515,4582918419585228352),(1516,2346778278894571127359),(1518,16454885153966),(1519,14591914732078),(1520,12815647305127461),(1521,3357093644141876775),(1523,4439755275993698454),(1537,14179597565455),(1538,14179598614031),(1539,16309646347919),(1540,31602362568),(1542,7893273882705966),(1545,17484857541166),(1548,14592988473910),(1549,6363594879812024380),(1550,16314218419850),(1552,2051487103508289498246),(1557,28504549952),(1562,4620287240226269261),(1565,13834958335660069),(1567,3826309070866127924),(1569,2292234987870138424),(1570,13378667594151477),(1571,58029738),(1572,16659698002580),(1578,22962928639502),(1585,14663332742303),(1587,23801711241),(1593,3465317336850131501),(1594,2346201810574659575327),(1595,7931148401453188),(1597,64346803),(1608,17281662946454),(1610,3826102568693828160),(1611,34274631341),(1616,25803670080),(1618,27702431825),(1619,15420595675720),(1620,8390129538333744),(1625,26130198594107),(1630,8315624722817039),(1634,16383060293262),(1636,8635318493599909),(1639,34125181025),(1640,10386268703705604),(1645,16797136145029),(1646,64845471),(1647,29979664045),(1655,8178122433841193),(1657,15348110280749),(1659,32123213455),(1661,11407237869474308),(1664,67485376),(1666,16247773284397),(1668,9023447024861229),(1670,16035036089990),(1671,7858231926880297),(1674,12530342776457),(1680,6633810855836278829),(1695,16037454370953),(1724,8390129547567212),(1733,49102486),(1736,3735817413582200452),(1739,9024747328854187),(1747,14311925762056),(1752,2364142396675182580260),(1754,2256065244645584949),(1758,16042292241063),(1759,55669430),(1766,1921998196476869644842),(1771,6486037373407781),(1780,2309650081268142640),(1785,93855),(1802,125603),(1803,33752981709),(1804,2143357926891024847368),(1806,4259569428757516860),(1807,2143575159334322085929),(1808,2180467588098120782405),(1809,34424603356),(1810,2960444330364965),(1820,13449243308357151),(1827,4257390680574286350),(1829,4403828864796645421),(1837,33603542701),(1848,2345046711555455740438),(1849,16798347274957),(1858,3465321337369165358),(1859,55650955),(1865,30115987585),(1869,4151137043749097111),(1872,55936663),(1874,56732355),(1876,5851883828957705),(1879,26218151055),(1886,8811378329097355),(1888,48589876),(1889,1025597568283200200196),(1890,22279223282185),(1891,32944525480),(1896,17209721459866),(1898,34157226682),(1902,26130203833901),(1907,32132910735),(1916,8390129538368048),(1920,125661),(1928,16792295131189),(1931,4185544952321740935),(1932,15418978271790),(1933,32805857940),(1939,2001149307240846345),(1976,2273370874297187904661),(1980,2996169743513440806),(1983,31870799048),(1995,4293912191934426675),(1998,14594332750453),(2015,16241731885115),(2023,4620002197474668589),(2046,2365368574519478876717),(2054,2183901960056381496),(2056,8319482697179192),(2060,4620075866645397560),(2069,2375008709303050016922),(2071,12803046144542),(2091,26267917808238),(2092,34154072750),(2097,50397748),(2099,13378874284209709),(2103,23395378831),(2104,16039733695110),(2106,23118010957),(2107,16241461853229),(2116,4617465059608910379),(2118,17209454072986),(2121,31326309001),(2123,8811378329097365),(2129,4295746324730533944),(2130,30255718093),(2167,8390129546731582),(2176,9023571567606831),(2183,6838367111687812),(2188,4295746327951757392),(2189,3898583486015310984),(2192,22841335521357),(2199,8318034482592301),(2202,28362481289),(2205,16929735398023),(2206,10280714513697284),(2207,32528492181),(2208,8989020060222626),(2209,22280833894933),(2210,31586339477),(2211,32002907853),(2212,62242513),(2213,25817575481),(2214,81558),(2215,16248989605436),(2216,6203733590430247),(2217,27425576073),(2218,32944540872),(2219,2310120247737564354731),(2220,62223531),(2221,41756302),(2222,34418825929),(2223,34426707131),(2224,15489718391438),(2225,15489719176334),(2226,16385488818830),(2227,4295599394819972639),(2228,27836912270),(2229,15967659050632),(2230,16383070510219),(2231,13449243309403679),(2232,213845),(2233,30254925972),(2234,13353362459780),(2235,14179607526415),(2236,8425243860378778),(2237,27690294799),(2238,17557080081079),(2239,10281059185872421),(2240,16042568016551),(2241,7048440523816463),(2242,8847113526539938),(2243,8177439544283784),(2244,17271987721866),(2245,16454879108267),(2246,2208537054542600690842),(2247,16935246204054),(2248,6837815878688388),(2249,15489718126728),(2250,16104159270543),(2251,63530651),(2252,12806297311397),(2253,4006950936773473429),(2254,31870771879),(2255,16798207543956),(2256,64342195),(2257,7155734524663464994),(2258,27295045803),(2259,203557),(2261,23129574020),(2262,55405747),(2263,2272956331817464852147),(2264,66940575),(2265,8812476094559374),(2266,29173575334),(2267,16452052139151),(2268,28506663561),(2269,64344755),(2270,201523),(2271,30783661714),(2272,58029746),(2273,199467),(2274,31317905573),(2275,45174949),(2276,46485157),(2277,17548210687126),(2278,201515),(2282,51728549),(2283,16860746438821),(2285,15828877659791),(2286,2208609392785905769614),(2287,32122948239),(2289,10281058111080964),(2290,17486887373998),(2291,59093200),(2292,8354875116201114),(2293,4277449768890374298),(2294,2356327461936969899682),(2295,16455287541928),(2296,15696548432516),(2297,4439367835568381575),(2298,64346828),(2300,8811239547181722),(2301,30645766788),(2302,62236869),(2303,26875318836),(2304,4620071603609303087),(2305,59853357),(2306,196465),(2308,17487424769198),(2309,16383207119558),(2310,32677152940),(2311,17486886589134),(2312,1913118077396995599),(2313,32528492171),(2314,8177091625390640),(2315,34418833624),(2316,13238136261865001),(2317,8670640300698771),(2318,26268053304887),(2319,11979644804746),(2320,16447756654218),(2321,32140284584),(2322,59087561),(2323,151333),(2324,31871062732),(2325,16042560671909),(2327,33736451730),(2328,12956661827803696),(2331,27425592964),(2332,44110470),(2333,61164169),(2334,49102478),(2335,55650951),(2336,28485937717),(2337,48053902),(2338,14178802278025),(2339,67224265),(2340,10278585284708868),(2341,10351428197436934),(2342,13449243309407287),(2343,1182883714622579308063),(2344,32123738283),(2345,8318177032639689),(2346,174925),(2347,2143575159334315774473),(2348,14321487261326),(2349,310071218169265385156247110810),(2350,14321487286926),(2351,27432933513),(2352,5922332856618116),(2353,25140472974),(2354,4006951489215751851),(2356,3507191623387966636603),(2357,8174891812573229),(2358,4511425704498387076),(2361,31333140553),(2362,2180830838716248724680),(2363,34284603067),(2364,13449243309436014),(2365,16314612651140),(2366,2374719880105242485391),(2367,34426711227),(2368,26881102468),(2369,34291178679),(2370,26895258246),(2371,3510866666515115055684),(2372,28509049029),(2373,4185825808144715817),(2374,46485129),(2375,27425578628),(2376,32945580204),(2377,5372203513187933706),(2378,31326310597),(2379,6777926045398510136),(2380,59091585),(2382,23396695183),(2383,31869458595),(2384,8813096587072666),(2385,27563746478),(2387,62246572),(2388,16383072373902),(2389,7226149638835332),(2390,3500961729889246852),(2392,28507738309),(2393,16454879106703),(2394,2346201392622937601567),(2395,16383207118025),(2396,6777926045390630453),(2397,65923812),(2398,64344776),(2399,12529525092917),(2400,67224280),(2401,22343102517285),(2402,11441799867419140),(2403,15829951401605),(2404,4620673869442281122),(2406,8425176210956967),(2407,1807455655721070312339544),(2408,66942642),(2410,31730014915),(2412,605636534121103834003544),(2413,44125833),(2414,31452649643),(2415,24469094966),(2416,31455796395),(2417,8315629300906029),(2418,12956662094667823),(2419,11443175870982184),(2420,16317309628629),(2421,12393711870980176),(2422,17205013863066),(2424,29583553682),(2425,32140282060),(2426,2310249386641485844),(2427,2292091427099271215),(2428,62217387),(2429,6591733046523018),(2431,32931145365),(2432,33199580821),(2433,58801272),(2434,32928516740),(2435,32928516757),(2436,34139075191),(2437,6768202503454263),(2438,4406371918309929),(2439,24206461151824),(2440,16240626391589),(2441,2365586929562937483306),(2442,34150089337),(2443,95907),(2444,2310249382204698132),(2445,34410421929),(2446,58818718),(2447,14389802781321),(2448,10280714513697289),(2449,15490522110117),(2450,8174062588686889),(2451,26887647849),(2453,8668024525368455),(2454,30108892200),(2455,14177456166025),(2456,10351427123695119),(2457,27690344070),(2458,2236333553466789681826),(2459,10351839440555526),(2460,2346093309130715192360),(2461,10351839037902342),(2463,58531465),(2464,10351222039006729),(2465,166695),(2466,10774465836771379),(2467,16447755603590),(2468,2346201817042747686455),(2469,10351839440555529),(2471,13760154599993),(2473,3717733458185305615),(2474,12530342776463),(2475,16448428265639),(2476,7259954917465646),(2477,10492439491008010),(2478,31320526473),(2480,150281),(2481,31317904009),(2482,16036111405223),(2483,25010198699),(2484,53565575),(2485,3825926647516031552),(2486,7258854982958095),(2488,7894102409771565),(2489,9024755801114828),(2490,31319218341),(2491,3681982982710661151),(2492,29046966420),(2493,58820127),(2494,15691842407049),(2495,31871060141),(2496,62248164),(2498,23129574037),(2499,23126901292),(2502,59091651),(2503,32808217284),(2504,3573301278731210887),(2505,7893822558208569),(2506,10281334062729737),(2507,41482305),(2508,30256766665),(2509,34290362002),(2512,16383070527115),(2513,605636407630808374082574),(2514,53565603),(2515,26887659145),(2516,4402421487757457456),(2517,4258306301824622637),(2518,4438028557263656598),(2520,14252499100335),(2521,6556135953077380),(2522,2254762350482360162346),(2523,4403828452479785005),(2524,4257602202076471341),(2525,6795940444041697372),(2526,16387099433670),(2527,4620003841104210512),(2528,4403828865601927213),(2529,7507624615810182),(2531,17553043578028),(2532,4185333223974271023),(2533,13414058129674296),(2534,7516516383606217261),(2535,1774244517161117179423),(2536,4257175715030784553),(2537,26199199117886),(2538,28486726261),(2539,16934164587686),(2540,8389301556581518),(2541,4293948553828589226),(2542,64349349),(2543,13767695733380),(2544,17487962431158),(2546,16241464264867),(2547,16383072345223),(2548,27426903684),(2549,4258587777631851652),(2550,104084),(2551,6849983777409644604),(2552,3507191623458835427893),(2554,16383071558791),(2555,4617890172271352362),(2556,32946903764),(2557,4583551325958077983),(2559,7471616407939129),(2560,31317904021),(2561,31854774916),(2562,16311526185131),(2563,63822540),(2565,2355461254855378162308),(2566,4601426637877237402),(2567,17626476174523),(2569,62232753),(2571,34426707127),(2572,10351221367918095),(2573,15487969608863),(2574,49108116),(2575,34284612289),(2576,31863169701),(2577,2180901626364667392041),(2578,33612203679),(2579,34284602040),(2580,2365587074143080468541),(2581,25952345773),(2583,17273598334602),(2584,31870785736),(2585,2254760258020069413),(2586,10386271933336068),(2588,2292234983030164494),(2589,9023170136834159),(2590,4620001647718856749),(2592,3898195765886259332),(2593,22582444584),(2594,10875022918174),(2595,7189178013208606),(2596,53577388),(2597,4618591518413066812),(2598,18973568281092),(2599,27694538377),(2600,17622442811593),(2601,5378642594998538279),(2602,5263726725977360900),(2603,10281059184822788),(2604,31329723048),(2606,44111497),(2607,16034633436815),(2608,26267918593134),(2609,4620001234596689965),(2610,15832234676391),(2611,26080788117),(2612,12736898866825),(2613,9024751764336278),(2616,16386971770940),(2617,4582213080711978536),(2619,17486880005263),(2620,17553716243632),(2621,44113545),(2622,16386429344305),(2623,34288004767),(2625,12185803234954),(2626,33737500306),(2627,18423023689),(2628,25818391177),(2629,11439874102266884),(2630,14388847512708),(2631,22588232324),(2633,31327619716),(2634,17622435721897),(2635,67224272),(2636,57750661),(2637,45154860),(2638,6415535501558943),(2639,112851),(2640,50688129),(2641,23126917676),(2642,8140396519304338),(2643,16041757743241),(2644,17626477223129),(2645,30256771201),(2647,67224223)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33691,get4 s33691 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33691 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d8876e629494b3ec8c7d24fcd3a261815e9d1483331c8a9e26e8e3a252897e20c893e431819621a598b181817a6625dd71f1a0353bfcefe62a43070c183dd74ddfae85884b67c55d1301a80e69b09161742ce7681044af82c84ad733c74a1cd95f5262c98a24fcc7224f50e3958a21136fcbf20af493f34b8dbe45d90e240c893d711c2724f55bf303894391b2c54e1b25b6f9c6a835238d716238471b2f68719697cb126974acb2b2a93d6bdca6a74d516301a916167dc06e67d5aeb025a925698c4fa8db5a3f04e8d0d5ecda3e5ec4e7f3d38e7d697cf56934590b0a6a93960ac0de92b472b0a7a321097c72a09757df5f7982a1cb9909637d1669914ea7601960e05796a12e0c7ea1fb8ea5233cb82233473f1cf98dd46cc9ea46c5a5b8c2a4b55f7c74a5f75a5727aa5d28f55a539708ead669cce66695a4f0a6829e1435a4b8f48d05691e18e79783427c45a3f1d287365f6403b00e832d12bcb1e12b5a37271a415162ca82162a8c95f7c7365f74c9708fa5d92decbfe3254a0b2de8a0933fccfe99a598333b8cea6604e5b93fa2be396a3155c3ca7e68d4f3f3cf8236058970d3cfcf3e05e8a7e09a5a3b30e97ba2f45a373e38f1d68be4fe29fa4c5685c9062478afd678d7be123466b52e866a53859ab2e999a9430cd4e05890c1676cd3e06259cb7c58d8e7c659ab2ec8d595afcf723d796bd669c9a636e423b08e817201759932b49c45663c41a44a4abb20c8ab9658c336797518731d9185600cab691855d738e8ce63a68f2e5754e3738d8d2e34c9801644cbae2ee8d59628e7b227555a72bc8af61b752ab35ea041252cd2e2524abb14d8ab928fc9ba28f46172c28ea21bf86153a9c9760584e8304392a9088c7660888ea61bf8e81414d5a65d9502b0e0836e6d54edf0d09b6d18cce9a39282061dc902a47991ea3ff90523b48ede9f88631627d89e6638d3660a589f34ca6b1621cb9e70a87214b8e62e4b85837961935d5efc0920b557b70a8829617557770d09ef55dcdc1679c837286b571f1c4a7a15c6dbf20d69f051a0c6828a547db1f6971e11297195c7d71e7974e673748e655d3c44a7d74c5b2958a5a316571f1f68442782571b7ea843e80f56979fb9696844a0515a5d6961109e1d5c5c7ea1fb8966058571397197125c584421179ded5c5de121149dd55c4e5c698884629dc56c30efa389599c12210c50933e79091582d6669fd960a1d896c1599e7f6599570f9569251267c99e1fd85955c1ca9a2d55703664914d326cc4232656e70e4a3895b6c05a50155efa5496dd197ce5e085865ea3f850a09a55bf26f8dc1569cc725cf559f92389d14dcd4362ce942941fcb3207f41d341f943106ecba6904405b157940e06e81d20168556157814a50895a69968b163c98b52a1394320408e06567a88e5728e9a34c937282b55a73c9974e5718276504c10250c41bb06e823608f8fe611a8b271b5a45e1b841bb157940e11f81b91d7c2765c141bb157855601681d257b9432569875e06e940a1d494111d7cf262c98f76502875e57195be2c28a9a597d88a4f0c9be4f055a75b6965e06e8b265698f7609d9715597d702597866e38f8f765c6971638189be5dc55ef016855e57b95bb83c9e5656e85ea179a16e2119d9157bd4361bf941556ee0f279585b682d41d301687d106ec236085826a06ea94a8ed405b1f181d22cc95ee19985561579b7e016940a50e87621dd970e5b995ba3f997115b9d6e63808e0e5bd56e750c8a925b9570f5718fe65c656e734c98852c9e8e699c405b2cc855e8be8e2a2b48afa2da8b6e978814a327a5622748056016847e1218c1e2c9565f59787621d4970d597d7021db971d074d5ee1f18556157940a1aaa65a3f9906a5b98afa07455ef15796a657b9be699655ef15785561f196a66f98b3250c965ea0ba2fa50d8e2a2b48f4e8818b6a2db97be8db95ed597d43250e8f3a59756935a4a8865d656a715786a95a4e8863d3975d597d69259794095a4e65a9238c9e328a1f1597e65a055943a744a2028dba92d57bcc9e87c9d120558ca1412cb8e2e890490ddd5ee0da837678355ef809836279055db3df8b6d473e8c29028db5471c9c646fcb1e2db46eb3ac86e91cec73a74291be1d4876a59651bf9e796411c8e71e4738721061c50602d895e04a8185056d9620569691467c95e27451632f7837289e515b2d28b46357471f2ff871d421c0964bd500f30083b63244fb73ed8f6a3d397f53edd7f23d7982126ac16235689aa354465b3d686593b0d556986942d3abc48e971a935345d1f65194b833aa8eae43090491ecd5ee1ec96192dcd1963418c0e78849ef381a605253cc2a908493b454821e788482b7049c163b09c091e3e1721e3a0c91ecc7561d797b51e3c6c27ef465b2698d1618b45831609b71185d8362d545831609f15183caa262445830dc9dc1158c9f647144af27188d693a44a39128f790a4c4ae0a443eb0fa9ae9105d1be51143eb6bd8e766a643474199001) (ReplayFast.packedGroup 6 0x7ef844e2d4937686782d6364a1ad4ddc07e9f49fbe113a94e86b89de224a18a5fc99012afe91e03e8882228937523ce1ba81482b205788f22af907b8148fa306da19d2afc8a626dcd9686b48f341e832326fa19d0b5e12686288f226d92e90acc32202482b211f82d60cca3550b5dc1686e960686b847e024a7d20539fbe0468cb274182d68e49f2612e916e459a189253c3868d542d750183862539f250acc3220249c16057a0520ac83320df82d686b487f10e8fa10acc2b219ae1ba86b8d9681442b38149c1606ca052705866a2d49c16277889e21f884a6baa18a01b8092446a1c20ac9f260e4a8810acc0aa38482b24014323705815e0c8948d19ac19674141b306ca19d0c8de72705a1ba6af9ac619a843a1139fbe0488abe0cc97720cf836a7c9a10e31184e69b386da0c886368e04abf86e9e7219a844e7ef812210ea4428708abe61d990f359a1ad61de7d2025a18a2128122910a1c261d856615a83ca1f4587713a84e67419f2613598763fe4abf2d48abe277a19d2afc1229108abd439c0969f44abf8708d6e86e466b79c9c162d489be8678abe19a9aea643507b2d489dd2afde727059abe6b183325dc833e0da9f2684389d6277976e311a8b26bd88362a0864643996de2af84f641e590f643a1ad19ae18a8678b5270589de212866a86ba19e2d4990f0649d064469903359a1c119ac2ba3fb8fba01a99027c9976e19a590302a80e5635c43a45958b330384829be581f10e98cd5fcd11a4a89d067c997ef0d08b7e5f7cfde0ae573710ea8055a9c8561fe4d0b30e83c29154aaf10e8d0d15ccd0a3329695085dc1679c97720cf8bf66de9f2505cc61a925415f0858172057857119ac192741457319a8d0e86e9f4a15c853e814466b2ab866a10284921ac84867ef843a86e90a6405a34e923843a03f9c1611f9e724818c9e5dc466b19a856681487d614f466b19a8aaf814a48e880466b15ba48e5cd8059057c21605c815e98d8aae19a97dd057c21605796a65f6e92a1f756a7057a05205c821619a97da5a9853657e56a714d97f1057c172085866a2c896a65f6815e5f6817208596a619a8b32958a20686257db05c8aae08543170ec83b60c556a71578d0e830a1b9057cee6062815e74152873ac8f1a93f89522968b612abc66a2ab4c378be93e52abe48e64a466b4a1a581085d70e05c8fe605c970e83a8aae085823205e840a8ad8b25085cc36085866a87e421730d991662c97ee085853686796a664e8d3247091ee460a46264d56a78af911a68b4c3783a9be61f496a61f540b330d80b20bb57d3257a5655ecd91664987f66435733153854a5c9570f5cc93f5523c1aa8144a0310e814d25fc43a15c4317a25a1ad05cca02a578aae28081725f4421726b991505cc17205e8c5505cd70e05c82260c5821609b948e446a1c234c958d0c5e1725ec831625f97ed5c3d70e5f4d21e867570f05c8c568a6911a5c3417305c8aaf275a19e26ba0e505cc17208986066f997d285c897e2ab57d30c5a1712abd7da1d697d10c5d902635875260741736f982262ab826683a813a09481721f587d208d805a157808e11fa8d20c59e72705833e7c962fb9bb9541057c15e055a6a5057d67a05795f9881e1fe569592b2cca562862827264a620306781aa741a74e70557f35f981025fc61ff546810254a61fb1a9a10d87cd4820409491844c01e2bf560b149a1f1504ce0e8714a035828a0284494124fd61f33708c760166113280960a504973183acd0e5e7a1b95ccd556040a605504cb32923a5822969f4a86e8d0ea18a6e65cc905a30394115cccd0ea18905a5cc60e72759972266a19d64ad3ea4fc87f64f958e3380a795280e63a2cc98e209ca48e4fa93fe4fe93f228093e5638e63a5f7cb32638a48e95897dd638d51a2cca48e958a18a04099295f7d5a6862573f2c5a7dd5ced6763399685582d60a5cea0522c8a48e2db97dea18a1ae35f973d5f7cb229238b6e86ea05235c973f870919e0679d055ced60a5ce973ea09a1b9504e1ae03f8ca25dc94115cfcb2290b8a5e2968b32923a5628628b6e83098e211f8ce65cf855285c97de569810264f573f6af9ac603f97ce705977286b885e5cf58e3558a0e6154a17263896761d295fd638c74e1d998e1839dabe6b197ce5ccd73286b573b5829f4a86ea0e68148d0e2cc905a923a562a1880fe86b9c163289732a25837e0409739839cd0e2cc905aa10805a923a86203f97717d2cb32923a0c24169f4a03fa0cb81481aa70560c3830918651a60c33398cea5155f4b0168b32416a48e5cdc0fe327847e5dc560b98e973698ea1ba5e79f4a81485565825f4b06d819e35ca19e7c1dd06446a1c15e7d79e83a997d5e7ccea339979d582d60a85c57c7800a0e687e97c67d25def9c7891624258a72e5a41959cccda3af55a759c9675398d5a68d2431339883115fac76e926518733a8cee55750c779985b68304fb333a8cee6464d3b3de87d131fc776461498734c8d2e5fa497f)) (q (ReplayFast.packedGroup 6 0x274a92d1b2cb223ab8cd630ea31669482323ac8b4a4a1a54293f43fb3678db286489d614d8d4e3ed4217045800e0fe82161b28b7b30c87233008bd11b2ceae33585021b28b2230c8c3a3278ee635446cb367969279983367c6421708582c7150a935085c3fa1b2848e0b1821630c8c3a9238c8d085cd9e36c8c32864a476446821670246cb1418d9e0ff43fb357a0b206e83fa024a3f62dea7ba2c88ee65f687221b28d9e7cea1b50feceae0fe8c3a30ccd9e36aa1a12dec536609498f2d3898d2b0d06e09a4abf11ca4a109bd06e09b4a8f6cb8fa9292e5822a88e291f3c7ce5c987ce5cb8f525ca49b7024814a8d548f306088f28f949832998aea3c441e791f80f104ac12a07948ff92380fd23cc0c606048d302480111f3c7ce5d68f625d9486b8e1a8a5209c1aa57747cf3d58f6e5d747ab116a1a119ac0be01f8abd18ac62a6d1837e798462b0d98362701434b0d283620cd9b71188c84a274461f06da19112ac3a21f3449f212a5010ffc19e73e43232cb86d90c5c84a20941e713fa43d06fc1be07942d30a7a30aa1742170659cf9077c19272f41170038116811815f35aa049045c00e3678d8686c40230aea17d003c00e077802204598b21208c0e705a6ea86b815e0cc835a0b49f26009a68d057c00e008811605798b270588ea24b9606103a18a86b83860c5806e7629f2642e80aa3ef4117077800e008815e79c81160cc821670592a27c98342911a1ad085de7232f80de0cf97720859f2630e976e8b4a599045c022077800e057811670583227ef92a27c99e72121849e74197a286b8c2a0ffa6863f4449f12184fa41d85660f187d1045c11606ba19d0c8c022077800e13ba5f1045c116008c1de003815e86e802286b832279c847e12798ce705449f0c89e7211f84aa7c9849e0ea9fbe23a891a862869612e9d0615cc4fa2579a62a3b8f9a08496d512ac4f60e185650c8c3aa7ef844e0c89c164a89f260d092a27c98c2a0ea9fbe1138cb29089d0613e80b63e6895e127cd92867432323a91623fb90b6762a18a364891a8674023077800e05783227c98c3a86e88ea5819e720ea9fbe32c844e12783320cf9c16a3d9d0602b810a3eb901600884aa862402301e8021127d60679c83aa7ef844e30e849e7418b7e3f792060ae9c1686283ce12ac89a2de449f13e849e86781ae70583ce5b6856d127c4fa5819e7230e88ea246895e8628d5a4ba8b9293943ab13b8cd61254323077800e05784f60e7814a15941df057a1c20c883aa00383225e481dd0eac3aa86b43ff2f788ea248892e867a18a01e96a5077e1c2077a1ae0c8815e0eac92235ea19d077de720ea8322870800e05788ea8ce9f26077a402248892e867a18a0b09c160f382b10b0cbf201e833e02a885aa1aa66d0acc566a3d8521077c3220ea82b1008d0b28d382861f88bf24d780220b089fa06f81de5e69da50eac322121800d0c8e1c2003832286e83aa6434323870a1ba0038322581990d0c8dc16870a1ba79c849e7c9990e8708c2e0cfa1ba0c8844e7ef806a2f9843a05784aa7419d861358ffa15ca18a24683fd15cd0ae86e8be60a18caa23a87e24d7911e27e8dfa37195ae87144ab00384ea12a83ca15944ab13a87d215a449f86e9e72870990e0c8843a86e844e7ef812200384e610b8ba22e4a3010c8e1c286e8322643449711aa5b90c8c322581800d0c8e1ba870800e0c89c160eac3aa0ffcd6e86743ab0f388ed0c8de722f9a1c2003815e0c89fbe0ea9f2690080aa0cf8c2e26082ed0eac06a2f988ea5db839e7418402405901e8d390b21ea82c235b97c2867891a862935e1fe8e0e2129d8e87143232f9800e11a83227c9833e99094063f783ca106a10e15fa1710c8c122003846a057839e1399406109a6ca0daa10e18da545003c00e41e42d710e97a10acccca477400f045800d07bc3aaa2f400f003866906cc08602f838e03c411310ea355003c00e91da0c902cc8a6342400f8148fa286ea052832815e23a891a86289b679c807a86ea0521169aba6b08c5e1849f260cd92964ba98363f78a8e106a38635ca1c206c9fbe1238496501a6b602c83d2003811284341b325e80de6ae9ac20619d0612a80aea0c80b20b98c3221a90be443862a85c4117248815d044ccb22f88fde3fb8ff2106a38642d87aa0b9a6b6429880233d862218781120458b123a88a49057c15e0ac82d606c807e07b42d740b81b20c89e728148d0e2d4a94e86b836625e8ce210e847a7ef82d6870911a2779d062128892127810a86296b671292ea3f78b02987a38644c83fe4348cba23f42d7a538d7e86b41ef1219a3e05341b3a09902e705a05206c9c168148b5207ba1ae0658d7e7c141ef79ca0522fd81ee10e857107bdaea8628bf22d489de212897a0d88ce29909c4a4ba8fde2c0a61e106a38644c81964349d0623f911a234a1c207b8e127ef9f2613fa5f10acc15e0ac88f22b09e720b58b5279c8322a53a1ae0d0a51a7c953771918a810b5e1ba01fa7d2) (ReplayFast.packedGroup 6 0x74cc4640341170ea8589035c11607480d6052832615983ae00387d232e4327045800e03581d232e855a26d41d3035814a0038116074832613983aa159839e1914327045800e035814a074a93604f83264a882665b6432700380d6052a93604581d219192865db86125b64267a419be62cd41d3035813e0528b2e003811607482660eaa6ce8c4832608c968e6aa8d6a6ac426704580d605281d2003894ea4d8216159972a1b283ce3848d9a363857209946cb1b2a935253c00e07484c7131972921de62a667999a3cb99951e8cdda8cb82511b2d6da15c96bd191c89e19143276ab8d6a6ad41d333d8116156800e07483260ea96926728bfe191e1a235aa1a50c9c1160038cf607496a61568d9a2f49691074ccf6045855a00383260ea81d1162e2be1b2432733d8116156800e035814aa4d832613e96923428bd25b7432715681d34a188ee4a59691035c116035847e024894e04580d6074847e0249606445814e046800e672972a9e48d8e099dfb212e9cf9074c0d6024811611f800e8d581bb1568cb9035c00e045826633d80d6333858a44683aa31381ba157839e0e5a9369b48e122a58d0a0cb8e7a6f9972a055a88a5ae41bb3338266162811603589d62d189de20d85660508c4e0c980d2011a6ae04592a20a6800e1e88c4e0c980d200fa6ae06ea0b20748c923ea8636191896238b8f4607f85d5162c11603589de33d8266003858a157839e21da936384889f35d8d8e86c458b333811603589d62d189de099800e159813a5b898a22b98af2227a51a1629729227e82e57b458b0748b7a3119a1a9b2889e35880d216286461939e223d147a3397a592a358962222889e1e84ccf04580d627589de20d8cf6099855613d84f2628a74235640d733d8266003811641e9286366976e0e78cd2313850a9ab832639780d63c58af2333a3b95b8e6aa6f9a90541ec55613984f241e56b75b8a0f9334cc3a3578d5682c8cd292ea3dd3ebc08e9f64a977e0a1021139e39099ccf6003811609989de2a5972a3eb855ea4d96b615c83aa34282165b684ba2299fb23639fad5adc9de13188779f4887604387d13ebd6b6159a94e11a97224468fad5c8d2960164a9727789d620d855a5a485562a585720ea8bd3155a93615682163428bd223b8e122ffcd8e0d09e652f4c1923ef4a979d0a2a64a5426733d800e045928636683aa099855e0f396bea4d426700392865c881160ea85660508266472800e3668c9e4a18bd22ff8c3a3588a9668e883682c88be5c98a5e2b48afa5b5a0de978572b5ca98163d69821099c00e36692862f4a0b20998fae003a6065cacf66606572722f8a5a3c55723003928604583aa33d855613e907b41ea9355b7c1a20cd56db3ef819234256b7159846a5ad56bf0cd81ae3ef56b715981425a48fae47285815a9c55aa3d85825a44cf70038cbb33d8cba64c8f5e6654cbb3da8cb9584c98e5da55df17aa19956bc9ba653548f5239ef27bd548f523833e7549e39523db460ce9bdd4a5d29635a9e667c6833e70252977c79e6a0cf9c0d366cd9a8648d8e8634d9b3668da686852874a1a19635aa1914a1cd82366a1b141ed07a0cd52077c49faa12da15d3dbc4c678c47231c88f6e83f833a79851a378e833e7bd510f79a844e7ed50bf2e383252decb7a8699cf6136a16142cc0ca3e6501f407a17a2189bfd407c8562169c053ebd01e3eb50a773d8342720507b0688d09384ce12868504b8639e5e0dc9c01407d01e72684b672a501f13384c27b14fbf6d19c0a1139b8d16ecfb678985ba7554fb716d85e675f4faf73a9f0a12e9fa13dbcf6e1c843370cda1913eacfaa7989b460e09e393eacfaa0da836e7014fab83f83726f744cb8699fae1329cf53e8c19206880093dcdfa2795844e8594f6f0d5834278e4b7b2de83727039b121369bf92dede6a72084da79545832de85813d8cf12a0784293abe82e4128329085c2167c64e13798844e7eb4b7b2de83420d69b4536cd80a5844d5b2b38af6a4c814d342dcfa30cdc821139ca92dede62701833e7c544c72de84c67c784b67ed4b7b7e8a16a12f9f092afc9822d2a82e3c78a5a5b747a338a8c1d1c8df16770836e7bd44c713484c67b146cba178f190cddfaa1139e5d085ddc21139ec5045c216003833604543670cf9bb10cdc7d681183663cc8d8e8109d260cd872230083922339eda78c8abe0fedf5612da0350cde046363a04230e8f327498d9a80f83663ab9dfe5f49cbe0cd8d4e14088ce7b689da2298c8a6ec833e1f343373ab8f320cd9e329289a2e05281565af97390d9c2960a78ead0cdceae3359a510b1c2c60cd834e79842c777083667c54217003821605282c5085c216045800e0fe8b7a0fe8d0a3ab87d63678db230ca19230e86ca35888ee14091a286d834a85987a25c84d0b0fe87d65cc8cf73dc99411efcd4e567a92d0fecc3230e83fa30083be323a48e1f78d9e84087be650993232ecf4e64d43fb30e8eae0a78cd61f583fa1b28d4e26a8c8a))) (q (q (ReplayFast.packedGroup 6 0x2d483ee19987d63c98d5a4938a364fe955a524957a33987762a89a568164a373608c763818a3646990325e58d324f4810252051af3ca810143ece3a3caa5e940fc9fa2918b2208c82520768b3e0528b5259f87d691fa5e23c9824616486d611e8d5a2ce93fa5569492339903d356cd5a5654a4743e8a45415d05645099dea4791ae03c4a47291967e56293f6561968e3c98f2a07a958d46ec40a143811a62399be017a4c22e6a3d61234a4729190fb6f9967d291d69209d93fa4f58f5238193fa2a693d60fb93ca291814a46e90fa4fa569309d93fd59fc3ee1aa4c232a6983231d8b563088a354b1ce3a3a68f2a380a77694b51c34f6876e4f4505768a967d352c27653844df79585ce82d43ef415810e94c810e4158aa2752a62e15781661a68232a0da8f24b9814a591847a0fb840a137959653986325b1960e5a6876e14d8d4918cd59218c9559137cb5213790234f6810253544df4088b523558e063a684de47093ea4798ce62c592c5137c1028b784de52050232d48d59137d0221375057415969137fe73607d8dfd5a4d69204396a72ca9b1675092e118ccce618c56935a493fa5a493f61a68166199965705293fe4f696564fa569398182765a3c1020529555595ce3e6da56534d696f631e9865590ccbe35451c3470940157bc67694b51c34f691c24f44f673d996c5579cc7619da141473cce64734f5b3d98f5a64155bf3d68f666365523359a07d4b3cf5a3d9989537fca5a39498911d4c76e1d4951137bcd321db9f2e8344d274b38b25347d7969678d263478dfe37ba3454d8e132186a1e1493c5364d84c4f4938c4e192466b9c995250e8c3a219a408b022a91933dd52233d450b3ca8509045c46a045494f141894d3edc5da3ed54cf086a721262cf3a26250b313c90b10b8c3320b851cf3cb91cd2c6c13e68f4abb26e8ab9183cb1a183540b05e816295653c314d95bd4ddc536525536315294094a5cf5a669403b00ea0514a1cf2600e47631cd876127fdd7681c89fe826521b7be9dc60da9b7541eccea6f448cf233907a05852072cba3f28c650cf3d68b0a4f09db9045c12204550a7383a48255e47cf5548e021f3507b353a82d412c2724fa503f0558536732501f3d38101403c7f65454a933cb8a913d0cf4254a4f6f3da8f4e3ce99453d1cf465648f2e5654f633d3952d3d0cf425658f565664f433d08f365644c4b5958c493d1cf4e3ce959920ccf3a20c4f0f35595913b6ce2e03d4eaf1d39ccd38bc0ba030a31d366d2460af4d8f31ca49d360d3d604094ad356d4020409561355d3fe040955d352cce68164d0b530866e53a4cf7533a2950cbd8e20cb4cd341ba2991d9d97a73247631d9876257e4ccf2e49811261c9865eb46332c58631312cc4a9a498b91dcd6861dc98b5312d3623124c4331093f9314e00e06a9bc9313d9ee91e4c4b9859641310d5961d995092ffc9ce8c34bd338095512afc2724f7460b40f8609251cd2e25191766904a93339973d2a3c7421d39651282d976912995d26ad4c63829581209c77219b94511f3d21a61c450b2a48e022c48a09132e1fe4f844ab2c8a29a2978b650cbcb123b6426709c93c906ec2724fe419b0389541003c03a00340d70d1868500eccba06e803a06684f2035850a9aaa82e21d40d706e803a06684f203280d61578876953832ea0b811a09943674078bfd066c7d632e403b00e81ba94684a900ec36606e803a0668abe21d419b00e8366035819a1218565066e446310969100ec19a06e81de0e78366035972a21d8cba157a82e8af8d0e00e84ca24889a9066c1ba077839e0d980d632f8c4e5b48d565ca8cba1578d0e2a3a2d22f4819a3699faa73c84c2857419b73d9c06066a18d0d9ccba06e84aa13d8b820a6855a0d980be3ab88750d9c4aa156855606e84f620980d6343840e24896920d9904912ac82606e80d612a87d610387ce96d8629190c6424dd44ab32e81ba12a81dd310c40e18a482720980d60fd81b9209ccba06e839e2094bd324889dd26ac36635da1951c6c06e1c641bb32e80d606e89aa1f583aa121a8265e889225ca9d363699205278dfa675989fe7ee49ab21d80d606e8d4e35289aa1f5855a13e85565e88c425a489e22f44c4303587d6155892234349ab32f829630389a92ffe18e700885e85d41bb03581ba21da2be8ac4beb048a2a5131c48a046a4f506ec0d640b81ba1f58f6e14481bb06e84c50d9cda6360a1a50acc03201581fd06ec1ba5a482b20d2807e035a91e0b1834a6878fc223b8bea0d9a26a67381a66994beb0ab8c9e22a8c41079c08207942b303584860ac91de2e882ad0acc2b2160436780f99627c442c70b19eda8a8a0410d2c3660d29ed92f4d0a672649e30689a4500ec03a3d8462b18a9dfe6ec837281048270e987dd0e4c392229808627841df57988260774b7b21289dd2b9c1ae864494f30e895e8c546cb02e91ad191cbeaa478c41162cad643343670d2836677f43278bc8c4a3c38d5100ecc5200e8425) (ReplayFast.packedGroup 6 0x38f85564979262525959a551955e4dda83626b875297b45572c8a732525959a55b8632557423b05582e232b8f4608e431f9c6890a62181f625289d108ec2e2055886e32b814a08e831e5509492565955a26e8ce61db853634c8e4a600431f2c8a73255a9492521955908ec2e22c881560898252076814221b8cae052813a155823a19b88be2c58b3a33989ae1f7875a90e831e4798dea4348c4254e8a3e52248bf52095361db8a3d19bcb22089825205b8ab61f2423b5529562499926a20995ea41b8ac208e81f656045572c8822609481da21b8cae0528aaa9cc866e2d9897a20987de15594ae57594b1209d562526948655c466f2c8a732058a62ea0d415705b82e2055a84e3d146331db893d055c1560b88b520528f0d0fbd32e61e41570b8814a0fb8f460b8814a0fb8b5235681564fe863252f415705282e22d483ee0558c362a789ba2d48d5a392816ea158d8220988bd055c14a0b883ee2c88aaa9cc8b6625e8155155ce0619b9039055cb523568e4a05ba85636088be0408826520954e28c8156a1c43ef05ba83e3dda48e155905a23fa5623278d3a3d383ed34ed5e60fbc19a0fb4c432a8890a453897a8904baf14d8d324a547df392947653e87521f74ab711a964522fd3ea4f491c21f7c5363398ab634c93791d7d1824de455705b805a1f742e3155875e22f96a634e8b2a0898252423814204e886e2d389ea05b96d631587ca2978a7a29f805a75296122eb93224b592f24c1857a0b848bf981875f15588be34e81425a9813a21b8b4e27a816e5b58c561f28a5e29e8a7e084855e016847e1219d4a584990a03c88663f09c2a310a8461d78d563b392f934ec16e34e48bf3b588be3d395893b5c8be052970d22fe5be09d93d619b965521bc16ea15455705b855634e486795f8676527475f5c6a13d155c16e1f48eca11a847e050814a016855e1558b4a2b28e2a05b8f262798d561d7822631596d608d990a97891ca2978a7a29f8ad23c8a4fa22f8c9e594921e70f475f052970e38a847e355814a3b588661d78f5a56f92ce19b886d1d7cf6619f82761d79669219ca9a2198e2a3d38f9226f8b5644d912690c8f513e4c47e3554f6709d96353d4c2765864ecb05b87c93b0cd928104d57788908e4544d4b9e99889310d1a26f74b077a9a1420da9c592c0cd32972a40aa304a3b34c89ae47342433ac82421b8494b6c88ac1219cb062c095510fbd55a55e954231e9c310cbdbc60679b25088d4ba09d93d505bc222016816e6f99b7e2ca8142089825204e8aca0528b4e8a690ea2978a7a29f9d4a695a7ca26342230cc816e6f986a905bc222564822205b869a50c832e2c8822205b869a0fb894a3c98b3290b8b6e92388fe38aa8b2066950a52f90a6219494b54294be15286fe252a83e2cc8c42775494b52f86fe38a957a4298a3a344432f981822305b82220cb8b221a694364ff8c762528f263d18b3290b8b6ea0b8e2a9eaa8b21f59a6223e494b50d854a31d8b52355a44a55180fe32780e23d948677159c121bf96510cbcf4e088816e1a683ee19988664f793d64f28ea21bf8d4a31d87c60cb8b324fc48670888b5205b869a0fb81022198aa22cc87c62528ec2352814a5084d4b31d854a3524ec32d48ec1352ce061bf8ec9252d41652894fa381a44a85294f625294fd219c2222d4810205b83ee38a88663a88b52040869a1998d4a50a940e50886fe912a64e0cb4d4b2d4854a3528ec30528d81352e4821bfa1c628ec7c6813486705294f9088c20605b869a0fb822252e95061bf814a3b042230fb8a9a3d48b0a214827659793d5081d692562416f05b94e605b9b7e0fb82062cc8f26a0f959254293fa56582227604207981816f6df83ee199816e081a83e242897a2cc8f262a88b522ca94ca4f694ee0409c7253591ea9128866534420705b820696f9649081cd4a05bcf926df8b323c9a83e0fb866605b93de4ff940228e9d8105bdb7e2cc8f26a0f8b520fb820604086aa059816e738950d05bc16e53e951291288262a794f53e4c3ee1aa81663e482764f791f64ff4f933e495053d9dc5a1f19bbd291d6a247896c9078d08e078486f1d78f5209d8f651d7d05660c875e26f970a6328b0221b475f291875e568505747d8e3e09d962a5ac89be2c0a01940fc27659a4f9356293f6538816e5614ed709d9631344c6fe5044a3b1d68d1228e94513b2e04e3e4a041308ceca7184a476228e063b591d121bd66238f8c210fbc86e10286d6623855698b8a460fb8232094814a72d81ca0508aea591863a18f863646ea5e214380ce8c7486f29183ee199886e3f9823e32ba62e66e9b162978a6aa0d9b6e2c8903e05282522e68baa00d90ea32490564ad92b24ae92a64ab8b1633992c521bca460fb814a40f886e50d8b222cf943a4f28b5250c91ae508503f2c8823205082521f1846a1b58a37072907d21bca462c8823209481da0528a362d48f0e55795923c9a48e2cc954621b957d28dd03e2918b222cf814a08c8b42)) (q (ReplayFast.packedGroup 6 0x5a996d63afa84900dc16e00d8f5e00d816e3da93bd00dd6ae058855e01480360118b223b980f62e68baa3238bbe38887e68999c6a88a885e48c405301485062e68bb69bf405315781624db852a26889ca01484aa4e6452b05b87863df855e4db8bbe2e68e22058854614a85b24d9936a33990a293ba1b61bd931116cc55e4db816e1e18f7e14aa4ee498816e1f985b21bd8ce670ea17e1fd939d16cd32657a931914acb9a1578162151816e2ef8e224e289b24e1935631ca1aa1bda4ee4c5450714aa89105bc16e4d2805a141852b1578bb62e68d064db450705b8d164d2416f05b855e0168bb62e68d064dba89105bc16e9b5934505bc50605b852a345933514ac55e0588bb62e68b1e4db89c6341805a576416f1578bbe2e68e220588bb61fa85b205b936e8b1817a32b8d0697c852a121864a813a0627dc86ba4c245b316c85061578bbe2e68e222ed9336340805a3dd92c289c45b31418f2616c8f4e4e145b331f855d141c8ea236805234585b1014cb9a2ed8d0215781621f980361fb80528c989ca8b085465c584fa14191b60f0a7d5236cb9a23a8bb6340855e2ef8e2205887e634585b2339a32615192d246d83ce82645b34d1933a57a9331157c55e236934a4d1933a38085b228e933526ccbd24e148db09f88d916ccbb62e690ca5ab855e3e39d262ef8b9a388a27200d8b9a052825e150a0a615a85b2802844e4579eb9236c55e7498bbe2e68e224eb93b626c8b0a3e38b5605288da89c4b571579d264d0854e4eb89b22ef8b9a3888f8e8298bb61218d052c2d3824eb89b24ed855e28edd262ef8b9a3888bb63408f8e61a455f1578a3a4eb89b20168bbe2e68e220588bb62ea8d16341a5aa270938d28ed3b601688db33a825d157c05a28e8bc6097855e3de8bb62e68d062ef8e2233a8d39157c05a2ed8b9a3418a3a2f1825e0588d1696a927225e89c233a855e4e788da4c9455f2c28a9a2d591323ff9dba1579311352ce768264d3b5aba27128ecbc60168bb62e68d064ef825e0588542345a5aa270936a31c8a39345c05aa244bc72ef8b9a2ed8bc62ea93a505bc1622ef8bc61fa8b9a68da2c6430816d31fd1c60584c436f0885e81c4b3b2159c212a2c4627874a3b49092324988b1241e48f79bd91fd236ca8a433474b28ea87a7dd8452827452b48492d2016852a0974747236a3d224d47331cc95f65f8874e5f547331cc874663a473359b874a59644171cc872e585425f105946e23d9be6510825e51a8b3a5118d165124b3b31388f52a7c6a60f9481b02491922068e1d1dbc22618181626314417105920a4838a9e5178b2a09793ce089906a631944650f94424b8876e512946a35294652a7ca9e513827e0974a9f1058a9e6f993cd2a7ca9e44b9032511a9362ce8c422a79136449912e40c944639289faa4d946a5fa95ce3a0940657b95e1310d46a2a7912e40c9446392a9365faa4f2346943e6628d2e5164b3b8b794692a7e936097a61e26f825d23de946097441709d825f518946a519825e23d81da2ce841651b48f7105946e5188b2209482264f394622c89106518946a519825e3808a9e23da93636394492a7d46223d8a9e5194b831c2a10d2cfc2365028c55105d4622cf944e9c38b2231382268d8825210581da519946aa4d825e3bda6323fd978e4749a5d2cfd4622c8a83e3dd8b3e510945e51aa93638a8d125124b032798f7920cc33a7c5425f51788f62c0a83e2c0883251a944e4f38c4e8d8944a511825e5104b0320c946aa4d8c7226e93ce51b8e3a2c0943e483920a63148332a8946a2d4a93609c944e040a83e23d9456852946e5168e9a20c4ab7242891a8b94827149882620b4a3f11784467eb9fba39d9f8128ee87a110845e8014a33a318a327ac845277d4a331128462801494b7369cf639d9d0124fcd6635ba23922fe876828a26236ba24921bc86e81da08a35ba08d21bc86e3648d7a825486f548a07920be2323628da2894482735f8dae88f47df3618d9e894477760a9c3e20b9b4d1d6c45271e475313a856519be6ce5c44633459970116cc4ee13a8b81157c5424f142e35408fb617785b2753416f94e9d5e676405b05b82e2a138f46016415731e9969016c14a0b881560169be62d48f0d016c16e0b8a84e3d1855e05b81560b8a84ea159be60528eca01693fa50093ea4f48c7638e8a39157c15605b82e2a158b526f98eca157805a05286323278c3603f8c7a0389c5a3dd8d5a708877687c46332c88b529238aaa9cc8f762d9882625e8e9a18c810231f948118cd492601956a55687763bf42e30b881566f9a605155c2321b8431f050a21d0b8c2e205ba9410b8c1566f98206055816e1f2814a6f9970e4878a9a975913a460960a339823b09d93e9055c2e22c8813a055823a052822609481425398556534831e53a94d657a94dd155ccae2c8a73253694ea53595d653b423b05594ea055823a3d394e508ec15653982e20558b520529021055c2e2055814a21b823a32b95923d18cae) (ReplayFast.packedGroup 6 0x18c405b016825d47fc43a9474d2710e8d25313c43a31351fb10ea54d47dc43a9b44beb10e8be9398c43a39851eb10e979d479c43a629432310e83210b4c43a0b451e310e98dd33fccfe09751df10e9a49325cc96097503710e9035474d9e209751cf10e96c1464c43a46451c710e96e5470c43a8ab51bb10e91dd46dc43a9b342df10e82dd2dcc43a2dc453f10e853d46bc43a5ea51a710ea7093b8c43a3b851a310e980d466c43a4af48c310e88c141dc43a41d519710ea521459c43aa17442b10e8429337c43a337515f10ea749452c43a98250eb10e9195433c43a97d50cb10ea78d430c43aa0250ab10ea46d429c43aa0650a310ea765427c43a9b1507b10e9a7d41bc43a8e2505b10ea4a1415c43a910504310e99ed40fc43a5df4e8f10e8e8d40ec43a983502310ea4bd406c43a452492710e89253f9c43a8ca458f10e858d3edc43a8d24f9310ea3ad3dac43a8cc4f6710ea31133eccfa0974f5b10ea289122c48a0974483120825d39bc43a457447311c825d11fc47e0974487121825d11ec47a0974143050825d119c466097446b11a825d104c41209742cf10e82cd159c43a159442710e842515ac43a15a443310e843110bc43a10b46db10e86d9154c552097440b102825d10fc00239b844210f99f139bda6611299e9278c9221ea471b7c29bfa856a16245ba165129e752278844648ba17d080c3ae0ef83ba0e286660a5843a04381661a691668cc89fa39b8f5a1c68036206a60e08084a610e8b2a18c8aa62a1881a8a2820298381da3c998de0a98f663da94e63819255129e1aa704a04e7c8a16e861a1b6129916d3dac57a40f950a182e572381860a46a4f6710e91665898f6615e98fe38196669e04f6763498be381a1aa704885e861471b804a0b682e9bce7bba0be1c684a666390a93d6c1663b5c6fa1c4950d39bc43a637800e3d68ed6206843a98382028a296663af874a9898e6e114a0993b5c43a637800e1c486fa45984421178b2a18c8aa663c881a080a28a5998ed67f6885e6e84f5b1be87126414f53023824a45aa4d93cdc19a50c4eff8408e768684ee71149f593afced63afa0893b5c4421179fed2d5cb563b584529e09d0a8074ed77dc9f5239d9f653b2e1e67f284528584ebf1149f6521ac41a21a4e4b4a1a1b938fc24e84b4e338649e5e116a03d388ccd62ea403700d90410c7c0360c7416b00d8169367c0366c84d8f00da3d90b4c0360b4498f00d898d2b0c0362b0426f00d826d361c0366964cff00d8cfd360c036a0d4d4b00d906d1cac0361ca4d3f00da81534ec0364b24d1700d92e1343c036a334d0700da785334c0364664c7f00d92512f4c0369554bcb00d8d3d2f1c0364064bc300da2812efc0368ba4bb700da3092eac0362f2405f00d805d2e6ce9a38e8e029dd8e7d2e3e64e5508c7a50c415731d81552e1c4429da4b578228d4a80a4b0b6cd9db60d49dd92c1c4622c19bee0ce9b812c1c36a0cf9f011d3c44a1d34a3b28e9e9a1129fed28ec4621149de926cc9b20db977526cddc20d59e3920ce0fe20c9e61268e22e7cf835684a424300d824125cc05a34348f72c188f60db83726fd48f76d89e51236e2a277047ab2369e621eaa041236c8da115846282248db7a6845e78348cf1149f5d1fbc05a8e347eb79b9eae1179e1919bc05a19b825d1f9c5f685547c31f095de79747c317685e27a447631d8a56a5a2478f4baa2291d3c36a6e7474304f81461ba47372fc807a0db8856491a8ad1bac0363344563158a11116ec8521be822116cc36a6e8454733a8545053c562053a4da012a909157c8ce6cb454733b969d14ac99a26b89be65c40f74139409015c0f601592290acc29e0a882321ba414b052825d015c27e01582b203d82960a89c2a4859e221a982728d891f9015c0f601592290acc0f648a40570ac805609c91f9015c05600c910a41f80f63df42b303d933e4ee852a4ee82b214992ee03d933e15193b21c28f363a687c2427903225c93a914ac74e1d087364a293023f9931d0acc2b24ee93b203d933e4bb829e0a8855e4df852a1cd86d64c7455f0a5829e1238bba2e790c914acb864ea42b30a782961238b2203d8bc22e7852a2a88e320ac97b644292de09c926d14acbba2e7852a2d942e30b885b9151c67a4ea452b2488d01123c48e5c4825d03dc05a097852a0a782a21b5878e2ee82962e785b2157854603d9e261138d067df478f1c486fa4ca46c32e7a53d16cc05a0978bba0a782962e78d065c4459f26f931d157c29e0a886d648840f7151852a016825e1be829e0a886d60a5805600c86c256e9e561f185ce03d907e764454714a805a09786fa0a7829601580320a89f7a77785b61739f8275987c61e3907e4a1452b4b6805a0978bba0a78b9e0a892fa341850733a9f7d04ec13a09743ef72d825d0f9cb8e5ee43d764b825d05bcad216741637fea1ad03dd28685c40530fb9899011c3e6a0083d500dc04600da71a49240472d488f600d9d4a2978b2a2ed8bbe)))) (q (q (q (ReplayFast.packedGroup 6 0x1598de2195886695f940d0a0c20e0a787421f1813e9128b1e0168b420a0855a13a84e632780fe4afa64e5bba13633a95c50a0c3aa12586da33382811efc29e04f81469128b1e0168b420948afe4668e622d981ca03f8a5629792d10a0da9a6a78d666a5420f0168052053820e1f18aae2a590aa2c88096023876a8b991061568281083c7d22cc814e016810e08386021d7c7be159420f2cc810e053805a159a48e327875e13b820d1d7c05aa4ba48e2748b320438c9e9608a5605385662c8a742280808e0948af625d831e083caae0168a320838429180cf1e6648f19083cf3a31d9439053c05a2ab848e42a81222c88096023930a8b9910610c8bb258b87ca043a32e37785d61ea8c76503405319987ca0168a3a3dd820e2c8814e1568aae3c98526199915e47d805209491062ef80968b98282180918613e8ba50a0c07e2ab84e60a08819180cc3e2ab8b524618f0e3569c8e5e58e9a06891ee20b875d014c05a28e8f7630f820e2c8814e1568b522ab8f261498b42023a7d247f8a02308811e3a5875e31d867e10a8c9e2aa8b6625e860245d903282b80511d7caae461943a723831a82b825a47b95c61d795b130fcc56442808e47f420f016915e3d4805a2ab814e1568b2247d820e0c7811a060a732290cc9e151cb8e10a420f2c8814e156805a2ab86660838bea4c290aa04884e608c824a02584328b982832ec8dde58b893a4af940d083cb22053855a0168a3a2ab8f262d4820e9cc8c9e57c8429083ca3a3dd805a0838cee33a998634b9975083c14e28e805a2ab855a1248b523dd8f261e19c8e0c6825a08386760a08fda422878234b93ed083cfd634b95c9053ca3a3dd805a2ab820e0538b229cc8d5e47d8f9a315876a10a8546723831a0968ba662784da58595fe29096012e9dffe86c844a7aa45473578cee33a8d6615199865ff980a4a0476b46d82324c2414f083805a28e8f761598c8a3218b422c88ba6053930a2bb8131053c5663218c8a2c88ba69cc839e2ab866647d8f9a3158c3e2d08c224409daa0538652788876a40f831930fcaaa2c88b662238b5202392ce53094ae30dd01e4f54ba798b82322ed9311083c05a28e8f7630d8b2294aa57a9c7820e441808e7438a010c6d31e859420f2ab866608391864bf420f94aa71e2ab8cce1258c22159839e199947240fa76e0c68c8e2e98c3a30f820e168983237b89a90c6cb422e5831a440802e16a9f7e5284c373848a3a98b8b520168aae3c98b2236082324c2842a31c8c35384c05a46d805a28e8aae3c9842a4578c723d48b5230d4a3b19987d110aca3a3844427478805904cccde10a81321094b9b2c48b994cdd1fa7bf53333e98c9d4cbe44a2ab532b012802e280532704482ce00ba37d4c8c36e774845276d531f4c784521129e794c7dde21189fcd1ecc1661f2476b51c87b2587876a60b492724990c32e5a27d19bc05a430866d4c6d6aa61153170409859433ccd290d805d164c5924334d275e29be6089805a345988e00a8d254c4d30a155413704d983a1234a071c386f2612499f281a4aa267530b094808e42a530739da1614c0d1f691c505305590514bee5c212352c3086a655080c20201641730d58171157c29e157493f35a893d219c3322194e633988059378cde24b052a701ea491481c29a4a949530a78951131c092131515b18fa6012f1e62e2f150fb0a88dda2ea4f2f4569205251cf2e25146470f486453f5d5b65d481025d1478b09ca05d142cfd6142878a43e52f344292ef0158d0d4b8c0024b884421149a814b8da661119aa94b6c3426dd4db34b68db14b7db121149b0d4b6d80a9b652d78bd818e4f452d3036805d4b3d1528b98e294b2df0284d869684752c76fb84526e24a972a592c677684627e552c7112845279152c31b496714acd2b254b86f254352b31c3870253c4ec73b199ea681845e67c4ec73b184561189a813b1daaa1169a65308e25e0009aaa11399f120ac82a3b18c2271a4ec73b18ece71949674ac89654aed2ba81e4d5734198ed166c93a355859a78852bf94589b24af8b060d6838276f52bf2c1a5166d083566cc52b74af92c24ad9b394b0c45a1179b454afdbc26d5845670252bb1189e094adc4626ec52b3295a3cd4abc3ce15b410b32d810a94952a704680ca0174e23296a7ad254cc3a38848e725488e5326cbfa32652978098d6680b528b0d79bbd49cca1238a526f0329841498c376498837277e526b21a8fdd499ce5e19852630df8375497d40a2b0525713a8c55494c27e54f524b33a8205491c0561d0524309f94a548cc1d6017522f335843148acc0e5de4ee748a8ee681684427f34ee71178ee548ae1667e8844680d521f8169ee612d9f69485ccd610b486f30382d920bd182180482721b8826365882d484d8d624d520f4a19abd482c922a4b4f53343910910ec43a3d4481b10e96650b6c43a0b6455f10e855d1b0c43a1b0475310e8819053c43a053404710e80450c7c43a1d4425f0c7825d18cc43a) (ReplayFast.packedGroup 6 0x1681260faa83a3da809247d91fe2ef8c7e0948b220ca43eb016932a01687ee0e187c619481260bda83a16a8b9690141271fb83861f1805a40e809a04986528da81ca63583535e181fd049c2f6016812624986d5049c05a40e83521fb83860bd805242381263dd91ea7df97c663f98fa3819845049c05a026829604991fe31f412701483523c981263738d59049c05a02691fe280804a04983ea47881fd0fac05a0bd80520faa0b290143eb04198a27f1a1da114a15d0d4c05a024835247f8c550d4cb520bd8b02024805a280804a2d482f69018b9616a832b46185750c6ca2a28b42f701482f6016402b6c5802a35242f7125817b2e4a405041c97a14a889656b4053014897a041817a0bd831a26689ae26e8a090c6c05225e810605e852a26689be4e487410bdc2f601481060168cea0c6417b05e860609a8af692c431b315925605e852a1d082a298b859e1b09f7d0bdc106014897a12a4107014897a1568f260418f7624289ae26e831a0bd832a9128b1e2d98a86550954a54e8b8e3808b1296c432b2c88b662aa95350bdc10601489ba26b897a0bd8fa6655431b0168cea46182f79129545041c55a041a6590abc9be26b9749041c3ea041805a081822233a971d05dc84205d8969041c05a2ab82f60ab810615687c6016a7620b591ba3328cc2148855692283190bdc1061f1805a20b8721014c0520ca8b9e016855a3a382f604187c62ab87420d4820699687be1c843530ca80520168aae301855a3a382f633881061f185263c98f760559ce603f83522e3a5150d4d43a50c8e3a2e38dc245f9126507942a39f94350cac352014805a5de8cc215581060b685222ab855a3a382f61f18526248892ea3d87760c688b63dda28e0ca435301680520cdccca5de431b1b08aae1d0a65a08188521c0948d0bdc05215680ae01642af156805a47e90fd055d32e01640af47e82ad014c3ea01484ea055855a31580ae99642834598afd036ca5629780d9074c2325bf8afd02bc05213a84ee041855a12487c602b81d226c883223b96b5074c7c6124855a041805213b84ea02b805a0748282118a12a7c088ee0d091710a0de3e7929e4623b8d660a041d301484ea0558c56981867e08840af016948e4af8b06377914602b9b420649c7d02bc6b2315805a1e180ae4869dd271d825a33a93fd02bc3526d29b5a6c2825a1868c2e02b82f64248779055c052055855a04b9431055c05213b810615687c601681d24cca8e21dd89a22fa846233aa44a0559e89074c05a04187c615680522d6831a4af8b5e3dd84ea0a78526074917220c807e1188cea048812e2b09e76722825a5b1431b3278dde912930a08c91450a0d17220c846279041d30a78c5e31e8c764af81222fa807e912a14a2b08ca2414996e2519959014c05a08481d21f1805a2a58106156828250c80529128a41074c05a084810615687c607483360c682832a5828203f88a610a89b20d59321151d31e3dc436b7238c32118865d0cdc05a156a8f60cd82830a08a950cde65a4808741074c7c60168a96041855a27581d2a3d817a99682835238b0619d8b0a0d4845277441d301691f61f18a96041855a315a65a91c81d252384521188b09084c33608484521189de5084dfe61129e8d074c2821d3844a16c4107084810613c84e615687c601685460748a969468c5699682061958cea0a0cfbe0da9e65074c5460848106139855a1f1805a074829a06c82820248f3d0a0e65a081865633a82811d3c65e06486776cd84526d5465f1d69c8d151c2123de431b315a659084c106139855a01682129128c9e0fa85450a0e1a27028382840421304187c63dda51a139855a016821232783ea2a5820e10a94326609029084c05a13c8c5613d84e615685268b282ca066c05a083819a660831a0969c8d066d69a29196c5041c05a2ab805a47ea33a13c8922156840e04187c601682129468faa996890a46594323e88949041c4f213d84e615687c6149805a19786762ab83f6912a28e03f8b8e0a0832a1d38866041819a1039b51219c922242432b2199431084e48609a82120ca486750e9426262941d19dc05a19d882f08187bf1c4822119dc4f2315465f139855a1f1805a3dd91fa195829a3cf865e963465708189e69b843eb15687ed0a0df9283f844a1039e41041c05a19d867e041a486088a44a8a391e69fc828250093e626293ed0a0c8fa0a0a2ce26a428355b8e02559410704194ee95494da8b38c564f6412f1f1820e9128f762c7805a04ba5f28ac93362488912332855a139910608c890a2d981da03fa11a3788b725be935a945412f08383aa8a387c604fa44a3dd8b1e0168b420a0812e15684961b68b922ec8cce38983ea33a989e6bb8e766c0412f0a0820e01685660c784e6195812e27a8ab609287bd04bc20e0a086560168566139831e9128c9e0a787c604f814603f92be04b8cd29d68a6629d87be0368bbd04bcf76083a44a3c9805a9ffa57e342812e5ba8cea2e646570168f76)) (q (ReplayFast.packedGroup 6 0x1109a71035d73648440af0e0927d014c04e016805202b8aae24887da43a8cc247e80d60b7843e679843a46587968aaa4d6049cdae35e8125055c04e1f240af01380ae1f24127264a04a1129e1502bc05a014804e25c80ae77b8156043933604940af013805a01499e610f897224887da24480d602b816604381d29818a2616e824a46b82069358e0636ba04d02bc04e016805202ba4d604be60631da659049cb8e93540d724c8aad031c1460954053123804f03580521f1805a04b804e05c812605680c6315a29a2978a7a066821207891fe56b807e3a441e38a68a7a0898b2e235a4163c19225066e8261b08741031cb46031819aa0986c22cb88d6051896e25a8f06298884210e8bd1031c5662d1811a0918ab2a4180c647d88420f88b2e235a41630e82d63c28c221c78935049c12e3de82f601680520b98172013812e03587c63c9832a0fa84063c28d46016832a159897a0498b2e05189223088f2e09280562f4a27607882e9049c1265c344073c88a768b6a55225d8fae28043eb016811a8378246a41857225691f6031a3963c8a77a39485ae0ba432b315a29a15c8a7e3c842f72b48afa09492ee2bc82e605c804e04b8f7a3c182f6046813e9ec42f73aa8afa2b48252023805a2808922087805a0bac20614188510b9c17204b8b01095c13e0174173014805a46d8d2601681220148f660138b4633791b608c9da20ea812e05ca0de091918a47d8b2e07f910505ce3669ec404f0168052056812e01391b697c90ca2cb8171013c05a014804e315815a04b80d61f189e6095836a36c8546013836a0968c5616e93d233a84c27ec4257016804e01691e6279872624e8c56088419b0668211013c04e3b8419b068836905ccee2275852a31591867478172876415b3de812f03580523dd815a04b4173096a2ed056c05a05685662c8a73205c91f6083876a30f998215182460da825a583819213084ce6e8839a7b44173271a28e24284ad056e82647ea3ca8a3412f3dd80d601487c63c9805a357825606688ea912804e315812e338a5f205c892224b93362a18aa246582e636c8ea60ba82f638d8b12380832a31c815a34c947d0cae1ee23e9ff696c84c258542f70bd9ff21129e9d0bdc7128ff42eb357832a0baa10686f8e7686942eb1368e36380a1aa31c947d0b9cd5e0b982ea1129cfe7409cee73d9cda73c989e38d8e0e1cd42eb7249c8a35e9c850b9dcba72c8d7a72b404f062804e1d0412f0358f760148256066813e9128b223578b42149805a31582e604b86da3a999d6671846267342e7151836a0968db23a98cea2e984da51f96162629601066c526016a82647fa7d206642572c8852601680260518f9aa09876a066cc3e0664173a098b1e2488b65049c206214a60676e8a9a476913e97540d71f1805a0bd87ee0ec902e03581264b19bdd049c05a01482f61fb83b21f1812623a902e0b980d60e181720959ba26e49b8e0ba94723648d6613380166e985724b742eb17891926ea425723a82e601683b20e1817230a83320959c0a6fe861a12d82ea024900241984aa90191922e59c1217b85be6ca9bce359821e07285a67038d3e82c4257016817230a87861149c2618684b61ae82ea40090961de82560969b1a0628b2e23598d618686ba12d8c2a0ba9002425877a0969b1a1df8eea4198ffa42ba39a23a9c3624d8bdaa3b9c5e32d840600187fa31c869105cdb826dc84526d940d71f182f61fb812623a902e0b983860ed83320a5805201680d605c845218185760fa9f36177819202985b27274577016845223a80aa0fa865612d85761a585e2464a221195c5de87445771e18575181c45223a9f0284584b663592c905cc0d61f182f61fb812623a902e0b983860168172840a0f27bd84b645ba0f62468d9283e417340b82f61f187ee04988ea0b983860cc829601481720fa9f0e17781920299c9a16cc742091417323a805a02a85de635805a1e1a15a18681724009192419a18639d8691035c7c60bd87ee04988ea40b82e60e1805a0359f827b19fa202a81723fe98d642b9d8a7e940d7016902e0bd87c61fb812623a82e60e180d67e59ec216c8d927e345b37e1891a7e2916e49684ce7e6857272940d740b82f61f187ee04988ea0b9833216c80aa03581ae7f1891a7f085df2179d8a01ba91516cd02e0bd87c61fb812623a82e60e18332016878663591927b29ed676285e239da5cd035c05a1e18c2a02a861a9a080d63fe85de17890ae6359d8a75a903a7f742e70e183b20ed833201687863b2859e0b99fee7eb9ece7e4861a16c83461a184ce134906272c9ff242b85727f899f66359fd516cc5e24649ff50b9c05a1e185b283f9f1618680aa12d82e60d180923fe900242b90666358e6e464869285e8bce86a806e382880116cc05a1e1845284d9f4612d83461789192895459f7149c061149b9d15dc4b60d1c0aa18686860d182e512ac7861a143eb6358059035c61a03581710cae16e4c1a0f1049d02e0bd8296) (ReplayFast.packedGroup 6 0x5389a24598f662be8ad24ad875e4c2814633490122ed819a2468949066cc1e1288c9d053c05a014802a01392b6141814e996805200a804e01692b6059850600a805a048801e066414f0138122007805a0538166066d5c210c416714e83ea37787aa0dc9e123599e15053c0da013801e0169432570814e20684a23778b8e1ea402b0558166141804e014875e016819a043869a08098d600a9b160268a5e0c686323e4a381059c156059819b01691a614187ea0b3416705586660a9805a3c9810e059869a0808426635819a4648b961d49786076a27e2a195c2968a6060818e969848e061c4860a46394e1230d9c211799ad1f2df62114a03d141c04e14187c9177c8c2177450701380521238092016850608c82020444507013805212389ee01680920948b2a14149ef016824a469810e1a6820207d8b25110c4426e849d326c8ebe11784523649f6126cc9b23688ec126ce18e365a03d26ac1b68114993811a1a235fa1b1258cb562308a3e2e18efd177e782177a099230e782117844280045df1149f71014c97249185de01447a309d9575014d02e01445df1e8a2b2177a5a23de804e8ac85de25c89321f289225709c2e96881da332a5f224b805a9c78fa62d991ba6df810e03f8e2246888c214e8b8e3e89cc5230c10e50e937250c47eb1fa8b922cb910620647eb024805a0668c1638785051e8c97224c91068ac463b42f82cd177d02e007c7ea048801e376804e01698f66828ec61e8a32e23081ca211a5fe093808e1b487ca18e86da34e85de1d9915a2109ee1230c01e376a32e78082511e8c04e016801e1fa98f63b19a0a1e882a2051805a04883222cf8b2e072884697f824a01786d21f2863a18da47e685915a1a68a12242896246ca65a32691411fac2a2013848e014874225c401f0a8801e25c87ea1d080511fac05a00786ce1fa89722cba5e2016801e1b389722cb81ca09447eb00789722cb805a27a88c201486ce1fa914e294896f8ac86d245a48c325c8b2e2d382266f989128cd8a251fac92e25c46cf2be8ae22bb8ad61b391c11d9e32e09481ca97840371fa9c95007c05a013848e048876600780da26880362cb918500dc05a0a8896e00d9249007c05a013876600787e91d9c05a0139c96123812268288c2036876626885623138991268ceb2459496f0169a0a123856225b91051d9cad22cb932a2faa7361508f224108765230c05a0139c96007cec6682848e0a88de20078b2a00d85621b388c29c7899308889ee08145633ed8562206401f013848e378805a25b8f7a2c88252441801e206496f3b19a0a072808e092824e5e6919a4ad894b06b8455251c5fa17f9e651fac7ea118845a81344b312c8819225d9522258d9635ca1e9225c896879493709f9419249c0564974383945836e0e048fb2b38b2e62848e36fa9bae6d048c70f1897d225cd7e87d40db3dd80d9219cd9e2b0485308c8b2e36148330f2897d20bcf5e2e047a32cb87a11f4e5a242947c733492651cac72a8ad450f02d80be143922e14747a733486611e5cf6e3d0477f94187391ddcbee2fca219172cf6254a45c31709e7e1729e29170c5f6170a0d51dcc7726d19b5e1729b3d1dcc7726f685f66f3477317085d2704476b6b29ad23599acd1d7c2960a7848d177c8c62bf45bf17785bd1d6c9222ab474f5889316613445738c92ba11784567a340272ca802607e871d05ac16a9fa805d1c7d4b6094469f6fc95491a2c16a238468702491fd19dcfbe19d84621129ba119fc772651465f4839a0e1189af9195dcf672692de45b9ced181ddca1189f3d0d6c35a76d46032f08f1117bc91a43945e31789ece0cf9b9d178c3720d09b65177c5de7ca833e70845df0dc92d916fde76771835a6d245bb4438ba515dd06a1a743830d583826cc44c30138569045c1162c784c224880da15a89c68ae860215d8afa3ac8eaa4ac80da0ea84f62cca42e0948a5e16e821e49945bb38a86a633d9f9e83ca10a1e9985515dcf16296923d157e1a21a5a17d130d1be045e92e18080da15a8d4e56740dba13805a15d80da130a84e016820e157811601f809602392b68b9810e16ce48e3cd455fa138b320438602036875e016411703684c201690aa12340db157a84e036819a8ae8b1e1308cae01681161808b3290b8b6e1519a62043a8b20daa30610a455f036819a130805a123855ea3c419b0248199036d1be2718b9e8ae8b1e130a84e32b805a2d287d604586022cca42e69883e60438a4e2968a5e13d97ce03f80da16c842a151a3060da45b32cc810e01680924698bd115dc42602485070438111136cf36133c82a414859d130d20a25c44b71c498e50b8c2e254044af80e9bb281086967b644ab1c286ee54344074be83eb3358cbe123432b05587d10bdc0b601742eb2bb86ca2ef42e727aa3fa4b842570959af90b7c13a01740670198689095c45e6a341e34a481e27ae8e7a7a841e339d8e727a941d34a1a1c5066ce6e01641735a587da369a4d5056c002))) (q (q (ReplayFast.packedGroup 6 0x2fc807e9d386462128d6286d89469628075008c08a799a102008835e0db833a03ee046868976e7c640230228ae6702a10216480b67998022767805601ca29e03e82be2fca17e226a50903ecae6702808a7999d9e01c85923fa8fca0bd81be76740230228ae670280b67998d1a020861286881ee3f78666123810a0f380fa25f889a00846672b99c0a022a1923468666362a045199c10a13a92ad07bc6128688ae6702808a8409e66106866607b9f1a15fa165199e386106808a3469fb2123810a5db83ce7c6897ea29461335ea191164de6643185e60159d9e07282f5148c46a7ec44d712fa6964018fba02a89ba039440345882ba8689aea85f43a30e8a101069c1a6864408b02283fe811408b73e9e666aa9aae0379c0a01f808a11a9fb210090168d38f9e148a19216484d67c686129ef83a286888928408bde85f836e01ea279164c3320e68591135c4d60d088ee86845230379c0a022846a7ec9cfa1008d7a86883ce405a34e346810a01f9e666aa9aae15b8522311a6ba9ef888622a889a190a17e35892fe4a945233468521022cd1a0379c0a042897e02283cea38410b013863286e83ce227a1a1022c0de7029cfa799828641e897e231a1a20cc839a8408bde3099f1a1358ffa8e686662fa932a47d9fb20228cb6042a17e1ac87e201e911e7618dc616a90c5199c33273e9f1a1358ffa42ba10279988ea246a17e01e87fa4d79d8621289fa179a37276740df0379cfa0649c0918cc04e23f8e49182c97e175c04e0738e4916cc89a54c45931359f1915cc37e0d8a1a241b9e65159c89e3698d5e271a191158c9f210f829e3328ba9143de96867844a7fa41133e18f325a5406f024902e464811221f8e6e635833286aa1a22e48b962f3a17a14383ae607838683f9c067c5806e14ec19273d406f01b81ae863853a42e87e247f8fe615c88ea7eba1a68a1880232c84be76691569a58dfa3728df2400a0be419868e89f453b02a900a0649cf63f985727eba676869450f21f854281042d32fe82d243e86dd141c01e3e34353023824a09395c284681ca0d441332b58aee08c8131133deb6118a26d09ed5a65ec900e09e43830e084cd136d26223844cf94584ce3b79b41133c3724a344b768b8b368af42f701f811a0bd44b308da65d128ddf236a87dd026c09a898a25a35ca091125c05a98e409b3d2a09e3598d968284013026801110ce03e4aaa049109cb9e2ee8d021d743231e1924252e431b246809642a42cf04e8d061c742ab71194a50a9cf5a10b420f3018335079c73e5b341cf01681ce15094be01681e6901820e007a92e27182820c6a48e0738b3203694c63ce94c252a8cea262987e89c41cf073805a0a986fa1c4801e2cc82aa1aa8e2a007a5822978b222cc81e6016950e44182323799d0e97885922f1876640442ab0c68321073c1ce0078b3204382aa38a9e210aac01e2cc810e2c8876637683210a9c01e2cc81e6016a4060a082a60c6832204382aa0b3432301681e6901801e78891520238a350c6c01e29242cf016820e16c88fe19d42ab0168a32036a2ba03f8c9e133842a136869e3ca90510a9c28201681e690182a60078b3201583aa38a82ce20684963a084e60ca82aa2c7a2ba90b8c9e6df8c5a3798ba90b3c32a336801e2cc805a0a081e690182a62d0810e159842213982aa2c7a42e1588e226df42ab016820e2fa85b26609c090a9c01e1f541e707981cf01691e207382c9079c1e60a0c9720078b1e016875a2db41e700782822cc8b2238a81e630742832cc8b222daa5122db41e70078b322da8c9e073c10e0ca419b891a23a365a085059c4b660f870261741570559c1e872885e87541570559c1a218a1cd055c85a2ce40f30078f81018c07aa2b40533ed828100ada0a3b18321007c05a01380521d785060188156048807e2fa8b2e00a801e6828ec639883222cf80f203f80be143a44a441820603fa44a99681e6059a4a60aa871222988da278416703fa44a0884157018805201381560ee807e14181220169a0a007810e27a875e2fa8b2e1b6816696887d21438bbd059c05a14180620558bea01f810e1a68f7a912890a3b68aa224697425e1414f6bca8fa69e8d666a240630188506014804e00a81220168ec6682801e1d7814e02390aa0c8824e0928e621f48afe4598eb63a08d0678b8e1a059a71e3de4167246890a3de414f018804e00a801e05387b20b892e6043414f018804e00a801e141814e17587b1053c4b201640631418052013802a048805a4ad801e1d7814e0668b3e018808e02581ce17580360c682a62068ca637781661ea94324a696f22f58c7231881aa27f8df29d58cee44842a78e08d15073c04e053850600a801e0148122066875e2cf808e3a2804e053850600a801e0148122066875e01681ce206876e58b419b016866e3d981cd053c19a1418052013802a048805a05391663ada57638a8bfa1ea805a04b860e02390aa2ff8b8d066c1561aa805a00a80520138506048801e) (ReplayFast.packedGroup 6 0x16816204b81ce0a283aa0ca82822cb8b2a043831e0419186891428301681ce08081620a2812e0489a120ad829e44186da34384ea0818cea89181a2751416307382b604b829e080805a25c820e0cd8b2e1d08c0a44189120d486d2593822104bc3120a082b608c86e23ac8876080831225c8b2e01682b608c832a47991061b88ade2ba91ae1b0874205886d689f869a04b4313080805a28c831207382b50c4c9e63d1428b0d7828a0c49e710a2c28a240435f00e828a82743437218462747420308087ed095c256483433b6a49ac61179afd091c24672f4203007a636016820205ec12205e842d080c2021b5832a1a68339080c2020ca433b01698d63e493260438b2a66d8a2e4308e6d0c4c45a00842f34c687121be98fd0adc01e0ad805a0bc870200342f30ad805a003871252842b7543801e01694c21be800d010e472a3d80422b042a30a884426f042a3114845e6e1429333a8021026c4a2026428b1178a89091dcca1149ca106fdb9a7f841b38639fe21129e89069c8de75e40fb04f814649740df248848d036c2360a6920631f40b302c84de76440b302c9d5a1719e2902cc5f239340871b3896d01dc3fa7b6404f0078f7d008c04e81183fe008a1b202180da013895e44689da23a884a01d9e661239dce2538186410891a16080dd01dc02286ca3be021802286c80da446804e2469dce7c6811a811a1667ec849a25788ea1d780761579c0a12c82f501dc086008a1b2013a04602c8075036c04e81183fe013875e3d48086008a1b2257804e811811a9978075021c1be013c02286c8086016804e392a1baa4b80da92380fa73e8192702863240883ce156856686840fb13ea8ed037d2ea85f40630eb8061022c22a0174087008a1b20ea9fb20219f1a0a28526022897e0cc80de73e81a206484ba702907a01f88c60ec856a868a1027998c2a2f7a1663f4825a1e6861a3fe9002425877a1e083f27df86c63ba82a22cf927a4478e4203e8f2636ea40a3bc40fb1e5a1b9037c08a008907686c408b0219f1a008a1b20229c0a037a1920689cfa069a1a230a847e7998bde13e80fa02d82463e6807e15b83c684085928bf8ff242681b285f849e840a1a286481a273e807e32089be3bfa1b63049086940a7326f9866906cc9ae1cd41a713e92ad03ec33215b40df11f9e66008a1b20ea9fb20379cfa03e80fe229889286897ee85f40fb79983320f18b7e2dda1023f792fe17982ba767a17e2248a19037c0b613e895e3e6408b008a1b26aa9aae06b81928649cfa052911a467a4fa9234087008a1b24a89c0a0219dce0374087008a1b24a88ae67024023008a192021808a06b9c09021e04618780230089c0a03e81aa811402303e8d1a00880860f08991021c08602d80fa346a0e2264408703e8292008a0460219f1a0e481a5021dcfa8119fb232d80860088c2e06ca4210a4c02211c802203ea04606cd09e069cd7e86840fb00880fa11981a670283b218c897d069c5d600880fa06984ea03741a715a846503edfb2008829200880920229c0a0ed83867c684be0649cfa046847e280807223a855d022c0220ec8089021c0860cc829200840870cc80228118086702837e15ca1a211c91d1021c022811808673e833206c80fe7c6834e86888a606940870088086702833203ea0460a4c60a11f40fb0cc837e5efa1a1021c0220cc8086472408b18c806325f847d008de66022802201880fa70280b60cc9aaa6aba0e286883420db83a27c640fb0dc83620cf80f9018c0620a4808a1d7a04606a9c0a0bd82362ac42930ad8062123a0461d780220229e6634684fe1029f1a85981aa70282f608d82923fe8fe20aea17e6ba89910a4e0461e781aa7028c2e0168d1a0a482f2840831256a83d226443131d594f10adc08a018848e811875e008807602d82f62fa807e08da66607bc9c2940407706a9c09018c0760189c0a008808a7998d1a07b805a100846a3f78ff27ec909a21a9f1a0a680ca5db90b28688bde309856e0e5889e86e82b63208f8e840805a272a69e54542b7046884a217a17e24680962088d5627741ef175856901dde660189c0a01a8022022828612484f213a9f1a7ec8c2e9a58cb60468ffa3f8840201ca17e1f88bf244782be371805617580764bf897e84083e243185e62fe9d9e023a27e211a32e042ccd20c48bc501dde661248062702808a13c9f1a9a58ffa3f88022100807217590063ee807686e8d7620ca1a101de17e02a806a0138832868885e0394073246809647f406302280b6008806286883ce838406302280728408592346810a0089e6601d897e0e6a1667c6857e046807e2808ffa2468fe2018a17d01dde662f7808a01ca1021648d1a04282b63f7807615b839a7c6886a148407713c84ea7c6886a7ec4073346810a008808a799a8d20f188c6767807215b84f213a9f1a7ec886a23b8fde8f1a1a1008c08a3468ae6702802206f83c601da8e106fc9aa8644077799a8d2767807204288c66aa9aae16ca17e)) (q (ReplayFast.packedGroup 6 0x4669042268815e013a05107cddfe75b81f217385fe804a37600d41f375b9dfe01a848e008a72a3f78fea1068fca07ca89a9d4a0122fe8dda254a04a9a584d283b44c74ad9eda02a834a0089dfe2f981b6123831a80e884a33b806a0dee9161fe42c72738391035cada035423b6ec84466e3422f08e9555014c12208b8051039c49215a406f03982c5018c00611f80921d6802233a856a12480620a5806e0de891a04f84c60ea8ac21c68656064825a6f7879a15644fb3c180f1131c06e001847e1d6802214e82c50dec47e1d6802215a876e11f8cea33b82c609c853a47c969d01bc00611f856a12484fa1318072008806e039cd667039f1e45ba181001c53e0de8472122802211686626eca0427b69f5602a8c2a32ca42272f807644a8ffa401a39a3eea6b6001814a467884a039466314f837a122802236581aa701453f0de81de024854213191fe01c802223a845a12b904201d445b227a04a365a1a50fddbb20fda0410dec3de010435f38a871e85543572f289750c7cf22198879d0abc2ae3688d6e81242af80f8d7286541a370081a26c441b706d8779010c0420ab814a1aa853e6ec81ae80f891a80e8392912837e327885e81042af0ab80220c7834f0d386450c7c0420d782ae0089186153814204e831e089906a0d583790c7c2720c7437b1a084590d7c29a0a58fc216092010d5c56e08d925d0d3cce6187431f4ff8ce64fa40ff1ec942d010e47202f831e0d780421758721010c0fe01fa8ba010805a912930291c80be0c7a8f60d7847e0de8356175834d0dee0420679cf50d5c37a0d59ed90d3e0fe807834e7bd435f0d780fd1bae44a242a23514ecd66703840f0649cfd0b1c53a70142af0ab88da0b181dd0fdc85e80e42c7236840e91c80fe02f831e0b1835f22988aaa2e807e010a3ce016431fa2e807e01082650abc2ae236840ea3d862a0fd83490abe8f60aba3fa24b809630292f609989ea2d382268f542af236811a0ab89222ab814210986ea099c2660c742af236835e0df88b62fd82ae052853e1dee03e06b9bb10abc35e0df88b60ab88b220e8c910abcaaa0ab87b21dea03d236c6aa121435f0d781b706d81aa70048cf83da0fa215a0fd231e03e810885680e422f08b809208c90a1227cd72359a041221e03a233a0711cec73a3b9484f03ca1e10d9c8b60d9837d20dc1663b58a0520cdcde0649be1200cb422b28e3d03ac0ea0df47ef0138b311fac8360df47df08c90ca05289411f5c0f200344a333a84a11efcaaa0df427ba28837d007c01e09e40630078061044c01e044467f007867d0aac01e0aa47b300789351eac01e20c416700781651dfc01e1df45770078575172c01e172474f007874d1a0c01e1a0453f007853d1d8c01e1d8473300787311e7c01e31247970078cf51e1c01e26144cb00784c91e0c01e5ce477b00797311dbc01e3ec475700795d91cec01e1ce4753007a0c51cfc01e3e24737007a9111cac01e41d471f00798551bec01e44446df0079a011b6c01e5d546d300792791b3c01e49d46c700793511abc01e4d346ab007897d15bc01e15b456b00785691a9c01e61346a300796751a7c01e645469b00798511a3c01e5474673007967919bc01e62b466b007991d199c01e64f465f0079919191c01e54646330079529187c01e54b46130079525182c01e53c45d700786ad171c01e65145b300797f5164c01e5f9457b00797c915cc01e51e45670079681157c01e57e455b0079685149c01e5a245230079621142c01e4f844df0079861135c01e5fe44bf00780ba0348a9d12ee77e89341332b8813112cd8d612342cf2ca82cd126c49a0c8c32210b44a31c38021126c42ea579c45119c87e123442f00794a5100c8b60df43ff39686490fce44a0df43c3235a56e0df436300783610dbcaae1c3836d0ebc13a1ba437f0df84023d483f10dfc3ae0df82b24c343af10b83fe0eb83c21bd95450ffc3ae19c95410f0c4020f0953e44286b210b83fe117908e82a857a52a445f00786a5116c01e1a9a01d110c13a04d440310093e510bc3fe534440309c83ad0dfc37e55243ff0df954a0eb82728d893e50feccea1c3875a008437f00795460fc8eea3df8b320eb954209c837d0a4c14a24882910fcd2520eb43c309f83af00795150e8c70200842df05082dd0e4c01e3e3800d0dfce463d5953a4f98e0244281da1428ef6552a2e28d891aa3a194d10dbccf200843632c795d90d7e03e6ec885a80e435308c884d0cac72a49741d376985fe07442830a082010c7c01e50643132ef92310adc502123428317d85f276c42037ae9e7217e9d61073c01e1a841637e984d67c3412f2d289823c4a3d22f0410f0078cb9016e63a007c01e04b805a07382b6043816210787d6415a2be21d416304381ce0ad812e016887693fa2be07aa5a2394a426485410f073820201681621978202016816204b81ce0a283aa0ad829e0a0810e4418d0e0818cea1ef8021043c12e0ca805a2ca88fa043831d0a0c202) (ReplayFast.packedGroup 6 0xc3c8562189bb50b8c8b60b8837d0bdc85621780090b8e0766ef885a81b42c71f6a4d621588c65d39e050afc7a24fc428f88e885e88441f307c8051080c91a8f841d78969c66217a22506bdfe288b845286341a301481a216781ae21684527f541d31bc8051070c7ca4e841b7272837d067c5c285b9e56174a0b5041c41200640f71df8109016c10e14187961ee835d012c10e0808282074403f06a8192734402f3c88f1a2968a7614186ea7bf401f5938499006cba22ee8bb2123802e0fa801a0128cc214582de27d8cc6007811233f803e2bf8b2201681b62e88bba2ec848e00b83ea0068cc214582de27d8cc6007811233f803e0508e3e16880f5033dd2a067a08500fcb422d2a2921b6a67e0438106213401b00b8bba2e88bb21238cfe2e480ce092824e06d801a27d803e2d3a3d5006c1c206d8bba2e88bb2123802e33f814204e8cc60fa816a481852a2758019070c48e3318cc220080cd06dc3ea14640cf03381b62ee802e2b5814204e8d4a09841b70338b2200b849500fc03e27da6662d1a3d5033c02e04e8bba2e88bb21238cfe0078cc60fa825208a82260d481b614180cd06dc02e2ee8ba22ec848e33f801e2d4845e0b88752046dc461d3404b01f85162ef402f12383ea2ee802e012807e1458b1a017404b04483ea046402f1238cc23318b922e885626798e3e2ee803e012802e2f48a01044c48e3308555033c10e05082de05a8516275852a713810e275852a01ac1aa821401f2e88b9200782322f1401f2ec8ba22e48bba36381d60078b2e0528756044401f0fa851a2ee848e2ab825e050813a3308cc60fa8bb2007851689a82f699f8bbe38fa3d2768906a0c48b229fca7b61668221007cb921238aae05081d62ec8ba22ee8d8e3308cc60fa9be600782de1a29206033801a652852a2aa86e9006c1b61238cc233183ea00281aa69d9a7281f9f627829ede38f806a0cf9e4e21a9d720068fc6070401f00f822a9998b46259a56e768810e03c87d656b90e282187b60078645046c83604641d712383ea2ee875a8a48142097851a1448bb22e88b922ee8d8e3308cc60c392062ef89f67688e3e2bfa7f20758b2218d80f2166849902bc4da02b83764a29b510a1c10e141828908ec0f221d8289085c2321b941f36e68452710a20906bdc52216a215068c8622159c361149b95058c792096855d055c156100410b04287621cc410b3ab84161cc40e7116802101bcc42822406381a885e81d4053014806e06896060d986aa0e18332018406f014806e03984f615a40e704280e5054c1ae19d410b014806e0ea82d619d872a07c40e706883661d681a201480e601b83aa008867610a821645b9e5a1139fa501bc052046810a01b84ea15a410b014811a139856901bc052068810a0d980e61d68022068806d042c11a048829e06880521aa83320f2839e0549bfe6d19c0e6f79b7201e8bf215a84ea6c49d8617985ea16d9b2a7049bce0238bfa97f88460928109054c05204681a215a84ea103856a13a81520649c81054c6aa0cc83ca0e7856a12484ea0c6875a0088122058a6963fe8fe29ca819267399d2736815217a85b60239d027358a020938846241a4c9058c192726415301a9cee7269cda71b8bf29a585e6668411b06880520a382860469c0e86081522fc806a1aa8aae0cc839e23a89227c7a19602a885a0de4153068834a0a1411b0a1828e068811a0d281a26ff807a2fc99b266b80521aa8aae0cc83ca0e789326f79b7246e8cc210e9b2a17982be3f7841a15f9bf9046c2860a381a201482c60d9811a01a86aa15a83320f2839e1248aae23a823a05485e685d9f122fc80aa99ba44ea2a415301a823a179816201a8bf22168d99046c28606882c60d98bf605481ae6a99aa273c9d96046808e280893209291dd054c1520c642c71d682870a381a2014802219d85ba1139fa60b19fbe13081f212486aa0cc87e2008844e2f98caa0a184f208580aa45b8c2e99b842a3fe87aa3f8911e2a58dc65e98e1a7ee42c735a80210a3de6a7778cb60689e5a0b180222f8836a0149b461aa839e0858c2e1f8828e0cc80aa15a849299b8ffa4478dc640090660f28a96151861a1e683461a48df63869e6d0dac2c60088d6610a42c70b19b450d2c75a0d942c706b875a79742c31ac821d08ee0fa83da1060b09ef5068c05208e856a24682c613a81a20c6c1ae0649cf10b1d8d608e8077246807619d81ae084423b635809647f90aa01d867607cc1920da415f008a8e20ea8212364842904acaea2b78afa477407724b8aad01cc8ba0df405306d875a077854204a8076057805247180720fd837e06d82c61a1407306d8072077415f69981aa23040771509a69014c12a008805208e81de06a887e04a868623a81b601c8076057405304a809206d81224458b2e014823246689a23d1804e832415f15084ad04ad2b606a848e05781de04a9be6406415f06d848e0c684c60df83f64ad9eda0d281226828ec600881f2023824a09381de))))) (q (q (q (ReplayFast.packedGroup 6 0x302836e10d830627aa3d6089818a07786f61134007009840e0038b2290b813a06d835e2d084c212b806a02a813600180ca1e48895032c40635783e608c8f067688201001c62a00140ab2b28026003840e06d835e130844612b806a4bc904a00f92d6062854e09c93ee4f498aa34d90f274c9b1e7249cfe40983721e480aa138403f2c8a42e04e8b426448d5e66a88e60ea87de3c28f060db8a822bf825e0d4832e7df400f05a80fe00f8026125843a27a8446103806a00380ca015845e097810e2758b460c68a821cf8e56389964d032c00e04e8026103844600f84da27a8056117849a088873e263400f009803e12584ae01a84c22758b468b583e2136843a27a8446103800e2bd822a0928bbe481a33e03494ce0c28a823748356399400f009803e12584ae01a84c22758b468b583e204e8b2a13689ea0418446103800e25580ca4818afe341817e082904e648864e49b400f009803e12584ae01a84c28b5840e1118b2a0b382525338fce1e58506003403f0c5814a38a803e043897a01a87f208b82be1138b0e339802216590d64348ff644ca61e0cf8a0e7ab85f252e433f1138e0e52e432f339844d0c5c02608084162e783ad00fc5068fe848600984da27a83162d18916302810605a810e13084ae01a847a2ca803e446832e481822a8f5432f0f7924e7dda0926f19e1e7baa0a249a91610c5c916275403f043803d041c10611a8026130806a12b816a0c583de03f431700984ae041810e13f850600f43078fe848d041c10605a855203f410701a891a041848e3028d010aacc0a979419f1789b360d69de905ac332043802613084ae01a850617588f5046c642073410b1758381003c10e0039e521768499039caf608a8169009c0260528b79038c5f612640270388c0a24583161468aa200940e30388c12025857d038c0e2025814a14540e30528aa278d809e0c58b96039862239a81f6015806a17b813a2cc886603889e601340e3015836e16a80e2154811a24e845e0e587c6042819d046cf262d48119038c58617580e2788940d039c06a24680961458aa20c58c1278d8b32092875e04e8d0607d89ea2e59aea2c88622219830681580e60cb82aa0f59e2e12a85d60cf432f16180be38b80a20f6430724680961fb85150aac44e0aa832e06a924e1dc8306169432f1c286060d3a099065c63610c8dae362a1a500fc03e0cb40a3397845d01ac0a214180a201a847e122814a026819a4468195066c10e0d286620664197028810e01a848a05284be065802211c866298fa245065cd96368a23a74ea63e0659c5912fc0a2043847e052803a198a08698f803e6f1447311c81967198daa71444737518daa74b444f9cb861d028c06a04e847e122814a3ae8c1a02883160e792f68ea829611ca63e03a844e1868b62158804d11cc14a30680a20c585b6306a3aa0cc80a24bd814a3ae8316122847e01a866611c839e0a584462cc804e0b384be8c78dfe3c28f0239782162258796117836e1ad8c51199c34a001c0e60019dce077406b30680a20528316130a12616d847e04385060e4866201a8015198c9ae26f986e65f870a1a7465f6b99a923629b0512ac7ae12a842d038cc7a0389bd670186be6e7465714188bd18fcc0a5de463710ca18e35fa195144c9ba14445db17687e50a3c28e100461b11787968084367853a142359a151055c1560d9460b05289ba11546073b385f678445e77489d1a3599d1d0abc2ae00841f3102836d06fc68e34d8571055c40205589ba17081bd06bc36e06b878a1d341af1bf86ee199855a040865d068c1a207c81ad045c1163d1428f26e828d174c5d21c387121a645d319a870662045cf043807226e8b7a0a344ab0db84aa1bf861d171c75603c45c31ae85bb279836d0d8c36203c459314d859116dcb221ef8b65168d0da0db427b0d78279167c7be0d78b65158ce5e2d290cd0ddc8d6158436f543860a0dd94fa0db859d0ddd2221d08375167c60a3d79222542827e541814a53e81023d493dd166c836014457f052831515de62e3d445631fa8969057c15e0d2402b40d80290bacae20ba43430d09cf112fc21a12f44cf133a1c1021c08611e454733889d1079c1e6171453f1819f1114ec23e15d43730dc9d11035cac6035412b2b481290dbc8ea0db411310881110a2c10e0a242a30a88051069cb2e069415b0569aa1090e62e0904203025820112dc1ea12d40332f78775009c032009452b21289d9146c84a207451721288210dfc8ae0df451322c837d136c8120df44c7270837d130c88e0df44af224837d125c8060df445b220837d113c87a0df444721c837d03bc0ee0df443b203837d10ac80a0df4417205837d104c89a0df440f222837d0fac8a20df439f2a9837d0dec83e0df43772af86090a3c28e713436b3188d2a36d435f273837d0d2c9b2008434709c84c90cfe1464a58d72365a1390c6c63e8d743130428ee50c3cebe008a0421119fad0b8c54290a406322d837e0b8830e0189bb9) (ReplayFast.packedGroup 6 0x1aca2b102ec1ea0db40b32ed836d026c4220db406f3ac836d016c2320db4047a14a1ad00ac14603d89221d7802a2cf8046248836e03f844d011c14603d892200a8232011806e0268b420d789c6161a90e0e383ba02e92c20168eb2968a35a685405b15d8b4201680b102ec0b624780f600a8a6602e832614740b3150a90e4b080b200f405b1508b5e01640b36a08cea02c9a6d026c23202680ba1be8232026810e24880f60329a1603c8339032c10e24880f603c825502eca66032409b03d89223ac80da3ac8ade2ba810e011806e4278232051813e03d89221d7891e00a8de202e84c603c8542026a0668278186140832633a80aa1e980b102ec02a03d892204f8146011806e02e80d212789b63ac8de23ad838e0ee86529f0851d034cade2ba814600f40bb3ac8de2043909e1d78a5a0fa85860e387a603c852a150809a257a06682780aa33a80b101bc04608c814603d8922241891e0379a0a3b19a169328eb201b823a3ac80f600a81122718586a4380be02d80ba1478d5290790121178301011c23224880f60119a0a3b19a163ac823a15d804e034406f03d835e08e404705180f6248875e00a8b3e21f8045016cf46046a09d011c06e03d89221d7891e00a82ca011838a042404708c825204f82ca01182fa0bf8d06016406f248891a03d806e0d7410b24780f6248891a00a849201b835e042406f150806e046ccea113410b0438232094903a141813103dc02a12486aa03d8296019838660783b6246891e248810603e811a08c810a094903a04c86de03c8eb2685413301488ea1138ceaa14882a88986967d3411b014836e045c70211340fb08d80f9042c57611380f608c8b420199a163ac835e0418922246981e1aa83b633a804e07540f724880f60418a3201389e60db80fe491844d041cf26045810d03fccea0e840f703f80f61b7802a13b804e08c802a10789a25748a6668540ff0db802a495844e1c0829103dc02a49580d3113849a1c4829100ac56a00a80d2024802b037812200a40d305e973603480524b8854203d870e074836e08c80fe1149a326858eb203689c6357989e7db40ff15092e26a19a163ac80da2718d5e627a09503dc0d24b8805203d80fe2d09a1608c816503fc10e141874903dc91a22180d20a8805203d835e271885e15c868e0598aba3ac8f4503dc10e1d280f213e8eb20db8ee61c085c216c9f6e7da84d23599ebe471830d036c10e03c8749034cb2e04f892200a80d22bb92e20a98251034c92204f802a42780d202680da0d78505036c146248875ea4380ba03080d203680f604f8ac200a909e026891a2cb85860ee80fe094823204c836e0c4873a397914a11382ea28b85de1c08b5e12982bd03fc13e00a82a604f802a40e824a248809a2418b2e258844e9818b5e43b854233a83fa1e1a09503dc4c69f3a90d036c14607ba89d034c13e00a80d24278922485830e036895ea2740db248813e485875e0518ac2036835e2718c721508ea609140db04f921624882061508cea0a4824648781623b940d30e380be18e40cb29c9a1500ac02a03740071ef800502bda2e0db40ab08f9a4e09b409f1aca05e14886fe156403f1b2a90d009c002242400f3e885e5001c10e195400301a802610384ae11184c2003835e06d800600f80aa2d6800204e80ae027875e123814e1108096102832a099904678b8bbe0b7825222581c643b879d027c006154800e000813a099910a08d809e24940af000800602b855247c826502bc06a001803e034800e000802613084ae1d783de3d48265000c03e001802613084ae01a800202b836e03280d313d82b5032d14216085be13b86ba06740af00080260cc803e00184c212b806a102848e13d8109000c06a00984c212b800216f800e02a80022d6800602b8a6a29989f22ba8aee09883ee094821e0c740af00984ae130800e01a80020e083320018b42111840e02b840a1b5831a07340af16091420db86ba11a819d000c332003803e0098b42130844612b840e01a8002053811a02b40030cc803e001802613084e60328aea2bb876a00086e20db86ba01040cb003800601a84f20cc80262d084c211184ae10380ca992811a20c40cb02a8096036844e013806a00f80960a6800e02a80260d78b42130844612b840e03280fe04e8561032c33207386823eaa846339879219140b319f8a8e07940ab009800e103a58100fc026003835e302800601a847a121801a3404007009800e2c88006103a955001c0064bc800d001c0b20018026103800e2c8a42e04e81b60d78b422d4844601a80ca02a83e608089ea00f83461a840ab06280a9032c18a04d80ca02ac44e02a818e0d381be74f40b30018026103800e2c8a42e04e835e2d0844601a80d210d84860c189ea6958afa08a824aa0382aa10982ce03f822603d80b103fc21a2a08e5e01340b316b80b210b40ab15786a25218671001c026103800e2c8813a06d835e2d084ae01a8006034848602a40d308c9a568fe40ab)) (q (ReplayFast.packedGroup 6 0xe821213b8506265403b00380060fc802a1aa80360ec800a057810603a80ee26689be071803a28c81d203c403b001800e00b802a13a81ed00dc00e001802e002802a100842a00d803a13b833604183f21418996133893e35ea25900ec036003802a0028076100403700a800e00298d6100400f001802e1aa800a00a89ba00d83b200e84ea13b8476003403b00186aa00d83b2002802a00e98d6068403b00a80061aa80360ec8106002892e24c828e05585c500dc00626e800a00a80366b7a18e6b881b27a28106118a23a88b836202180ca04c4037001802e26e802a00d82f600e8212041807e24c86c214385c63cf805e113870216e405f00a802e00d82f600189ba00e821201886aa0e683c61fc84920cc800a7979f12233807a0178dbe3f7841a9989cf1018c07e127405f00a91e61c987c100ec0061aa802a00b80360bd839a0f187f231b89ba0cc800a13a84ee00e9e5e7c49cf2a38a196233807a761820e1f0403b001802e0a786aa00a80360bd839a31989ba1248332041807e2cb80faa43844e02987021c4805a017807a36f8fde10682ee6899f42688803a14f405f00b829e03e802a1138cea2cb9e8e67e99fe7a5803b02187d2171403726e803600e800600b84ee002802a85d8062a38403b26e80360178039018ccca18f405f001802e13b84ea0a78c7226e800a00a809624b8b3e0d0a1de0968792159403b001802e00d84e613a84921aa833200a9e826b59ada745a1ca7cc8462998a20a3fe8cca083814e021a37a883a0da17d86269a2403700a821224b9e827f4844a85d402f15a8007150802e26e802a001845602481c2048800a2098162416904202a811a81e402f00a800a001882600b809600d8122416904205880aa046803600a800a0018826048816200b809601690420dd858e243892a1d7834a1509a8681e9a827b9a05a0678afe266a0160c986261e998c21c3866d00dc00612c802f00a800a001834a150802e0c381c21518da6266a09e00d87ea174402f001802a150800a018807e05b88261d78122410816205e802e01781ca2f4402f00a800a01880c20798036043a0928278d920334007150800a00a91fa24b8912018802e032a5f200e80c205d80660df803629680060369641019c02a150800a24b806200e80be02d802e97c8492083847626e82e2231a082782a06a730923a7b785f601ea6629138dbd00ec02a150800a24b806201f802e04886c2017a90e00b8cca032892e47e800a00a803a0df8036296800603690420dd8d5100ec00a00a89f600b80ca332893247e8a6e1fa808604c8d52171859e04388bd00bc02a150800a24b806201f89321b091fa00b81720b199e610f87da935812600d837a1fa96423c1811e022916900dc00a00a81e6141402f00a8542002892e018807e24c91e61b091fa48a886e30380d6019874606581be0898115002c03a002814a1ea802e2cb802a473860a3b184562668036104816e162a3f2174804100dc00a05287aa00b802a473803500ec00a05287aa00b802a0ef83d200dc60a1238456014899a054402f052803a2fd8b2e002802a15091fa02682d61b091e601b810e03c80b21aa865e00d802e06f40b30f283be5a5406f00e8bf62cb804e939827900ecbf600e850605291fa07a403b2fd803a0b6814900ecbf600e8bba9c0403b2608b4a2cb803a2be91ae052403b2cb8bf600e800a38586029398cfa324827a0f2803500ec06e016813604b4017829a0523b3a09d002c14a00586aa0f381d60024017005800a052802aa4b8037150802a043803a82189be071402f2939a8e2d8810d005c03600b814a2cb850600589ba1674017026854200a87da730909e064801500dc6de00b814a02686c200d802a2938a620b9815a89a851100dc02e2fd814a04a86c20b68b2e002802a46b81a608a822600da41621080c500dc18202d8116014402f052800a00a813e119816206182ad002c14a00289ba266802a150802e026812202c815200880520aba01e33a909e104904230e8cd677f858a0dd988206385ea00d415300a815241081ef0dd85d1054c02a0f085d102cc02e26e899a00a86aa0ea83ce0f085d2014402f00b84661aa83b60f3815100bcbf61b091fa02c8165002c02a05285420029a7669c802e1f681c20a58c0247991fa06f402f052802e026cbf60cd402f052802a002887e115400b00a86aa0ed800a00b8106143400b00a856a1aa83ce00283b602684ea46e81920d0402f1aa83ce0ed802a0848bf647e82d604a802e0d841eb2c7a4e616741e71ef837d00ac02a05240730de807102ac0aa0db41d71ac8599074c2420db41af1ac81ad073c2160db41c71ac82f106fc8520db419f932836d063c2d20db418b12d836d061c6b220d417f14e836d05ed5c20db416b325836d059c5560db41631ac922d053c6b22064147441836d04dc2b20db4133968836d044c3fe0db410b8af836d03fc64a0db40f74a7836d037c3d60db40db93f836d034d88e0db40cb) (ReplayFast.packedGroup 6 0xd8ce6003800a2c8814500dc01600cc01209c93f100ac01200b813a0028b222d08aa28b981fa01580e60314027004802e00080aa0028d1a0218cbe301a71e00a802600c958200180123d7854e918917a3ff917640c8efa1e48a9100ccd4e04a402b0018012346800a3d7802e06d854e9188d52037917a3ff9965009c0060048d1a3d78ce61fd854e918917a4348595007c01200582724f440174bc800b00180123d78009003c006076899e0034013005850a00186320048b521728101005d2f2004c006043800a187400f06d85b5001c00e01d80523d48005003c27e00d40070018035002c00e184800a0048506126867a20b4013561800f09d800a141800e004801e009802a2c589a65c191323ff8ce63b48e9644b90322a69136449a59e44e9182005816a00c91d651c4033135810a04480ae06280ba03f8d465f49f424d8857900ac0121418e06126402726980122a68ce61858321007cb1626980125c191323ff801e027862d007cb1626980125c1913a460913644991323ff912e40c8a9a003800a141801609f8b161b386d215780de1498a92347a59e4208e061c5401733980ee287a79a39da14d003c00e004c27e18c400f33989a62c5970644e9182003836a44c800a141853691893c22eb93c63468d223178c6a004810a09f8ce60058dea4e540171ab86c63ff90d22c58ce6005a79a9438ed2829a2723a784822e297de078401738184dd004cc5e2c589a65c191323ff8a9a3398ea2196a0ce3b48dea3808e760d9a03284c848200081e2a19a121003c52e31d8dc1002c012141800a004804e117a3622d4805e30d94bd002c02a004800e002801600b8026141400f028804d002c01200c800a2d78505002c01200580321c2802a141804e175845e8d8800a0f483ca0038e0606e400b2c88aca00b80021c286de015800a09481420978bbe0ba8a8200e8071002c02e04ea3622b280021c286de015a47e007800a00e81b623c81de023803d002c13a0028561007c01e020845a158403f07f808a08d814900eca7a153812a0fd895a022826a0524033005870a004827e3c9802a141804e11785b68d889ba04c963e86640170048016141400b0028141007c07e00f40172d480123c9845e013a36203540130048f4e3d78631004c06200480ee00887121264013018802a0058012022801d004c016018802a004801f008a2720389eb1004c02a004801601a801e88aa18a0389e85007c02a004801601a806e153801e7a99eba36b80667a5401f00a8012005806a011806e152809a00c807a0ae8fee42d803a1ff89fa012824e1d9801d00ec14226e804aa43a47e02d803a033404b126964e012a32e4174047004801600a804601be05282980e27874047011806b302800202188bd011c54e00a828e00e81aa1c79c69005c01200a80161228045005c02a018847e01a902e89c801636b854e12e806700e871d018c01200a8ce233a8046365801611f802a0048ce20118ce236484ba33a800200e8ce601885d603683321e39eb9018cce631c806100ed7869c7812e0e7401300a80123388cea339803a0058da212e8002234848e153854a01b811607c86fe3449e7260da18900ed6060f2801233a856e04e8142339805600a849a59380661bf870a0a0817e03281ca09d907e00e40678719e7238385fe0199da62cc81f649780f5004c49a00a801289ca1c602f8cca3308095004c02a004809a02f8bf63328cc20259ac66af902e5939e728cb85fe0309da60b080d1025c6fe059401300885f617e9eb20049dad009c0269c740931fa81b6079402b00a8bfa3e58e2a00a8bfa3bba4e60e78b2a32483be5e0809212381220e9a3425d880f21e9845d00ac5d600a846e49c80560248e2a025810e14180b204f87360a340b3046812e1fa810658e83c603a828a0b3409700a8e2a11781f60928a1627a80920238b5241f890a3c9804e02ca36216880fa008814a04c80c900ac0960248e2a2ca802a4648286049814500ace2a0248096141810e175802a04f83c60a38c128d0a5760e48136047402b04b800200a411f043813e11a907207340972d08b2238a860e27a8aa22888dd604780962d9414f301a701049c6aa0f181d5025c0020258125052c0220cb8007001904904fc0060664137001866104cc0060d1412f0018b7904ac00618841270018a01046c00627541170018591041c00617340fb00181ad03dc00608b40f3001842503bc0062ab40db00187cd035c00613240cb0018781031c00669540c3001a3d502fc00691440b3001a05502ac00643d40a700180f5026c006a034093001a3e9022c006a094087001a5e501dc006555406f00186a5019c00655440630019559017c00652b4053001923500ec0061a74037001864500bc0062ab84a100ac39e9bc400f81381aa704400b1c48051001c14a001802e00383f200291e61b086aa00d80ea03b83b20f180fa0318bd207d81ca9fc9e22088400b00186aa00d83b2003802e002802a04183f2))) (q (q (ReplayFast.packedGroup 3 0x2d7a3d2029814609c80c602f81da4fb80322678091006c012000800e14c86f61cba035003c0060048ce600b8486003400300189ae00180120008ce6003c0360084003004802e007800e1bd80020028b220378755003c012000808a153a03d000c01e003801200b800200981f240b808a006814e00a801200dc70a09c80164f5402b004808a40b802e15380160109dfe80ea04e0cc9c4a09c8e0e4f54027001801200281b60058b1665991da4378d4223282724fb400f04a8012001801e009802e000854e00a80361fd800e1bd848680e400f00480060078026002802e000802a) (ReplayFast.packedGroup 1 0x4bc8005000c0021134007004800209f9589000c01200d8012001801a016800a2c88f5e000948626b800e14c8b420058ce6008a052699a03e)) (ReplayFast.packedGroup 0 0x2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z800:=zl 15 0 [14,13,11,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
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
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1481:=zu 28 0 [30,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2634:=zu 51 0 [50,55,35] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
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
  have Z2791:=zu 54 0 [55,52,22] (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2794:=zu 54 0 [55,50,22] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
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
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3469:=zb 15 0 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  intro h8 h12 h16 h56 h70 h76 h78 h90 h94 h95 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u120 := (R u56 (m.sepC 55 (by decide)) 56)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33691 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 18 3 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z1067,(R (R (zp true [11,14,62] [] 0 0 (by decide)) u12 12) u76 76),Z1067,Z1067⟩,⟨Z1756,(zp true [22,38,41] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(zb 41 3 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),(R (R Z193 u72 72) u76 76)⟩,⟨Z1187,(R (R (zp true [11,28,41] [] 0 0 (by decide)) u12 12) u76 76),Z1187,Z1187⟩,⟨(R Z1969 u6 6),(zp true [28,47,62] [] 0 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z512,(R (R (zp true [11,19] [16] 1 0 (by decide)) u12 12) u76 76),(R (zp false [30,54,63] [] 0 0 (by decide)) u95 95),Z512⟩,⟨Z1329,(zp true [14,22,38] [] 0 0 (by decide)),Z1329,Z1329⟩,⟨Z2176,(zp false [17,51] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨Z2958,(R (zp false [17,23,30] [] 0 0 (by decide)) u95 95),Z2958,Z2958⟩⟩,⟨⟨Z969,(zp true [26,47] [16] 1 0 (by decide)),Z969,Z969⟩,⟨Z1528,(zp true [19,26,28] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk45.2.2.1.1.2.1,(zp false [54,57] [40] 1 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3238,(zp false [18,27,53] [] 0 0 (by decide)),Z3238,Z3238⟩⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(zb 25 2 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.2⟩,⟨Z1097,(R (R (R (zp true [11,21,25] [] 0 0 (by decide)) u12 12) u76 76) u90 90),Z1097,Z1097⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [25,28,41] [] 0 0 (by decide)) u90 90),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(m.conC 10 (by decide)),(zp false [27,51,63] [] 0 0 (by decide)),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u56 (R u8 Z1217 8) 56),(R (R (R (zp true [11,35,59] [] 0 0 (by decide)) u12 12) u76 76) u124 124),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2018,(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),Z2018,Z2018⟩,⟨Z2828,(zp false [6,53,57] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [11,41] [32] 0 1 (by decide)) u12 12) u76 76),(zp false [39,53,57] [] 0 0 (by decide)),bk109.1.1.1.2.2.2⟩,⟨Z1394,(zp true [14,26,31] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk43.2.2.2.1.1,(zp false [17,27,51] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨Z993,(zp true [31,47] [32] 0 1 (by decide)),Z993,Z993⟩,⟨Z1579,(zp true [19,35,62] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,17,27] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3271,(zp false [18,39,63] [] 0 0 (by decide)),Z3271,Z3271⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 29 2 (by decide)),(zp false [23,39,57] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1134,(R (R (zp true [11,22,37] [] 0 0 (by decide)) u12 12) u76 76),Z1134,Z1134⟩,⟨Z1870,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u90 90) u126 126),Z1870,Z1870⟩,⟨Z2652,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2652,Z2652⟩⟩,⟨⟨(R Z348 u72 72),(zb 55 3 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R Z348 u72 72)⟩,⟨Z1275,(R (R (zp true [11,41,62] [] 0 0 (by decide)) u12 12) u76 76),Z1275,Z1275⟩,⟨(R u56 Z2052 56),(R (R (zp true [37,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2848 56),(R (zp false [9,24,30] [] 0 0 (by decide)) u95 95),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R u16 (R (R Z800 u12 12) u14 14) 16),(zp true [14,37] [32] 0 1 (by decide)),(R u16 (R (R Z800 u12 12) u14 14) 16),(R u16 (R (R Z800 u12 12) u14 14) 16)⟩,⟨Z1431,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1431,Z1431⟩,⟨(R u107 Z2241 107),(zp false [23,53] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3074,(zp false [17,33,39] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨Z1009,(zp true [37,47] [32] 0 1 (by decide)),Z1009,Z1009⟩,⟨Z1597,(R (R (zp true [21,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1597,Z1597⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,18,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨(R (R Z3313 u124 124) u126 126),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 35 1 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.2.1⟩,⟨Z1162,(R (R (R (R (zp true [11,25,61] [] 0 0 (by decide)) u12 12) u76 76) u90 90) u126 126),Z1162,Z1162⟩,⟨Z1889,(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),Z1889,Z1889⟩,⟨bk113.2.2.1.1.2.2,(zp false [6,23,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(m.conC 1 (by decide)),(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),bk1.2.2.2.2.1.2⟩,⟨Z1312,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1312,Z1312⟩,⟨Z2076,(zp false [3,53] [40] 1 0 (by decide)),Z2076,Z2076⟩,⟨(R u56 Z2866 56),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z908,(zp true [21,37] [32] 0 1 (by decide)),Z908,Z908⟩,⟨Z1477,(zp true [14,47,62] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨(R u45 Z2312 45),(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3169,(zp false [18,20,27] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨Z1031,(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),Z1031,Z1031⟩,⟨Z1647,(R (R (zp true [22,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1647,Z1647⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,23,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3395,(R (zp false [20,30,33] [] 0 0 (by decide)) u95 95),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 20 1 (by decide)),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.2⟩,⟨Z1072,(R (R (zp true [11,19,26] [] 0 0 (by decide)) u12 12) u76 76),Z1072,Z1072⟩,⟨Z1772,(zp true [22,41,62] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.2.1.1.1.1,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 42 2 (by decide)),(R (zp false [27,30,51] [] 0 0 (by decide)) u95 95),bk1.2.1.2.2.2.2⟩,⟨(R Z1196 u95 95),(R (R (zp true [11,28,62] [] 0 0 (by decide)) u12 12) u76 76),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R u70 Z1979 70),(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R Z2785 u126 126),(R (zp false [6,30,63] [] 0 0 (by decide)) u95 95),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [11,22] [32] 0 1 (by decide)) u12 12) u76 76),(zp false [33,39,63] [] 0 0 (by decide)),bk107.1.1.1.2.1.2⟩,⟨Z1361,(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),Z1361,Z1361⟩,⟨Z2197,(zp false [17,63] [46] 0 1 (by decide)),Z2197,Z2197⟩,⟨Z2968,(zp false [17,23,53] [] 0 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨Z980,(zp true [28,35] [32] 0 1 (by decide)),Z980,Z980⟩,⟨Z1537,(zp true [19,28,41] [] 0 0 (by decide)),Z1537,Z1537⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3258,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3258,Z3258⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 26 2 (by decide)),(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.2⟩,⟨Z1104,(R (R (zp true [11,21,35] [] 0 0 (by decide)) u12 12) u76 76),Z1104,Z1104⟩,⟨Z1847,(R (zp true [25,31,38] [] 0 0 (by decide)) u90 90),Z1847,Z1847⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,51,53] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z300,(zb 48 4 (by decide)),(zp false [27,54,63] [] 0 0 (by decide)),Z300⟩,⟨Z1228,(R (R (zp true [11,37,41] [] 0 0 (by decide)) u12 12) u76 76),Z1228,Z1228⟩,⟨Z2025,(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),Z2025,Z2025⟩,⟨(R Z2834 u120 120),(zp false [9,17,27] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R (zp true [11,59] [16] 1 0 (by decide)) u12 12) u76 76) u124 124),(zp false [51,53,54] [] 0 0 (by decide)),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R Z1407 u95 95),(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨bk107.1.2.2.2.2.2,(zp false [20,51] [40] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk107.2.2.2.1.1,(zp false [17,27,63] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z997,(zp true [31,62] [32] 0 0 (by decide)),Z997,Z997⟩,⟨Z1583,(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),Z1583,Z1583⟩,⟨Z2435,(zp false [3,17,51] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3276,(zp false [20,23,27] [] 0 0 (by decide)),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 30 2 (by decide)),(zp false [23,51,63] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1148,(R (R (R (zp true [11,22,59] [] 0 0 (by decide)) u12 12) u76 76) u124 124),Z1148,Z1148⟩,⟨Z1876,(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),Z1876,Z1876⟩,⟨(R (R Z2676 u120 120) u124 124),(zp false [6,17,54] [] 0 0 (by decide)),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(zb 57 0 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1292,(R (R (R (R (zp true [11,59,61] [] 0 0 (by decide)) u12 12) u76 76) u124 124) u126 126),Z1292,Z1292⟩,⟨(R u56 Z2057 56),(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2852 56),(R (R (zp false [9,29,30] [] 0 0 (by decide)) u94 94) u95 95),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R Z1438 u12 12),(zp true [14,35,62] [] 0 0 (by decide)),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨bk43.2.1.2.2.1.1,(zp false [23,63] [46] 0 1 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3078,(zp false [17,39,57] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨Z1019,(zp true [38,47] [16] 1 0 (by decide)),Z1019,Z1019⟩,⟨(R u16 Z1628 16),(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [3,20,30] [] 0 0 (by decide)) u95 95),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3318,(zp false [20,27,51] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 37 1 (by decide)),(R (zp false [24,30,54] [] 0 0 (by decide)) u95 95),bk65.2.1.1.1.2.1⟩,⟨Z1166,(R (R (zp true [11,26,35] [] 0 0 (by decide)) u12 12) u76 76),Z1166,Z1166⟩,⟨bk45.1.1.2.2.2.1,(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨bk113.2.2.1.2.2.2,(zp false [6,23,63] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 61 2 (by decide)),(R (zp false [30,33,53] [] 0 0 (by decide)) u95 95),bk65.2.2.2.2.1.1⟩,⟨Z1316,(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),Z1316,Z1316⟩,⟨(R (R Z2098 u72 72) u120 120),(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨bk113.2.2.2.1.2.2,(zp false [17,18,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z932,(zp true [22,31] [32] 0 1 (by decide)),Z932,Z932⟩,⟨Z1510,(R (zp true [19,21,25] [] 0 0 (by decide)) u90 90),Z1510,Z1510⟩,⟨bk109.2.1.1.1.1,(R (zp false [30,54] [40] 1 0 (by decide)) u95 95),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3179,(zp false [18,20,53] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨Z1035,(R (R (zp true [11,14,22] [] 0 0 (by decide)) u12 12) u76 76),Z1035,Z1035⟩,⟨(R (R (R Z1674 u80 80) u94 94) u95 95),(zp true [22,26,47] [] 0 0 (by decide)),(R (R (R Z1674 u80 80) u94 94) u95 95),(R (R (R Z1674 u80 80) u94 94) u95 95)⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3460,(zp false [20,33,39] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 22 3 (by decide)),(zp false [23,27,39] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z1083,(R (R (zp true [11,19,37] [] 0 0 (by decide)) u12 12) u76 76),Z1083,Z1083⟩,⟨Z1779,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1779,Z1779⟩,⟨Z2575,(R (zp false [3,30,51] [] 0 0 (by decide)) u95 95),Z2575,Z2575⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 44 2 (by decide)),(zp false [27,33,63] [] 0 0 (by decide)),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R Z1200 u95 95),(R (R (zp true [11,31,41] [] 0 0 (by decide)) u12 12) u76 76),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u70 Z1985 70),(zp true [31,38,62] [] 0 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u56 Z2791 56),(zp false [6,39,54] [] 0 0 (by decide)),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [11,28] [16] 1 0 (by decide)) u12 12) u76 76),(zp false [33,53,57] [] 0 0 (by decide)),bk45.1.1.1.2.2.1⟩,⟨Z1369,(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),Z1369,Z1369⟩,⟨Z2203,(zp false [18,39] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨(R (R Z2993 u124 124) u126 126),(zp false [17,24,27] [] 0 0 (by decide)),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z984,(R (zp true [28,59] [16] 1 0 (by decide)) u124 124),Z984,Z984⟩,⟨(R Z1544 u14 14),(zp true [19,31,41] [] 0 0 (by decide)),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [3,6,57] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3263 u95 95),(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨Z35,(zb 27 1 (by decide)),(R (zp false [23,30,57] [] 0 0 (by decide)) u95 95),Z35⟩,⟨Z1113,(R (R (zp true [11,21,47] [] 0 0 (by decide)) u12 12) u76 76),Z1113,Z1113⟩,⟨Z1856,(R (zp true [25,31,62] [] 0 0 (by decide)) u90 90),Z1856,Z1856⟩,⟨(R u56 Z2633 56),(zp false [3,53,57] [] 0 0 (by decide)),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨Z340,(zb 51 4 (by decide)),(R (R (zp false [29,30,51] [] 0 0 (by decide)) u94 94) u95 95),Z340⟩,⟨(R Z1249 u120 120),(R (R (zp true [11,37,62] [] 0 0 (by decide)) u12 12) u76 76),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2038,(zp true [35,38,62] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R Z2838 u120 120),(zp false [9,17,63] [] 0 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R (R (R (zp true [11,61] [32] 0 1 (by decide)) u12 12) u76 76) u126 126),(zp false [51,54,63] [] 0 0 (by decide)),(R (R Z773 u80 80) u95 95)⟩,⟨(R Z1412 u95 95),(zp true [14,28,41] [] 0 0 (by decide)),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨bk107.1.2.2.1.2.1,(zp false [20,63] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z1001,(zp true [35,47] [32] 0 1 (by decide)),Z1001,Z1001⟩,⟨Z1587,(zp true [19,47,62] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨Z2482,(zp false [3,17,63] [] 0 0 (by decide)),Z2482,Z2482⟩,⟨Z3280,(zp false [20,23,39] [] 0 0 (by decide)),Z3280,Z3280⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 31 2 (by decide)),(zp false [23,54,63] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1152,(R (R (R (zp true [11,25,28] [] 0 0 (by decide)) u12 12) u76 76) u90 90),Z1152,Z1152⟩,⟨Z1881,(zp true [26,28,31] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨(R (R Z2680 u120 120) u124 124),(zp false [6,20,23] [] 0 0 (by decide)),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(m.conC 2 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R u16 (R u8 Z362 8) 16)⟩,⟨(R Z1302 u90 90),(zp true [14,19,26] [] 0 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u8 Z2062 8),(zp false [3,17] [46] 0 1 (by decide)),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u56 Z2856 56),(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [19,35] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk45.2.2.2.1.1,(zp false [17,51,57] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z1023,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z1023,Z1023⟩,⟨Z1634,(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),Z1634,Z1634⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,20,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3324,(R (R (zp false [20,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(zb 38 0 (by decide)),(zp false [24,39,63] [] 0 0 (by decide)),(R u8 Z160 8)⟩,⟨Z1173,(R (R (zp true [11,26,47] [] 0 0 (by decide)) u12 12) u76 76),Z1173,Z1173⟩,⟨bk109.1.1.2.2.2.1,(zp true [28,31,37] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2734,(zp false [6,27,51] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z479,(m.conC 6 (by decide)),(R (zp false [30,39,63] [] 0 0 (by decide)) u95 95),Z479⟩,⟨Z1320,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z1320,Z1320⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [17,20] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [17,20,30] [] 0 0 (by decide)) u95 95),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z941,(R (zp true [25,38] [16] 1 0 (by decide)) u90 90),Z941,Z941⟩,⟨(R (R Z1516 u94 94) u95 95),(zp true [19,22,38] [] 0 0 (by decide)),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨bk109.2.1.1.1.2,(zp false [39,51] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3183,(zp false [18,23,51] [] 0 0 (by decide)),Z3183,Z3183⟩⟩,⟨⟨Z1039,(R (R (zp true [11,14,31] [] 0 0 (by decide)) u12 12) u76 76),Z1039,Z1039⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [22,28,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [3,27,30] [] 0 0 (by decide)) u95 95),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3489,(zp false [20,39,51] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 24 2 (by decide)),(zp false [23,27,63] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1093,(R (R (R (zp true [11,19,59] [] 0 0 (by decide)) u12 12) u76 76) u124 124),Z1093,Z1093⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [25,26,41] [] 0 0 (by decide)) u90 90),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.1.2.2.1,(zp false [3,33,51] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 47 1 (by decide)),(zp false [27,39,63] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨(R u56 Z1210 56),(R (R (zp true [11,31,62] [] 0 0 (by decide)) u12 12) u76 76),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u70 Z1989 70),(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u56 Z2796 56),(zp false [6,51,54] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (zp true [11,35] [32] 0 1 (by decide)) u12 12) u76 76),(zp false [39,51,54] [] 0 0 (by decide)),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1383,(R (R (zp true [14,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1383,Z1383⟩,⟨bk43.1.2.2.2.1.2,(zp false [20,23] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [17,24,57] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z989,(zp true [31,35] [32] 0 1 (by decide)),Z989,Z989⟩,⟨Z1575,(zp true [19,35,37] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,17,18] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3267,(zp false [18,33,39] [] 0 0 (by decide)),Z3267,Z3267⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 28 1 (by decide)),(zp false [23,33,53] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨(R u70 Z1127 70),(R (R (R (zp true [11,22,25] [] 0 0 (by decide)) u12 12) u76 76) u90 90),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1864,(R (R (zp true [25,37,59] [] 0 0 (by decide)) u90 90) u124 124),Z1864,Z1864⟩,⟨(R u56 Z2645 56),(zp false [6,9,57] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z344,(m.conC 3 (by decide)),(R (R (zp false [29,30,63] [] 0 0 (by decide)) u94 94) u95 95),Z344⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R (zp true [11,38,62] [] 0 0 (by decide)) u12 12) u76 76),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2047,(zp true [37,38,47] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨(R u56 Z2844 56),(zp false [9,23,39] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),(zp false [53,57,63] [] 0 0 (by decide)),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1420,(zp true [14,31,35] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk107.2.1.1.2.1.1,(zp false [23,39] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3065,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),Z3065,Z3065⟩⟩,⟨⟨Z1005,(zp true [37,38] [32] 0 1 (by decide)),Z1005,Z1005⟩,⟨Z1591,(R (zp true [21,25,26] [] 0 0 (by decide)) u90 90),Z1591,Z1591⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨(R u56 Z3284 56),(zp false [20,23,57] [] 0 0 (by decide)),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 33 2 (by decide)),(zp false [24,27,57] [] 0 0 (by decide)),bk1.2.1.1.1.2.2⟩,⟨Z1156,(R (R (R (zp true [11,25,38] [] 0 0 (by decide)) u12 12) u76 76) u90 90),Z1156,Z1156⟩,⟨Z1885,(zp true [26,31,47] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨bk49.2.1.2.2.2.2,(zp false [6,20,51] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u8 Z372 8),(m.conC 8 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R u8 Z372 8)⟩,⟨Z1308,(zp true [14,19,37] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨(R u56 Z2066 56),(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2860 56),(zp false [9,57,63] [] 0 0 (by decide)),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z904,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),Z904,Z904⟩,⟨Z1466,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1466,Z1466⟩,⟨bk45.1.2.2.2.1,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk109.2.2.2.2.1,(zp false [17,53,63] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z1027,(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),Z1027,Z1027⟩,⟨Z1638,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z1638,Z1638⟩,⟨bk113.1.2.1.1.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3337,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(zb 38 5 (by decide)),(R (R (zp false [27,29,30] [] 0 0 (by decide)) u94 94) u95 95),(R (R Z188 u72 72) u76 76)⟩,⟨Z1180,(R (R (zp true [11,28,31] [] 0 0 (by decide)) u12 12) u76 76),Z1180,Z1180⟩,⟨Z1955,(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),Z1955,Z1955⟩,⟨Z2754,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z2754,Z2754⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(zb 62 4 (by decide)),(R (zp false [30,51,63] [] 0 0 (by decide)) u95 95),(R (R Z485 u12 12) u14 14)⟩,⟨Z1324,(zp true [14,22,26] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2949,(zp false [17,20,54] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨Z960,(R (R (zp true [25,59] [16] 1 0 (by decide)) u90 90) u124 124),Z960,Z960⟩,⟨Z1521,(R (zp true [19,25,41] [] 0 0 (by decide)) u90 90),Z1521,Z1521⟩,⟨bk109.1.2.1.2.1,(zp false [53,54] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3232,(R (zp false [18,24,30] [] 0 0 (by decide)) u95 95),Z3232,Z3232⟩⟩,⟨⟨Z1051,(R (R (zp true [11,14,41] [] 0 0 (by decide)) u12 12) u76 76),Z1051,Z1051⟩,⟨Z1731,(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),Z1731,Z1731⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,27,57] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3496,(zp false [20,51,54] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 18 4 (by decide)),(zp false [20,53,63] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z1068,(R (R (zp true [11,19,21] [] 0 0 (by decide)) u12 12) u76 76),Z1068,Z1068⟩,⟨Z1768,(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),Z1768,Z1768⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z194,(zb 41 4 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z194⟩,⟨Z1190,(R (R (zp true [11,28,47] [] 0 0 (by decide)) u12 12) u76 76),Z1190,Z1190⟩,⟨(R u70 Z1973 70),(R (R (zp true [28,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [11,19] [32] 0 1 (by decide)) u12 12) u76 76),(R (zp false [30,57,63] [] 0 0 (by decide)) u95 95),bk43.1.1.1.2.2.1⟩,⟨Z1330,(zp true [14,22,41] [] 0 0 (by decide)),Z1330,Z1330⟩,⟨Z2177,(zp false [17,53] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨Z2959,(zp false [17,23,33] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨Z970,(R (zp true [26,59] [16] 1 0 (by decide)) u124 124),Z970,Z970⟩,⟨Z1530,(zp true [19,26,47] [] 0 0 (by decide)),Z1530,Z1530⟩,⟨bk45.2.2.1.1.1,(zp false [54,63] [46] 0 1 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3239,(zp false [18,27,57] [] 0 0 (by decide)),Z3239,Z3239⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 25 5 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.1⟩,⟨Z1099,(R (R (zp true [11,21,26] [] 0 0 (by decide)) u12 12) u76 76),Z1099,Z1099⟩,⟨bk107.1.2.1.1.1,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.1.2.1.1,(zp false [3,39,54] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zb 48 0 (by decide)),(zp false [27,53,54] [] 0 0 (by decide)),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u8 Z1218 8),(R (R (R (zp true [11,35,61] [] 0 0 (by decide)) u12 12) u76 76) u126 126),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2020,(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),Z2020,Z2020⟩,⟨Z2830,(zp false [6,53,63] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [11,47] [16] 1 0 (by decide)) u12 12) u76 76),(zp false [39,53,63] [] 0 0 (by decide)),bk109.1.1.1.2.2.1⟩,⟨Z1395,(zp true [14,26,41] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [20,30] [40] 1 0 (by decide)) u95 95),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk43.2.2.1.2.2.2,(zp false [17,27,53] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨Z994,(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),Z994,Z994⟩,⟨Z1580,(zp true [19,37,38] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R u56 Z3272 56),(zp false [18,51,53] [] 0 0 (by decide)),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 29 3 (by decide)),(zp false [23,39,63] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨(R u70 Z1137 70),(R (R (zp true [11,22,38] [] 0 0 (by decide)) u12 12) u76 76),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1873,(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),Z1873,Z1873⟩,⟨Z2664,(zp false [6,17,39] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨(R Z349 u72 72),(m.conC 9 (by decide)),(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),(R Z349 u72 72)⟩,⟨Z1276,(R (R (R (zp true [11,47,59] [] 0 0 (by decide)) u12 12) u76 76) u124 124),Z1276,Z1276⟩,⟨(R u8 Z2053 8),(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u56 Z2849 56),(zp false [9,24,57] [] 0 0 (by decide)),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [14,41] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1434 u12 12),(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2242,(zp false [23,53] [46] 0 1 (by decide)),Z2242,Z2242⟩,⟨Z3075,(zp false [17,33,63] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨Z1016,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),Z1016,Z1016⟩,⟨Z1625,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1625,Z1625⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,20,23] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨(R (R Z3314 u120 120) u126 126),(R (zp false [20,27,30] [] 0 0 (by decide)) u95 95),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 35 2 (by decide)),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.1⟩,⟨Z1163,(R (R (R (zp true [11,25,62] [] 0 0 (by decide)) u12 12) u76 76) u90 90),Z1163,Z1163⟩,⟨Z1890,(zp true [26,41,47] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨bk113.2.2.1.1.2.1,(zp false [6,23,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 61 0 (by decide)),(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.2.1⟩,⟨Z1313,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1313,Z1313⟩,⟨Z2077,(zp false [6,17] [40] 1 0 (by decide)),Z2077,Z2077⟩,⟨Z2893,(R (zp false [17,18,30] [] 0 0 (by decide)) u95 95),Z2893,Z2893⟩⟩,⟨⟨Z922,(zp true [21,38] [32] 0 1 (by decide)),Z922,Z922⟩,⟨Z1481,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1481,Z1481⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3171,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z3171,Z3171⟩⟩,⟨⟨Z1032,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),Z1032,Z1032⟩,⟨Z1669,(zp true [22,26,28] [] 0 0 (by decide)),Z1669,Z1669⟩,⟨bk113.1.1.1.1.1,(zp false [3,23,63] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3412,(R (zp false [20,30,39] [] 0 0 (by decide)) u95 95),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 20 2 (by decide)),(zp false [23,24,53] [] 0 0 (by decide)),bk1.1.1.2.1.1⟩,⟨Z1076,(R (R (zp true [11,19,28] [] 0 0 (by decide)) u12 12) u76 76),Z1076,Z1076⟩,⟨Z1773,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z1773,Z1773⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 42 4 (by decide)),(R (zp false [27,30,53] [] 0 0 (by decide)) u95 95),bk1.2.2.1.1.1⟩,⟨Z1197,(R (R (zp true [11,31,35] [] 0 0 (by decide)) u12 12) u76 76),Z1197,Z1197⟩,⟨Z1981,(zp true [31,37,47] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨(R (R Z2786 u120 120) u126 126),(zp false [6,33,39] [] 0 0 (by decide)),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (R (zp true [11,25] [16] 1 0 (by decide)) u12 12) u76 76) u90 90),(zp false [33,51,53] [] 0 0 (by decide)),bk107.1.1.1.2.2.1⟩,⟨Z1362,(zp true [14,22,62] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2200,(zp false [18,20] [40] 1 0 (by decide)),Z2200,Z2200⟩,⟨Z2970,(zp false [17,23,54] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨Z981,(zp true [28,37] [32] 0 1 (by decide)),Z981,Z981⟩,⟨(R Z1540 u14 14),(zp true [19,28,47] [] 0 0 (by decide)),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨(R Z3260 u95 95),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 26 4 (by decide)),(R (zp false [23,30,51] [] 0 0 (by decide)) u95 95),bk65.1.1.2.2.2.2⟩,⟨Z1106,(R (R (zp true [11,21,37] [] 0 0 (by decide)) u12 12) u76 76),Z1106,Z1106⟩,⟨Z1849,(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),Z1849,Z1849⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,51,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u8 Z308 8),(zb 48 5 (by decide)),(zp false [27,57,63] [] 0 0 (by decide)),(R u8 Z308 8)⟩,⟨Z1229,(R (R (zp true [11,37,47] [] 0 0 (by decide)) u12 12) u76 76),Z1229,Z1229⟩,⟨Z2026,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),Z2026,Z2026⟩,⟨(R Z2835 u120 120),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z724,(R (R (R (zp true [11,59] [32] 0 0 (by decide)) u12 12) u76 76) u124 124),(zp false [51,53,57] [] 0 0 (by decide)),Z724⟩,⟨(R Z1408 u95 95),(zp true [14,26,62] [] 0 0 (by decide)),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨bk107.1.2.2.2.1.2,(zp false [20,53] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [17,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z998,(zp true [35,37] [32] 0 1 (by decide)),Z998,Z998⟩,⟨Z1584,(zp true [19,38,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨Z2456,(zp false [3,17,53] [] 0 0 (by decide)),Z2456,Z2456⟩,⟨Z3277,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 30 3 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1149,(R (R (R (zp true [11,22,61] [] 0 0 (by decide)) u12 12) u76 76) u126 126),Z1149,Z1149⟩,⟨Z1877,(R (R (R (zp true [25,59,61] [] 0 0 (by decide)) u90 90) u124 124) u126 126),Z1877,Z1877⟩,⟨(R Z2677 u120 120),(zp false [6,17,57] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u8 Z359 8),(zb 57 1 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R u8 Z359 8)⟩,⟨Z1293,(R (R (R (zp true [11,59,62] [] 0 0 (by decide)) u12 12) u76 76) u124 124),Z1293,Z1293⟩,⟨(R u8 Z2058 8),(R (R (zp true [47,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u56 Z2853 56),(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [14,62] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R Z1439 u12 12),(zp true [14,37,41] [] 0 0 (by decide)),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨bk43.2.1.2.2.2.1,(zp false [27,51] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3105,(zp false [17,39,63] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z1020,(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),Z1020,Z1020⟩,⟨Z1630,(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),Z1630,Z1630⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,20,33] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3320,(zp false [20,27,53] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 37 2 (by decide)),(R (zp false [24,30,57] [] 0 0 (by decide)) u95 95),bk65.2.1.1.1.2.2⟩,⟨Z1167,(R (R (zp true [11,26,37] [] 0 0 (by decide)) u12 12) u76 76),Z1167,Z1167⟩,⟨bk109.1.1.2.1.1,(zp true [26,47,62] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z455,(zb 61 3 (by decide)),(R (zp false [30,39,51] [] 0 0 (by decide)) u95 95),Z455⟩,⟨Z1317,(zp true [14,21,37] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨(R (R Z2099 u72 72) u120 120),(zp false [6,53] [40] 1 0 (by decide)),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨bk113.2.2.2.2.1.1,(zp false [17,20,23] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z933 u90 90),(R (zp true [22,59] [16] 1 0 (by decide)) u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R Z1513 u94 94) u95 95),(R (zp true [19,22,25] [] 0 0 (by decide)) u90 90),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨bk109.1.2.2.1.2,(zp false [33,39] [40] 1 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3180,(zp false [18,20,57] [] 0 0 (by decide)),Z3180,Z3180⟩⟩,⟨⟨Z1036,(R (R (R (zp true [11,14,25] [] 0 0 (by decide)) u12 12) u76 76) u90 90),Z1036,Z1036⟩,⟨(R (R (R Z1675 u80 80) u94 94) u95 95),(zp true [22,28,31] [] 0 0 (by decide)),(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R (R Z1675 u80 80) u94 94) u95 95)⟩,⟨bk49.1.2.2.1.1,(zp false [3,24,51] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3465,(zp false [20,33,51] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 22 5 (by decide)),(zp false [23,27,51] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1089,(R (R (zp true [11,19,38] [] 0 0 (by decide)) u12 12) u76 76),Z1089,Z1089⟩,⟨Z1780,(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),Z1780,Z1780⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [3,30,53] [] 0 0 (by decide)) u95 95),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 44 4 (by decide)),(zp false [27,39,51] [] 0 0 (by decide)),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1201,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u12 12) u76 76),Z1201,Z1201⟩,⟨Z1986,(zp true [31,41,47] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨(R u56 Z2792 56),(zp false [6,39,57] [] 0 0 (by decide)),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (zp true [11,28] [32] 0 1 (by decide)) u12 12) u76 76),(zp false [33,53,63] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1371,(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),Z1371,Z1371⟩,⟨Z2204,(zp false [18,39] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z985,(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),Z985,Z985⟩,⟨(R Z1545 u14 14),(zp true [19,31,47] [] 0 0 (by decide)),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨bk109.2.1.2.2.1,(zp false [3,6,63] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3264,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),Z3264,Z3264⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 27 3 (by decide)),(R (zp false [23,30,63] [] 0 0 (by decide)) u95 95),bk1.1.2.1.2.2.1⟩,⟨Z1122,(R (R (R (zp true [11,21,59] [] 0 0 (by decide)) u12 12) u76 76) u124 124),Z1122,Z1122⟩,⟨Z1858,(R (R (zp true [25,35,59] [] 0 0 (by decide)) u90 90) u124 124),Z1858,Z1858⟩,⟨(R u56 Z2634 56),(zp false [3,53,63] [] 0 0 (by decide)),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z341,(zb 51 5 (by decide)),(R (R (zp false [29,30,53] [] 0 0 (by decide)) u94 94) u95 95),Z341⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R (zp true [11,38,41] [] 0 0 (by decide)) u12 12) u76 76),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2043,(zp true [35,41,47] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨(R u56 Z2841 56),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R (R (zp true [11,62] [16] 1 0 (by decide)) u12 12) u76 76),(zp false [51,57,63] [] 0 0 (by decide)),(R (R Z774 u80 80) u95 95)⟩,⟨Z1413,(zp true [14,28,47] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R Z3047 u124 124),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z1002,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),Z1002,Z1002⟩,⟨Z1588,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1588,Z1588⟩,⟨(R Z2483 u80 80),(zp false [3,18,20] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R u56 Z3281 56),(zp false [20,23,51] [] 0 0 (by decide)),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨Z88,(m.conC 11 (by decide)),(zp false [23,57,63] [] 0 0 (by decide)),Z88⟩,⟨Z1153,(R (R (R (zp true [11,25,31] [] 0 0 (by decide)) u12 12) u76 76) u90 90),Z1153,Z1153⟩,⟨Z1882,(zp true [26,28,47] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2681,(zp false [6,20,27] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R u8 Z363 8),(zb 59 0 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R u8 Z363 8)⟩,⟨(R Z1304 u90 90),(zp true [14,19,28] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u56 Z2063 56),(zp false [3,20] [40] 1 0 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2857 56),(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z883,(zp true [19,37] [32] 0 1 (by decide)),Z883,Z883⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,51,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z1024,(zp true [41,62] [32] 0 1 (by decide)),Z1024,Z1024⟩,⟨(R u16 Z1635 16),(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨bk113.1.1.2.2.1,(zp false [3,20,54] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3325,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(zb 38 2 (by decide)),(zp false [24,53,57] [] 0 0 (by decide)),(R Z165 u12 12)⟩,⟨Z1175,(R (R (R (zp true [11,26,59] [] 0 0 (by decide)) u12 12) u76 76) u124 124),Z1175,Z1175⟩,⟨Z1939,(R (zp true [28,31,61] [] 0 0 (by decide)) u126 126),Z1939,Z1939⟩,⟨(R u56 Z2748 56),(zp false [6,27,53] [] 0 0 (by decide)),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(zb 62 1 (by decide)),(R (zp false [30,51,53] [] 0 0 (by decide)) u95 95),(R (R Z480 u12 12) u14 14)⟩,⟨Z1321,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z1321,Z1321⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [17,20] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z2942,(zp false [17,20,39] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z957,(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),Z957,Z957⟩,⟨(R Z1517 u94 94),(zp true [19,22,62] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk109.1.2.1.2.2.2,(zp false [39,63] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3184,(zp false [18,23,53] [] 0 0 (by decide)),Z3184,Z3184⟩⟩,⟨⟨Z1040,(R (R (zp true [11,14,35] [] 0 0 (by decide)) u12 12) u76 76),Z1040,Z1040⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [22,31,37] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.1.2.1,(zp false [3,27,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3491,(zp false [20,39,53] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 24 3 (by decide)),(R (R (zp false [23,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk65.1.1.1.1.2.2⟩,⟨Z1094,(R (R (R (zp true [11,19,61] [] 0 0 (by decide)) u12 12) u76 76) u126 126),Z1094,Z1094⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u126 126),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.1.1.1.1,(zp false [3,33,53] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 47 2 (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨(R u56 (R u8 Z1211 8) 56),(R (R (zp true [11,35,37] [] 0 0 (by decide)) u12 12) u76 76),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z1990,(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),Z1990,Z1990⟩,⟨(R u56 Z2797 56),(zp false [6,51,57] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [11,37] [16] 1 0 (by decide)) u12 12) u76 76),(zp false [39,51,57] [] 0 0 (by decide)),bk109.1.1.1.2.1⟩,⟨Z1388,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1388,Z1388⟩,⟨bk43.2.1.1.1.1,(zp false [20,24] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(zp false [17,24,63] [] 0 0 (by decide)),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z990,(zp true [31,37] [32] 0 1 (by decide)),Z990,Z990⟩,⟨Z1576,(zp true [19,35,47] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,17,20] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3268,(zp false [18,33,53] [] 0 0 (by decide)),Z3268,Z3268⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 28 2 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1128,(R (R (zp true [11,22,28] [] 0 0 (by decide)) u12 12) u76 76),Z1128,Z1128⟩,⟨Z1866,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),Z1866,Z1866⟩,⟨(R u56 Z2646 56),(zp false [6,17,18] [] 0 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z345,(zb 55 0 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z345⟩,⟨Z1254,(R (R (zp true [11,41,47] [] 0 0 (by decide)) u12 12) u76 76),Z1254,Z1254⟩,⟨Z2048,(R (zp true [37,38,61] [] 0 0 (by decide)) u126 126),Z2048,Z2048⟩,⟨(R u56 Z2845 56),(zp false [9,23,53] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(zp true [14,31] [16] 0 0 (by decide)),(zp false [54,57,63] [] 0 0 (by decide)),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1422,(zp true [14,31,37] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk107.1.2.1.2.2.2,(zp false [23,39] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3067,(R (zp false [17,30,51] [] 0 0 (by decide)) u95 95),Z3067,Z3067⟩⟩,⟨⟨Z1006,(zp true [37,41] [16] 1 0 (by decide)),Z1006,Z1006⟩,⟨Z1592,(R (zp true [21,25,28] [] 0 0 (by decide)) u90 90),Z1592,Z1592⟩,⟨bk49.1.1.1.2.1,(R (zp false [3,18,30] [] 0 0 (by decide)) u95 95),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3300,(zp false [20,23,63] [] 0 0 (by decide)),Z3300,Z3300⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 33 4 (by decide)),(R (R (zp false [24,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk65.2.1.2.1.2.2⟩,⟨Z1159,(R (R (R (zp true [11,25,41] [] 0 0 (by decide)) u12 12) u76 76) u90 90),Z1159,Z1159⟩,⟨Z1886,(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),Z1886,Z1886⟩,⟨bk49.2.2.1.2.1,(zp false [6,20,53] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(zb 59 3 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1309,(zp true [14,19,38] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨(R u8 Z2067 8),(zp false [3,39] [40] 1 0 (by decide)),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u56 Z2861 56),(zp false [17,18,20] [] 0 0 (by decide)),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z905,(R (zp true [19,61] [32] 0 1 (by decide)) u126 126),Z905,Z905⟩,⟨Z1467,(zp true [14,41,62] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk45.2.1.1.1.1,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [17,54,63] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z1028,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),Z1028,Z1028⟩,⟨(R u16 Z1639 16),(R (zp true [22,25,26] [] 0 0 (by decide)) u90 90),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,23,33] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3351,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(zb 41 0 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),(R (R Z189 u72 72) u76 76)⟩,⟨Z1181,(R (R (zp true [11,28,35] [] 0 0 (by decide)) u12 12) u76 76),Z1181,Z1181⟩,⟨Z1964,(zp true [28,41,47] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨Z2759,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z2759,Z2759⟩⟩,⟨⟨(R u78 Z492 78),(zb 62 5 (by decide)),(R (zp false [30,53,54] [] 0 0 (by decide)) u95 95),(R u78 Z492 78)⟩,⟨Z1325,(zp true [14,22,28] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2950,(zp false [17,20,63] [] 0 0 (by decide)),Z2950,Z2950⟩⟩,⟨⟨Z962,(R (R (zp true [25,59] [32] 0 1 (by decide)) u90 90) u124 124),Z962,Z962⟩,⟨Z1523,(R (R (zp true [19,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1523,Z1523⟩,⟨bk109.1.2.1.1.2,(zp false [53,57] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3234,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),Z3234,Z3234⟩⟩,⟨⟨Z1063,(R (R (zp true [11,14,47] [] 0 0 (by decide)) u12 12) u76 76),Z1063,Z1063⟩,⟨Z1742,(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),Z1742,Z1742⟩,⟨bk113.1.2.2.1.1,(zp false [3,27,63] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3498,(zp false [20,51,57] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 18 5 (by decide)),(zp false [20,57,63] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z1070,(R (R (zp true [11,19,22] [] 0 0 (by decide)) u12 12) u76 76),Z1070,Z1070⟩,⟨Z1769,(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),Z1769,Z1769⟩,⟨bk113.1.2.2.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 41 5 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),bk1.2.2.1.2.2.2⟩,⟨Z1193,(R (R (R (zp true [11,28,59] [] 0 0 (by decide)) u12 12) u76 76) u124 124),Z1193,Z1193⟩,⟨Z1975,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),Z1975,Z1975⟩,⟨(R Z2783 u120 120),(R (zp false [6,30,54] [] 0 0 (by decide)) u95 95),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [11,21] [16] 1 0 (by decide)) u12 12) u76 76),(zp false [33,39,53] [] 0 0 (by decide)),bk107.1.1.2.1.1⟩,⟨Z1333,(zp true [14,22,47] [] 0 0 (by decide)),Z1333,Z1333⟩,⟨Z2178,(zp false [17,53] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨Z2962,(zp false [17,23,39] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨Z972,(zp true [28,31] [32] 0 1 (by decide)),Z972,Z972⟩,⟨Z1532,(R (zp true [19,26,61] [] 0 0 (by decide)) u126 126),Z1532,Z1532⟩,⟨bk45.2.2.1.1.2.2,(zp false [3,6,17] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3242,(R (R (zp false [18,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z3242,Z3242⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 26 0 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.2.1⟩,⟨Z1100,(R (R (zp true [11,21,28] [] 0 0 (by decide)) u12 12) u76 76),Z1100,Z1100⟩,⟨Z1837,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u90 90) u126 126),Z1837,Z1837⟩,⟨bk113.2.1.1.2.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zb 48 1 (by decide)),(zp false [27,53,57] [] 0 0 (by decide)),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u56 (R u8 Z1220 8) 56),(R (R (zp true [11,35,62] [] 0 0 (by decide)) u12 12) u76 76),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z2021,(zp true [35,37,38] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2831,(zp false [6,54,57] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (zp true [11,47] [32] 0 1 (by decide)) u12 12) u76 76),(zp false [39,54,63] [] 0 0 (by decide)),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1400,(zp true [14,26,47] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨(R u43 Z2225 43),(zp false [20,33] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,27,54] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z995,(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),Z995,Z995⟩,⟨Z1581,(zp true [19,37,47] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [3,17,30] [] 0 0 (by decide)) u95 95),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨(R u56 Z3273 56),(zp false [18,53,57] [] 0 0 (by decide)),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 30 0 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨(R u70 Z1140 70),(R (R (zp true [11,22,41] [] 0 0 (by decide)) u12 12) u76 76),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1874,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u90 90) u124 124),Z1874,Z1874⟩,⟨Z2670,(zp false [6,17,51] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨(R Z350 u72 72),(zb 55 4 (by decide)),(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),(R Z350 u72 72)⟩,⟨Z1278,(R (R (R (zp true [11,47,61] [] 0 0 (by decide)) u12 12) u76 76) u126 126),Z1278,Z1278⟩,⟨(R u56 Z2055 56),(zp true [38,41,62] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2850 56),(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [14,47] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1435,(zp true [14,31,62] [] 0 0 (by decide)),Z1435,Z1435⟩,⟨bk43.2.1.2.1.2.2,(zp false [23,54] [40] 1 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3076,(zp false [17,39,51] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨Z1017,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z1017,Z1017⟩,⟨Z1626,(R (zp true [21,25,62] [] 0 0 (by decide)) u90 90),Z1626,Z1626⟩,⟨(R u49 Z2505 49),(zp false [3,20,27] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3315 u120 120) u124 124),(zp false [20,27,33] [] 0 0 (by decide)),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 35 3 (by decide)),(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.2⟩,⟨Z1164,(R (R (zp true [11,26,28] [] 0 0 (by decide)) u12 12) u76 76),Z1164,Z1164⟩,⟨bk45.1.1.2.2.1,(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.1.1,(zp false [6,23,53] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 61 1 (by decide)),(R (zp false [30,33,39] [] 0 0 (by decide)) u95 95),bk65.2.2.2.2.1.2⟩,⟨Z1314,(zp true [14,19,62] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨Z2080,(zp false [6,20] [40] 1 0 (by decide)),Z2080,Z2080⟩,⟨bk49.2.2.2.1.1,(zp false [17,18,39] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z930 u90 90),(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1489,(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),Z1489,Z1489⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [30,51] [40] 1 0 (by decide)) u95 95),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3173,(zp false [18,20,33] [] 0 0 (by decide)),Z3173,Z3173⟩⟩,⟨⟨Z1033,(R (R (zp true [11,14,19] [] 0 0 (by decide)) u12 12) u76 76),Z1033,Z1033⟩,⟨(R (R (R Z1672 u80 80) u94 94) u95 95),(zp true [22,26,31] [] 0 0 (by decide)),(R (R (R Z1672 u80 80) u94 94) u95 95),(R (R (R Z1672 u80 80) u94 94) u95 95)⟩,⟨(R u113 Z2521 113),(zp false [3,24,27] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3417,(R (zp false [20,30,51] [] 0 0 (by decide)) u95 95),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 20 3 (by decide)),(zp false [23,24,57] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨Z1077,(R (R (zp true [11,19,31] [] 0 0 (by decide)) u12 12) u76 76),Z1077,Z1077⟩,⟨Z1774,(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),Z1774,Z1774⟩,⟨bk113.1.2.1.2.1,(R (zp false [3,30,33] [] 0 0 (by decide)) u95 95),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 44 0 (by decide)),(R (zp false [27,30,54] [] 0 0 (by decide)) u95 95),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨(R Z1198 u95 95),(R (R (zp true [11,31,37] [] 0 0 (by decide)) u12 12) u76 76),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R u70 Z1982 70),(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2787,(zp false [6,39,51] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (R (zp true [11,25] [32] 0 1 (by decide)) u12 12) u76 76) u90 90),(zp false [33,51,57] [] 0 0 (by decide)),bk107.1.1.1.2.2.2⟩,⟨Z1365,(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),Z1365,Z1365⟩,⟨Z2201,(zp false [18,23] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨Z2971,(zp false [17,23,57] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨Z982,(zp true [28,41] [32] 0 1 (by decide)),Z982,Z982⟩,⟨Z1541,(R (zp true [19,28,61] [] 0 0 (by decide)) u126 126),Z1541,Z1541⟩,⟨bk109.2.2.1.1.1,(zp false [3,6,53] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨(R Z3261 u95 95),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 26 5 (by decide)),(R (zp false [23,30,53] [] 0 0 (by decide)) u95 95),bk65.1.2.1.1.1⟩,⟨Z1108,(R (R (zp true [11,21,38] [] 0 0 (by decide)) u12 12) u76 76),Z1108,Z1108⟩,⟨Z1850,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u90 90) u124 124),Z1850,Z1850⟩,⟨Z2626,(zp false [3,51,63] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z309 8),(zb 51 1 (by decide)),(R (R (zp false [29,30,33] [] 0 0 (by decide)) u94 94) u95 95),(R u8 Z309 8)⟩,⟨Z1232,(R (R (R (zp true [11,37,59] [] 0 0 (by decide)) u12 12) u76 76) u124 124),Z1232,Z1232⟩,⟨Z2029,(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),Z2029,Z2029⟩,⟨(R Z2836 u120 120),(R (zp false [9,17,30] [] 0 0 (by decide)) u95 95),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u16 Z732 16),(R (R (R (zp true [11,59] [32] 0 1 (by decide)) u12 12) u76 76) u124 124),(zp false [51,53,63] [] 0 0 (by decide)),(R u16 Z732 16)⟩,⟨(R Z1409 u95 95),(zp true [14,28,31] [] 0 0 (by decide)),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨bk107.2.1.1.1.1,(zp false [20,54] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z999,(zp true [35,38] [32] 0 1 (by decide)),Z999,Z999⟩,⟨Z1585,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1585,Z1585⟩,⟨Z2475,(zp false [3,17,54] [] 0 0 (by decide)),Z2475,Z2475⟩,⟨(R u56 Z3278 56),(R (zp false [20,23,30] [] 0 0 (by decide)) u95 95),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 5 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1150,(R (R (zp true [11,22,62] [] 0 0 (by decide)) u12 12) u76 76),Z1150,Z1150⟩,⟨Z1879,(R (R (zp true [25,59,62] [] 0 0 (by decide)) u90 90) u124 124),Z1879,Z1879⟩,⟨(R Z2678 u124 124),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u8 Z360 8),(zb 57 3 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),(R u8 Z360 8)⟩,⟨Z1296,(R (R (R (zp true [11,61,62] [] 0 0 (by decide)) u12 12) u76 76) u126 126),Z1296,Z1296⟩,⟨(R u56 (R u8 Z2059 8) 56),(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,⟨(R u56 Z2854 56),(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [19,25] [16] 0 0 (by decide)) u90 90),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1444,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1444,Z1444⟩,⟨bk43.2.1.2.2.2.2,(zp false [27,53] [40] 1 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨bk45.2.2.2.2.1.1,(zp false [17,51,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z1021,(zp true [41,47] [32] 0 1 (by decide)),Z1021,Z1021⟩,⟨(R u16 Z1631 16),(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3321,(zp false [20,27,54] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z139,(zb 37 3 (by decide)),(zp false [24,33,39] [] 0 0 (by decide)),Z139⟩,⟨Z1168,(R (R (zp true [11,26,38] [] 0 0 (by decide)) u12 12) u76 76),Z1168,Z1168⟩,⟨bk109.1.1.2.2.1,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z459,(zb 61 4 (by decide)),(R (zp false [30,39,53] [] 0 0 (by decide)) u95 95),Z459⟩,⟨Z1318,(zp true [14,21,38] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨(R (R Z2100 u72 72) u120 120),(zp false [9,20] [40] 1 0 (by decide)),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,20,27] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z934 u90 90),(R (zp true [25,28] [16] 1 0 (by decide)) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1514 u94 94) u95 95),(zp true [19,22,28] [] 0 0 (by decide)),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨bk109.2.1.1.2.1,(zp false [33,39] [46] 0 1 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3181,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z3181,Z3181⟩⟩,⟨⟨Z1037,(R (R (zp true [11,14,26] [] 0 0 (by decide)) u12 12) u76 76),Z1037,Z1037⟩,⟨(R (R Z1676 u80 80) u95 95),(zp true [22,28,47] [] 0 0 (by decide)),(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,24,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3469,(zp false [20,33,53] [] 0 0 (by decide)),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 24 0 (by decide)),(zp false [23,27,53] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z1090,(R (R (zp true [11,19,41] [] 0 0 (by decide)) u12 12) u76 76),Z1090,Z1090⟩,⟨Z1781,(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),Z1781,Z1781⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [3,30,57] [] 0 0 (by decide)) u95 95),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(m.conC 4 (by decide)),(zp false [27,39,53] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨(R u8 Z1204 8),(R (R (R (zp true [11,31,59] [] 0 0 (by decide)) u12 12) u76 76) u124 124),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u70 Z1987 70),(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u56 Z2794 56),(zp false [6,39,63] [] 0 0 (by decide)),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (zp true [11,31] [16] 1 0 (by decide)) u12 12) u76 76),(zp false [33,57,63] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1377,(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),Z1377,Z1377⟩,⟨Z2205,(zp false [18,51] [46] 0 1 (by decide)),Z2205,Z2205⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (zp false [17,24,30] [] 0 0 (by decide)) u95 95),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z986,(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),Z986,Z986⟩,⟨Z1573,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1573,Z1573⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3265,(R (zp false [18,30,51] [] 0 0 (by decide)) u95 95),Z3265,Z3265⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 27 4 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R u70 Z1124 70),(R (R (R (zp true [11,21,61] [] 0 0 (by decide)) u12 12) u76 76) u126 126),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1862,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u90 90) u126 126),Z1862,Z1862⟩,⟨(R u56 Z2639 56),(zp false [3,57,63] [] 0 0 (by decide)),(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨Z342,(zb 53 2 (by decide)),(R (R (zp false [29,30,54] [] 0 0 (by decide)) u94 94) u95 95),Z342⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R (R (zp true [11,38,59] [] 0 0 (by decide)) u12 12) u76 76) u124 124),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2044,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z2044,Z2044⟩,⟨(R u56 Z2842 56),(zp false [9,20,33] [] 0 0 (by decide)),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),(R (R (zp true [11,62] [32] 0 1 (by decide)) u12 12) u76 76),(zp false [53,54,57] [] 0 0 (by decide)),(R (R Z775 u80 80) u95 95)⟩,⟨Z1414,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z1414,Z1414⟩,⟨bk107.1.2.2.1.1,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3061,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z3061,Z3061⟩⟩,⟨⟨Z1003,(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),Z1003,Z1003⟩,⟨Z1589,(R (zp true [21,22,25] [] 0 0 (by decide)) u90 90),Z1589,Z1589⟩,⟨(R Z2484 u80 80),(zp false [3,18,23] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨(R u56 Z3282 56),(zp false [20,23,53] [] 0 0 (by decide)),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 33 0 (by decide)),(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.1⟩,⟨Z1154,(R (R (R (zp true [11,25,35] [] 0 0 (by decide)) u12 12) u76 76) u90 90),Z1154,Z1154⟩,⟨Z1883,(zp true [26,28,62] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(zb 59 1 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),(R u16 (R u8 Z370 8) 16)⟩,⟨(R Z1305 u90 90),(zp true [14,19,31] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u8 Z2064 8),(zp false [3,23] [46] 0 1 (by decide)),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u56 Z2858 56),(zp false [9,53,57] [] 0 0 (by decide)),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z894,(zp true [19,38] [16] 0 0 (by decide)),Z894,Z894⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),(zp true [14,41,47] [] 0 0 (by decide)),(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [17,53,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z1025,(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),Z1025,Z1025⟩,⟨Z1636,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1636,Z1636⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,20,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3326,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z177,(zb 38 3 (by decide)),(zp false [24,53,63] [] 0 0 (by decide)),Z177⟩,⟨Z1177,(R (R (R (zp true [11,26,61] [] 0 0 (by decide)) u12 12) u76 76) u126 126),Z1177,Z1177⟩,⟨Z1943,(zp true [28,31,62] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R u56 Z2749 56),(R (R (zp false [6,29,30] [] 0 0 (by decide)) u94 94) u95 95),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z483 u12 12),(zb 62 2 (by decide)),(R (zp false [30,51,54] [] 0 0 (by decide)) u95 95),(R Z483 u12 12)⟩,⟨Z1322,(zp true [14,21,62] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [17,23] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2946,(zp false [17,20,51] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z958,(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),Z958,Z958⟩,⟨(R Z1518 u95 95),(R (zp true [19,25,35] [] 0 0 (by decide)) u90 90),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨bk109.1.2.2.1.1,(zp false [51,53] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3211,(zp false [18,23,63] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z1041,(R (R (zp true [11,14,37] [] 0 0 (by decide)) u12 12) u76 76),Z1041,Z1041⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [22,31,38] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,27,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3493,(zp false [20,39,63] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 25 0 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.1⟩,⟨Z1095,(R (R (zp true [11,19,62] [] 0 0 (by decide)) u12 12) u76 76),Z1095,Z1095⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [25,26,62] [] 0 0 (by decide)) u90 90),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,33,54] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 47 3 (by decide)),(zp false [27,51,54] [] 0 0 (by decide)),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u56 Z1214 56),(R (R (zp true [11,35,41] [] 0 0 (by decide)) u12 12) u76 76),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2006,(zp true [31,47,62] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2807,(zp false [6,51,63] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [11,37] [32] 0 1 (by decide)) u12 12) u76 76),(zp false [39,51,63] [] 0 0 (by decide)),bk109.1.1.1.1.2⟩,⟨Z1389,(R (zp true [14,25,62] [] 0 0 (by decide)) u90 90),Z1389,Z1389⟩,⟨bk43.1.2.2.2.1.1,(zp false [20,27] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z991,(zp true [31,41] [32] 0 1 (by decide)),Z991,Z991⟩,⟨Z1577,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),Z1577,Z1577⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,17,23] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R u56 Z3269 56),(zp false [18,39,51] [] 0 0 (by decide)),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 28 4 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨(R u70 Z1131 70),(R (R (zp true [11,22,31] [] 0 0 (by decide)) u12 12) u76 76),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1867,(R (zp true [25,37,62] [] 0 0 (by decide)) u90 90),Z1867,Z1867⟩,⟨(R u56 Z2647 56),(zp false [6,17,20] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z346,(zb 55 1 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z346⟩,⟨Z1255,(R (R (R (zp true [11,41,59] [] 0 0 (by decide)) u12 12) u76 76) u124 124),Z1255,Z1255⟩,⟨Z2049,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),Z2049,Z2049⟩,⟨(R u56 Z2846 56),(zp false [9,24,27] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u16 Z787 16),(zp true [14,31] [32] 0 0 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1426,(zp true [14,31,38] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨bk107.1.2.1.2.2.1,(zp false [23,51] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3070,(R (zp false [17,30,53] [] 0 0 (by decide)) u95 95),Z3070,Z3070⟩⟩,⟨⟨Z1007,(zp true [37,41] [32] 0 1 (by decide)),Z1007,Z1007⟩,⟨Z1593,(R (zp true [21,25,31] [] 0 0 (by decide)) u90 90),Z1593,Z1593⟩,⟨bk49.1.1.1.2.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 33 5 (by decide)),(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.2.2⟩,⟨Z1160,(R (R (R (zp true [11,25,47] [] 0 0 (by decide)) u12 12) u76 76) u90 90),Z1160,Z1160⟩,⟨Z1887,(zp true [26,31,62] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk49.2.1.2.2.1,(zp false [6,20,54] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(zb 59 4 (by decide)),(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1310,(zp true [14,19,41] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨(R u56 (R u8 Z2068 8) 56),(zp false [3,39] [46] 0 1 (by decide)),(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,⟨(R u56 Z2864 56),(zp false [17,18,23] [] 0 0 (by decide)),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z906,(zp true [19,62] [32] 0 1 (by decide)),Z906,Z906⟩,⟨Z1468,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1468,Z1468⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk109.2.2.1.2.1,(zp false [17,57,63] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z1029,(zp true [47,62] [16] 1 0 (by decide)),Z1029,Z1029⟩,⟨(R u16 Z1642 16),(R (zp true [22,25,38] [] 0 0 (by decide)) u90 90),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3357,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(zb 41 1 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),(R Z190 u72 72)⟩,⟨Z1184,(R (R (zp true [11,28,37] [] 0 0 (by decide)) u12 12) u76 76),Z1184,Z1184⟩,⟨(R Z1966 u6 6),(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2770,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u78 Z503 78),(R (R (zp true [11,14] [16] 1 0 (by decide)) u12 12) u76 76),(R (zp false [30,53,57] [] 0 0 (by decide)) u95 95),(R u78 Z503 78)⟩,⟨Z1326,(zp true [14,22,31] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨Z2155,(zp false [17,39] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨Z2956,(zp false [17,23,27] [] 0 0 (by decide)),Z2956,Z2956⟩⟩,⟨⟨Z967,(R (R (zp true [25,61] [16] 1 0 (by decide)) u90 90) u126 126),Z967,Z967⟩,⟨Z1524,(R (R (zp true [19,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1524,Z1524⟩,⟨bk109.2.1.2.1.1,(zp false [53,63] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3235,(R (zp false [18,27,30] [] 0 0 (by decide)) u95 95),Z3235,Z3235⟩⟩,⟨⟨Z1064,(R (R (R (zp true [11,14,59] [] 0 0 (by decide)) u12 12) u76 76) u124 124),Z1064,Z1064⟩,⟨Z1754,(zp true [22,31,62] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.2.2.1.2.1,(R (R (zp false [3,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3500,(zp false [20,51,63] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 20 0 (by decide)),(zp false [23,24,27] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z1071,(R (R (R (zp true [11,19,25] [] 0 0 (by decide)) u12 12) u76 76) u90 90),Z1071,Z1071⟩,⟨Z1771,(R (zp true [22,41,61] [] 0 0 (by decide)) u126 126),Z1771,Z1771⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.2.1.1,(zb 42 0 (by decide)),(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),bk1.2.2.2.1.1⟩,⟨(R Z1195 u95 95),(R (R (R (zp true [11,28,61] [] 0 0 (by decide)) u12 12) u76 76) u126 126),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R u70 Z1976 70),(zp true [31,35,47] [] 0 0 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R (R Z2784 u120 120) u126 126),(R (zp false [6,30,57] [] 0 0 (by decide)) u95 95),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [11,21] [32] 0 1 (by decide)) u12 12) u76 76),(zp false [33,39,57] [] 0 0 (by decide)),bk107.1.1.2.1.2.1⟩,⟨Z1360,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z1360,Z1360⟩,⟨Z2180,(zp false [17,63] [40] 1 0 (by decide)),Z2180,Z2180⟩,⟨Z2965,(zp false [17,23,51] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨Z979,(zp true [28,35] [16] 1 0 (by decide)),Z979,Z979⟩,⟨Z1534,(zp true [19,26,62] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk45.2.1.2.2.1,(zp false [3,6,20] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3248,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z3248,Z3248⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 26 1 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.1⟩,⟨Z1102,(R (R (zp true [11,21,31] [] 0 0 (by decide)) u12 12) u76 76),Z1102,Z1102⟩,⟨Z1838,(R (zp true [25,31,37] [] 0 0 (by decide)) u90 90),Z1838,Z1838⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,39,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(zb 48 2 (by decide)),(zp false [27,53,63] [] 0 0 (by decide)),(R (R u70 Z296 70) u72 72)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R (R (zp true [11,37,38] [] 0 0 (by decide)) u12 12) u76 76),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2023,(zp true [35,37,47] [] 0 0 (by decide)),Z2023,Z2023⟩,⟨Z2833,(zp false [9,17,24] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R (R (zp true [11,59] [16] 0 0 (by decide)) u12 12) u76 76) u124 124),(zp false [39,57,63] [] 0 0 (by decide)),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1401,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1401,Z1401⟩,⟨bk107.1.2.2.2.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk43.2.2.1.2.2.1,(zp false [17,27,57] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨Z996,(zp true [31,62] [16] 0 0 (by decide)),Z996,Z996⟩,⟨Z1582,(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),Z1582,Z1582⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,17,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R u56 Z3275 56),(zp false [18,53,63] [] 0 0 (by decide)),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 30 1 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨(R Z1143 u94 94),(R (R (zp true [11,22,47] [] 0 0 (by decide)) u12 12) u76 76),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1875,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u90 90) u126 126),Z1875,Z1875⟩,⟨(R (R Z2675 u120 120) u124 124),(zp false [6,17,53] [] 0 0 (by decide)),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z351 u72 72),(zb 56 0 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R Z351 u72 72)⟩,⟨Z1279,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u12 12) u76 76),Z1279,Z1279⟩,⟨(R u8 Z2056 8),(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u56 Z2851 56),(zp false [9,27,57] [] 0 0 (by decide)),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [14,47] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1437 u12 12),(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨bk43.2.1.2.1.2.1,(zp false [23,63] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3077,(zp false [17,39,53] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨Z1018,(zp true [37,62] [32] 0 1 (by decide)),Z1018,Z1018⟩,⟨Z1627,(zp true [21,26,28] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk113.1.1.1.2.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(zp false [20,27,39] [] 0 0 (by decide)),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 37 0 (by decide)),(R (zp false [24,30,53] [] 0 0 (by decide)) u95 95),bk65.2.1.1.2.2.1⟩,⟨Z1165,(R (R (zp true [11,26,31] [] 0 0 (by decide)) u12 12) u76 76),Z1165,Z1165⟩,⟨bk45.1.1.2.2.2.2,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨bk113.2.2.2.1.1,(zp false [6,23,57] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(m.conC 7 (by decide)),(R (zp false [30,33,51] [] 0 0 (by decide)) u95 95),bk65.2.2.2.1.2.1⟩,⟨Z1315,(zp true [14,21,22] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨Z2086,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z2086,Z2086⟩,⟨Z2916,(zp false [17,18,51] [] 0 0 (by decide)),Z2916,Z2916⟩⟩,⟨⟨(R Z931 u90 90),(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1509,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1509,Z1509⟩,⟨bk109.1.2.2.2.1,(R (zp false [30,53] [40] 1 0 (by decide)) u95 95),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3176,(zp false [18,20,51] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨Z1034,(R (R (zp true [11,14,21] [] 0 0 (by decide)) u12 12) u76 76),Z1034,Z1034⟩,⟨(R (R Z1673 u94 94) u95 95),(zp true [22,26,41] [] 0 0 (by decide)),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨Z2522,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z2522,Z2522⟩,⟨Z3418,(R (zp false [20,30,53] [] 0 0 (by decide)) u95 95),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 20 5 (by decide)),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.1⟩,⟨Z1082,(R (R (zp true [11,19,35] [] 0 0 (by decide)) u12 12) u76 76),Z1082,Z1082⟩,⟨Z1778,(zp true [22,47,62] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨Z2574,(R (zp false [3,30,39] [] 0 0 (by decide)) u95 95),Z2574,Z2574⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 44 1 (by decide)),(zp false [27,33,53] [] 0 0 (by decide)),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R Z1199 u95 95),(R (R (zp true [11,31,38] [] 0 0 (by decide)) u12 12) u76 76),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u70 Z1984 70),(R (zp true [31,38,61] [] 0 0 (by decide)) u126 126),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u56 Z2789 56),(zp false [6,39,53] [] 0 0 (by decide)),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z559 u76 76),(R (R (zp true [11,26] [32] 0 1 (by decide)) u12 12) u76 76),(zp false [33,51,63] [] 0 0 (by decide)),(R Z559 u76 76)⟩,⟨Z1368,(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),Z1368,Z1368⟩,⟨Z2202,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z2202,Z2202⟩,⟨Z2972,(zp false [17,23,63] [] 0 0 (by decide)),Z2972,Z2972⟩⟩,⟨⟨Z983,(zp true [28,47] [16] 1 0 (by decide)),Z983,Z983⟩,⟨(R Z1543 u14 14),(zp true [19,28,62] [] 0 0 (by decide)),(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,6,54] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨(R Z3262 u95 95),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 27 0 (by decide)),(R (zp false [23,30,54] [] 0 0 (by decide)) u95 95),(R u65 Z34 65)⟩,⟨Z1110,(R (R (zp true [11,21,41] [] 0 0 (by decide)) u12 12) u76 76),Z1110,Z1110⟩,⟨Z1853,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u90 90) u126 126),Z1853,Z1853⟩,⟨Z2628,(zp false [3,53,54] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z310 8),(zb 51 3 (by decide)),(R (R (zp false [29,30,39] [] 0 0 (by decide)) u94 94) u95 95),(R u8 Z310 8)⟩,⟨Z1238,(R (R (R (zp true [11,37,61] [] 0 0 (by decide)) u12 12) u76 76) u126 126),Z1238,Z1238⟩,⟨Z2032,(R (zp true [35,38,61] [] 0 0 (by decide)) u126 126),Z2032,Z2032⟩,⟨(R Z2837 u120 120),(zp false [9,17,57] [] 0 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z750,(R (R (R (zp true [11,61] [16] 1 0 (by decide)) u12 12) u76 76) u126 126),(zp false [51,54,57] [] 0 0 (by decide)),Z750⟩,⟨(R Z1411 u95 95),(zp true [14,28,38] [] 0 0 (by decide)),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨bk107.1.2.2.2.1.1,(zp false [20,57] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z1000,(zp true [35,41] [32] 0 1 (by decide)),Z1000,Z1000⟩,⟨Z1586,(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),Z1586,Z1586⟩,⟨Z2478,(zp false [3,17,57] [] 0 0 (by decide)),Z2478,Z2478⟩,⟨(R u56 Z3279 56),(zp false [20,23,33] [] 0 0 (by decide)),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 31 0 (by decide)),(zp false [23,53,63] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1151,(R (R (R (zp true [11,25,26] [] 0 0 (by decide)) u12 12) u76 76) u90 90),Z1151,Z1151⟩,⟨Z1880,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u90 90) u126 126),Z1880,Z1880⟩,⟨(R (R Z2679 u120 120) u124 124),(zp false [6,18,53] [] 0 0 (by decide)),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(zb 57 4 (by decide)),(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),(R u16 (R u8 Z361 8) 16)⟩,⟨(R Z1301 u90 90),(zp true [14,19,22] [] 0 0 (by decide)),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u56 Z2061 56),(R (R (zp true [59,61,62] [] 0 0 (by decide)) u124 124) u126 126),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2855 56),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [19,35] [16] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R (R Z1460 u76 76) u90 90),(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨bk43.2.1.1.2.2.2,(zp false [27,54] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk45.2.2.2.1.2.2,(zp false [17,51,54] [] 0 0 (by decide)),bk45.2.2.2.1.2.2,bk45.2.2.2.1.2.2⟩⟩,⟨⟨Z1022,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Z1022,Z1022⟩,⟨(R u16 Z1633 16),(zp true [21,37,47] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,20,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3322,(zp false [20,27,63] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z141,(zb 37 4 (by decide)),(zp false [24,39,51] [] 0 0 (by decide)),Z141⟩,⟨Z1172,(R (R (zp true [11,26,41] [] 0 0 (by decide)) u12 12) u76 76),Z1172,Z1172⟩,⟨bk109.1.1.2.1.2,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [6,27,30] [] 0 0 (by decide)) u95 95),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z469,(zb 62 0 (by decide)),(R (zp false [30,39,54] [] 0 0 (by decide)) u95 95),Z469⟩,⟨Z1319,(zp true [14,21,41] [] 0 0 (by decide)),Z1319,Z1319⟩,⟨(R (R Z2101 u72 72) u120 120),(zp false [17,18] [46] 0 1 (by decide)),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z936,(R (zp true [25,31] [16] 1 0 (by decide)) u90 90),Z936,Z936⟩,⟨(R (R Z1515 u94 94) u95 95),(zp true [19,22,35] [] 0 0 (by decide)),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨bk109.2.1.1.2.2.2,(zp false [39,51] [40] 1 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3182,(zp false [18,23,39] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨Z1038,(R (R (zp true [11,14,28] [] 0 0 (by decide)) u12 12) u76 76),Z1038,Z1038⟩,⟨(R (R Z1677 u80 80) u94 94),(R (zp true [22,28,61] [] 0 0 (by decide)) u126 126),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨bk49.1.2.1.2.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3488,(zp false [20,33,57] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 24 1 (by decide)),(zp false [23,27,54] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1091,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u12 12) u76 76),Z1091,Z1091⟩,⟨Z1782,(R (zp true [25,26,28] [] 0 0 (by decide)) u90 90),Z1782,Z1782⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 47 0 (by decide)),(zp false [27,39,57] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨(R u56 Z1208 56),(R (R (R (zp true [11,31,61] [] 0 0 (by decide)) u12 12) u76 76) u126 126),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u70 Z1988 70),(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u56 Z2795 56),(zp false [6,51,53] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [11,31] [32] 0 1 (by decide)) u12 12) u76 76),(zp false [39,51,53] [] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1381,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1381,Z1381⟩,⟨Z2206,(zp false [20,23] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨(R (R Z2996 u90 90) u124 124),(zp false [17,24,53] [] 0 0 (by decide)),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z988,(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),Z988,Z988⟩,⟨Z1574,(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),Z1574,Z1574⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [3,9,39] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u56 Z3266 56),(R (zp false [18,30,54] [] 0 0 (by decide)) u95 95),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 28 0 (by decide)),(zp false [23,33,51] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1125,(R (R (zp true [11,21,62] [] 0 0 (by decide)) u12 12) u76 76),Z1125,Z1125⟩,⟨Z1863,(R (zp true [25,37,47] [] 0 0 (by decide)) u90 90),Z1863,Z1863⟩,⟨(R u56 Z2640 56),(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z343,(zb 53 5 (by decide)),(R (R (zp false [29,30,57] [] 0 0 (by decide)) u94 94) u95 95),Z343⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R (R (zp true [11,38,61] [] 0 0 (by decide)) u12 12) u76 76) u126 126),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2046,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),Z2046,Z2046⟩,⟨(R u56 Z2843 56),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z776 u95 95),(R (zp true [14,25] [16] 1 0 (by decide)) u90 90),(zp false [53,54,63] [] 0 0 (by decide)),(R Z776 u95 95)⟩,⟨Z1417,(zp true [14,28,62] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [23,30] [40] 1 0 (by decide)) u95 95),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3063,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z3063,Z3063⟩⟩,⟨⟨Z1004,(zp true [35,62] [32] 0 1 (by decide)),Z1004,Z1004⟩,⟨Z1590,(zp true [21,22,62] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨(R Z2485 u80 80),(zp false [3,18,27] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3283,(zp false [20,23,54] [] 0 0 (by decide)),Z3283,Z3283⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 33 1 (by decide)),(zp false [24,27,53] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1155,(R (R (R (zp true [11,25,37] [] 0 0 (by decide)) u12 12) u76 76) u90 90),Z1155,Z1155⟩,⟨Z1884,(zp true [26,31,38] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk49.2.2.1.1.1,(zp false [6,20,39] [] 0 0 (by decide)),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(zb 59 2 (by decide)),(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1306,(zp true [14,19,35] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨(R u56 (R u8 Z2065 8) 56),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R u56 (R u8 Z2065 8) 56),(R u56 (R u8 Z2065 8) 56)⟩,⟨(R u56 Z2859 56),(zp false [9,53,63] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z898,(zp true [19,41] [32] 0 1 (by decide)),Z898,Z898⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨bk109.2.2.2.2.2.1,(zp false [17,53,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z1026,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z1026,Z1026⟩,⟨(R u16 Z1637 16),(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.1.2.1.1,(zp false [3,23,27] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3328,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z183,(zb 38 4 (by decide)),(zp false [24,57,63] [] 0 0 (by decide)),Z183⟩,⟨Z1178,(R (R (zp true [11,26,62] [] 0 0 (by decide)) u12 12) u76 76),Z1178,Z1178⟩,⟨Z1949,(zp true [28,35,47] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨(R u56 Z2750 56),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z484 u14 14),(zb 62 3 (by decide)),(R (zp false [30,51,57] [] 0 0 (by decide)) u95 95),(R Z484 u14 14)⟩,⟨Z1323,(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),Z1323,Z1323⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [17,23] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2947,(zp false [17,20,53] [] 0 0 (by decide)),Z2947,Z2947⟩⟩,⟨⟨Z959,(R (zp true [25,47] [16] 1 0 (by decide)) u90 90),Z959,Z959⟩,⟨Z1520,(R (zp true [19,25,38] [] 0 0 (by decide)) u90 90),Z1520,Z1520⟩,⟨bk109.1.2.1.2.2.1,(zp false [51,54] [40] 1 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3220,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z3220,Z3220⟩⟩,⟨⟨Z1042,(R (R (zp true [11,14,38] [] 0 0 (by decide)) u12 12) u76 76),Z1042,Z1042⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [22,31,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,27,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3495,(zp false [20,51,53] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 25 1 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.2⟩,⟨Z1096,(R (R (zp true [11,21,22] [] 0 0 (by decide)) u12 12) u76 76),Z1096,Z1096⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [25,28,31] [] 0 0 (by decide)) u90 90),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 47 4 (by decide)),(zp false [27,51,57] [] 0 0 (by decide)),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u8 Z1215 8),(R (R (zp true [11,35,47] [] 0 0 (by decide)) u12 12) u76 76),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2017,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z2017,Z2017⟩,⟨Z2827,(zp false [6,53,54] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [11,38] [32] 0 1 (by decide)) u12 12) u76 76),(zp false [39,53,54] [] 0 0 (by decide)),bk109.1.1.1.1.1⟩,⟨Z1390,(zp true [14,26,28] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk43.2.2.2.1.2.1,(zp false [17,27,39] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z992,(zp true [31,47] [16] 1 0 (by decide)),Z992,Z992⟩,⟨Z1578,(R (zp true [19,35,61] [] 0 0 (by decide)) u126 126),Z1578,Z1578⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,17,24] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3270,(zp false [18,39,53] [] 0 0 (by decide)),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 29 0 (by decide)),(zp false [23,39,54] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨(R u70 Z1133 70),(R (R (zp true [11,22,35] [] 0 0 (by decide)) u12 12) u76 76),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1869,(R (zp true [25,38,41] [] 0 0 (by decide)) u90 90),Z1869,Z1869⟩,⟨Z2648,(zp false [6,17,27] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨(R Z347 u72 72),(zb 55 2 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R Z347 u72 72)⟩,⟨Z1258,(R (R (R (zp true [11,41,61] [] 0 0 (by decide)) u12 12) u76 76) u126 126),Z1258,Z1258⟩,⟨Z2051,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),Z2051,Z2051⟩,⟨(R u56 Z2847 56),(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(zp true [14,35] [32] 0 1 (by decide)),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1428,(zp true [14,31,41] [] 0 0 (by decide)),Z1428,Z1428⟩,⟨bk107.2.1.1.2.1.2,(zp false [23,51] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3073,(R (zp false [17,30,57] [] 0 0 (by decide)) u95 95),Z3073,Z3073⟩⟩,⟨⟨Z1008,(zp true [37,47] [16] 1 0 (by decide)),Z1008,Z1008⟩,⟨Z1594,(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),Z1594,Z1594⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(zp false [20,24,53] [] 0 0 (by decide)),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 35 0 (by decide)),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.1⟩,⟨Z1161,(R (R (R (R (zp true [11,25,59] [] 0 0 (by decide)) u12 12) u76 76) u90 90) u124 124),Z1161,Z1161⟩,⟨Z1888,(zp true [26,35,47] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨bk113.2.2.1.2.1,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z406,(m.conC 0 (by decide)),(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),Z406⟩,⟨Z1311,(zp true [14,19,47] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨(R u56 (R u8 Z2069 8) 56),(zp false [3,51] [46] 0 1 (by decide)),(R u56 (R u8 Z2069 8) 56),(R u56 (R u8 Z2069 8) 56)⟩,⟨(R u56 Z2865 56),(zp false [17,18,27] [] 0 0 (by decide)),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z907,(zp true [21,35] [32] 0 1 (by decide)),Z907,Z907⟩,⟨Z1471,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),Z1471,Z1471⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R Z3153 u126 126),(zp false [18,20,23] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1030,(R (R (zp true [59,61] [32] 0 1 (by decide)) u124 124) u126 126),Z1030,Z1030⟩,⟨Z1643,(R (zp true [22,25,41] [] 0 0 (by decide)) u90 90),Z1643,Z1643⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,23,51] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3359,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(zb 41 2 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),(R (R Z192 u72 72) u76 76)⟩,⟨Z1186,(R (R (zp true [11,28,38] [] 0 0 (by decide)) u12 12) u76 76),Z1186,Z1186⟩,⟨(R Z1967 u6 6),(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2779,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z2779,Z2779⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (zp true [11,14] [32] 0 1 (by decide)) u12 12) u76 76),(R (zp false [30,53,63] [] 0 0 (by decide)) u95 95),(R (R Z509 u76 76) u90 90)⟩,⟨Z1327,(zp true [14,22,37] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨Z2175,(zp false [17,39] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨Z2957,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z2957,Z2957⟩⟩,⟨⟨Z968,(R (R (zp true [25,61] [32] 0 1 (by decide)) u90 90) u126 126),Z968,Z968⟩,⟨Z1526,(R (zp true [19,25,62] [] 0 0 (by decide)) u90 90),Z1526,Z1526⟩,⟨(R u109 Z2328 109),(zp false [53,63] [46] 0 1 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3236,(zp false [18,27,51] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨Z1065,(R (R (R (zp true [11,14,61] [] 0 0 (by decide)) u12 12) u76 76) u126 126),Z1065,Z1065⟩,⟨Z1755,(R (zp true [22,37,61] [] 0 0 (by decide)) u126 126),Z1755,Z1755⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3501,(zp false [20,53,54] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
