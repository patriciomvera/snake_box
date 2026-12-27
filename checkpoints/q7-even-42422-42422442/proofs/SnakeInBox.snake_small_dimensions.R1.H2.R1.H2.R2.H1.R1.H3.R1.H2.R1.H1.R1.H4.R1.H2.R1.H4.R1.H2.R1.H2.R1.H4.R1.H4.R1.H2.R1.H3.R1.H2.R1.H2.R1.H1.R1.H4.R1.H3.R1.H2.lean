import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s30740 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90117) (lf 90117)) (node (lf 105014032031887) (lf 109962102308936) (lf 105014032031887) (lf 105014032031887)) (node (lf 16443154611) (lf 837768491032854580) (lf 16443154611) (lf 16443154611)) (node (lf 6510288981) (lf 765702107344224292) (lf 6510288981) (lf 6510288981))) (node (node (lf 92918464454791) (lf 3375413) (lf 92918464454791) (lf 92918464454791)) (node (lf 26940786663433) (lf 6420178589958019465240) (lf 26940786663433) (lf 26940786663433)) (node (lf 9224227824150620029098) (lf 950356287794053132) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990891) (lf 8560081973902582349860) (lf 1990891) (lf 1990891))) (node (node (lf 81604190059559036492267526) (lf 3342691) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 59926672416781) (lf 98960341893148) (lf 59926672416781) (lf 59926672416781)) (node (lf 117111747322053) (lf 6494019600652427411464) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925227) (lf 9002866888664269963312) (lf 1925227) (lf 1925227))) (node (node (lf 117110136316053) (lf 10939531292) (lf 117110136316053) (lf 117110136316053)) (node (lf 131403384938639) (lf 7822230227550390878248) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920488879339945998) (lf 765699907113009166) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 136905641320629))) (node (node (node (lf 1597587) (lf 3293461) (lf 1597587) (lf 1597587)) (node (lf 352291) (lf 756683904920027152) (lf 352291) (lf 352291)) (node (lf 65425170161703) (lf 837769590544482358) (lf 65425170161703) (lf 65425170161703)) (node (lf 761931) (lf 1071947981517602854) (lf 761931) (lf 761931))) (node (node (lf 1138699) (lf 3350935) (lf 1138699) (lf 1138699)) (node (lf 15637749927) (lf 783709902341521432) (lf 15637749927) (lf 15637749927)) (node (lf 35738221912093) (lf 950362886474530852) (lf 35738221912093) (lf 35738221912093)) (node (lf 6778560549) (lf 8707745998485074772004) (lf 6778560549) (lf 6778560549))) (node (node (lf 26939175854093) (lf 3482023) (lf 26939175854093) (lf 26939175854093)) (node (lf 130304812916909) (lf 954875276826345500) (lf 130304812916909) (lf 130304812916909)) (node (lf 15503843527) (lf 6567680478356856487948) (lf 15503843527) (lf 15503843527)) (node (lf 15906726093) (lf 8560172059089269456956) (lf 15906726093) (lf 15906726093))) (node (node (lf 12282175639) (lf 92369916002344) (lf 12282175639) (lf 12282175639)) (node (lf 35737416605713) (lf 927833888658145320) (lf 35737416605713) (lf 35737416605713)) (node (lf 1679505) (lf 6936723447322287325198) (lf 1679505) (lf 1679505)) (lf 16712130743))) (node (node (node (lf 13221568645) (lf 3440927) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 756683908678221840) (lf 99517413499013) (lf 99517413499013)) (node (lf 12282405017) (lf 954865381221597242) (lf 12282405017) (lf 12282405017)) (node (lf 2056347) (lf 1062946279820984368) (lf 2056347) (lf 2056347))) (node (node (lf 42333143932939) (lf 3408201) (lf 42333143932939) (lf 42333143932939)) (node (lf 90067113590792198824411146) (lf 954846689523925016) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 35738356211743) (lf 1098994320172548156) (lf 35738356211743) (lf 35738356211743)) (node (lf 7449927719) (lf 9002812839971183280166) (lf 7449927719) (lf 7449927719))) (node (node (lf 11879456911) (lf 3539325) (lf 11879456911) (lf 11879456911)) (node (lf 61026184060967) (lf 783713203023888414) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668906181) (lf 1071944681640542220) (lf 128107668906181) (lf 128107668906181)) (lf 1958063)) (node (node (lf 10805780629) (lf 98966985769012) (lf 10805780629) (lf 10805780629)) (node (lf 1466419) (lf 94564442964012) (lf 1466419) (lf 1466419)) (node (lf 134704738771093) (lf 882793497827508244) (lf 134704738771093) (lf 134704738771093)) (lf 1007675))) (node (node (node (lf 13355786375) (lf 3457321) (lf 13355786375) (lf 13355786375)) (node (lf 96218610196615) (lf 954842291477413904) (lf 96218610196615) (lf 96218610196615)) (node (lf 33539064487979) (lf 1117005965339246656) (lf 33539064487979) (lf 33539064487979)) (node (lf 778271) (lf 1099008062188847212) (lf 778271) (lf 778271))) (node (node (lf 774698310208405636) (lf 3424599) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1417261) (lf 954849988058529820) (lf 1417261) (lf 1417261)) (node (lf 12819226783) (lf 855771899257929736) (lf 12819226783) (lf 12819226783)) (node (lf 13282196222757233557544) (lf 7231970447087142141994) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 12013707411) (lf 954870333587488792) (lf 12013707411) (lf 12013707411)) (node (lf 105015240155307) (lf 954849988058808350) (lf 105015240155307) (lf 105015240155307)) (node (lf 13758980237) (lf 8560081960708442816524) (lf 13758980237) (lf 13758980237)) (lf 130857723297968)) (node (node (lf 15944730714125) (lf 107214866743354) (lf 15944730714125) (lf 15944730714125)) (node (lf 1482805) (lf 9150422825756193669166) (lf 1482805) (lf 1482805)) (node (lf 974919) (lf 6936741465019331723284) (lf 974919) (lf 974919)) (lf 16779165886)))) (node (node (node (node (lf 1138821) (lf 3195149) (lf 1138821) (lf 1138821)) (node (lf 855771900802187406) (lf 116559172075604) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12685058213) (lf 918833285130879028) (lf 12685058213) (lf 12685058213)) (node (lf 6510288969) (lf 882795697656070180) (lf 6510288969) (lf 6510288969))) (node (node (lf 84122371432581) (lf 3522869) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727649128485) (lf 7600770210677578252312) (lf 57727649128485) (lf 57727649128485)) (node (lf 1548349) (lf 950362885400789012) (lf 1548349) (lf 1548349)) (node (lf 1597603) (lf 6936777502612443775012) (lf 1597603) (lf 1597603))) (node (node (lf 113810124972175) (lf 3309929) (lf 113810124972175) (lf 113810124972175)) (node (lf 59927477723149) (lf 100062001020956) (lf 59927477723149) (lf 59927477723149)) (node (lf 125908377182341) (lf 8560081958509419560968) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040960235) (lf 9003083061446384140336) (lf 16040960235) (lf 16040960235))) (node (node (lf 954862087250813074) (lf 878294296917508126) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8781505959783715651726) (lf 837761893963087912) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13893165199) (lf 882793497424855054) (lf 13893165199) (lf 13893165199)) (lf 136905641074869))) (node (node (node (lf 1409359877) (lf 3424537) (lf 1409359877) (lf 1409359877)) (node (lf 1400995) (lf 927820693310242832) (lf 1400995) (lf 1400995)) (node (lf 11437512784544503480342) (lf 927841584031465526) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 680011) (lf 846770199171924010) (lf 680011) (lf 680011))) (node (node (lf 9597722763) (lf 3473729) (lf 9597722763) (lf 9597722763)) (node (lf 128104984289445) (lf 6862999526919656341528) (lf 128104984289445) (lf 128104984289445)) (node (lf 4094074909) (lf 950362886608748582) (lf 4094074909) (lf 4094074909)) (node (lf 15638241445) (lf 6936741474914936373286) (lf 15638241445) (lf 15638241445))) (node (node (lf 1225005488064806924) (lf 3342709) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 6936768500368374268044) (lf 116554675683356) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 40136939708425) (lf 6051198665889813790732) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906480301) (lf 8781695117560772362300) (lf 15906480301) (lf 15906480301))) (node (node (lf 12282224791) (lf 810742501865848876) (lf 12282224791) (lf 12282224791)) (node (lf 11215908654132681342992) (lf 783720899605282860) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 942163) (lf 6936777490517815869454) (lf 942163) (lf 942163)) (lf 2023607))) (node (node (node (lf 11074183301) (lf 3178789) (lf 11074183301) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 7379481334988652527632) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16711606425) (lf 927843784262795322) (lf 16711606425) (lf 16711606425)) (node (lf 794717) (lf 1044932980823097394) (lf 794717) (lf 794717))) (node (node (lf 42333143965709) (lf 3391821) (lf 42333143965709) (lf 42333143965709)) (node (lf 96218878664843) (lf 900803494800850968) (lf 96218878664843) (lf 96218878664843)) (node (lf 34638576082975) (lf 720654014831771656) (lf 34638576082975) (lf 34638576082975)) (node (lf 15638257831) (lf 8707709970787567370278) (lf 15638257831) (lf 15638257831))) (node (node (lf 97317584773261) (lf 107212047908880) (lf 97317584773261) (lf 97317584773261)) (node (lf 34637770743847) (lf 810734798640676894) (lf 34637770743847) (lf 34637770743847)) (node (lf 128107668906121) (lf 6936714439023520940044) (lf 128107668906121) (lf 128107668906121)) (lf 16040911023)) (node (node (lf 14563942553) (lf 878304194132918326) (lf 14563942553) (lf 14563942553)) (node (lf 63225610002451) (lf 954857685445673004) (lf 63225610002451) (lf 63225610002451)) (node (lf 8117540287063797563540) (lf 6125057704176870785044) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16846315707))) (node (node (node (lf 13356032135) (lf 3309867) (lf 13356032135) (lf 13356032135)) (node (lf 127005875364007) (lf 900799096754339856) (lf 127005875364007) (lf 127005875364007)) (node (lf 94905178124558541550665754) (lf 954873078608461896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876647) (lf 8560036937906308562980) (lf 876647) (lf 876647))) (node (node (lf 918828891447050372) (lf 3490139) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 59926672416811) (lf 92363272028188) (lf 59926672416811) (lf 59926672416811)) (node (lf 4362575921) (lf 6125057697579801018376) (lf 4362575921) (lf 4362575921)) (node (lf 136904835915977) (lf 9002857878166480322602) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1220629) (lf 107212987154460) (lf 1220629) (lf 1220629)) (node (lf 97318524477583) (lf 9150512888952648220702) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758931085) (lf 7231970430594467725324) (lf 13758931085) (lf 13758931085)) (lf 16443662515)) (node (node (lf 10478164998020038606860) (lf 112163272884288) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 29140480991253) (lf 954858784151830574) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777875) (lf 6936777493816350752788) (lf 1777875) (lf 1777875)) (lf 991297)))) (node (node (node (node (lf 1138823) (lf 3326221) (lf 1138823) (lf 1138823)) (node (lf 88521290481808) (lf 136347495694403) (lf 88521290481808) (lf 88521290481808)) (node (lf 16443154597) (lf 1116991671687970868) (lf 16443154597) (lf 16443154597)) (node (lf 8120901657) (lf 1098968479770247204) (lf 8120901657) (lf 8120901657))) (node (node (lf 110512261177481) (lf 3506487) (lf 110512261177481) (lf 110512261177481)) (node (lf 10920940892388331929608) (lf 6420223625954293252120) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 33539064504365) (lf 116010289201200) (lf 33539064504365) (lf 33539064504365)) (node (lf 7852597349) (lf 7010609514903689986084) (lf 7852597349) (lf 7852597349))) (node (node (lf 6420178585566483398790) (lf 3244397) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915460059301) (lf 1116994970222805020) (lf 103915460059301) (lf 103915460059301)) (node (lf 8412670172895966150788) (lf 7010609499510527197192) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943819) (lf 9002857882564526833714) (lf 16040943819) (lf 16040943819))) (node (node (lf 2080579607) (lf 878304192522305566) (lf 2080579607) (lf 2080579607)) (node (lf 26941189365801) (lf 918826688061112360) (lf 26941189365801) (lf 26941189365801)) (node (lf 131405532684431) (lf 1098966279539032078) (lf 131405532684431) (lf 131405532684431)) (lf 1117027414004367540))) (node (node (node (lf 2483134469) (lf 3375389) (lf 2483134469) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 6420178585559972954128) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819292327) (lf 900819987475267638) (lf 12819292327) (lf 12819292327)) (node (lf 104576584825608356753915930) (lf 1062942981286101034) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 11476787339) (lf 3178821) (lf 11476787339) (lf 11476787339)) (node (lf 11879653513) (lf 819738701508034584) (lf 11879653513) (lf 11879653513)) (node (lf 12685099188) (lf 846774592051052594) (lf 12685099188) (lf 12685099188)) (node (lf 16443547845) (lf 6936768496512700645414) (lf 16443547845) (lf 16443547845))) (node (node (lf 88520417992845) (lf 3473785) (lf 88520417992845) (lf 88520417992845)) (node (lf 8707709974640019669132) (lf 7600815249972386922526) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12101460469257547055112) (lf 747685508469276684) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1648378493627318318)) (node (node (lf 1261021641035644936) (lf 819750800632234030) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 97318524493969) (lf 819749694476828716) (lf 97318524493969) (lf 97318524493969)) (node (lf 1990867) (lf 8707709957593427836942) (lf 1990867) (lf 1990867)) (lf 13872496543863466164312))) (node (node (node (lf 1105927) (lf 3309861) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 810727104206766096) (lf 30239724216359) (lf 30239724216359)) (node (lf 16711491737) (lf 954873077803057216) (lf 16711491737) (lf 16711491737)) (node (lf 6241820701) (lf 882808891795603516) (lf 6241820701) (lf 6241820701))) (node (node (lf 81000834017446539126980612) (lf 3457359) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816082649227) (lf 1116976278525444120) (lf 102816082649227) (lf 102816082649227)) (node (lf 11732417495893667069982) (lf 6567707497755597504520) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15503777959) (lf 8781532975879558823974) (lf 15503777959) (lf 15503777959))) (node (node (lf 10805715081) (lf 734173610880778264) (lf 10805715081) (lf 10805715081)) (node (lf 61027123585067) (lf 819742000042917918) (lf 61027123585067) (lf 61027123585067)) (node (lf 15772262603) (lf 8707601870102859120652) (lf 15772262603) (lf 15772262603)) (lf 16040960177)) (node (node (lf 3959660571) (lf 100066497658934) (lf 3959660571) (lf 3959660571)) (node (lf 102816485367955) (lf 7379508373079091216430) (lf 102816485367955) (lf 102816485367955)) (node (lf 729171) (lf 7010501419716539875348) (lf 729171) (lf 729171)) (lf 892989))) (node (node (node (lf 22541666230281) (lf 3457327) (lf 22541666230281) (lf 22541666230281)) (node (lf 8486322024707362447522) (lf 1116971880478933008) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 105016045559963) (lf 954876377143345230) (lf 105016045559963) (lf 105016045559963)) (node (lf 1925349) (lf 6936741473815424745508) (lf 1925349) (lf 1925349))) (node (node (lf 25839664226311) (lf 3440993) (lf 25839664226311) (lf 25839664226311)) (node (lf 33538124898317) (lf 94564442800156) (lf 33538124898317) (lf 33538124898317)) (node (lf 1614019) (lf 8560027915313891016712) (lf 1614019) (lf 1614019)) (node (lf 15638241449) (lf 9002812845468741419056) (lf 15638241449) (lf 15638241449))) (node (node (lf 46730922074117) (lf 102265520603164) (lf 46730922074117) (lf 46730922074117)) (node (lf 105015105904807) (lf 774711499179786280) (lf 105015105904807) (lf 105015105904807)) (node (lf 121509793800333) (lf 9002857861673805905932) (lf 121509793800333) (lf 121509793800333)) (lf 2007157)) (node (node (lf 10551960982613777399830) (lf 116561319460928) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 64325524299813) (lf 918829987938271278) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728711) (lf 7010609506107596963860) (lf 1728711) (lf 1728711)) (lf 3227907)))) (node (node (node (node (lf 1204363) (lf 3522833) (lf 1204363) (lf 1204363)) (node (lf 88521290481808) (lf 684626312492679184) (lf 88521290481808) (lf 88521290481808)) (node (lf 134702859460757) (lf 918833286473154612) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711885001) (lf 846768000148668454) (lf 16711885001) (lf 16711885001))) (node (node (lf 7379454313395251101828) (lf 3473723) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 6715389545532692463640) (lf 128104447402149) (lf 128104447402149)) (node (lf 4094124077) (lf 103364831207484) (lf 4094124077) (lf 4094124077)) (node (lf 7315693637) (lf 8781496945983028166692) (lf 7315693637) (lf 7315693637))) (node (node (lf 7600842271574581174406) (lf 3244399) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 130303739125901) (lf 116553870213148) (lf 130303739125901) (lf 130303739125901)) (node (lf 98531217785703672605851654) (lf 8781496930589865377800) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023324234301610) (lf 8560145037491505184828) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3691175943) (lf 918841536971112478) (lf 3691175943) (lf 3691175943)) (node (lf 26941189333009) (lf 1116985074618204200) (lf 26941189333009) (lf 26941189333009)) (node (lf 13893181585) (lf 6936714440123032567822) (lf 13893181585) (lf 13893181585)) (lf 7986896951))) (node (node (node (lf 4630814725) (lf 3490077) (lf 4630814725) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 6420223621556246741008) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105015642841255) (lf 1116992771199860790) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056403) (lf 846773497706807344) (lf 2056403) (lf 2056403))) (node (node (lf 7453250302387237781643) (lf 3293509) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1400875) (lf 9150422813661565763608) (lf 1400875) (lf 1400875)) (node (lf 35738356244535) (lf 1062952873400885308) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892455) (lf 8707655927592038826022) (lf 1892455) (lf 1892455))) (node (node (lf 97316511015049) (lf 3391869) (lf 97316511015049) (lf 97316511015049)) (node (lf 26941189349391) (lf 6641611579735509680158) (lf 26941189349391) (lf 26941189349391)) (node (lf 13490512009) (lf 855771899526365196) (lf 13490512009) (lf 13490512009)) (lf 1958123)) (node (node (lf 1261056275853246472) (lf 900827139535339566) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 11879686313) (lf 900814488306450476) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400632900) (lf 765699907515662356) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16712114393))) (node (node (node (lf 79187223900077411688054791) (lf 3227943) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 88859811084653856798556166) (lf 837748701971038224) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 136351657033880) (lf 112156629106752) (lf 136351657033880) (lf 136351657033880)) (node (lf 14832804045) (lf 1098981673909780540) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552835723) (lf 3391829) (lf 112711552835723) (lf 112711552835723)) (node (lf 8633913991695816810658) (lf 837756396002066460) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12819325103) (lf 747685508200841224) (lf 12819325103) (lf 12819325103)) (node (lf 13282196222757368004680) (lf 8707655929791062081578) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1204243) (lf 837759151089598488) (lf 1204243) (lf 1204243)) (node (lf 61026049777679) (lf 9150422816960100646942) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 6936741460621285212172) (lf 59928551661581) (lf 59928551661581)) (lf 1941737)) (node (node (lf 12550660251) (lf 900827140340645946) (lf 12550660251) (lf 12550660251)) (node (lf 8929061901273753084066) (lf 819750796135940142) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 680007) (lf 6494001592850987663380) (lf 680007) (lf 680007)) (lf 16846348479))) (node (node (node (lf 79790579942186610048679940) (lf 3244337) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 83567178907672) (lf 1384489) (lf 1384489)) (node (lf 105015911211163) (lf 950356287525617672) (lf 105015911211163) (lf 105015911211163)) (node (lf 1925351) (lf 6567833613938326896676) (lf 1925351) (lf 1925351))) (node (node (lf 43433863553039) (lf 3539297) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941055082509) (lf 900815587817930780) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734412161093) (lf 6936723444023752441864) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712016041) (lf 8707709976285125509168) (lf 16712016041) (lf 16712016041))) (node (node (lf 83418980840616371454885892) (lf 4496818204) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 131404458746027) (lf 783718700582027304) (lf 131404458746027) (lf 131404458746027)) (node (lf 1695823) (lf 6124985643284297842702) (lf 1695823) (lf 1695823)) (lf 66528305913909)) (node (node (lf 105014166282395) (lf 13087014976) (lf 105014166282395) (lf 105014166282395)) (node (lf 11363716799950764785684) (lf 1116988373153349678) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1630359) (lf 9002857866071852417044) (lf 1630359) (lf 1630359)) (lf 3318163))))) (node (node (node (node (node (lf 90119) (lf 3490055) (lf 90119) (lf 90119)) (node (lf 105014031999119) (lf 109964249792584) (lf 105014031999119) (lf 105014031999119)) (node (lf 103915996995749) (lf 837768493180338228) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973385289) (lf 792723705108496420) (lf 5973385289) (lf 5973385289))) (node (node (lf 92919001325703) (lf 3391797) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727649128487) (lf 6641539518842936737816) (lf 57727649128487) (lf 57727649128487)) (node (lf 9224227824150620029082) (lf 950362884863918092) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925283) (lf 8707655926492527198244) (lf 1925283) (lf 1925283))) (node (node (lf 87420906365067) (lf 3178857) (lf 87420906365067) (lf 87420906365067)) (node (lf 33538124849165) (lf 98962489376796) (lf 33538124849165) (lf 33538124849165)) (node (lf 125908377215173) (lf 6936741458422261956616) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449976939) (lf 8707746005082144538672) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136283269) (lf 6442999836) (lf 117110136283269) (lf 117110136283269)) (node (lf 7010555477762724118670) (lf 810740298346299432) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920488879339913230) (lf 792721504877281294) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 134706483601589))) (node (node (node (lf 7158066364012550996100) (lf 3326229) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 417827) (lf 783705503086903312) (lf 417827) (lf 417827)) (node (lf 11437260579116744491030) (lf 837769592691966006) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1007709) (lf 1098969579281874982) (lf 1007709) (lf 1007709))) (node (node (lf 1006739467) (lf 3375425) (lf 1006739467) (lf 1006739467)) (node (lf 128104447402121) (lf 7379481339386699038744) (lf 128104447402121) (lf 128104447402121)) (node (lf 4362575917) (lf 1044951123033391140) (lf 4362575917) (lf 4362575917)) (node (lf 15906709733) (lf 8707908128071660404772) (lf 15906709733) (lf 15906709733))) (node (node (lf 26939175854089) (lf 3178869) (lf 26939175854089) (lf 26939175854089)) (node (lf 130304007577741) (lf 112156629106716) (lf 130304007577741) (lf 130304007577741)) (node (lf 15503777927) (lf 6936615359831718608908) (lf 15503777927) (lf 15503777927)) (node (lf 15906726061) (lf 8707746011679214305340) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671546515) (lf 107213658521640) (lf 10671546515) (lf 10671546515)) (node (lf 35737416572945) (lf 954855486422417448) (lf 35737416572945) (lf 35737416572945)) (node (lf 1646737) (lf 8781397854696597929998) (lf 1646737) (lf 1646737)) (lf 2023667))) (node (node (node (lf 10000375941) (lf 3473695) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 774698305040252944) (lf 125906229502117) (lf 125906229502117)) (node (lf 16711606453) (lf 102261024358458) (lf 16711606453) (lf 16711606453)) (node (lf 1126020867216195738) (lf 1071953479075741744) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 42334217674763) (lf 3424585) (lf 42334217674763) (lf 42334217674763)) (node (lf 90068884478223274941366282) (lf 83569326686232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 35738356146207) (lf 1098982770468347966) (lf 35738356146207) (lf 35738356146207)) (node (lf 16040927463) (lf 7010609516003201613862) (lf 16040927463) (lf 16040927463))) (node (node (lf 88520417976457) (lf 3383707) (lf 88520417976457) (lf 88520417976457)) (node (lf 34637904994319) (lf 9150368773764572102686) (lf 34637904994319) (lf 34637904994319)) (node (lf 15638143177) (lf 1098966279404814348) (lf 15638143177) (lf 15638143177)) (lf 16040714415)) (node (node (lf 10268876937) (lf 107214463828020) (lf 10268876937) (lf 10268876937)) (node (lf 32439284441139) (lf 1116987273641459756) (lf 32439284441139) (lf 32439284441139)) (node (lf 134705007206549) (lf 1044923084413141012) (lf 134705007206549) (lf 134705007206549)) (lf 2056435))) (node (node (node (lf 11208351879) (lf 3162411) (lf 11208351879) (lf 11208351879)) (node (lf 127005338443943) (lf 79171280175120) (lf 127005338443943) (lf 127005338443943)) (node (lf 34638576115755) (lf 116554675683392) (lf 34638576115755) (lf 34638576115755)) (node (lf 1585320401457348696) (lf 6494001601647080685604) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 918813498284261508) (lf 3473751) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055131685) (lf 86867861291036) (lf 26941055131685) (lf 26941055131685)) (node (lf 860289795624386718) (lf 1044923083607834632) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16712016103) (lf 8560136020396645777450) (lf 16712016103) (lf 16712016103))) (node (node (lf 12013723795) (lf 89620398997528) (lf 12013723795) (lf 12013723795)) (node (lf 97318524510351) (lf 86867861569566) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886871749) (lf 8707655913298387664908) (lf 130305886871749) (lf 130305886871749)) (lf 1990771)) (node (node (lf 33537050976269) (lf 109962102112320) (lf 33537050976269) (lf 33537050976269)) (node (lf 33538661834789) (lf 900815587818078254) (lf 33538661834789) (lf 33538661834789)) (node (lf 581655) (lf 6567833605142233874452) (lf 581655) (lf 581655)) (lf 16510730430)))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 1204357) (lf 1204357)) (node (lf 855771900802154638) (lf 116561319559252) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12685058197) (lf 927840484519837748) (lf 12685058197) (lf 12685058197)) (node (lf 6510288921) (lf 1044925284241702948) (lf 6510288921) (lf 6510288921))) (node (node (lf 92918464454789) (lf 3359031) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727112224777) (lf 7822131139562495524888) (lf 57727112224777) (lf 57727112224777)) (node (lf 35738222026805) (lf 116009483894820) (lf 35738222026805) (lf 35738222026805)) (node (lf 8929278100447367282850) (lf 7010564478907416199204) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96217938911371) (lf 3342697) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318390292645) (lf 102258876825628) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412670172896167502018) (lf 8707655911099364409352) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16846266603) (lf 7010609522600271380530) (lf 16846266603) (lf 16846266603))) (node (node (lf 954862087049461892) (lf 878297595452440606) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8781505959783715618958) (lf 837761896110571560) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040714383) (lf 1044923084010487822) (lf 16040714383) (lf 16040714383)) (lf 134705544077493))) (node (node (node (lf 2483101701) (lf 3473689) (lf 2483101701) (lf 2483101701)) (node (lf 1466531) (lf 79171279880208) (lf 1466531) (lf 1466531)) (node (lf 12819292339) (lf 954863182198341686) (lf 12819292339) (lf 12819292339)) (node (lf 679963) (lf 855777398426681386) (lf 679963) (lf 679963))) (node (node (lf 10403029131) (lf 3506497) (lf 10403029131) (lf 10403029131)) (node (lf 11342749833) (lf 810731500105793560) (lf 11342749833) (lf 11342749833)) (node (lf 4094009373) (lf 950362887279837232) (lf 4094009373) (lf 4094009373)) (node (lf 16443613413) (lf 7010528451209908797478) (lf 16443613413) (lf 16443613413))) (node (node (lf 1225005488064806920) (lf 3252619) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 8707709976289488486564) (lf 136347495694364) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933166948361) (lf 6936642381429482881036) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307497500845) (lf 9003056046445689634876) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12282159239) (lf 94568939257900) (lf 12282159239) (lf 12282159239)) (node (lf 11215908654132681310224) (lf 6862999537914772619308) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 679955) (lf 7010609502809062080526) (lf 679955) (lf 679955)) (lf 16577781943))) (node (node (node (lf 13221666949) (lf 3195173) (lf 13221666949) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 783705506442493968) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12148088985) (lf 954865382027067450) (lf 12148088985) (lf 12148088985)) (node (lf 6510321693) (lf 1062947379332612146) (lf 6510321693) (lf 6510321693))) (node (node (lf 42334217805837) (lf 3359055) (lf 42334217805837) (lf 42334217805837)) (node (lf 129204361732267) (lf 918817893310365720) (lf 129204361732267) (lf 129204361732267)) (node (lf 34638307647519) (lf 6936615357632695353352) (lf 34638307647519) (lf 34638307647519)) (node (lf 16040911047) (lf 8781496947082539794470) (lf 16040911047) (lf 16040911047))) (node (node (lf 10805715085) (lf 89619862126608) (lf 10805715085) (lf 10805715085)) (node (lf 25841409253391) (lf 810734800788160542) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262138234951729288) (lf 7010501415318493364236) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040714415)) (node (node (lf 14563877001) (lf 100066497396790) (lf 14563877001) (lf 14563877001)) (node (lf 92487031301390908245950482) (lf 1116987273641721900) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9003002018649834406036) (lf 6493992585651732906004) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16846250171))) (node (node (node (lf 7305658333200028598407) (lf 3326251) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127005338427527) (lf 918813495263854608) (lf 127005338427527) (lf 127005338427527)) (node (lf 94905178124558541550600218) (lf 1117002666804510792) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942183) (lf 8781397866791225835556) (lf 942183) (lf 942183))) (node (node (lf 918828891648401540) (lf 3318163) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 33538124898341) (lf 900812289282998300) (lf 33538124898341) (lf 33538124898341)) (node (lf 1441187619047702576) (lf 6493992579054663139336) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 136904835915945) (lf 8707718980185845383210) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 46730922074131) (lf 107214061027356) (lf 46730922074131) (lf 46730922074131)) (node (lf 131403519221927) (lf 954849988864278558) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832738445) (lf 8560136003903971360780) (lf 14832738445) (lf 14832738445)) (lf 16577880243)) (node (node (lf 10478164998020038557708) (lf 113260637044800) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 64324987412517) (lf 95663954591790) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777863) (lf 7010564470111323176980) (lf 1777863) (lf 1777863)) (lf 794689)))) (node (node (node (node (lf 1204359) (lf 3293455) (lf 1204359) (lf 1204359)) (node (lf 88521290481808) (lf 136352529055840) (lf 88521290481808) (lf 88521290481808)) (node (lf 16443154581) (lf 7527172400960118521908) (lf 16443154581) (lf 16443154581)) (node (lf 14564368585) (lf 765703206855852070) (lf 14564368585) (lf 14564368585))) (node (node (lf 110512261243017) (lf 3359035) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824421) (lf 756688304577249304) (lf 97318121824421) (lf 97318121824421)) (node (lf 33539064504349) (lf 116010423418930) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047258181) (lf 7231970443788607258660) (lf 7047258181) (lf 7047258181))) (node (node (lf 7600770206283894702214) (lf 3309933) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 95119232770189) (lf 109955995140124) (lf 95119232770189) (lf 95119232770189)) (node (lf 1630279) (lf 7231970428395444469768) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 9002866889763781591090) (lf 16040943787) (lf 16040943787))) (node (node (lf 3691192343) (lf 89620801388574) (lf 3691192343) (lf 3691192343)) (node (lf 35737416622125) (lf 927833887450071080) (lf 35737416622125) (lf 35737416622125)) (node (lf 1071970524325265550) (lf 6125057700878335901710) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1103514964915290292))) (node (node (node (lf 4630618117) (lf 3391773) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414894044227608610) (lf 711647910256951312) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 16577454263) (lf 918834385984782390) (lf 16577454263) (lf 16577454263)) (node (lf 1810635) (lf 1071950180540858410) (lf 1810635) (lf 1810635))) (node (node (lf 13624270987) (lf 3195205) (lf 13624270987) (lf 13624270987)) (node (lf 15637815465) (lf 837753097870065688) (lf 15637815465) (lf 15637815465)) (node (lf 12685099180) (lf 846774592856358962) (lf 12685099180) (lf 12685099180)) (node (lf 16443547813) (lf 7010555472807673069606) (lf 16443547813) (lf 16443547813))) (node (node (lf 97316511015053) (lf 3187075) (lf 97316511015053) (lf 97316511015053)) (node (lf 8707709976289488437388) (lf 756691605259616286) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12101532535098123534344) (lf 765699906978791436) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 13503516619794991923246)) (node (node (lf 10330573011789929414664) (lf 878301994572759086) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11879702697) (lf 819749696624312364) (lf 11879702697) (lf 11879702697)) (node (lf 1728659) (lf 8781496933888400261134) (lf 1728659) (lf 1728659)) (lf 16712130805))) (node (node (node (lf 1006706695) (lf 3326245) (lf 1006706695) (lf 1006706695)) (node (lf 30239321546759) (lf 819734301314039824) (lf 30239321546759) (lf 30239321546759)) (node (lf 100067639099544) (lf 109957605818432) (lf 100067639099544) (lf 100067639099544)) (node (lf 761933) (lf 1044938478381236284) (lf 761933) (lf 761933))) (node (node (lf 81000834017453136196747268) (lf 3490127) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 129205167055019) (lf 756691601501437980) (lf 129205167055019) (lf 129205167055019)) (node (lf 105015911309487) (lf 6936642379230459625480) (lf 105015911309487) (lf 105015911309487)) (node (lf 9076870068535266164902) (lf 9003083055948826001446) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11879456905) (lf 878288798956634136) (lf 11879456905) (lf 11879456905)) (node (lf 61026049810447) (lf 9150404802561591132190) (lf 61026049810447) (lf 61026049810447)) (node (lf 8634004080183119200394) (lf 9002749775282748817420) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1958121)) (node (node (lf 3959676955) (lf 107214598307894) (lf 3959676955) (lf 3959676955)) (node (lf 133603213615283) (lf 810743596881182766) (lf 133603213615283) (lf 133603213615283)) (node (lf 729159) (lf 7231862348601457147924) (lf 729159) (lf 729159)) (lf 761917))) (node (node (node (lf 40133852274697) (lf 3506479) (lf 40133852274697) (lf 40133852274697)) (node (lf 8486285992611741450374) (lf 711652306021744664) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 103916399648939) (lf 1117005965339394126) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990885) (lf 7010528450110397169700) (lf 1990885) (lf 1990885))) (node (node (lf 43431850270727) (lf 3473761) (lf 43431850270727) (lf 43431850270727)) (node (lf 59927477723179) (lf 810743593928343580) (lf 59927477723179) (lf 59927477723179)) (node (lf 1630403) (lf 8707601867903835865096) (lf 1630403) (lf 1630403)) (node (lf 136904835899593) (lf 7010609521500759752752) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 46732801155093) (lf 107214866432028) (lf 46732801155093) (lf 46732801155093)) (node (lf 96218744414351) (lf 774711501327269928) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 8707718963693170966540) (lf 130305886822541) (lf 130305886822541)) (lf 64329148440629)) (node (node (lf 10551960982613777399822) (lf 6442975267) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 64325524299797) (lf 927837187193028654) (lf 64325524299797) (lf 64325524299797)) (node (lf 2023635) (lf 8560136008302017871892) (lf 2023635) (lf 2023635)) (lf 3252619)))) (node (node (node (node (lf 1335435) (lf 3358995) (lf 1335435) (lf 1335435)) (node (lf 10805772432) (lf 7822104113566684741648) (lf 10805772432) (lf 10805772432)) (node (lf 134702322458773) (lf 927840485727911988) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564270233) (lf 855775199403425830) (lf 14564270233) (lf 14564270233))) (node (node (lf 7379454317793297612932) (lf 3506491) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879653543) (lf 774702703086764056) (lf 11879653543) (lf 11879653543)) (node (lf 4094124061) (lf 127557510103144) (lf 4094124061) (lf 4094124061)) (node (lf 7315693605) (lf 9002857874867945439268) (lf 7315693605) (lf 7315693605))) (node (node (lf 7600842271574514024582) (lf 3285391) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103915728511141) (lf 6442975260) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893181639) (lf 9002857859474782650376) (lf 13893181639) (lf 13893181639)) (node (lf 1941613) (lf 8707718990081450033212) (lf 1941613) (lf 1941613))) (node (node (lf 10268893331) (lf 954870333990141982) (lf 10268893331) (lf 10268893331)) (node (lf 35737416622097) (lf 7822320299542938452008) (lf 35737416622097) (lf 35737416622097)) (node (lf 1695889) (lf 8781388847497343172622) (lf 1695889) (lf 1695889)) (lf 16712130803))) (node (node (node (lf 9463472261) (lf 3522845) (lf 9463472261) (lf 9463472261)) (node (lf 99517413531813) (lf 6862945479326081286160) (lf 99517413531813) (lf 99517413531813)) (node (lf 105015642742935) (lf 900822184887844922) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728667) (lf 855780696961564720) (lf 1728667) (lf 1728667))) (node (node (lf 1155085) (lf 3342661) (lf 1155085) (lf 1155085)) (node (lf 32438747504683) (lf 900803493190172696) (lf 32438747504683) (lf 32438747504683)) (node (lf 35738356244527) (lf 1062965523153518652) (lf 35738356244527) (lf 35738356244527)) (node (lf 7449944167) (lf 9002803832771928522790) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731956873) (lf 3416479) (lf 9731956873) (lf 9731956873)) (node (lf 61026184060971) (lf 6715398556030482104350) (lf 61026184060971) (lf 61026184060971)) (node (lf 128106595147913) (lf 882793497290637324) (lf 128106595147913) (lf 128106595147913)) (lf 1958119)) (node (node (lf 10268893333) (lf 918841538044854318) (lf 10268893333) (lf 10268893333)) (node (lf 11879686289) (lf 918828887084367916) (lf 11879686289) (lf 11879686289)) (node (lf 102762089264516544363790356) (lf 792721505279934484) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16712016089))) (node (node (node (lf 9597689991) (lf 3260711) (lf 9597689991) (lf 9597689991)) (node (lf 88859811120682653817520134) (lf 900799095143661584) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 136351522816152) (lf 1117004865827602496) (lf 136351522816152) (lf 136351522816152)) (node (lf 14832795852) (lf 1062957274937262148) (lf 14832795852) (lf 14832795852))) (node (node (lf 95117487743109) (lf 3424597) (lf 95117487743109) (lf 95117487743109)) (node (lf 8633859947400709554314) (lf 86865713807388) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12819325087) (lf 765699906710355976) (lf 12819325087) (lf 12819325087)) (node (lf 13282196222757368004648) (lf 9002803834970951778346) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 3422724115) (lf 878304192119652376) (lf 3422724115) (lf 3422724115)) (node (lf 61027123585039) (lf 900806791725056030) (lf 61027123585039) (lf 61027123585039)) (node (lf 12249124504285601153092) (lf 7010528436916257636364) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 15906709681)) (node (node (lf 12550627475) (lf 918841538850160698) (lf 12550627475) (lf 12550627475)) (node (lf 8929043885775664726162) (lf 9150404811357684154414) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 974931) (lf 6567788569145960087572) (lf 974931) (lf 974931)) (lf 16846282943))) (node (node (node (lf 79791760605864921497911300) (lf 3326257) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 900803493189877784) (lf 26940786663461) (lf 26940786663461)) (node (lf 138001528610987) (lf 846751502306869256) (lf 138001528610987) (lf 138001528610987)) (node (lf 1990887) (lf 6936768495413189017636) (lf 1990887) (lf 1990887))) (node (node (lf 43433863536651) (lf 3162467) (lf 43433863536651) (lf 43433863536651)) (node (lf 59926672416805) (lf 927837185984806940) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926681079912863791333380) (lf 8560036922513145774088) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638012073) (lf 8781496952580097933360) (lf 15638012073) (lf 15638012073))) (node (node (lf 117108257235091) (lf 13086752796) (lf 117108257235091) (lf 117108257235091)) (node (lf 131403384971407) (lf 9150368779262130241576) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197556239) (lf 6936642382528994508814) (lf 61028197556239) (lf 61028197556239)) (lf 7852433461)) (node (node (lf 88521357582479) (lf 136350381572160) (lf 88521357582479) (lf 88521357582479)) (node (lf 11363716799950764670996) (lf 6863008549512073887796) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 2023575) (lf 9002866873271107174420) (lf 2023575) (lf 2023575)) (lf 3326211))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 720663361889681550) (lf 112163273048140) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 103915996995733) (lf 9150422829054728552500) (lf 103915996995733) (lf 103915996995733)) (node (lf 8120901717) (lf 801730904363253796) (lf 8120901717) (lf 8120901717))) (node (node (lf 110511187370119) (lf 3424565) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112241161) (lf 6862900447727854010392) (lf 57727112241161) (lf 57727112241161)) (node (lf 9224227824150619963546) (lf 116009215311886) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990851) (lf 8781442902787499622436) (lf 1990851) (lf 1990851))) (node (node (lf 87420906365063) (lf 3211625) (lf 87420906365063) (lf 87420906365063)) (node (lf 59927477723173) (lf 1116991671687872540) (lf 59927477723173) (lf 59927477723173)) (node (lf 125908377247941) (lf 6936768480020026228744) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315742763) (lf 8707908134668730171440) (lf 7315742763) (lf 7315742763))) (node (node (lf 810731505810817156) (lf 13087014940) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8781505959783715651750) (lf 819747495453573160) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644899552838074382) (lf 801728704132038670) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 136905641205973))) (node (node (node (lf 1089541) (lf 3375385) (lf 1089541) (lf 1089541)) (node (lf 1351843) (lf 837748699420655632) (lf 1351843) (lf 1351843)) (node (lf 11437512784544503578662) (lf 9150422830154240180278) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 761883) (lf 792727003643379754) (lf 761883) (lf 761883))) (node (node (lf 2885787659) (lf 3408193) (lf 2885787659) (lf 2885787659)) (node (lf 11879653541) (lf 7600842268271616311320) (lf 11879653541) (lf 11879653541)) (node (lf 4362575901) (lf 1062965521542905892) (lf 4362575901) (lf 4362575901)) (node (lf 16443580645) (lf 9003074047650059616292) (lf 16443580645) (lf 16443580645))) (node (node (lf 26939175837705) (lf 3277173) (lf 26939175837705) (lf 26939175837705)) (node (lf 103915460010125) (lf 1117004865827602460) (lf 103915460010125) (lf 103915460010125)) (node (lf 8486430125394151096454) (lf 9002650696090946486284) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676941) (lf 8781532987974186729532) (lf 15906676941) (lf 15906676941))) (node (node (lf 12282159251) (lf 92369916264488) (lf 12282159251) (lf 12282159251)) (node (lf 11215908654132681343016) (lf 1116985074618466344) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 113263389507728) (lf 6936741461720796839950) (lf 113263389507728) (lf 113263389507728)) (lf 16577880247))) (node (node (node (lf 11074117765) (lf 3490079) (lf 11074117765) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 774698307187736592) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12282306713) (lf 1116994970222854202) (lf 12282306713) (lf 12282306713)) (node (lf 6510321749) (lf 1098975076840013872) (lf 6510321749) (lf 6510321749))) (node (node (lf 15944059559941) (lf 3457353) (lf 15944059559941) (lf 15944059559941)) (node (lf 90068884532266470469812234) (lf 1116976278525181976) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 34638576148527) (lf 720652915320127496) (lf 34638576148527) (lf 34638576148527)) (node (lf 16577798375) (lf 7231970444888118886438) (lf 16577798375) (lf 16577798375))) (node (node (lf 97316510998665) (lf 878304191582781456) (lf 97316510998665) (lf 97316510998665)) (node (lf 61027123601455) (lf 6715425577628246376478) (lf 61027123601455) (lf 61027123601455)) (node (lf 14564270217) (lf 6272631652368769122316) (lf 14564270217) (lf 14564270217)) (lf 16040943823)) (node (node (lf 14563877013) (lf 98966986031156) (lf 14563877013) (lf 14563877013)) (node (lf 32439284424723) (lf 900814489917128748) (lf 32439284424723) (lf 32439284424723)) (node (lf 134704470204565) (lf 1062937482922655764) (lf 134704470204565) (lf 134704470204565)) (lf 2056427))) (node (node (node (lf 13355835527) (lf 3195179) (lf 13355835527) (lf 13355835527)) (node (lf 127005875314855) (lf 1116971880478670864) (lf 127005875314855) (lf 127005875314855)) (node (lf 94902964506261946789871642) (lf 1117009263874179136) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 843877) (lf 6567788577942053109796) (lf 843877) (lf 843877))) (node (node (lf 7527046280383705464964) (lf 3359067) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538393350187) (lf 1116979577059786780) (lf 33538393350187) (lf 33538393350187)) (node (lf 4362592317) (lf 1062937482117349384) (lf 4362592317) (lf 4362592317)) (node (lf 15638257865) (lf 8707709972986590625834) (lf 15638257865) (lf 15638257865))) (node (node (lf 12013756563) (lf 107212585041944) (lf 12013756563) (lf 12013756563)) (node (lf 131403519221931) (lf 1116979577060065310) (lf 131403519221931) (lf 131403519221931)) (node (lf 130305886871693) (lf 9002803818478277361676) (lf 130305886871693) (lf 130305886871693)) (lf 7852679219)) (node (node (lf 10478020865789331144716) (lf 109964249595968) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 33538661834773) (lf 918829986595995694) (lf 33538661834773) (lf 33538661834773)) (node (lf 974871) (lf 6936768486617095995412) (lf 974871) (lf 974871)) (lf 137455464202430)))) (node (node (node (node (lf 1335429) (lf 3260685) (lf 1335429) (lf 1335429)) (node (lf 855771350710796430) (lf 136347495694371) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16443220149) (lf 954862082686713908) (lf 16443220149) (lf 16443220149)) (node (lf 8120901705) (lf 1062939682751217700) (lf 8120901705) (lf 8120901705))) (node (node (lf 92919001391241) (lf 3408183) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727649128457) (lf 711652310450946072) (lf 57727649128457) (lf 57727649128457)) (node (lf 35738222026781) (lf 116009618112550) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876069) (lf 8707664933691781955620) (lf 1876069) (lf 1876069))) (node (node (lf 96217938911367) (lf 3178861) (lf 96217938911367) (lf 96217938911367)) (node (lf 103915728511147) (lf 954865381221548060) (lf 103915728511147) (lf 103915728511147)) (node (lf 8412634141899923931268) (lf 6936777487219280986120) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726059) (lf 8560136024794692288562) (lf 15906726059) (lf 15906726059))) (node (node (lf 954862087250813060) (lf 819744752982736926) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8781505959233624260750) (lf 9150422822457658785832) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 113813078204559) (lf 1062937482520002574) (lf 113813078204559) (lf 113813078204559)) (lf 1117027414004498644))) (node (node (node (lf 4630585349) (lf 3490073) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 1116971880478375952) (lf 1351717) (lf 1351717)) (node (lf 12282388647) (lf 100062001102902) (lf 12282388647) (lf 12282388647)) (node (lf 614427) (lf 882798996190953514) (lf 614427) (lf 614427))) (node (node (lf 11476770955) (lf 3522881) (lf 11476770955) (lf 11476770955)) (node (lf 15637749925) (lf 810731502253277208) (lf 15637749925) (lf 15637749925)) (node (lf 103916399665325) (lf 1044951123838697520) (lf 103916399665325) (lf 103916399665325)) (node (lf 15906676933) (lf 7231889380094826070054) (lf 15906676933) (lf 15906676933))) (node (node (lf 1225005488064790536) (lf 3424633) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 8707655931444491223180) (lf 6420223629252828135454) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259970569) (lf 7231790286609372577804) (lf 57729259970569) (lf 57729259970569)) (node (lf 1067481769849749676) (lf 8781713131959281877052) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6715326495144419672198) (lf 94568939520044) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11215908654132547092496) (lf 810742495222071340) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1745107) (lf 7231970431693979353102) (lf 1745107) (lf 1745107)) (lf 2039929))) (node (node (node (lf 13221798021) (lf 3227941) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 9150368766067990708240) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16711590057) (lf 9150539925943575281722) (lf 16711590057) (lf 16711590057)) (node (lf 6241820749) (lf 1098976176351641650) (lf 6241820749) (lf 6241820749))) (node (node (lf 80999653353768227677749252) (lf 3408207) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102815948431499) (lf 927825092565123096) (lf 102815948431499) (lf 102815948431499)) (node (lf 11732417495893935570990) (lf 720657313366704136) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 16040911015) (lf 9002857875967457067046) (lf 16040911015) (lf 16040911015))) (node (node (lf 11879456909) (lf 107212048171024) (lf 11879456909) (lf 11879456909)) (node (lf 61026049810471) (lf 6863008537417445982238) (lf 61026049810471) (lf 61026049810471)) (node (lf 5302231115) (lf 7231862344203410636812) (lf 5302231115) (lf 5302231115)) (lf 16040960233)) (node (node (lf 7969714099905612644488) (lf 107214598045750) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 92487031319405306755432466) (lf 6862999539014284247086) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9002984002601856041108) (lf 6567779561946705330196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 958573))) (node (node (node (lf 1122313) (lf 3359023) (lf 1122313) (lf 1122313)) (node (lf 127005875298439) (lf 9150512881256066826256) (lf 127005875298439) (lf 127005875298439)) (node (lf 105016045559987) (lf 954875277631717452) (lf 105016045559987) (lf 105016045559987)) (node (lf 106994141370981130044981282) (lf 9002758795676143108132) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1171471) (lf 3375457) (lf 1171471) (lf 1171471)) (node (lf 24741897609229) (lf 92365419511836) (lf 24741897609229) (lf 24741897609229)) (node (lf 565315) (lf 6567779555349635563528) (lf 565315) (lf 565315)) (node (lf 16712016101) (lf 9003083058147849257002) (lf 16712016101) (lf 16712016101))) (node (node (lf 29139004497941) (lf 100066497314844) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015240155279) (lf 9150539910550412492830) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906480269) (lf 8707709956493916209164) (lf 15906480269) (lf 15906480269)) (lf 16846315699)) (node (node (lf 1302559) (lf 113262784528448) (lf 1302559) (lf 1302559)) (node (lf 64324987412501) (lf 1116988373153087534) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023641) (lf 8707664924895688933396) (lf 2023641) (lf 2023641)) (lf 8120967233)))) (node (node (node (node (lf 1335431) (lf 3375377) (lf 1335431) (lf 1335431)) (node (lf 10805821592) (lf 6198790635077291409424) (lf 10805821592) (lf 10805821592)) (node (lf 103915996881045) (lf 7822320306140008218676) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711885013) (lf 792724804620124198) (lf 16711885013) (lf 16711885013))) (node (node (lf 6198790635083801870468) (lf 3391803) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11342766245) (lf 7822176175558769311768) (lf 11342766245) (lf 11342766245)) (node (lf 4094124085) (lf 103364831109180) (lf 4094124085) (lf 4094124085)) (node (lf 7047258149) (lf 8560136017098110894116) (lf 7047258149) (lf 7047258149))) (node (node (lf 7600842263877932630150) (lf 3342701) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 130303739125925) (lf 112155286831132) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302198343) (lf 8560136001704948105224) (lf 5302198343) (lf 5302198343)) (node (lf 16846250155) (lf 9003074055346641010738) (lf 16846250155) (lf 16846250155))) (node (node (lf 3691175955) (lf 107212987432990) (lf 3691175955) (lf 3691175955)) (node (lf 26941189365777) (lf 954855485616947240) (lf 26941189365777) (lf 26941189365777)) (node (lf 1695949) (lf 6493992582353198022670) (lf 1695949) (lf 1695949)) (lf 1117027413064843444))) (node (node (node (lf 2483200005) (lf 3440925) (lf 2483200005) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 711647912404434960) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12282290327) (lf 927841585239539766) (lf 12282290327) (lf 12282290327)) (node (lf 2056413) (lf 1098971778305130538) (lf 2056413) (lf 2056413))) (node (node (lf 11476885643) (lf 3227973) (lf 11476885643) (lf 11476885643)) (node (lf 15637749897) (lf 7822257240352062128152) (lf 15637749897) (lf 15637749897)) (node (lf 12685050028) (lf 950367286131720252) (lf 12685050028) (lf 12685050028)) (node (lf 15369543845) (lf 7231916401692590342182) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731956877) (lf 3219847) (lf 9731956877) (lf 9731956877)) (node (lf 1433647) (lf 774706001621647390) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 792721504743063564) (lf 128106595147973) (lf 128106595147973)) (lf 1648378493627121710)) (node (node (lf 1261056275853262868) (lf 95668450885678) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 11879702673) (lf 837764092986343468) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 738678309751390228) (lf 1744981) (lf 1744981)) (lf 16712130793))) (node (node (node (lf 2617319431) (lf 3162407) (lf 2617319431) (lf 2617319431)) (node (lf 30239724199943) (lf 819734303461523472) (lf 30239724199943) (lf 30239724199943)) (node (lf 136351657132200) (lf 1117002666804314176) (lf 136351657132200) (lf 136351657132200)) (node (lf 6241755165) (lf 1062952876890751036) (lf 6241755165) (lf 6241755165))) (node (node (lf 81000834017453136398098436) (lf 3539279) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 129205167022219) (lf 783713199668314140) (lf 129205167022219) (lf 129205167022219)) (node (lf 105015911309471) (lf 9002677715489687502856) (lf 105015911309471) (lf 105015911309471)) (node (lf 1908841) (lf 6936768498711723900970) (lf 1908841) (lf 1908841))) (node (node (lf 11879587985) (lf 878300893584719896) (lf 11879587985) (lf 11879587985)) (node (lf 34637770711055) (lf 837756396404949022) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679437) (lf 6936723446222775697420) (lf 1679437) (lf 1679437)) (lf 16040927409)) (node (node (lf 10671579283) (lf 102265520652346) (lf 10671579283) (lf 10671579283)) (node (lf 133602810945683) (lf 6863008546213539004462) (lf 133602810945683) (lf 133602810945683)) (node (lf 974937) (lf 8707601874500905631764) (lf 974937) (lf 974937)) (lf 7852630077))) (node (node (node (lf 40134926016521) (lf 3178801) (lf 40134926016521) (lf 40134926016521)) (node (lf 8486322021408760414342) (lf 756688302966538264) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 105015911276715) (lf 1117009263874277460) (lf 105015911276715) (lf 105015911276715)) (node (lf 1876163) (lf 8560054952304818077732) (lf 1876163) (lf 1876163))) (node (node (lf 25840603766799) (lf 3490145) (lf 25840603766799) (lf 25840603766799)) (node (lf 59926403964941) (lf 837765192095219740) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663171) (lf 9002749773083725561864) (lf 1663171) (lf 1663171)) (node (lf 136904835899561) (lf 7231970450385677025328) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 46732801187861) (lf 4295254044) (lf 46732801187861) (lf 46732801187861)) (node (lf 131403384971431) (lf 783718698434543656) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306960629901) (lf 720657313769357326) (lf 130306960629901) (lf 130306960629901)) (lf 8121131093)) (node (node (lf 10551960982613777367054) (lf 10939531328) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 64324987297813) (lf 9150512897748741242926) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728663) (lf 8707709960891962720276) (lf 1728663) (lf 1728663)) (lf 3260675)))) (node (node (node (node (lf 1597579) (lf 3178773) (lf 1597579) (lf 1597579)) (node (lf 303139) (lf 684626314640162832) (lf 303139) (lf 303139)) (node (lf 9002857884217955877012) (lf 954862083492184116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711884953) (lf 882796797167697958) (lf 16711884953) (lf 16711884953))) (node (node (lf 7379454317793767399558) (lf 3162431) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318121824393) (lf 774702705234247704) (lf 97318121824393) (lf 97318121824393)) (node (lf 35738221977629) (lf 129756533358700) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852564549) (lf 8707718976887310499876) (lf 7852564549) (lf 7852564549))) (node (node (lf 1187857) (lf 3309935) (lf 1187857) (lf 1187857)) (node (lf 97318390243469) (lf 136347495432220) (lf 97318390243469) (lf 97318390243469)) (node (lf 15503794375) (lf 5460875833932270125068) (lf 15503794375) (lf 15503794375)) (node (lf 7315497005) (lf 8781505966376422457404) (lf 7315497005) (lf 7315497005))) (node (node (lf 10671562903) (lf 89620801650718) (lf 10671562903) (lf 10671562903)) (node (lf 35737416605737) (lf 900812290893873192) (lf 35737416605737) (lf 35737416605737)) (node (lf 1679561) (lf 9002749776382260445198) (lf 1679561) (lf 1679561)) (lf 2040055))) (node (node (node (lf 10000343173) (lf 3359007) (lf 10000343173) (lf 10000343173)) (node (lf 95119098552453) (lf 756683906530738192) (lf 95119098552453) (lf 95119098552453)) (node (lf 9076653868811560468630) (lf 918836583665762362) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 882802294725836848) (lf 2056395) (lf 2056395))) (node (node (lf 15944059559947) (lf 3293511) (lf 15944059559947) (lf 15944059559947)) (node (lf 25841543503883) (lf 918817891968090136) (lf 25841543503883) (lf 25841543503883)) (node (lf 35738356244511) (lf 1062952873400983612) (lf 35738356244511) (lf 35738356244511)) (node (lf 7047274535) (lf 6936777503711955402790) (lf 7047274535) (lf 7047274535))) (node (node (lf 97317584773263) (lf 3441021) (lf 97317584773263) (lf 97317584773263)) (node (lf 34637904994343) (lf 6862972508620426952734) (lf 34637904994343) (lf 34637904994343)) (node (lf 15638012101) (lf 1044923083876270092) (lf 15638012101) (lf 15638012101)) (lf 16040911023)) (node (node (lf 10805780631) (lf 95668451147822) (lf 10805780631) (lf 10805780631)) (node (lf 11879653521) (lf 927836086473326636) (lf 11879653521) (lf 11879653521)) (node (lf 102762974726248130400632852) (lf 801728704534691860) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1121531563521933528))) (node (node (node (lf 10134560903) (lf 3309863) (lf 10134560903) (lf 10134560903)) (node (lf 88859811120685952352403462) (lf 918813493921579024) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1531963) (lf 954876376337989696) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 1071964474192019524) (lf 794719) (lf 794719))) (node (node (lf 112711552868493) (lf 3490133) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913990596238000266) (lf 900806791724777500) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12819292335) (lf 792721504474628104) (lf 12819292335) (lf 12819292335)) (node (lf 13282128667113555558440) (lf 6936777505910978658346) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 82814444134824463330082835) (lf 89620398735384) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 91277957943850287122137102) (lf 918821190502973470) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12249052438445024641036) (lf 8707628891700623392780) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 1941681)) (node (node (lf 12550627467) (lf 954870335869190202) (lf 12550627467) (lf 12550627467)) (node (lf 8929061900174174208146) (lf 837765192497971246) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 679959) (lf 6936723450620822208532) (lf 679959) (lf 679959)) (lf 16779231470))) (node (node (node (lf 79791760605869319544422404) (lf 3162419) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 22542605918217) (lf 83569326391320) (lf 22542605918217) (lf 22542605918217)) (node (lf 102816351084699) (lf 950362884595482632) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892547) (lf 7010555471708161441828) (lf 1892547) (lf 1892547))) (node (node (lf 43433863536647) (lf 3195235) (lf 43433863536647) (lf 43433863536647)) (node (lf 33538393350157) (lf 95663954444316) (lf 33538393350157) (lf 33538393350157)) (node (lf 97926681115941660810297348) (lf 8707610875103090622472) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835670185) (lf 9002857881465015205936) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117110136283283) (lf 109964249595932) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015105872015) (lf 810740296198815784) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322920488879339946054) (lf 738678309348737038) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 112434528969722038816768052)) (node (node (lf 105014166282391) (lf 136352529055808) (lf 105014166282391) (lf 105014166282391)) (node (lf 12685058227) (lf 819754092523339828) (lf 12685058227) (lf 12685058227)) (node (lf 1108004269683425430) (lf 9003074038853966594068) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3350935))))) (node (node (node (node (node (lf 1106053) (lf 3293449) (lf 1106053) (lf 1106053)) (node (lf 855771900802187414) (lf 113262784675918) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 134702322573477) (lf 900818886352961588) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973385241) (lf 846766900637040676) (lf 5973385241) (lf 5973385241))) (node (node (lf 110512261111943) (lf 3506485) (lf 110512261111943) (lf 110512261111943)) (node (lf 26940786647049) (lf 711652308303462424) (lf 26940786647049) (lf 26940786647049)) (node (lf 9224227823600260169882) (lf 116009215361044) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990819) (lf 9002803831672416895012) (lf 1990819) (lf 1990819))) (node (node (lf 96217938927759) (lf 3228009) (lf 96217938927759) (lf 96217938927759)) (node (lf 59926403915789) (lf 100059853537308) (lf 59926403915789) (lf 59926403915789)) (node (lf 125907840311429) (lf 7010555456314998652936) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449960491) (lf 9003074054247129382960) (lf 7449960491) (lf 7449960491))) (node (node (lf 954846693886673028) (lf 136352529055772) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8781442908838841073806) (lf 819747497601056808) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040714439) (lf 846764700405825550) (lf 16040714439) (lf 16040714439)) (lf 136905641205941))) (node (node (node (lf 872488965) (lf 3408153) (lf 872488965) (lf 872488965)) (node (lf 1368227) (lf 79169132396560) (lf 1368227) (lf 1368227)) (node (lf 11437512784544503578646) (lf 900819985864589366) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 778267) (lf 801734202898137130) (lf 778267) (lf 778267))) (node (node (lf 2885804043) (lf 3440961) (lf 2885804043) (lf 2885804043)) (node (lf 97318121808009) (lf 783709904489005080) (lf 97318121808009) (lf 97318121808009)) (node (lf 4094074925) (lf 950356289538883622) (lf 4094074925) (lf 4094074925)) (node (lf 15638241477) (lf 6494019617145101828134) (lf 15638241477) (lf 15638241477))) (node (node (lf 1224988445433233416) (lf 3309941) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 130303739076749) (lf 113256140750876) (lf 130303739076749) (lf 130303739076749)) (node (lf 1646665) (lf 720657313635139596) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 8707908141265799938108) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671546503) (lf 107213658783784) (lf 10671546503) (lf 10671546503)) (node (lf 11215841098488869093392) (lf 783720897457799212) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 696403) (lf 6936768483318561112078) (lf 696403) (lf 696403)) (lf 2023655))) (node (node (node (lf 13221601413) (lf 3522847) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113757855906) (lf 783705504295010320) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16711606441) (lf 900822186498523194) (lf 16711606441) (lf 16711606441)) (node (lf 6510321741) (lf 846774597218435122) (lf 6510321741) (lf 6510321741))) (node (node (lf 24740957921293) (lf 3375437) (lf 24740957921293) (lf 24740957921293)) (node (lf 102816082665643) (lf 7822320290746845429784) (lf 102816082665643) (lf 102816082665643)) (node (lf 34638576148511) (lf 6936606350433440595976) (lf 34638576148511) (lf 34638576148511)) (node (lf 15638257863) (lf 8560136018197622521894) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731940489) (lf 89619861864464) (lf 9731940489) (lf 9731940489)) (node (lf 61026184060943) (lf 6862999530218191224862) (lf 61026184060943) (lf 61026184060943)) (node (lf 15638012041) (lf 6493992581253686394892) (lf 15638012041) (lf 15638012041)) (lf 16040943791)) (node (node (lf 10805780617) (lf 107214464090164) (lf 10805780617) (lf 10805780617)) (node (lf 63225878470707) (lf 927836087681400876) (lf 63225878470707) (lf 63225878470707)) (node (lf 9003002018649834406084) (lf 1098966279941685268) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2056379))) (node (node (node (lf 11208417415) (lf 3244331) (lf 11208417415) (lf 11208417415)) (node (lf 100617059360903) (lf 7822320286348798918672) (lf 100617059360903) (lf 100617059360903)) (node (lf 94905178124558541550665770) (lf 136347495694400) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 876645) (lf 6936723459416915230756) (lf 876645) (lf 876645))) (node (node (lf 918828891648401546) (lf 3391835) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941055131661) (lf 783718697226534940) (lf 26941055131661) (lf 26941055131661)) (node (lf 4362592305) (lf 1098966279136378888) (lf 4362592305) (lf 4362592305)) (node (lf 15638257833) (lf 8781496949281563050026) (lf 15638257833) (lf 15638257833))) (node (node (lf 7748434236364146507923) (lf 89620801110044) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015240155303) (lf 927828391100006430) (lf 105015240155303) (lf 105015240155303)) (node (lf 15906480325) (lf 7010609501709550452748) (lf 15906480325) (lf 15906480325)) (lf 16577896691)) (node (node (lf 10478164998020038606868) (lf 112161125400640) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 64325524299827) (lf 927837185984954414) (lf 64325524299827) (lf 64325524299827)) (node (lf 103367511432038938879508502) (lf 9002803822876323872788) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 991329)))) (node (node (node (node (lf 1597573) (lf 3293453) (lf 1597573) (lf 1597573)) (node (lf 88521357598865) (lf 136350381572192) (lf 88521357598865) (lf 88521357598865)) (node (lf 12148056213) (lf 98962489475124) (lf 12148056213) (lf 12148056213)) (node (lf 5973286937) (lf 1071946882005975076) (lf 5973286937) (lf 5973286937))) (node (node (lf 110511187435657) (lf 3424567) (lf 110511187435657) (lf 110511187435657)) (node (lf 10920688686960707141640) (lf 9150296712871999160344) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 4362575931) (lf 116009886548010) (lf 4362575931) (lf 4362575931)) (node (lf 7315726437) (lf 9002812838871671652388) (lf 7315726437) (lf 7315726437))) (node (node (lf 113811198828687) (lf 3195245) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318390292621) (lf 102261024309276) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412670170696942895236) (lf 9002812823478508863496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16846282987) (lf 8781496953679609561138) (lf 16846282987) (lf 16846282987))) (node (node (lf 1237015) (lf 878301993499017246) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 900812289283194920) (lf 1450033) (lf 1450033)) (node (lf 131405532717199) (lf 1071944681774759950) (lf 131405532717199) (lf 131405532717199)) (lf 1117027414004498612))) (node (node (node (lf 1409392645) (lf 3522841) (lf 1409392645) (lf 1409392645)) (node (lf 29140078370853) (lf 6198817656675055681552) (lf 29140078370853) (lf 29140078370853)) (node (lf 16577388723) (lf 1116992771199598646) (lf 16577388723) (lf 16577388723)) (node (lf 1007643) (lf 1044928582776586282) (lf 1007643) (lf 1007643))) (node (node (lf 13624254603) (lf 3547567) (lf 13624254603) (lf 13624254603)) (node (lf 128104447385737) (lf 819738699360550936) (lf 128104447385737) (lf 128104447385737)) (node (lf 103916332548268) (lf 1062965522348212272) (lf 103916332548268) (lf 103916332548268)) (node (lf 15906676901) (lf 9002776811174164250662) (lf 15906676901) (lf 15906676901))) (node (node (lf 79724190736521) (lf 3449251) (lf 79724190736521) (lf 79724190736521)) (node (lf 8707709976289488486540) (lf 756691603112132638) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12101532535098123534404) (lf 738678309214519308) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1957999) (lf 9003074060844199149628) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 107213927219244) (lf 1253401) (lf 1253401)) (node (lf 11879702701) (lf 810742497369554988) (lf 11879702701) (lf 11879702701)) (node (lf 1728707) (lf 8560136005003482988558) (lf 1728707) (lf 1728707)) (lf 8121131113))) (node (node (node (lf 7231862348606289805445) (lf 3260709) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368103) (lf 810727102059282448) (lf 1368103) (lf 1368103)) (node (lf 16711590041) (lf 1116994970223116346) (lf 16711590041) (lf 16711590041)) (node (lf 761941) (lf 855787294031331388) (lf 761941) (lf 761941))) (node (node (lf 81000833945388945089052676) (lf 3440975) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129205167038635) (lf 954846690329395224) (lf 129205167038635) (lf 129205167038635)) (node (lf 11732417495893935505438) (lf 6051198663690790535176) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 16577781927) (lf 9002866883166711824422) (lf 16577781927) (lf 16577781927))) (node (node (lf 97317584773257) (lf 107212584484888) (lf 97317584773257) (lf 97317584773257)) (node (lf 34637770743823) (lf 819741997895434270) (lf 34637770743823) (lf 34637770743823)) (node (lf 7181295691) (lf 8560027917512914272268) (lf 7181295691) (lf 7181295691)) (lf 1958125)) (node (node (lf 2080612379) (lf 927841589735833654) (lf 2080612379) (lf 2080612379)) (node (lf 133602945179827) (lf 810743594733699118) (lf 133602945179827) (lf 133602945179827)) (node (lf 9003002017000365523092) (lf 6936714443421567451156) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 958525))) (node (node (node (lf 40133315338247) (lf 3440943) (lf 40133315338247) (lf 40133315338247)) (node (lf 6715398561535624495238) (lf 954842292282884112) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 105016045559979) (lf 1117004865827766348) (lf 105016045559979) (lf 105016045559979)) (node (lf 1892581) (lf 6494019616045590200356) (lf 1892581) (lf 1892581))) (node (node (lf 43431850270731) (lf 3408225) (lf 43431850270731) (lf 43431850270731)) (node (lf 59926403964965) (lf 94562295316508) (lf 59926403964965) (lf 59926403964965)) (node (lf 581699) (lf 6936714436824497684488) (lf 581699) (lf 581699)) (node (lf 15638241481) (lf 6936777509209513541680) (lf 15638241481) (lf 15638241481))) (node (node (lf 46731190542357) (lf 107214597963804) (lf 46731190542357) (lf 46731190542357)) (node (lf 131404458762415) (lf 1116979577060327454) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306960629957) (lf 8781496932788888633356) (lf 130306960629957) (lf 130306960629957)) (lf 9224480056519836713138)) (node (node (lf 10551960965571011592206) (lf 116559171977280) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 33538661720085) (lf 900815589428756526) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777815) (lf 9002812830075578630164) (lf 1777815) (lf 1777815)) (lf 3162371)))) (node (node (node (node (lf 1597575) (lf 3457297) (lf 1597575) (lf 1597575)) (node (lf 10805821584) (lf 6420151563962208682000) (lf 10805821584) (lf 10805821584)) (node (lf 134702859460773) (lf 900818887963639860) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564368537) (lf 801732003874881574) (lf 14564368537) (lf 14564368537))) (node (node (lf 7379382255801213173892) (lf 3440955) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 756688306724732952) (lf 92919941079177) (lf 92919941079177)) (node (lf 33539064438813) (lf 116011094507580) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852630117) (lf 8707709969688055742500) (lf 7852630117) (lf 7852630117))) (node (node (lf 7600842271574581174410) (lf 3162479) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 103915460059277) (lf 113254932676636) (lf 103915460059277) (lf 103915460059277)) (node (lf 4899528711) (lf 8707709954294892953608) (lf 4899528711) (lf 4899528711)) (node (lf 15772246187) (lf 7231979464182001549372) (lf 15772246187) (lf 15772246187))) (node (node (lf 3691241495) (lf 900827138461597726) (lf 3691241495) (lf 3691241495)) (node (lf 35737416622121) (lf 92365419708456) (lf 35737416622121) (lf 35737416622121)) (node (lf 1695945) (lf 6567779558648170446862) (lf 1695945) (lf 1695945)) (lf 8121147447))) (node (node (node (lf 4630683653) (lf 3473693) (lf 4630683653) (lf 4630683653)) (node (lf 88255274414891845003001860) (lf 9150296708473952649232) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16577388711) (lf 954863183003811894) (lf 16577388711) (lf 16577388711)) (node (lf 1810587) (lf 801737501433020464) (lf 1810587) (lf 1810587))) (node (node (lf 13624500363) (lf 3260741) (lf 13624500363) (lf 13624500363)) (node (lf 8560081976655523119240) (lf 837753100017549336) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1564735) (lf 1044951124644003900) (lf 1564735) (lf 1564735)) (node (lf 9003074085041038983332) (lf 8560081975002093977638) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 88520417992841) (lf 3375485) (lf 88520417992841) (lf 88520417992841)) (node (lf 26941189349415) (lf 774706003769131038) (lf 26941189349415) (lf 26941189349415)) (node (lf 15638012103) (lf 846764700271607820) (lf 15638012103) (lf 15638012103)) (lf 1648378493358686254)) (node (node (lf 1261056275853262856) (lf 107214061174830) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 97318390276241) (lf 837764095133827116) (lf 97318390276241) (lf 97318390276241)) (node (lf 64327135043605) (lf 747685509006147604) (lf 64327135043605) (lf 64327135043605)) (lf 16712114409))) (node (node (node (lf 2617368583) (lf 3211559) (lf 2617368583) (lf 2617368583)) (node (lf 88858040197222780681601030) (lf 837748699823554576) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 136351657132184) (lf 954875276826345536) (lf 136351657132184) (lf 136351657132184)) (node (lf 761885) (lf 1071960076145508412) (lf 761885) (lf 761885))) (node (node (lf 95117487743115) (lf 3375445) (lf 95117487743115) (lf 95117487743115)) (node (lf 6862972516324592599178) (lf 819741997224149020) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12819325111) (lf 738678308946083848) (lf 12819325111) (lf 12819325111)) (node (lf 66527500509225) (lf 8560081977201117233194) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 6493974569610265067656) (lf 878301993096364056) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 61027123585063) (lf 837756398552432670) (lf 61027123585063) (lf 61027123585063)) (node (lf 59928551710789) (lf 6494019602851450667020) (lf 59928551710789) (lf 59928551710789)) (lf 1958065)) (node (node (lf 10671579275) (lf 107214866481210) (lf 10671579275) (lf 10671579275)) (node (lf 6863008549520194945170) (lf 819750793988456494) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 729111) (lf 9002749779680795328532) (lf 729111) (lf 729111)) (lf 14020074998952721350716))) (node (node (node (lf 40134926082057) (lf 3211569) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322024707295297670) (lf 810731499300290584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 105015911276699) (lf 792708306778325000) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876131) (lf 8707628904894762926116) (lf 1876131) (lf 1876131))) (node (node (lf 43432789811215) (lf 3514795) (lf 43432789811215) (lf 43432789811215)) (node (lf 33538393350181) (lf 95661806960668) (lf 33538393350181) (lf 33538393350181)) (node (lf 1613893) (lf 6494001586253917896712) (lf 1613893) (lf 1613893)) (node (lf 16712016073) (lf 8560136023695180660784) (lf 16712016073) (lf 16712016073))) (node (node (lf 83418980840614172431630340) (lf 10939269148) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015105904783) (lf 7379481348182792060968) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854107422429315212) (lf 6051198666989325418510) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121131061)) (node (node (lf 86441664369572064459407374) (lf 6442999872) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11363716799950764785700) (lf 954858784957300782) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 2023623) (lf 8781496937186935144468) (lf 2023623) (lf 2023623)) (lf 3293443)))) (node (node (node (node (lf 1335443) (lf 3277077) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 711647907975233552) (lf 319523) (lf 319523)) (node (lf 1499191) (lf 1116991671688233012) (lf 1499191) (lf 1499191)) (node (lf 1117012018828214424) (lf 1062940782262845478) (lf 1117012018828214424) (lf 1117012018828214424))) (node (node (lf 7379454317793767399556) (lf 3277119) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11342766217) (lf 6862972505321892069400) (lf 11342766217) (lf 11342766217)) (node (lf 4362575925) (lf 950356289404665892) (lf 4362575925) (lf 4362575925)) (node (lf 7852564517) (lf 9002866882067200196644) (lf 7852564517) (lf 7852564517))) (node (node (lf 9346855575561) (lf 3342703) (lf 9346855575561) (lf 9346855575561)) (node (lf 103915728511117) (lf 109957605818396) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490512007) (lf 720654015100207116) (lf 13490512007) (lf 13490512007)) (node (lf 13429720636300764741676) (lf 9002866895261339729980) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10268893319) (lf 107212987695134) (lf 10268893319) (lf 10268893319)) (node (lf 26941055115281) (lf 918826689403387944) (lf 26941055115281) (lf 26941055115281)) (node (lf 13758963857) (lf 6567788565847425204238) (lf 13758963857) (lf 13758963857)) (lf 16712130791))) (node (node (node (lf 11074084997) (lf 3408159) (lf 11074084997) (lf 11074084997)) (node (lf 125905692598437) (lf 7822176171160722800656) (lf 125905692598437) (lf 125905692598437)) (node (lf 12282405033) (lf 927843783054721082) (lf 12282405033) (lf 12282405033)) (node (lf 1663131) (lf 1044931881311469616) (lf 1663131) (lf 1663131))) (node (node (lf 24740957888523) (lf 3375433) (lf 24740957888523) (lf 24740957888523)) (node (lf 58827831894059) (lf 927825091357048856) (lf 58827831894059) (lf 58827831894059)) (node (lf 35738356211759) (lf 1071972722408276028) (lf 35738356211759) (lf 35738356211759)) (node (lf 7986864231) (lf 7010564480006927826982) (lf 7986864231) (lf 7986864231))) (node (node (lf 10805715087) (lf 3506557) (lf 10805715087) (lf 10805715087)) (node (lf 26941189316623) (lf 783713200876404766) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490495625) (lf 1062937482385784844) (lf 13490495625) (lf 13490495625)) (lf 1958095)) (node (node (lf 10268893321) (lf 107214061436974) (lf 10268893321) (lf 10268893321)) (node (lf 797232803100295312) (lf 954857684640202796) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 102762974726246480931749908) (lf 846764700808478740) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2056315))) (node (node (node (lf 11208302727) (lf 3326247) (lf 11208302727) (lf 11208302727)) (node (lf 100617059377319) (lf 927820693310537744) (lf 100617059377319) (lf 100617059377319)) (node (lf 34638710399027) (lf 113256140750912) (lf 34638710399027) (lf 34638710399027)) (node (lf 778319) (lf 1062977066146562152) (lf 778319) (lf 778319))) (node (node (lf 112711552835717) (lf 3539285) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633913991695749628042) (lf 927828389891653660) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12819292319) (lf 846764700003172360) (lf 12819292319) (lf 12819292319)) (node (lf 13282196222757367775272) (lf 7010609518202224869418) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10134659219) (lf 107212584779800) (lf 10134659219) (lf 10134659219)) (node (lf 97318524510375) (lf 927828389891932190) (lf 97318524510375) (lf 97318524510375)) (node (lf 13758980293) (lf 6936768482219049484300) (lf 13758980293) (lf 13758980293)) (lf 1908913)) (node (node (lf 837756402512576650) (lf 102265520914490) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8929061901273685835922) (lf 837765194645454894) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778263) (lf 9002758786880050085908) (lf 778263) (lf 778263)) (lf 16779231422))) (node (node (node (lf 84122371432583) (lf 3309875) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112241189) (lf 1116976278524887064) (lf 57727112241189) (lf 57727112241189)) (node (lf 7010609527555859234970) (lf 950349690724188172) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892515) (lf 7231916400593078714404) (lf 1892515) (lf 1892515))) (node (node (lf 43433863667727) (lf 3309923) (lf 43433863667727) (lf 43433863667727)) (node (lf 59927477755949) (lf 837768490630152220) (lf 59927477755949) (lf 59927477755949)) (node (lf 97926681115943859833552900) (lf 9002758780282980319240) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9150634525732254580904) (lf 8707718983484380266544) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 117108257235077) (lf 6442737692) (lf 117108257235077) (lf 117108257235077)) (node (lf 131404458746023) (lf 7527082322370501181480) (lf 131404458746023) (lf 131404458746023)) (node (lf 12322848423038629232654) (lf 747685508603494414) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 136905641320661)) (node (node (lf 105014166282383) (lf 918844288233209928) (lf 105014166282383) (lf 105014166282383)) (node (lf 12148170917) (lf 819754094670823476) (lf 12148170917) (lf 12148170917)) (node (lf 1777753) (lf 747687708834709540) (lf 1777753) (lf 1777753)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p30740 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x169c30281750ef219442de45018b5a1402841c0c9025142062d68fd6a0ff1b5c30680750a2a14ca83ec397097e13aa83dc7410fc141e63cf86e30f7941de2fe87bd0dee1492759c79d0fbd341e6838eb304fa39f283ac10704354136303904ca0e709442144871924221c2838c16f03cd172e2d685caa0df195c0b6904520db408c0da506b830605f401150698352419e0ec820ca0cb1acc345506383a2124c0b681e6a0c314e42fe505f8c6a18dc241505d8cae18443ba9012a0b7102c22d50598b16045a82bc08900fe008a213c427111b11a444688959276225282ac5a709f216e2445c94311151d1e3a390538f461e9c34548ad915e22b2828c92111a1413e03981b6a09b05bc0da448187861202825c4db1e85172e0c085caa09316c43215047815e008a822c16d0952079a821c6a9048d41063048662908f22bc423488f925e223a81fc8f1105324bc414503d8ef63fc23cdc79f0f361a2a803c65d03a6198c4768943032213248035009a01220f281dc7c50f861a2a81cc5b10f861dba81bc65d0cc540d61a98efaa0671f1c26d87e4a06316b432c85ca8b8f16b42e545018a02171a817ce431c4a0d3470a502d91563f940f9502b8b5a171a47ac8f711e940a60b083d6a04f074424681e6a04b079c811c833104d40860e781911fbe07c280fcf4b036940760c88ffca0371f1c26d87dea033138480bc7410fc5027e0d3851f0bf9027604e8007013d3fa63768fe88e931d1c3a4868aa02b1e043c3868aa02705bc7f6c5a71fd94046352879296e73cdc1e18845090223dc44d4b7196e22dca807c3c31e15403639c900b8e761a2a804c94311d9401e41e81f0a00b075c08182049fe3181c2d38ff0a00723dc45550018e1a0b6a5b8c7eb16e13f4e26b8fd29fff074c3e08661032e0f0c2638469112a24ec41f81f0927324ec49c4ffd8cc212f40e981f09ff70f0c1fc4ff9819201cc6624ff791b2230649d88c09feb24bc46d4ff3881a12d27f8c5bd036a3fbe46c893b104d3fb62de88db125e20d40f34feb8d861f727f4c79d0dc61a2c3e287390fb93f9e2d687850e221a2a7f2c8f7108920ce49d88329fc720f44a188a29fc3073c7a28fdf83ce3f7641e894310613f6e30586629fb3075c1034235807208d27ebc6590a0217227eac6d10d9e17f27e9c7c71f871ea43ef4fa3844e1b447d14f5d844e3d7421b85fd0da23f0a7aec22704e211543cf8f5c82cb1a04341816507b93f4602180e89f9f1a6c38f4fcd85961a2a416c8f710593f2e05680e09f4b1ac47d245358d4e14d437f4fc9909624d443b83a69f8f08a4056831705b9246609980e090b3216449589190e613eee38680ad06320b727c7cf8f10953eb605a864281d708ac7d640e781ce00240754f798d9a1c4c7bc827690cb1ac43c748558e0e0d4c05382c28467015c1a5821d10aa0964332866904663eec7e24855843a215442b8933126a212443282330cce3f16053834b05853f0e03482729f6b02c47da4fc18cd21c7a7dfc4ed0ab213fa7dec2e109693eee43188489f73001c0884fb7845610043b483da917323ac45c4fb586c60b6a7d9cf8b109115962b285750c853ec627685b709f93eae19c80a71f553ebe11586790d0209dc00983de968b12f425c8b449f5b004400c82770cf60f7a7d5c21d05c60b027d4c04b0b8a062a7d3c7230d153e962e287949f4701a413a4f5d8da217f2494c04b1eb91ff63fe8928920f24ac4834fa183ba076c0114809926a2022433c8670fe63da23f7c7ef00093e7e1a283a49f3b1c543214f9b925624421d5cf7f07553e66276869d0b6e13fa2b7c2250092105412645638ade158c321487d88123e52417c93310f92006400882e8a2313c42884f9780d217f2492c8b7123624927cac225008a0c941224f9380c609ca7c8c8091f1f24d443b4f8d84de09c4008867905bd24563fe89149f1724cc42a4f89814a15647b582c49f0f089402686b504953e162aa890d0e3d1fce3f98858920319b43fe89009f0713cc03285910d9614927c0c3a51eff215449988749efb24d443249238efa21f449989229ef713c402686b50a192086278804d0d6a143a3fcc7f91041218e49988629ef3004416d480f91d6203a7bbc80b1eeb24ac45a4f73844a013435a82489ee32444426c92b10993dbe38b80b705b93db60b0876908e60f727b5c71f10c624cc4864f698442015c1a582588233250c41e4117822e004408c4f6780aa1af412c4cf5816e190a678c0b10e1a0b7a462c92111893356141827b19e1333e6678cd507d233d2667c3ed07d6333a2a0c0ad061e038229ac5410a6a17f27b2c71505b53d8e3e587c90d153d867a4820d1ebf075c0114f5d89e21714358851095130cd407a8a888e231c44387864295132a0407c8a889eb723bc370c93b11b11b7e37086650dbd3d6646d892f10693d5e419893b11dd3d562a6855c9ea738241528e3c91a734bc1528d348fb317f43ec86428fff1ffc4694f518f8e1f827a7c7c70eda0f727a6c71305bd3d2e41e8943104912060e8849308d111fe240864108fd3d260d181d504193d1e1c082769e8b19840e78f3a9e8707641034f4189723cfe1e18426812717dc2f680930a953cf61e1848b07f13cee2608f369e73073404684549e6f065c0f84f358cba197c63940af815602bc3214f33843a08d2798c04301c5) (ReplayFast.packedGroup 6 0x2efc0648bb1198a1e8429c89430bf93d9e10d81b195de195c85b8b711536168c5dc8077178242945df88f1176220a422181b102da2eb27acc6151eb217227a3c03d0082172266ac0610bf9250e0c78bb49277069401149358ab615f446588c692671dfc7f3492f8cbe3e6a496c6991f1124ae3288fec92431984810491f8ca2404a48dc60b200d245e32b9044921f1aec398490b8cba410211ac6a1046923fe1148f8c91fb087c7e248fb8d323efa47bc2291ef123ae1408cd4880b10147b648af850a3d9a0f9c66103e5095e10f82568797089c7a3422384460f2a1e6c2230799096610f825884bb087c12e42c384420b0a160c22105810b1611082c489f713b427d44fd89da13f227fc4ed09fd08e610e82388aff197c2bf45bd8b4e16f22dcc5a70b7116fe2d385be83ef19840fb41ef8cc207ba0fac66103e9161632f85848b07197c2c1457d8cbe15f22c0c65f0b0108de10e8236846308741184889915e2222318c8f70c61016647b8058907323dc41c47f192561fc2402c92b100922f649a88bc916724d4459484b926a212a474c935121d205e490881690c3248443047fb925e1fea473c92f125922164978884900724ec40148c992762322441c93b1105206e4a1881a82bb250c0ae48939286224a436c94310d92286450891e91cb228448548bb914222ea28cc8eb0a31204e4758812900f23ac403489f9236227a40fc91b103d19b6499866c8fdf24cc3f748e39266245a44ec933113919b647d866c91c323fc33648bd91fa19b2318c8e90c61206e47286309007239c31845e791c6179a3fdc8e10bcd146645e851882bb206c0ae405990060162002c7fb00091fd63fa80048fe31fc4002425b843e096a855c19703e319840f850a58c1640da834c47505b21a0416b801907b9140630986590a0140fe0ce82069e77198479d50398c3642aa814c22b20513e6601b8f9890ab088442a4fb584523ed27c9c2271f2533c61148cf09ecb08a47b24f4f84563d3a7a6c2291e990936112824c84970894125450b89e2142a287c4f10a1d1dbe2d8876e82cf16cc0b34247844a091a124c22504910916112824484eb089c13a4277844e09da16bc22905ad09ce113827284e3089c138426f844e09ba2e7c5ad0b9d17262d685c88b9b16b42e6455389ea154a286c4f10a191496279852485bf08a416f42d984520b6216ec22905b90b6e11482da87bb08ac1ee43df84560f7a1edc22b07b50f5e11583d687b308ac1ec44d589aa41a27f5c7a320713eee1148fba9edf08a47b74fdba17606d27ebc51d0bf93e6e0f7862d0afd2efe0c98bb58c1619740db903f1fb52e9e37b87bc96e700ec04a4b3582a202724d5c193085123463d38fea8cc71b1437f451ba16e1e7485b844f175a12a42248bb1096a2f0432e89ab16e2146c0ce81bd166a2dcc5da87c70fba429439d8ba704e23e6a28dd0b7089e2eb42248bb10cc62f0432e88db0c2a16b47eb8b35039e2dcc5da87c70fba42942fe8bbf0e5e2e9c289851b10862ef449080ff11a2160a7ebd0b7089e2eb425484b50892198c46d86150b5a2dc485f85fd0382071c1078fa31fae290c0738bbb01921bdc864ccc71aaa0a146b5466397822ee486490b7089e2eb42548449176212d432e88db0c2a16b432b90cb166a2dcc5da86090cc5432e0de81c708922ec42278b71041e290c03a879d20322e9c7ae825119f1432685b844f175a12a42248bb1096a197446d86150b5a42fc59a8b73176a182432b86638f3a198a5b9c1cf0f82131c5b950c7912a20fa85fc4491762113c0ce90bf21831e7480c50bf96e22e9c7ae8f9b84a2386279bc3c31d792efe3308f37096e3aca46dd0b721822efc5e08f9b15361bdc30c88daa177064c5d848db82de18042d386570f3a1ef43b88ff10b7a064c46d8bb1125e3f4c41a90c517693e6e85b8bbf21762f0245ac71f1f3622d285dc6010f3a113c85f8bad2176073c0e88b3520362ed2862c65703a2126c0f350c1a1822efa46cc8d91276209c0d850c38ef642ea460c5151eaa14c446088c8a1832ee45e090c116e201dc85b816f0c06195c3ce8663176a074424d9024a1832a6c5e08bb9216e195c3ce90bf089e2eb425486030cc63fb40e88bb48cc719743e38fd3214a1f743ef8bb1174e1cfc26d8bbd166a03fc0e781970cc640240f750bf8ef6113c5d650bd8206041401150bb8cae12a47f650b9833a412a85bcbc30fce2f02812d025036142d62058452a16719840c881f0a16319440b79026a08708948214f5982d206c2461c92f118516ee2d3816f204e3d642dd50038c1e06da422c845200613aa857d09f09d540b61cb865f205920ee457883aa15b01dc328816f0362408c813483d907a250c1d188a309d542ae0ce820f011e0732816c0ff205941ee270907a9f87137c7e148bf919622fa854c5a70b75429e06481e8a14b13643ef50a38ca242860b78ff0a13f20cc452502da05a13aa84ec8cb10293fb60ba8feca13705d40f350999082223c21447f7800a23ac3fb5097832206d284ac071036d424e33084cb1e6d42462fc81cc91bb23dc46e4819915e2062465c9431195400601d80e0837308a480041b18372175c0d8508f8f7a40e47f4508d8c5e188c0f3508b9052229a844c64b0cba15348418815102e250c49088cb11e615fc2e98662a10f175c2ea8428a10b)) (q (ReplayFast.packedGroup 6 0x3a546b582f91ded353e8e38d6105ee353a8e3c30305fa3a02724c73f0b49385e7028e1704fe39228e2c1c3031146c68e291b11ab20bbc6a451b185ea46c28e2cd6d1d2e0bb477251c3a3860bc41818e76a38735741758d50a1471dc485151c184fe0a0c73d51bf8ada039a8dec015002e414a73ece7d237a3a7417f8e90a37b0bdc17d8f1a9cfb39f477f83051de546ee35782489a5b00d401c80311a59438e30090e2a373206447c51b786ea09c20c6c601031946d6249892a91131acc12347798ef222228d9cd3305d634ba8d8c3071ce144a6894883ea35f3d5c0f450e190664382444d08502ea237c44483faa35b0d948d5c71305b146a61778dc4a34f0a1473151a5854e09128d1cc1f189e0f0c61c51638326182c8b143cb8d5e091a0f5c6cd079507960f2862503d546862c086218c4240da8cfc7e10fc61e9c81d519d808e466e05480e2a333242436e51978b4a46562c58760a327089c11282b6a32301242e7518f809201342e4518d84ee1e9c36687e4a31712ac0f4462990864144420866101ee14543fd86290afd46263a58f50836b18440da404ba056012c2e3476d87b21db43b587dea30f1e3c35885c88097012c0c251858e821f8c3f085ed0f4e18d42e485c70d6240ea8c1cfd504ed049e0648126a103184c8405181867e38828bfc043008e17227afd16d1ebd45f6793852d1e4542f635182b69ebf42f4104d16d041608240d38f5ea2f7414c3f15179811602040115177815204523a3c7df0e8e1f828bac6dd22e72394429517183b208228b7c5ef0bf2152a80fd16f203e0fa41f28e06a2df36f472383ef1c09429680490a49fff12547ff516d83aa068c103516ba1fe13ea7c4c1d51f1145a634a8fbea2cf1b7403d9165900e24227b6c3ad0d363db443c516382da192c836d06d20c5458601d80e2a2bf15342c0515d82ea37e28adc23f20a53fc60b98ff0a2b318f43f04b5383262d4a53fc17314fd221e0b78607039e221a8abc1970a2a132c89051558326064456b5153820e082a8a8c7410ec114ce32f85150a65428632881932141453e0e790b2a29b18440398feca07b05cc81e512181fe44840fb501f9b7e0f8c6da4ff18c9e3fc2443c197203e42aa1fcc5bd110e0fe28a5c8871ff545168a2914d22963b541818d56a29b0b8c17c82f71ab1452e17582ed1abd45168a28e7b1a8e0bc47375145a28a351417e8e70a2930b8c17d82f71dc9451e17582ef1df1451617382e51a91057e0af81aca2871acc12651418b3a025a89fc191203e42ca2a1c073176914de2a185370bf944f636386c50bf944de30086070c062b2289ac3c314a944ce89b913307ce44d289dc193036944de72c91371c9942a627c90a8a27303dc8964b5383222d4a81ec64f20790b060538339058144de1f18e10a26b0fc470251339c8e0fac7035131863206e246ec2cf0d15221e46e8886920324044294ffb892a3fea7becf7d10ed44be0e88657093607a2896cd1f199204946c1512b82da06d2894c83303d120e641c889a831b402488b4189831a002c0c4503d832640f2893c009012d449602280e0a247043c2c95121a026160a88fc0ad05b5447602f8b72a23740343ee51198e823d4288bc645206d4456361903aa22717ec106426784ce008a888c4cb01ea07d2887d03b0fb944360e9910b899207ca884c0450499441e35587090d15238647088b909f544163e38482a1b703dc86d8580a20703dc093510181ee07ba87fc8bb10a543f6356850ca1f71e5c3d850f98bf61f7a878c7dd0fbe1cbc25b90f10b0543de0e781f0a1eb14942fe50f38f82206a878c8d5108e07ca86fd0df03dd43be08c81f2a1db19ec3c750eb815203825e1c7c70fc9020e041819f03992f060e781e68a37153440d41b1978206c43f38bc308a2146a086c5150af9042e085810d00450f2e03183ca95df402481b451b8a362bba874c79d0fb91bd637a868aa1cf1ad428848f3a0a223ca871d0e30b79439685490e38dc243864779036a1bf178c2bf50dd898e074c85550db8c5a07ba86cc5f70b25435e26f8206a1ab011c28650d381520392868c1b30b79433e4618530a19b193c0b9877b0b79432e31e8576a17f184c3c28503205542ee3d484df0fc942de02d8096a09b025c822c013030941063e387dea0431f7c3ee84b70e5e07d42c09013a0a2210a803c04301c123163d283cf0edd0b4616884848a67179c46285329fef00640c24fef9fee16e2388c8cb0b05163e388858f0aa53fb60c981b6927714542bf41ab835624ea7f3c191039e07ba7edc52d1ca53f1631f85928f2b1c6c3eb47918f2a19cc3c84fbf9e663e3c1d64f9b8a9a15fa7c6c62d0afd06c685b81b117813e260d181669ef31b3413b4f6d909a3cca7b3c0ed0afd3d66353850c83673fbc0d94bbd8fde207254dc04d0d6a09322bec54d0af9236e32590a483632bbc46d8a9b0c96182c85288f1105206c25ddd02b0b8e060c28641b183622a6c2238fda977340ac025850c91b706c454d816d11b52ec60c9904c975b194485288f1148720a482649438e361d8246dc44d1759142e353850a8fe31fc440541b19ece2dc454d81b1148601c4577865711b616b485b861512862ee404e8bb11776039c0648cc49763183c32c859517822ef4852851511e2230c414853109ee3d624a1ca4300e216745e08bbb01ce) (ReplayFast.packedGroup 6 0x138a96fd0810826140296ec19703ed431e863846aa4f749ec47652db88d603b412782b9070d4b660158236a5af195406581e897ab130c5ea45cf8f16141628285ce8f071e0c3b752d58c62226a969c0c703d14b460318110a19f433c47852cf8d161c84169c55105a61c6295ec741257943be87788a2a59b161c2fe48658b9221942e352cb858e0cb2964c1cf0322184483752c38e7e4b0a963c4bd09822fea7ebc4f90c0a19342dc4bf38e7e1d045f947ab8f563f5a962c31325014b0e3d484d717852a9607b8aa4a5831c5c2a9526f81ee1534329866103a612f43e081f324de20fc2ee8802a57f17cc3ee511989b2446295ec7a909ba1f9295dc7a909ba405a937c66124dd4ae63d487dca4df153407b926f03de1764401883ea56f1d041c352b58a9a25ba959cb7907262dc2130c261056d4ac629b86fe8afb1534465881b0bb215f2957c58b02ad4ab639386b306594aae022927ea1db19bc87652a98cea1a143c752a79faa09d2952c0a915294a8e2cb8112952b016c0884a1b952a01d450d50e7809a439a950c74f0fb94a7e207929d8092092a678c37719e14a6e0548110a53305841ee4f2f84de09c40338fd49e0f3cbc78382f71d494a5e05b82dea52b1c3416e5293844a08a41944f598a7a3d62948c6af0495147e28f80870a954a3e33886810f1d4a3602d8094a46b1acc18e9234a5171ac40238510a513064488052878f521f8a810c54d2041263e330898ea50b1c3416c52838d5e0932940c0ad01c949fe359824aa3330b1c1c244ef89de4662859c4c9216549f628e86d2a4f7224c2354e499c921d82133c38b04ce0e2293cc1ef01da164a93bc05f013149d6359878e99eb1f1c67a8484a4e703d40f942bb857611aa7a3cf47039949c60038009022149be2a680f703de404e809857ea4db1b9c378903aa4d73a0c7f68ed8a4d31ddc3ba8c0ca4cf13cc2d785fca4cb035c06d8022a4c717a42fa81cca4c319c433c86fe9e07066c0b34e7f9dea39fc1828f02a4bf37c478b85b71e3d42462f59090a1e7016c01d809892df169c326880292db25bc4b680229fdf3fbc297498f83a643ca4c6c98d131e008a92ec19f010a07328a3c7a90f460f6a854c64d21513f061418fc09fe31dec7f850a78caa429a895c193225544463089094a1f7184487d50e38c8a438a7f6c2e3228d2f060cb91108b5718447f645198c962f020aec5ab02b913be2778518a23b0a7488e51b78d9a46da21dc0670875469e05691a6a34b00fc8d250d78352435a866c607219908d610e823491f700cc47d48f786ea23da202c22b08094396300864521c9496e1e98feaa4b31e9c3d1903b201a1f822c7c6430166163a49ac54d1269495e2a6893aa4ab1fac3f389fc9cd316bc279861d0f3a17f2684c7eb13e133ee007867519d30a9c12448eb99d234244758e69050e33ea929c5af09e61ee43d985fca4a308b48d883052385493e23c8642a493471c1954eb78f524922684cce91a123a0413e8eb6a35f19148d79116a49b18542e4524b8c3a16bc27987a1249306842fe5247892607440f34f5791b63d5c831418d831a07c26dec49d1b79491626d8214a11b0f0c7234dbd82ea19447f046f59b7a0fac6da462f906624e484687d688cf1364820446588ce18bc23246eb8dd61bd248fc607123d475e058871323ad490e0038009023548ee16b82d9001248ea898c0ad22613dfe3b7868a915f015c7bf421f843e22ba88ec1452239490602f8094a47f19e416d523da2e61b6a8ddc045237548ee3388248a47302b416b52378d5248d60228248a46710c4918c6c904e10f363b283cca167074c859522f8d520abc01f8248a4370a8c90d522d91c6240a915c851100e01e2914c80710a1489e3af87bca44b1b3413a52238d9209d2910c05f00b60e1a133c2c904cd487e1fe843ca43b1d940ad8222a4371b2402f8274a4331c1416152178d9a09c2241c3ff09054856031826e97cf2f9c07b8a46a4271c0c38f521180be09ca907c05f04dd48363648272a41704841d6520980a601ea598c0f901ea2cc2903c879109a08c2902cfb323e9480e3048c50a40304fc10b51ff80aa47ca8fec05504b547ee2a380989f57218c7d54fcf8e063f3a8fcc707058547de35d86dca3eb015c1ac91f38d8209628f8c0a9022547be0588f4ca3db192481b51178c02445a8f5c49b171147a612c91e78dba1796472885e884b1b347c94231806208c2211c4250bca108a8f2c6190c3a026a8f1c0b106e60b6a8f0c03309f63ddc06751df80563cca8eecf710e3d45d635d869522ea476e0188f328a7f14fc7bd51d98e0e0cec1d38f7d05853f0602b8fc0a3af0dec16d4f91874e3e440684fc18d7a3dfe19f83a71efe0962332c6651f8147563e084c70cae073c855883f1066225449c81e908d60bd43eb443b8bf61f743ef86cd06fe10ec13b51d38ed20f6a8cdc03b025e466a87ccc4316c6412c26d90f8a3a31a8c35587bca39f018c8c651cd8ba6178c81b900903e11ec63cb86d70f61472e30b808902fe07328e4cd5f1cf60c1c77c51c785b20b7c0568332a34f0c4c02280e89f73003400d80e099d33ee41448283051a33a27dccfb9051609fc67b4fb9a34e33aa6b2ce870606359276bcfb901c539d673a8ee31d2a0b8c77b4e759dae0b9417b8e749daf3a041758ed69ac31c4c88f4d4f9a9e))) (q (q (ReplayFast.packedGroup 6 0x23c1da92610dfe4db41c3868d0d4611bc7e3880b9a5222ec00289871c22350c69682f904f6202c70f4d2d9a5a08dc17c8fc8930f34ec7048d891cba387417c86c104f622ba002cd290f9a38347258e5b1b8a387c6c68d3f02b6015c00248bb9c8a1f3472045498022002404c43f3886603043da86c5056a1524351875b070e08a4386845908aa070c0e388bb01861a2c26c8fbb07e649544d348bb862a48ba1f9c0c307e21a2c4bd89850fda261a1f8c3f11b7636d413d8db687e30fc470381e31a5d0fc61f781e31a6a09ec69843ef9c7209ec70c43e787ce0fbc45d83f107c637ba1f3c3e707e63a6c1f68e8887e70f941f98e8e87cf37346e783e71bad22ee1f78de907d637e21f7c3f507de0fa478848b78022002404a454988661ed415a84590a9210cc06087b50d8a0ad40e1854724c21bfc33986a90d4a136422a841d07be004c00c800b01320ed419982dd070d1dae34d82391092218c38288fc8ecf46c48e1830905e635122a4c4330f6a0ad422c81c30a8e00ec21987b50d8a0ad437f86730d521a9426c8455028e107404c801307bd030e3b3876b0839030621b921a817f072c2a4809c800b0fd42db821d0d3a13b40608239017e00143fa88bb103e3e640658178817f02fc06188b702f103062db84ed1092213c42887ef103e22e40bc80c11f314dde0ad817684471d9411153758d3e0fd401a8236a45300b4914807aa6e706a49a593718c8208329b7c0ff032e07d29b6c6a70dfd413e307904ea6d7016c8bb536983aa081246cc17311b2433286fc8cb0232073c86f501381fe130c0f991cd202522de45b84fea6cf10ac1eb513594b244d452853658a3a152a9b1c6b121a940a600980190229058e1eb902902c60732590c6450c8e192c590515d8ef64572914d22904694d8605882dea6bf46e409452b3a5660e5c1ce8ba8a6bb136c0ec90411ea217ec8eb820ca5234a441978244a6b700fc9a1c6a904954a7605882d6a39316cc2d6818a9e8f185c0bf8f46a38b1da41ec518d83a6065c26381f6a1c3194c06490e1225d106e20d929ca30f1a4c10f84fb1166215a842c2b1038e02527c8d08502ea237c41d81e4973747245cd4e6b8b1e444a0d3d18d239e069c10645cb8c2e172a38ac1d51e05124638a82dc845f12441e1822f1d11368e30b8659230e40c2408c25106b9203e3c9924d0f1d202e15a86990ab200cc40587030e3e2444489884d1eea203c47d80d101aa16d40518d9304720f840ba91c51af1202e34c85590066368c40588111eea0f8447d84fb0ef6149c9a18ed29023202c408884d122a08e438f87031cd53b46208927e9ba710241224da39da2368c0198d4d8ab2028c0684d2d9c063e447064d299a5a374c69480371a99374e01780331ba547269ad91c905ee0be46b651c9a6b6358c18191c8a6b70c1418382fb1abd2e6e9ad8b9b1a8e0c248e44b9b85fe2e6a9adce831aa20bf474b4f919c1e35f47048d2f068e028c18085591f214d667ea90f489a7134c22b53578e2a0b629aac3af0e921d829a9c16d12414d4632f86470a3542762a680f90b024274841534f8b5a16c43c9534d95de2f02839c79720e54d2e3d487e4a6933f4c3d482df0e2a1f72315c62b03ed4d1e7c691a124bb23b492e53458f8e1f729a1c7b70d4a43b437f533b88624cea9a0c0270d1e156499fc52d09f54cf623a8f4ca5070c54941533b86fa0a54137533987ae0f64009867b04ed46d60e891b48e2f1c5c16d530f82de44fa94bc16f124149e60c785f924f11bce22489ca8dd31bcc374903aa4bb07d40f985d7261d436e465811921b5468642191a120a2174c2c147b18c1a1ec2854c603215143ce09790f29f5f186c92e44398e2e4a5a075c43906e211d40758faf05bd41de83c90768c5f195c31751d58956475299bc19320dd434630390d0925b088449650d9a1b21f8a310c60901ee18822a8c5510e31101e20393358ed21e4a626c77b18992fd607b80f517e94cce3e390e88c431454310533181fe1892997c17321c524be07b8609121614544768621119624ba996c4d917854cae3a090e897370c046a44a3f947e01cc5cd4505a2861414126532985f62dc2993c79d0f7a1be4229532596ea03fc5c953238c2a40c2990c077177d3e36465811901ee178e0fa81f30bc63e32372c6ef0dc94c7e2648c20a63b0e6409546e58dca1a2a45bc81f116d4c6e1d083a316e14c6693687250ec101ae2fb806aa62f22cc48250db81ee436c2f18582a217074c885531580e604aa310c8430232414447686210afd18963ee87df0e5e12dc8d081f30c4a18b481b88f30b014c4e323903711da046446590dea623191c81b50498d163d8c824530f8c4a40da86fc54d01ee437a87dc6d521f54686421811920a223b48d0510b81ea442a986c3b522a1411e2fa819f208d4c2e26581cf21554c267f5900c85a33e841688022a60f05bc2de5305801a007c0c25303892e4b5a980d2590fbd4bfe1778e28a5fb00ac34d8236a5f70ddc0978328a5f30c1c7204bd589822f52287c6b50a1d4bde450885e9ecf3d9c0ab52f5850247fa979c1191ff94bc6115822908fd4bbe25092d6a5db05a486252eb8e520eec19945318a2a14c2974c4d91ea14b9e0318274a5cb1f7492d900ca0e7065c2659072a133065c265909304a24262971c3bb03614b863ef87dd0e82) (ReplayFast.packedGroup 6 0x323c17d869b05de0c1c7128d33079a336c01d814505620efc19a853b071a026404e90f300a2018402f81c3039617f470991a9006a001472f827f0d7a09642f288570f5a212c11b83e107d211542178e26800b1d54002438d807638940a282e1071a038229dc05d037e02521c6c5271c4a0ac40a282e1077e0cd46478011015222dc2cb8d81037e070c0e5838d1cbe47a470992a71faa10dc8c085fc871b1d5429d80c10bfa093c002c005071947a613f86bd00ae47a27f9c01101c13ef601d8e618a9203821e6c2e10e3638c417d82ef27724eec8d48ff31cc20fd49ba8849105e3ef41fe8e27079a11742594fbd8e363ef471843cd82b60f329ddc2e10e364eec71853b9a7724eee20584b4a7730a2c13e80c11c5d24660548918a76f0b8444486b322124edc15293a0a76f0a949cf53afa75e34dc69982f31a7d4bfe7008e0d05e6381a730ce3505de3982647cc8f05de32728d4d1a91b71397e71782ef1cbd38c6718830525fd38c671882eb1ca94ed635e85e499d300fc6744041808243f29d9d3b31c020c0c71453b385e20bb470353b1854a3dca535ca6b0fd629729d7d3af1c620bc472a53af86120bd471453ad8fba1d041df53ab85ce38a29d4cd3705ca34ca9d3d3a51c4a34d41768e0305e238e4170840909694e9617080e6a747105c8a153a1a7420c0417a8e24a74338c41738e40a73f34d469f82e91a654e7684584eaa27f12f40e9913ea7370da496845e3919a20fc2f150ffa1fe08d29c4d389215146460269190a733435c3208fc2a177435c32090baa72f086c10b819d20cd221e2608886924319440b784bd091a24829cac8d10dfd4e4e28a8582a72318e4874508f8f3a423a9c7c61d271b1e7470887bc851f0944147538b89420e4c275538991ae232c08653878f3a4102837c191039e41ba983c7bd0dd6114a8acc651260d440e3c485c6a1b3456486c50df8192437c40a9102a70b1e2499153838022038a9c0c79d20354dfe08c90f6a6fb0e5c275537ba15e07a28c5c0c723154de61808d16a6df1dfc3c28748a4e7130c9394fe389d63f8c80e513f82e644fa521ca43106946762b4919c88371acc20d533f8d264cfa9b6c1d90f8e136c24248fd9f16218c7b4866911f9179612c85e50db54bce270810f0fca18f432085930bf2083296cc39910214ac68a28329036149a61158229090d0f762d883dc97ab067410246298f2e065c263860d01ee074c31481f6816702cc08a4b6d8eee1dec5b64b4d9a6a047c66e4b3d8d020f7a59dcbd5167a2d3425d8b3a967b12e425f8b3c81a73ddc06951e18a5a478290dc4f918a9067e0cf8cd497ab12f45ea520584ea06fc7ea51c385ea39ba8d8d26918ca1dec60851818a72018429251218d3e4b62889c22704520e1a867cbdd167e131c5eb50478336411a84dc73f21d1426636a87bca0eb3f4c9ab91ab0fb941b608686090c8e211a821c5a11eb104ce0a4813304093fb682191491fda3b52821ce7b1d2e0ba47384fc98eaa38420ebc1d704090aa61549042811f01fc04781bf21e93f1e24e81cf21863ebc2eb92f310613ebe328909a9ebb083c85c4e8f8ea6384272ec1c9037a17f272dc31b234910d679784351eb929be34d830723b51cce1a0873294c329bc5304e4b84a23b0a721c797213138de3b887d69c570cdc214462b8a2a448224bc62b0afd0aee0e884970575388e3e0849b03a211a2423c8f3206d16162f085848c57198446788d50ff6211c315406980d209ca70ec4bf09d63f8c9b74e119fd21f0c8744a6f8fd629ba6f7c2b90659375e88987e49b9b05b48364845908a42aa6c8c7250d1534b63048515219e40da563c1a914cf081c83a820c91c313b44704a3f874a21e43f991f490cf219c47e4a1b8f3a1f8a492c3730d923e4a491c923147e01dc0388a669247286c563487f8b6e3ec4492877c8a6f17bc21a88ba88bf0534073423987d20fb470842238446393c22f84631c5103063af80c08447117c2308e2a818303046968dbb1c2a08e411185370d921aa437f82751f5e116229bc6a90d92088c37f8c91086a14da111c6c919221eb43db87bb1c8a22ec20f842d088638dc7c383ed02b61d9471e82230d3a16dc49142399c2a1b246488dbb018234b4701803510fe1edc3dd8e450d3e0fd445d841f085a110c71b815b044620bc42482390f9e0b8425a8e3891773e8c13a80670bf921fe6dd8e031c2a1b240608d2d10fe09d445d845890ff1b24648841f086a10b429a8e371c7a21fc72286a5256121fe350815b07d200d42db822310fe20bc45c88491f3213f411c85270e3a1bfc3518e4091773ebc37f86a50d4622ea060cd2d0bda17ec3da8d91086e03040e684589b231d7c70a436f9ee208e2002c36d06de0012696c2b305423852694c2511afd2dee92a898793f21fa4509480b90162fe43f48bea90171fac3b5c7e717d91b165bd87e716f110ce902823687e70fcc72191811b1d0fce1f9834706b238521f9cd83068235fa002c547130e0fcc21987b5056a11541fe840d08120f8422c81c70386030436292610dfe4db42a4868d0d461364002803b1f8e0e1c1d780e0800b1dac0028d428ed734a419a880b06c200147308e351b22384471183070ed5202e45d880b024236343e68d90930f0ad43da80c108660fcc22c81c3038e11541f08409081a0ff419a86c5023a)) (q (ReplayFast.packedGroup 6 0x111c5d984ef15e114163b881b1089a2ebc24f8447176626b44d784af176e0f0c2828bc90a1f05cc8a590cc8a0b111c22683350f0a1dfc80683d921d23c3c9ab8edd069a0cec75e829b1ddd13be0c9849f096e195c9a98b3709b62edc3e083c303a237342ea842688bf1e1421bc77f201910be0d884158fd62a721e6c8ad09d50f260d8834f8fd61fa45e542bd97520aa63f581b0854f014c296807b22ca1b7a03ecb750fd62de2014c5691eb1001603e802905ea0ba417980050e360b8415392ff1ca24ec471c42a7854e0aa469d88d31ee50aa620491091f2a1ad47a942a79c0634bc704829d829a15a4073425b8bfa10dc95342378d761b744818f8b069a087a03ec02905ea0ba400282e1046e01f412d8409053a34d46478e3e853b102415282a91f2a34f212dce030ebe382a03ec23700520bd4174800505c201f4293852d04b6102414e8f95048a00fc662429d854a0a9a12dce031a5e335c0a682b11f79056630b902a80fb08dc01482f505d2001414e807d1c0621f469a407d853a08dc0ac887d005208dc14e815900fa0cd434c82f50e0a1c6c1708409276e091472d8d4300923314693850f11623e2c471821f1a620dac4878d4080fb0bd4170807d10fa10241228e5b048e001c662866f04e634c4110c28504b501f615e82f50e0a0ba411082e110fa0efc1a78d310d7a0d2c1a68d1f02723314016828500f90d3e1a78d390792347c1a987571a810f262189214869f0d241a8834f1a6235042128d1e82b300a417a800505c234bc0ac845e871b10c490b4159800a00a417a8d2f02b237fc34c8555071a0cd41b58e0f079213ec016803719ae36d40e1911c87931c1412ec25d11610e36014800505ea34bc0a682e1053a0efa12ec8e3121d056601482f50e0a0ba411080050d7a0e340ac8cd7050a0f3412d8f69057a0d3403e4159871a1af4002802905ea34bc14e86d5046e1a6438282e1028a00ec1df8335085e35f407380e10aaa22dc0ac81c31b69056602b80a7049e13b411088e109f61d8c4588f8b0fde3da412e815902b6385c20f83fd07b50e36002802905ea34bc14e82e1004a00b401b8cd71b6a051407081c3116d0a760148005053a00b41c683c90562335a1e4c2a5071b0ba470182a78556337214ec02905d2001414e86bd082a0a94002829d0d7a0a9a14ec02905d2001414e83c9071a105670182951c290e361528005053a0f24153c29b1bfd0a7613c83cd0d3200a417a800505c23da41538905121222cc40384fb0aaa0e3414e805300f6047420a829301ce34ba20ac0e71a610e3613c802905d200147018e15274e0a5c08e920919b90a9e13c838c853b0a7466c829319ad0a7614e82a71bfd0f3634c91e6879309e41e6825b00520bd4174800505c20f2420a82a71a5e35f4217c03b028a43aa20ac2e11c0634d46c1803f085d0f3613c869900520bd438282e90442001417082bd06960d3403e83c90dba241445984fb0aaa0f349d381471a690f361538d2f1afa00ec0a290d287930b8466b8cdd198a33240aec045123101f634c84ed00aa0e34481890512123e2c33687ef1166201c8fe85a9267e13f403e807b03260f243cc85570c0e05ac0948815102e232c0ae85810c4e13bc2f3438d8d321b7211bc02905d20bcc002871b25fe38e4152823684b71af4296869923ce087a11bc71b000a4bfc9d7804500520bcc1748e390d320b841229237246a0f847298e59046e36fc01b83ff1c8e1d9412d85270f5e21fa12dc7af0eca00dc2db869904b61df4296892719be1fe40a29377035e027212dc0370d32143c43f88b90cd6242436c423785c201142b84029800a1c6c1708e0100524ebc71482ff1c4a0a942824029882a38b434c8237000a380438d82e108124edc12d82ab054a0ab466d93a11c5e00a49cf838d0799096e71a84090d32149c1228f95048e001c0058049007e34cc33786730d5236e466d85591c5e16dc28788b11f1620bc12d8e350d2e0a147098275083e10b490e8e268d2f2dfc2808b80871b24146dc80450719143e01b8fb0882b0014700804d05c21ad41268f73054a102471282ff1c5108de0028e01082a0a9411b438d9166143a11bc415000a380438d82e1046e38bc1549237071908de0028e0105c208dc0248571881e091211bc23719b6001470082e11ee638b429684150e3636e428293af1a6615649a088b11f16374c00584091112091c71a86730b6e15c412dc3ed1c4e0f6c20f842d1c26015435e828504b515c660a8c130adf19648c84505808a48d41228e3508121f547144415800a380438d82e1274238949cf82ff008a38a46e982e1000a380438d93a1273e011471282ff1c524e8c71a8697046e336c282856f082a1aa435a8e2f1c5a397c287c02d0a5a13f499f85b50aaa062c00c8fd08a0b0b840028e010e364e849cf80451c4a0bfc714823719b636e40148e2d1ef6143c2b884090a0900a617080051c021c6c9d0939f008a389417f8e29274638d434b80291cbf22e448483cc991f1aa488443cd84f20a541568e131c5e1af429686dc805300a417080051c021c6c9d0939f008a389417f8e29274638d434b8fb10a5a0ab47174237800a380411b8e2505fe38a415583cc885f04bc87543cd85c200fc6e94237800a3804170803f0e3646941538237071b10249d74237828a3982002c71b05c2) (q (ReplayFast.packedGroup 6 0x137c7e181a926e1323e07c931c93770e0408a45d9a66226ea2cfc59f0bb2257c4fc897b198a13c46a188db1eae185447789c310661e246474d4393e205bc46d88ef10664312647d2ed0b991d9e30487ee8bc70a3c92887668b3f17644f685e30b3e25246da89f90c3a13c427984c70c42279437b859d0a9627a44bd806d21bd178e2ec8c8e8ba3191c2a6865f03a603dc2f193130ba2200a577caef21ed167e2ec859e998b192432b89848b3f27e46a189e90b3e279430487a1132a19245778cc49a8727e46a189f90c12168c4f24d439a8636d63d089949a874c444768119198b4374647d24b139928160c98a0382de290c862498f8f3a4b822ecccc5191e1fac2ec845d13da13c42d784f312ca1874502854d0f3a3adc4e9848f24de194c4a685a314064b8431a855b141649344c281691fc1156e32985a709f2180c4c788c711ae156c3e685b8940b1fac5028cc5191e1fac4c2848d0bb225940e984bd13da16844a680f703e604644518451134e0e8c2754cc58fd617643d08964991f1fac4cf47a1833a39a22ecc5d91b6a063c0c98d43091a07443f589d3198a1e8430c8a0b1406323c22189c69b6b350c6da868513da17640d7845d001e008424687eb1416185466283df13a637343c481850962271c0b683c31bd1373630a86570f82074432f84f12056173431a865902d243a450290c50e5e15f44184db58cda350e3f589848bb31fac4cf87eb13da40744219051107e074c3e081af0bb228146da8d43141536d60d7850589e2003c01086150cb2141481545d98f3a197c2a6865312de200c50585d90c2a15fc27780ff257626fa6a1c92113091e8630a87a124cd281e1cd84ea93db27b45034d418cae3f824f6c7eb13d934f63c48a9c9a77185c2e44d398c2e1732699c0c71a6d2a7630b8a9c99b70abc9ad4cd99c624bfa662c7a10352499a647c6030ef624aa60ac6390bf9304e38691e28e6f4d7c81b4735a3724c52334c7350cd21cda5e4c07720492f1e3258f56978b463c9a148b1863622c25dbc14b01cd2ece3938fa6880f1acc2034bb185563b425d7c56901c506ce30181b321512dde0908cc4917f3b443de45318a2a13e42a68531117e15fa551c41724fd2a465518a9100e62dda551c07100ea2a8a5d5cce50f9a339a5d4cf8722652e0667782811ccd2dfe26f81a914ce190495e4b3783263cfa54ec1810b991fc63f880cc95333ecc8ef4a4589be4a1a4d7cf4b209d26b68c791429253195406481cf22523cea493c4b70b5124260ff8116920710ec470cf9726b1234e30184f90a2a3fba460c17521c5193e0e785191fba07c21aec64f06b9188607b86211f1a4972458c417111122464458f40905b224441685aa911b00f4826487381523cc2437cf71046920be323934c8fdf192c0e78aef212519b652190b08b7b00b499f450f8e721c62282c5c90f120612277c017004206b493344158ef6143a1e6d39d209d0f262d0872c86bb180c2de434f83de23b42eb903685531e7450d91150fbd0a3e1a78b7107921e741478467055206c43a092bb2032405c97084b70f7e1f0c3f5848f17662cdc0cb81d3079a10541ae8841023220a445184eb263629142d18bc508d301dc80143cd935e26b47f48bb316e2113c9c784af07b22ebc44483c31d123c34234827f0c4d0aa61e4879d051e119c1548bb686bb407486e8a98857b3ac46d3834b1da90a3e1e4828f089206c420a8fd3088612bc1a787eb0a0a26b44d78ba925662edc25d82bd06ba2f241e68b370cda074c2f343cd8f3a137c7e18a1b1de618d4320873b1f9224cc3de435d975e43341e688de857b110c5d781b10bfe18543dc87ef1792137c277428f87920d7430e81b1082a0d3c5b8835d057a0f240d8861d08a61ee430a86190bfe1fac5d98bc5179201dc14747ff89f22302147c64f032612fc1288397036e20944158829111621844538423051e13ac1e0822d09121f3c20e816921a11916322932086bb0f241a7858506ba0af22c2d21727223cba1aec3c90f3a0d3c5b8882f096e22349a284db03621cbc1cb873f0fd62ecc59b8bc704a2065c336835d10e621bc7f287ff111e07dc214862d0b09223641783c9069e06c43f58b7103620e5c27189ad135e2ecc5db8251091e2234874938d0f8622c42578baf07b23cda458c44f0f1210342098a9d179237740b78af0911b06c45db848f135e26b43ce87db0e721cfc39d888d202a423c3de83fd0eaa3ac2446c1b1176e123c5d98453095e2ebc6548eb107864eb475e820f011e058a417c3c9069e2dc49c381b10fd62edc0d884bb0f3a1f7c3e19387143626b44d78bb31fd24034128848f0f7a1e1c2578ec288c309442628eab08c23b0a335c2510cd51fe61bf92168fdf2ebc5db8b37227e2f223eac1cf0c0e4c3a3ccc1c31252152a3b6c60b22551d96305819321291b6632b84a926a51a5e44684228cdb03d407f8a450b362f1a335c4c51d7d189e44b888f0845179e87784ea8b53194494b45818eda15c625c900e8a0b127c2478baa885f2ec481190b0869f0f2422681b1069e1fac5d7434f889a0d3c223879d208212bc0d8845114361d0415e842f0fd6127c54e8bb30a0a2f2425f84ef8ef63c7a217c34f14361d0415e879d208206c42288447089a185499387eb08a2141454e434f83620d3c0d88451085e1fac0d8844d175e) (ReplayFast.packedGroup 6 0x394c66d8e06a257391c71c835f044544a60e481c110c944561a9846aa2130d2c1a98ecaa20f07240e0844910c9441622483d8a1df391c6df83ed1cb1439e21a81c90429437e21e8425250d436e19490d9a28a0a3a85ec6af2179434e1958fed051d1cae11f832906561cac07150d1888a10d259bd12b0baa2cda725c4bf1c95433e72b90cf040a361c0ce834706b2114c71c829b1c31433e9b08e29069a0cec70c8e3905364852858c359069a3b766d493611db942a619d85e6a12b34141428ef695ff0a2c733414f9d862bfc0a78d1104fa0a147488f971e312bfe7618ef304f60a0c1408e911e32336c68845b3894a123c57f43dd8b660f721b7c69b06de1c7a849c7c103a24b54235508583fe480283bc373253941d61a383a6a0e332841448cb6994709ec6515055852a0e32826c243235540ce354868aa03b0c44147501380223d32807c1211f81402625681b086ff1b341bf82768b5f16c42d79106a0070a5c9084ff98e0e3ec47f7c6bb10d622843984fe58c724afa651c28319453f5e121828e9f8b09041474fb1867647e27d3c5ad21ce167441046dda62e1b727cfc43124453e5e15693429f1b1a5413f8f8c9f2b054c0a3832c9f1b1af436e4f7186824bd267ac52d19e93da63a887dc9ebf014c091807a9eb30cb41474f57808647227a9c5e90c853d2e1bb89089e830b946b64d519aa23d046ab82f31abd3d0618482f51da935466b18ed905e23be26a2cd4505f20c041738e769a8b35146a882e31ab9351617482fb1a893cfe12183308223005c00e81109e6f07fc09e82169d7f180c82a4eab8fd62dba742d0092215398e3f58c6a8b1b17c42c686429cbf1fa462c4e5b98b61f9c62c496b846a25ac791447b88f6493a717cd6f1d320c1c7964e21889a111c1ec4e1783b244124dfce5f137d36d63ba8fd689fb14b427e49bb815204d42c58063137514de2fd85369b2b2cec8674cf5805a461a4b6c03912d93336308913a91a71934469450f8f8a143a662c7a920e9053e0a79084925b0bd449649b78d4226da4b0c2e912c10e361bf838c976304d48ce4aef825e4a92505c60722b102fe15a80be93ff0a84919437986f24cf24f6c03f1761279619391ba816f02dc9604717816e1c5a4eec59b030d0e561cd83950361276e0c3907693b31f1c9724267a226099a09cc13925f515f632f857c93a7077467a492d8e0a24b24e4c0dd25d526e63059096936f00e427f49b384ee266e0338f969333192c5774997839e462a250c4a125a526460ce91cb1ebd26360cb864e931700ec875498997360ccc147497d807602b40a380e092e7139c7cf496f855a3b424b6c6a122d608d2212c381084925ae34d8f3292c30ce4053921890ff0bec1808d2e8d3b1a7443f495b8d36477a4abce631d0a0d646ca495586f647ba4a9c9531c420cec709495386820cdc71949459c3238e41a08e569193412c2fd90328e971d2c979466b89c21d2c08790d88cab1d2c0ce84e1021e4bcc10685f71f89167e19a82710cd5061e0c387ad24aa167a306c0ff098607ca2cfc59f030d125e0cb854d01fe145430684968c8f003c00b8097003a038c4af89e912f625247fc89e48bb317ec80d459f8fd227e22aecb9b16e114160ce8db489af4e5c8b841e1821a233446486550a9a197c27c938912de07842ae4213839e07ca0c3c213030e385c2cf89e10a0a136426b89bf13f226144e9879d133e12947a28119114641f44d3845112ca13bc4438615141514160c3859f13c24e1c70b4213830e167c4f093811c2d061e70b89530b3e385c0c3821312b6168c2cf89ed0e5e14142ec899920da265a2ecc5a30c8e27fc304859f13da255c3ce87c70bb1191e4f6872f20da191c2a685a3128a27940e790130e8226e24a2c7eb12f523ce47991168a0b276c83689d88427385c2cf89ed0a0a2554109895b128a1cbc4f6879d208212dc9a38e5a92b74ccc4a249579cc2276a109c0f7042639844c849559c2e254e2cf93811289253e30c854a928b1fac4eb4187830e1684282c7eb1291061e70b85a1030e1e8410b85051cc22512282c0170b4200743d0811313da251400780210cfa084c92582771afe39a42fd894f0a0a26341288451131114164f68945129e084c4a9800f0042007400b87c7139a33144b684c30a09254e5e091a10e5e4d124a7c213131626cc3e389b7198a25ac2608505839e4734878421381ee38ba0c3ce1712b6061c9c08944830f27b42828961222e23b408c800f0042061c4a785a1003a005c0898953042603dc0e78d75220205d40cb89550886255a4adce17128a4e042d089ed198a14142ce860b206e23b408c800f0042061c1098017012e256c0c89101125e073c4be495b932e25a44cd8073199925162d0859f0b3a27644b98945001e008400b852713ae27244ad8505012e086c039818713ba33360b78ccc9393192c48588ed023211244e48f450f422642730c79d08cd397e3f589b69cb71fac4ca434f8c96073c07b91a121b60d3a2adc54d0ab538d632590709b1f35fc6c0834d1b1d38c666c828e9c5f03e44c54e09841e06747044e2d8c363ada704c4e122a536d61079152930f153428a810d1c1215fa2cfc59f130e36d2713c3bb051d261e4c38e17a4aa284a4c3c7ed130d38261ac834706a63a9a6e9c0bb225d373626f93729b6b27e42cf92549a87))))) (q (q (q (ReplayFast.packedGroup 6 0x111c58684df0429053e3e384b100960124313878f093e1f0c1ec8f4f253210ac2168e210026002c6f8814f0fd62a5c0b68aec8f1f127c3c781c10f8e1f0c3ed844907b2259c3ce87ad093e1f1431c8635038e114472e87b71f4640cc4b487eb14de399c6778e95050a29fe5c383c3171529be1f48df71bba37cc66986bb050a015434a85e5066a0d6427181ff1af525a67878d0d1e1a3af435d828500aa3a2434a85e5066a42c24b3c61d0f3a1f0c3e286390f7a06f473480a68f1f1f0c3e381c11be21e3c78f83ed220a3c2a3c7c79d0f861f1c31c8449037a397492983d914363c2c36583e91d220894359903a8c4f0124313878f0fd61fa4025849f0f8e12c44b38df1165605b456849678f8e1e3c25887e908ae4a1c02482150c8206a410689550f521fac3e1929916da10f410d83bd052a04c4194914517952596805917a8f1f01244b2878f0429259602486278fd21fac31387c30c6a44a463a478f89be115a313c7eb0fd2012424f87c7096216d43bd87910c4e2cac0ba81c11bf1189e2da81891bf205d453f4257a18a20e471140498fd21f1c258804b0092095c31387eb1655189e3e387c30c82435c1ec849f0f8a1efc3f587e908ae40fc3ed84e117f2313c61c91a309023c3c858862684af1fa43e384b10096012412b8eab093e1fac32b87c30f7e18d43f481cf0db2393c3ed8e570f1e3f1c7ff8ad118ea30e443284dd02d22fe40f388310232224c88a910c8f1f1f1c62742578092088e3f58ba88093012c3e384b10092088c24f82570f7e393c3ed8e570fd62b8c7ff81d3161213742248afd14fa42cc41f8119112a228c235833b09d5095e3e382568447012c3e384b112ce1f1c02584b10f1d012602587c7096201240f6822312cd01263e384b1093e012c3f5879d0f86393c4b482231f8e1b647ff80490892258c4b28acf1fd21854729844708622a5c4dccff91c31012672787c30f8e0f642718c371562185c2288049170d25a624f8e4f0fd61f0c3e38b570db22adc224861d08a20f6427180491715259e32090d7093e1f143e38e4f0fb613843f590cf17bd256657f8ec68447012c3e384b10f1e088a4a8d05703991e3e3e387c30c82435c1ec849f0f8a1fac7278e470fb613841e190cf17b1088e0e886570096127c3e384b10f861efc72782230fb6454c83187eb1cae4a6441888331c8e224c45283c308d613ac5a8833b12cd088e24f87c30f8e393c3f58a8d0c3a11442248b3307b20124271404b8f8e12c43e186410c6a452c1118b8d21ae2a2c4a89299260a012c010878f12b245ac25d89678fd64aec5a04959896e1f1c26184bd12b21fac55b4959893e195c0b481cf03ce20d441486350f8e41bc4dc860f17be111c6238ae1217e4a7c899478f834a12f412bc7eb161d06963f58ae2809719048a58b8d21ae012c3e38c4d097a1e3a025c2230f8e012c25e87e912b241bc3058c4e8097195c3e387c312a24a640b48a8b0c82452c5c690d704461ea420f84b7093e12c43df863512ce116c13c87e916b212ec0e890c51686409441a883b04be22144a08e19087a01542f781a504ae012c0c288570ee2010c42583fb0fae29bc69b49678fd22a3a4a8ca8b0c82452c5c690d70446127c3e384b11b7e259c0b6895112b22a3c3f38a8c92b312f43f48ab892a312dc3e386350c2a00842e38951098612f454f895915c1254625b87c7150a254425d8ae11501259e320914b171a435c54584b70f8e18d455a8ad909762b5457189670fce171c30a8ae492cf190486b896712d22b8457287e715c52b869b79286956b1f1c26184bd25762bd2545c64122962e3486b8223093e1f1c2588189151636fc3f5817502e629f2545cae122a62a2c25e8ab4a2a705b46df4b8d896e452c5c681a90c82083411190df827e086a7a3c6cb0a492c365b6821495c32c3425e8ae096db19040d48b6d04192e36111821496db1ea486f4223a296127c3e384b10f8618d411181c116da2e3443287911bf23d1c895c7eb0fd231d27a3c7eb02ea2ea2626c7e915c92ea63f48b2a971b11248a54b6d88921dec3bb87c3038218d443287eb18e91e3e3f48b108447452c24f87c709621f0c31a822308921fa42228b8d16da39643c8878f24ea1a944328e071ca6070c1458cde96db1dc4626861710ca40ac94c8ba8844719048a590d7093e1f1c25887c30c6a12f41119299089221943c88b6d1cb1219630b8864844712f4320914b21ae06843d484b7093e1f1c25887c30c7218d421e844508920684723822322a639643c892a90f1e49d435286ab0c2e21947a3817b1c0e394c72a843506be44ac1b9837504ce0a2499451538ee22db489986171f0e40aa8a5d14b0f8e12c424f87c307b212dc8a985710fd6461e3f48c38a2971f1c258849f0f860f6425b91530ae212ec8a5918721821fac5ec40218042003c27881852499461e3f58b50a2a7452c3e3915322d71fac5ab5153a2a612fc3e387eb17be43043f48c4ea2b304f410d51538f8e450a8a5c4c10f8e12f48a1c7eb184544fe3e187c7220940ce7c386b3101d029e3db913d07ce0894819404984f21e7431c8e4f0fb6395c0538e3906ce38647fc8e530f6e43bc899804926853fe636a828504fe1ef466f89ed1c0d029e13c8335073a44fc70c837d06e222ec6c38e290d92029c7fc8e52a27f0a04141827b19be) (ReplayFast.packedGroup 6 0x181463348c198c618be3f38c648b8b18d43e387c30092167c31684b111821cd42e287712056441c3b89133088a3e1a2e2c0490b3e18b43e384b1130e319c32e86570936074431a87c310ca05a40f3883b128220c408c87bf0c8223043eb89430b8a4aec5f6862f192a435c728881b16ca155c88589ad98b6168453249878cae126c0e886350f8621940b481e70e6a20ec4a088310f7e1f1c46087770fce1f5c95d8beb12861714883811903a219043df8c951932435c728881b16c6155c8858e5f0b42298a4a1c7c30c6a441c72c48c187b2230424d91b10f223c444a187e7181e0f0c616494398220f0c61748c187b2126c432873511820f0c0e08e46918330b43ccc7e7185d1cd660887e7181d18be31a87c3220d18b602487c70c5a31143f38c428c5b01243e38c4300921f1c4eb87c313aa3fa43ce8c010962167c32b87c50c7218d44608c410c2a15c43de868b0c5a05a40b6924d156613dc228913f171240cc80f8e5d038e1cd4368852111d630ec61f8d2d00ea055452b462d8f8e01244eb87c313aa3fa431a859f1802230462086150f8a1e742b8868b0f7a1dc480684a90962195c3168c3d0f32295c4a1862f11de40dc30485a31875250e38d871d25c61d823ccc7c7187a1e743de80c903ca20cc47788db00962acc61d851d0e6a1e646df462d8f8e01244eb87c313aa18d42cf8c011182310430a879d0ae2403450d84b70952195c2d0859d0b2a295c61d8c3f0096188447688ef16aa232c41990c103ce2f7431680f9127523063bd88c0927b18542b8411189e6061c4ee81110e7e164a39ac79d0c72147472e45718ae21e143de459f8092167c313cb1d0fce2c6a2cfc04916021f1c58584950c4e29e44bd897709621f0c3e286390c6a1e7430e873515d244fc7f4908f08922c1c1e18f0d0b3e1f8c45d866f0f2610d4744918f1da110d613f82891d7a3bbc1b3843491771a2c45d86b31d7a09fc744459f960e2ba43e38b0b0fb61cec3a0859f15ed1cd6024862708a229e2313c1af1286012439a87c7096224f458584950f86261c1ec8453160e0f0c20a8b191ffe2b6c10d861512ee1f144bd86eb0f3a189a4c3c9430e6a06bc4b4c4470f8e12c402487c50c82085410d84df03522db4563820d1e9e04c49b0813d00164a4495849438e6a012449e86410f8e1f0c2588b0b092a250c86b8adb03223fc458c8615088e2ba44bd89770f3a18e47f492bb1ca610d44dc494396162c1c1ec908c8c4f1ef43c290c1201a0ef43138af6927b012458047358e6a012458d490b82e62c6239ac0490fce2c72313cf0f1dde0cec1a38edc8ae31a9c352902a87631cd4025c64b12150126024857100961fac3f48bd32182307a025c0490fd62d2c3f587c70092012c1d885710c4e16cc58187e90fd61f1c3e183d90f7e195c5ff8f45107e046449c88a317a6271c4e28c1f0e8218748478fe90ee213ac3eb838f128515c63f487eb0f8e01240258571066a189c2d984b10f7e18e46018b0317fe307c22881d10c3a3cbc5c182511d861f6c271878f9d960944761907d1c32228c0ff8893222a3682313c04b0f8e01242d984b10f861f1432087bf0c721e3c19a893d0c4e1fac3f48b03155a271c4e28c1f1fd2195c0c9879d0cda307430a932708a61dc43c2900d2076286c27190cf043607f41de85fd0ca6166c3b0851d183616840a8871b0e5a305c60c82b70fae0c5449b88cb130d24f6024804b101d1e3e02580490f1e203e3f58bfe8f1f1f1c02486350f7e012c31385b309621f0c3f587e916062ab44e389c517a6307c86087411fd2195c0c98215169619b47298e5721ba3f8460e84530d7620fc0b4861504f2203c49c8e370b8d189e3f58c028ae312ec25f8bfa87632d149638b468097012c02487e9029f1fac60f404b80961f1c024857107624aec0a7457180961f1c02484490c8212dc56387eb180612ec5e943b1898612ec5a3414f967212f45e6404b8096053c2248641042a06a40fdd0df0419053e02584df08920852025c7c7009216cc25886410f7e435c02587db09ba112472b87eb155a300c5a58bd30322074c7fe883f112a11ac1a990a880971f1c2588e4e80931f1c258804b0092189c3c7879d093e053c4b4845303f60ec43f58215202e1f1c50d8641041a255476f893d1d86086c542833717b215c45ef493d8c8207ac106821487631f1c258804b0092189c3c783b10435203e34787030db648b439846539faa26ca1d8c3b10fd61f6c3e384b100960124313878f12d2114c3ce849f0f861efc31a86f913ba0ef43b081510b42168c38d90bd23260adc81d822d1ef61b4c2f587bd0ee2203c0b483fb110a24f43eb86570ca62c8a1d8c1fb0f8e12c402580490c4e1e3c4b48453029e1e7431c82950b36168c47086150f7206241f341fb8f8e12c402580490c4e1e3c4b484530f3a1f0c3e285ef0bf207ec3ed81fd0422138c277813f076205440a591130dd61ef44d6829506e2436a4d6c2b70da641920fdc5ef0f8e12c402580490c4e1e3c4b4845304f2053c3ce87ad093e3c2c10a821b03f6068c08e8dab150a26b476182a1053e0a543de8f191a223a441f4802b1be20a9c7d48f16950b0ef477949ad84f21e743e186350df21eb43de8f191f8229bc170868d0d2a1e4c4d68e9094df015c35e833f0bc925a60a787c70962012c02486270f1e)) (q (ReplayFast.packedGroup 6 0xf4c3b74a8f8cb218548154a8b8c9620a44789036931f263c542cb330fd62cba4c7c1ed131e2a145d287e9172d2a160f6898f14ff1f9c3f58b98931f263c4dccb870fd62e124c7c98f1372272e57687eb15d126e632b89b917162e5c24d8fe102d21e74970844f0c6a2a5c49089cb174526e64dc8197098e126c32781690fd61e74970844f0c6a2a4c2d48b951397185488149c7971626e63f58b88931f00844c749878a1a17324b4c7c726010bb66a28e831db20bb46b14967a15e1282245c967093a122c5884967960a1234602496594fe2e0a0eec2db0e2e0b640ee864292bf2cec6ca895f098a132c5aa495fa63e2d3a4acc95912be39cc17a8d4a92bf0c1c1778d5a92b335cc74e82ed1dd5250e2f98e6a927b18643ce8ba69267136c70b458b86f6016c2c5813b117523ce34c803309f522ee058811491371864229840d0f79221634a828b1e652196218826e8f432fac5ef8bd917ee2a9c2178afc86f308a41bc8f7e8f2b18542fe46cb85d2048c19c89610d2f3df41d346318f861f143a4917a8c5b39543e68e588c43346c3e68d168bcb1f0c3e289648b3f43ac00391768ae320c42eb937e886b02ec6f743f7878604f2134c007208904f626282510d2d029e742804a809307447ef910a804309a409e80210c3a1e743e384b10b3e18b424d81d10cae01243e187c50c7218d405386f308920f6461689cd07ee118c615893d0d1610d460a84511cba06ec8778461203d10d65a7879d0f8e1efc36585210d8e147450d8c290f7a309c25b84e30ee21824310903714a623bc98689390f290fde31c861d0f3a06742fe86f3089227343e387c307b2190431a84512032423c7f48fa3170a2f5c23083f714361b2c499846318550fde3e287c70c721f6c1fb857107d210d46f98ec7038609f468a45719d32399c1ac834d1b324d84738443587d20a2c13f8ddd038633e21fbcf0d086a3a22053c269027a008430e879d0f8e12c42cf862d093601243e187c50f7e18e420f83c307b215c43d0819d014e12dc3ed84e109023c3c32988971d7a221485889b508a2423c7f48b750ee23c3413f83f6814f18e430e819d0f421f1c3e1841f07b20f0c3d687c50c8218d481f8a1b1e16083426281eb1d7a11440e081c712ce029c68684611e1a01541428e890d7a1a542f245718b3e18b424d87c7083e12c413483c3004204f40248fff0f8e1f0c1ec861d0f3a1f1431c863513262654228908f1fd22cbc78688bb0e76286c21a8e8908c3106c81942698092008409e879d0f8e12c42cf862d093618e460782690ae22ff423084b70c622d2410b84e3032e193c0b48e5d0f8e1f0c1ec89c11386187431a84511fd2423c1da8b7d1f4640cc0e388ea8c632ff43e387c307b227044e1861d0f3a18e431a819d09c22f3c32984511fd2423c5be81c1038e0944819859192b233e2230c049027a008460789c1138618743ce86410c7218d450d872f08c2067410685fd01da164428986cb1f06302c81d90bf181a23cc2c144618092167c316813d0042126c3e384b104d215c45fe87c307b21e740e887bf0c722d2486e84c7107e3c2c44a846b0572114480b8b7d179e439c2304571827a1124010426984d211245fe4269883e1f1c3e183d91382270c30e879d0c6a11447f4908f16fa394c7fc8e191f4630540dd81bf2066337c1458e06804301242b8802117fa2aac09e87c70962167c316849b0c620624606816f04d118c601080490ae22ff44e089c3027a1e743e384b10b3e18b424d87c30c6a185449e8fe9201a286c5228447086208545be857b9c323fe472940218ae204f43e384b10b3e18b424d81d100921f0c0108aaf1586118c2bd8ac10c2a25a44ae895f0f3a3fa48068e531436111c21889b9152515ee0248021158604f43ce859f0c5a074431a8463127a2b02231c601218500862b8813d0f3a1f1c258859f0c5a126c0e880490c6a05b448b8021106a3fd4866893d031230ac134c9691b7d0086024859f0c5a126c3e384b10ae205b4231863503a204f4010879d0c6230b44b481d1122e20c408c87c30f8a1a2c0b6849b0cae1f1c320863d0f7e325464c8dbf21ae206c94c8b630db206440f790b3096e2fac3a482691cae10f42bd927918bd18c62cf8bc70c5900864fc80210c16430c4f84463845608a44e593051bc236fc6f48463042a137c6f845718c5a15c41e187c70f86107c1ec813d0f3a12c42cf849b03a201243e28e47042a086c31889f913ea2b0c0b68917266e114c41a85ff0dd622143de87711ff518c61e1849b196232cc0e886570f7e458c80c8aa1098a1204785889b0fb607fc3188f0f0b3636a42bd8abe8ae31f1c3e1841f07b204f43ce859f0c5a126c0e8865700921efc31a8aab138627040c98c0f10ca303430a8571211e3fa480687711436114c25b89431066225449c81e908d61f5c38d82f50ec20ee40d849438092167c5558c0f11de236a432ca431c691dde0ba816d158117160048ff6827b167c02485c5027a1cd40b68ac3036b1f9c562413d8092167c31685c50e6a04f46338bc7158904f62cf86570c5a126c0e881e7106a20a444287c70962012432087770fce2b0c0da92c9199a063c5b183fb185a435c26f8a45041a08b410d8955026204f495845c58092167c31689430f861f1c31a88650c2e4a642e24943a3621cd446091b50c02) (ReplayFast.packedGroup 6 0x2b345de8a35891a12745a342a78cc2114c51a82a70b772aa4010879d25c2114c874873b0e822ad42dd87b9096216d40c48aad02ea32246df89b3043607fc6ee83bd1af61fac6f2833f154d16ee25885b50312457455642a78cc2175433080210f3a4b8422986f921d21ce43a08ab502de181c22982790b6a062432884b1100236fc6f98771043607fc1de8d7b1bca1a446ee9055053e4ce41bf83e71b9e334c008802b22420a9c16f88490b763eac6f04a358b6a06243ce901b042a28d4566c17502de2a0a51ac2c10f1f12946df42c18f3a406c22e802121d21d0439f8ab508de11c46dc8c8704f212d417083b91b760b046ba81170b42163a330c78f088607b43ce8a5125c212943df844d0cc2138c59d87e30b521cfc51a46618f3a405c25b85a90fd6073c33086510b4e2ac450e8f45107e166c40185a1159a15345654a518f3a4ccc73090410e7e12dc22687d5094a28d63f58aa715622a5c5668a0b872e38723c7c78f0886282a088c4f50221282e5288891094a28d23c7cc01094a1e3a495cbb30ec11e863ef8641040d1e3e2268ab91c0222443d087710f0e1e0420687b90b0a20043f58aa712c62ac455b8a97097640340e887c104a21e3a400c60710011e8649e866d0fd61e8248fc7bd0bde07ec10347a1954e2ac455b8a1d152e07443e0907d114a16845658b7d0b362b32336c7eb226e16d43d0866d170e308c8568c308cdb05bc0c9892b0cda2e2a46fc3c1027920060b7891f1416074446f88012276450a700c9dd0fd6253255cc4a5157137c60c98bac95731e7480d8a511fa6224451ac44d146929463008607151928d63f585b5151a2ae45a0816f16a224ae89d908b20f922463ce90c1202e1fac6f88a8c91031fac4ce4517839e145a2ebd1c721a5145e7d785711255095681d90e880df113c037419980423f0a078ca3514a236f452a406f89c22ad202cc19904aa03c4037851700b11196211833708c9175624e8ba687f30f0c79e83f91102175c2ea88909bf3409c84f907c9553123424e8aa8948718643de458f8cb6163a0f3c191039e05bc3288a4303cd37de85792469be3119c26e8b57085e2d426f7c48d215d242e24e890a9bd303249bd4da98c5e31d26cad12b1181358e0e8848d03d1355e26d84d69a13358c61b4c6d800e4e0a62bc1d1260517962f2930092cf4d5c87443b192ce34241d8496798da0ec462b849b1ac6074431790c10fd618bc2288be9172a113c3e083f71aad0e861d0896698af31b41d88c571a1311243174c5788ba18bc3ce92e1089e0082249c89309010ec61d88c570e8218bc50d90c1096e2b1c68443b18762124c6364d9189be17947e144938c5e110c2494d098fd62d82249cc5708ba06240108d571f86124c0b68215177b12c46df4765977a4dda1d8cc6d0b1a18bc6b18c5722c6355c6848d950b42298410d87eb0f821d946c883b103611d9644b88290eca11345ca43b18e52126c3e084c503260744325846b0762103449e854318a10ec64f7862d0f0e1e048068e570b3a0cec1a983b118a136563f58be89b23131415d4d638fd630aa636cc6d1ac5359644590869ac71fac58c4d5b889e346e01090e898db346c6368d5a9abb1c846c84d5b8c5e1fac9c08b6098db31b46ad8e610c5d356e3178449270e4ccc25b872f0e7e1fac0e78c2b17d2317485580ff2341355e3f58c0c9aa70e5c4224d518b26061a6a3c7290ec135160c884c321ed120e15b840909050b1e25682c726d931b663682151a364e043174d2da6ba4db2636cc6d0bb2346a636cc571a3631b4317c7eb0c5d346e3f58c4098db4e1c25b87eb16322b1c5b04c578fd62b022c6c58d18ad17662ec904a8be31f1c2f84c0189be250e2218ab48be3076426d901b12863d422c6c7eb18d902ce05b847a80cb01942f886430b1a02ca4d4d0ff136d1a5e112822b083a1a5c4d44971980225c425289d49803123c24d8976974f16cc5d34b71a28a0ca45b84aad8fd62ab253bc04526851a5e115822507cd0b0619c86970581242e2528a768eef1ddc4858a78974f300424d8b0085d72e9c13d827d05d534066808d1b05ee0be46b84d1b9aca3bf2680ce9b1d0e0bf46a94cb385c63ba2658c1cb011d32661fa8ef0992b48549078156987f052c70343ab8756087a60cc007002203a260bc0550d7a459a175cd0505d63402348c6910f5e29ba602cee7068e3692172cc0305ca0bac17b8e2485cb380c1728e009807381c71482e31c712f1e14782f39fda2f1c17982e505fe39da179ce8305e639ba5e3cfed22920c149354b6d96da0a3a55ccb7915722f1a5fdc0ad05b92f76373868a90ff21fc1474bcd8f6e1bfa5e3cba316662bb43ea8a969753193475f4ba7974e3aa41718eb0974f0bdc1758ea6971b1d0c0c3874896fb197c95a4b6d9aa22db45be82e71e812df65b68ee505fa35725b6c2ff06020ba46ac4b598032002c0744b45867e3aa2588c00d003e062a586c013000e062a104c10b041121fe586887f1c1a0be469f4b0d9c064be469a42ed9a8a0bb2582c5ed20550bb61768b05060e470a582cd4705de355a57fd13d0dfd2bd600c800b01c100f601e818495cb074c86390dc95c313e487243d987b20f5c340801905b92b66163828e958f0644305899895732ccc2658b86956b1e7401087de955719bc33c917a953f18f43ed859287a7))) (q (q (ReplayFast.packedGroup 6 0x2294440d07d1101221e5fc83971101082e1058c25097e2f821d0c40303f603c43288e090caa13840c387410fd6406483d83d7141e29c42c787a724b2190481f83a1075e2204225824307464b9c0e38d0687431fac62781d1094a0e84147488188962e922c7cc390972313a201c4a503f603c43e384db03b244640d38403095a112c3f5880b1872392c5d24403a232136c3e381d924d207ec0ce90671eba03c42da87eb16f6202c1479041090e4d7461c85f30f461e9c39f936d054e12fc2c7859f080635744ac442f8fd629c2106c7a909be06a43ef864121ae456410641fb81e210bc0fd80f111023f4c3f58c4f12422dba440c1fb01e222045a98bac9103220461c41fb81e207ec217c7eb15a107ee07881fb09b6137c21741fb910e06a47e193990c8207ea443c0f1110e10be3f58c4f085e30e2443c5d921be0e32440c88716dd21fe10d9398907b0b6c00482488e973f0c22b420b897612e45ed420989c2082c8b681870411082e270874b021e17ec10547a18bda17bc3d0480f9b7e39442db8e588f1f1f8434bc7c526c116be54f87dc8abb12b49b645179b4e40d476a448789b63d421ebc7e30fc217ec9b8438da036136c2fd9066854f136c0ec8486822300ec2a480e281e30a9c228861d0f3a16d4227802121d203c433b8687162204443c982290f7a1d343aa84b110020e32088c5b5089e2c4434386770892114430e86510f260084874879d0f7a1d543a686870452089433b873b0e821cfc55a84b70222073c1c68801065a122405d81e9106204647a28213139e03fc4d8438d8452089425a82f30d2d03c6153844f004243a4228873f0e7618743ce80f1031a1ef43ab85d509621d0439c802125420e3433692491e9a002493f438d85b22224869418d8892061c30e879d0dee1edc7f4908f0b621f541eb40f1854e11242278ab5096e114430e879d107a1ef43b885af01e20e3c252851709d6228c08c8f45101d03c6153844f0f3a008495085af039e0a9c227802121d21cfc30e879d08a220f43de87712036112439d87390e822ad425b85b5094a145c1c692ab24fe2224359929f13da490c9a7878f042e07340c7818d183644e4078438d854e113c01090e90e82112430e879d08a220f43de85af094a073c3b8901b156a0e3425b86510b6a157410b887f110211bc19680bb11b24dec8d783a301e122063de8771066615ec05d888091b31294440c1cf0a2e46bc5c1455d871a1cec39c87410e7e168c2ae887f110211bc238890a910319b4440833290ff12d4147887f1ac20bca2aec1c7029623ac2ae832d08de0cca2aec4b50ab916be153844f004243a43ab85ae8b7703e496c45af854e113c3ce802125420a9c227802121d21cfc30e879d08a220f43de85af0d664d3c4f6929f1f0e2ad43a0873b071a406c2dd87390b6a23643c7916f042e07322d7c2a708a2113c3ce901b004243a439f861d107a1ef45178ab5071a1cec3a088eb038e28d42d78cb1146238fc701827f1c2928d615381bf038e1144227879d20360084874873f0c3a28bc39d874111b246042d185fd146232422ddca2f094a12d444485bb11d616bc0e38cb1146238e2517c7eb166523663ce901b054e113c01090e90e7e1874228883d0f7a129422e8ab5071a1cec39c87410b6a16ec46c846f08e2242c955927f1f0e1acc4f6800724864d3c2928e5d0f1e28bc5188e3d1c8234d44968e2494630e5c1d18a30945f28bc5968b312259242e0c38021065a242c10b81171c9215842b590490c861a346468c91193632146518a6e9217061c2d0814b028e036c06b865b0aa6411c32191c903992366170901b0cda2364199927f0d6627b40039243269e149472e8e531b0e386471c8cdf1a6e04947e048d988f2008444082171c92325c448c5610ad6190a440c5a10296051c06d865b0166472493145bb894a12d444485bb21a520f601090e9156a1cfc0c386ed0f6e1d343aa908f08da11d44008247178d20061958a77065d1f56009819b21e91e3e0c385a10cb602cc33684712092154c00480d704960cb2336c32b25560cba2ddc28f1ac22e6a176c32b178d0b061768f5882231e74999901b1cc21ce408888810d150a9e2da82a7023a086c160818900422ad487484b70e7e1d042dd81ed0faa045c55681751aea2a2455245bb804243a43a0873f0b6a062408e821b0b763f4c9cc81170f1e28d40b78bbc8b77008487487410e7e16d40c4811d04361e7433685bb2036045c3c7ca83150205d45448d748cdb047422985b50312086c33685d502de16d40c4811d04362ef2336c16f004243a439f8741023a1e7480d81171aea1e3c0b784b5077236ec1cd812311b22ce2160c44305820a9c3ce8a51089a2004252866d202e12dc3f58ab1152e20f47a248018c0e05bc4908887212e2a2c61142c1854e224455c844305821294336c44d023a086c336840d08221ee43db8e070b0a394c330827f1c3119b608e821b127a19b425987eb023a02745538ac9152e0e6c03a8bab06423372336c11d013a337c33080750fd62b22330c7eb152d0b0622684a5157222444008771127a19b2153c5b50cc2062455a84b7054e07b410a87d512160b047e98aad02ea2ef2160c45303da00843ce92e1042a16d40c48aa902ea0b046df4aa9956a12dc3ea8aac854f198455a85b503120a9c7e984df042a) (ReplayFast.packedGroup 6 0x95e53087eb186e2b3c0cb8f451252210412b858c8bab171c3f587890c2a26744cf879d0af641e424945c78fd62daa2ddc609133115ee30a87850dda1ef228dc7190aa218cc5dc85c6893b18543de445f9f4623aa1d8c06f0762185424e845f02eb11247e98ab51a361cfc3a0879d0fd612c42ea8215088e12dc0ba81cf0a3610c42dd860d072e15ec3aa8e388c1b1b6433045bb8db22a9a28dcb8317a640b460d4175951a2d2c5998b4116ae05b41cb865702e9117e24e851b08be1fac0e78d1b0e82114455a84b70e7e12942dd8b8717b240b461a45bb88a2346c39f872f1e8a210c08c9051114616842dd907d17422e7c08685a3173916ee3a0872f17e62fc408685a317dd117e28d8451093a2ad425b8d1b13ba12943f584238e8218545a88b33133a2d0483e82511146222c21183c108be423a28dc49d1a361cec39f89dd0f3a18542d693270efe1e148068015003e06b42fe85a30a4912764ee879d0c2a16b43c484430f7a41e422786ed0926005400f81ad0b36276a249d03b13b24b82245d25b07ef2e3499643b180de01241d887eb094a2dac60e81cf1a362ad43a0873f096e2fdc63886d90c1a2b3c08c845111464df45d143b180de012422187eb076234245b581971e8a210441483f688d3090c19643f7889e2b3c22685a3131e11a463443b19cc21fac5b58c3717ee3d142528119114641f424542bba0523d22047c4b909d605d44518623092501be9c082bb0fd6023c25283b107ee1274227802100de300422890e918462ffc5ec81990e5e1cfc0e8865709764dec2758175186a0324451816901f230cc4659081272630c224ec4a50436146c43f90c10b7612ec24e45bb90fe2f6228dc87f18450fde1d884a5011e43041fb8451089e06640108ab521d212dc397873f09d6228c43688930a36107c3e08e23090225945e985bb1835146e5ef8b8b0b7631221fbc41f094a086c1fb84b9093b127428d85bf8042426c0c3449d8cae07443ce86150f1211343de819909d64dec45280c9106643140b490310b7e03021fbc41f094a278455b8bdf03260e6c25f84eb0a36229c3c48829127a413c62343b1811e0ec46008a548763023c52c87c103a2129420f90c114960ec4228844f148244d409e43b194b212e420f87c103a2252c4a684a50c2a146c3c4844d211e237c52042bba7021fac02484a518960aec6008d08857701240478a6107ee195c0e884b9076237a415d43f7873643045fb43b180921f040e8844f08a2430460e8ba307ee2fda15dc0490b1a0ec40c984b900921e740478a6120322fdc1cd84eb114e095e414904f0b3a31a20b1c76d105223c446d408f8b42095c15d87eb0b5a1e74860901b0c2a300455a802121d21cec4d984b70b36175425889dd0a360674228820f011e07340b181691c8e12744b2818d0af5146e30a93270f0a146a15dc61513ba3004860879d20361e24227844d127a1ef43768bbb0c6a43a439c874d0eaa1fac2c2893d094a0aec8478015001a27444de89a512c6280404d8251072e01dc67b42bb87fa0ffc2eb425780923004860879d2036195c2c68d0905762ad425b87eb094a30746258bf707861f040e88257027a05b45d18451159d0aee3f582ba8ca323d446d42bb8f3a406c600844f0092342425289dd218228246258acf17ee1f040e884b905760a3c1dd86510dc217ac30c8c6910261f0c3ed859b1fd231c43b0865f0a9a2ecc369844d1746483c83e839700ee228c63b881a902743045fb90e90b361cbc638810d089a23545d188ad20f91b865fb8a09089a2e8c2c28251072e04f475883c1081a423a328c79d0fbe179432087870dda247a2dfcbf1186609445cf45318a06173228dc02121d21854993877f201a27144b189df13a20f0c0b68256893b277c4e889a5137a195c6fc448b889a2e8a1d8c3b1159d0aee15d883918ad1196394828e87f7180c29843f98cbe146a1aeca0717f1082e5c684f52246061a0fdc3071a6d07961dc828e83330e8c1cd8b7882eb12346fb40698bfa3f54034410190260402078d2471062222c44984648093082c01080f10ca2066446c81e5257a07ec0a78175093a3aac4058fd3009222020fdc20b00423f0c0f2c20b01e2122c3f5819911b203c4105802120f6202c1cd814f093a05d42da87910ca230e425f877b09d60fe445288811066220c3708d5709b607941fd835d0b7e473c76780c7019209444b64199841603c40fd81991d56053c7e98fc711010666105819883f7082c07881fb09173aac0e7814f1b7a118c61c41fb83f603c47ae820b0962122c10785b50f2239643f5877b183d082e0fd844104152366078842e91031fac62744a1839e3d147ee84a084171fac0788c3904162dbc7a2883f106619444908c4f1ac6123408c88a3098223640fd87c115ca220415c8b6f039e20cc1d7895918de429c5be8a710b3631ca4acc0bb0e520cb4204832e924303c461c820b16de3d1408c88a303f61294485d119110123663f5820b01e230e446c8b6e910322045fc48d981e219440e7828f1e8a20fc41984a114e24bbc201c5a118dd0e866f48c6e841712940fd80f10ca2100c1d0820b0fd6202c61c8c4f03a21f0444388d9085e242c5d2907d26f622a4064881718de2e942ca859d18e6323c03a8c6a9217112c0fd48d981e2313c0e881fb0b42166c6378c7316fa)) (q (ReplayFast.packedGroup 6 0x8403282c300de1fac62781d1091a02440248c750c2e16b404787a91d6e073495e90a718de196481890811b46172487687690b2a157c3ea85250b1a190c00884df03bd0b0e032806f0fd6313c3e0804918ea02440c08c1f0cae05a481388311126095c01081cc84af019403787eb189e30e42c78480839b20c408c806500de1fac62781d1011e4af45fc92731f863aaa0a7c4b10b02053a068cf890785023e0378a7101a2095c037809100ca012463a8c4f011e07345b78bf903a2185c2d687a91d6e0084289859b18e603fc87842578122110404741cd941e284c10784df1321023e032806f189e2fe424680911872023c5b78f450232228c83e8ba518723ffc2258c1e811f01bc5fc865700de30e4048804918ea185c0328c4f039a307c2778169011d0736048820f00ca01bc627848d009231d40e6844b112a2e94452907c81a30244201806f187201bc048804918ea01946278a71091a38245b78f45107e24e444a8833097a0cd430b81af0cae1f0412b8fff225e388c572816902b600bc05283c702ee2074411881f10c61ff440680d118de315c16192190cce1df43eb40d18aaa40c4068877123a9100e95e8441004101967e98064871f45fc8c7832c80cb12943f5806f00ca100c61c8a7116de13040e7884522320e6c5fc406588061fac6ab80ed00de0244234838f187229c4252911917f212fc1cd84eb1152205c032908318dd019685c87c703b2067430b85ad0cb201942fe87a32251100e3f5809100de30e47ae8b6f1e8a210c88c905117f2166c639840301fe495c2d18c6a871f1fac048806f071e2dbc22084a518723d1408c88a3121511a603780491b510e3e3f5838e87870674107900512a10e3e048806f009231d45098a0f0c2e060426d8f5d14e24464243896917f2221c397873f0f1631cc818909d18dd082e33a8685041502463f58090820f13843a0810707ad083693484830de22f72048c06f01222dbc56884a5041a4aec5fc8d450232228c26184eb00de2b440488b6f041a4aec5fc806f072e2e9426186d9087e307a106c06f094a2b440488b6f032230e47a28841105208345388929209e31bc2ce8c6a841b01bc61c809116de3d1408c88a3098201246ca84a509d6073c10a820d066a4e2c1cb8bcb174a0e3c2718c4f1c9e12c432b87c10ba90e3e037809116de2b4425287c71e8a046445184c109d60e3c41f8833039e01bc5078a130cae1b640f48c1f017608ec25683330e4e1c8c82992a0841b01bc0488b6f042a2fe43a084e92232313c0378ad1187213047a28841111e20a459b8c1f023a20fc41987c1225e2b941738bcb08b20294173827904760e9c8ec92071c1d0246037809116fe2fe4106839b078629c2106c06f012212945bf8bf9041a137c5078a13009236542348c4f09763bcc25884b31b221c9c3c58eff0f9a3c02234cfd301210f0e03780910cae2dfc5fc84df009236542738fd31f86313c3df802103a21752048c06f15a201246ca8c3903260f0c5fc84bf0122086c53885d90736313c0e8848d09d6229445388331052429c8278c6f18d64bb4840409180de115c0378c3909ea313c24683c317f212fc04884eb1146224c0e886570f8211ac4518bf9119616842d1859b18de398c639857d0463153428a83530afd04263938468812301bc1e18bf907260a3c1cb8ba504760e3c1f084f5189e12340e88c39097e2b440c980491b2a195c3e085d5046203b408481ff1e6a31cc2c188251062024489780bb0b42168c6378e630a9a14547b388cd119e2254401888f08d6176c71545838f8207444458893119611ac19d8337085217842c1423180de1f041c9828f072e12340e884bf15a2064c5078a13141a28442f38831126e44bc118889920a2168463785a30b36398c639810d0a2a15341a3857e812301b404881b70c1e398a118c0bb0f82195c1c781d11c4611ac1e083c705720afc19c833b065a1c6c39387d70ee23fac9848bb31b361ae4118869f1201179e4458893119611ac19c833b066e10a42f0859b0b0631ca2eac393051e0e5c5d2823b071e283c50985e50f161bc439385a10b46166c3b086b718de398c79a8c730e5e13dc2a6810d0a2a233449a88030f9a330a27ac5d9027e0e321e1c06f0307283c50980491b2a13843a0907b230a0f5c010817d830605f408543b7876e0a3a0e6ca0f1426264425b819d200a185c0c081cd1c46415c1e0871481e313cc27a8d50811f0f0c25d848d01e2023a2c6c1a121a210f2277c19d041e3ce2249c6310e8d105e3ce857b0f121dfc20b4437a646261a20bc79d0042446a1d8c0212655095e2528d4082eb0cbc20b832c80df01bc02483b104ae1fac21b8615088605d221bc443094a085c5308b6b1a363f4c95d873f09622fdc08b80f51b0d095e1d8806f0092124c12b44238f3a346c21b893c84af1fac21181cf04ae12942288d1b156a1d0425b84ef033221142f380f517b113be52a8a4b1aa62902211c257094a1fac5b5899f08a2346c55a84b70845095e12b858d0fd617544e884ee8bab073c7a2883f10661754277c6150f3a346c99384ef086d17564b189171389163612b87eb0c2a26744cf879d1a364c9c21bc57b086d095e25282570b8d124e03783b10092113c25285d504ae1fac3c486150f3a24f4277857b20f2124c4a5896313a228040c889af1e89) (q (ReplayFast.packedGroup 6 0x10cc42b885d07c222cc40384ff00f216d40d78173031237d2266c989051e0bec45181231151120e2738a2688430a3c40e90d3131202b409a842119423a5c44287031cce229424185790b3d1086147881d21a62624056802b05f632ec65e8cb91e461a844428ec91ee2120c42b8579116613ec294852b0b3e3dc442d889f068203b41478989015a0ddc4528e7d0e02153c27382dd1276117446784cf099a065c21087fa910b41dc8f188ab03b23e72441c813131215ac2b085690aaa434c05682e101ba1c547968e990d36256c424885310963e2c48a88770cca1c7c38088a71d96221444188a985422882453ccbf00aa096445383351e3a11ec16f48859152434a38ac2e121a62624056888519423a5c74987030d321c7c48689151f1621ec7b8871512e6399c6cc88ad1d21221617090d3131202b4015896b1092214c4258f8b122a21dc7b8871512e622147e78cbb1d923c6c456c8ab06e611ec21cc20108711d2629687489027204c3b048ab86e64b42409c813131122a6150892490bf00a4455885e903b3cb417d8e989027204c40e885f10d92296360833510b247fa450c2291ec6124242fc8a5051e0bec4544483851e120c7968f710682217c450866889070bec74c87030905207602a802921a60b844558e7b1df600ac4b588491f1647d48f98da706ae3bcc40e8e3891570b8445688ab11b236cc74c833f110e00ac7c7896a91b33dc442b8f8b109621d44ad87151b3122b67968e971ee200ac7d9896a915722ac74c87030d823dc41a0885891570b84869802b12d621244258f8b10ee3dc44538f1d103a395a453c4e7067a0e92411c8231ccd204e40988a7115330fc07348a7902621b414782fb114b039c451c14b1ca922660a58e3890db2edc71c48459b4e0bec6d848239d620bec764481385c2204c411884510d9220e015896b10a6245444281231dea3be44418efa910b36b46d98db111071a84909486d9d62399c7648ecb1b42256c7c78714908b0b8401490d304521b24436833506e2211473d8e971d263664443802d10f220143e68f5f1d36149c3528bcc908b0cd4015888312d6212c43b8887110a1a94422488782460e9a442c3351dea3bec11a884911c619a42bc81870925220e6d68da71b6636ac43fc2351f1e25ca436d0d3246202b49a448459df220e63e68efc90470b8486989251d62399c7648ecb12b6212c43b89731d86386440ec377026a02b40ff8ed690270b841508eb11cce3b24765895b109621dc38a89731b423b0c70c813503fe085a406c1231df238e43e68efd251e112c10d480386160d94389883c8fab0d9438987d48dbb1b742de47fd808e24623eac30f223d1b8602d86e08547017c15187468f9725547e981ea8efb16f498b91f68edb22d42de4769838e086a3b2c53d1ef500067d880011e651d2601686931ebe45948fb425b8a76026429c854504b51d1e01d814723f51cce09a919689073dc497b84828e2b048c83a40d38066034c27d40d580660c042ac83a11eee0352370c13b01311a7e347855923c11a7635690d48ccf288453a807315d50336051811f019919866168beb04a22e5a32fc6fb0a2518c639f93328c4713843a083d68c1f16dc491460d80764a322d7c73f0b5d17d657b8a2701f22c5a2f3ca19157601d454945e1949201dc51c45d58baa2f9c07a80ff14bd17565198b5f01f22cfa2e4c5b3145203fc51145b381ea03dc57d458f9f5a0b7a0b2c1650c85163658e87751631160e29b8a1888730cac92484391f39160634793b48aff001472a457d85f2381a0fdce5503f6381a2afc0cb1ad9121607080ad015612122aec049018e032c52e45378a6e28f403b8a5a8a6f01cc0388b8e89bf395c1a68e28835306a426f87a9243d07560d181d514cd144e11d83b9056d140611d83b90e520cb227ec0f501ee2fca275c3af1a8d130e682811f1b4d130638380550d820d3425fc85904b112ee1fe935d054d12961fe8f8889431dc43d841998332292c1cd83971481043692b8353021908363e3901b090e0e347e984db03b215743d1873903d6162c106431f863e0a3a246c047175d120e3608732806f00dc34e42d38f960b4a240c49f0b6511a6347921288331a4c27e44038bea14da105c4f304150a9e3e382a687a700ac44243a18ab223ca1aec7c907a50b46097898a8587018c99d4029808e00a212bc73b0e721cfc0c3868a846f4bc416841cd850a08da0c1c33f147d05f632b899682eb44b45a6812316ed053e84084190a0103167b18749259d02f61d7919880931fa402440918f464b82047c4e1092501be2708741230a05f41eb406597ea2d0c07c8b6880b30ebc96540498586019403787eb189e1f0432b81d1091a02440248c750c2e023c0a781cd1872163c02c80bd16de24a42508f3b15ca31bc5e5883f057240c439483af106605d405d8d62817b016403787eb0305016603787eb17f201bc3f5808f0736024412b8c6b00ca07342c78c4f0cae30e40a783e1091a01245088a0d035e0d748138d63018a02f427588a31156224c02c8e23078a1d921aec06f0fd60194627808f039a163c1cd8dee84af01bc3f58065039a163c1618657189e0744246808f009231d484083a0839b053c2208090829f019403787eb189e1f04246808f183e073461c858f04ae3ffc0a7889516de1384452835c839b) (ReplayFast.packedGroup 6 0x18843db87bb0b9a298413387b50b06139c92f880f0e3e03c4708471f8b12397426845838b0625249c7460f8d523dec94f821d0b12183a34cc6bf004a1aa40888603044a1c7c2d285270a7a0e8434c8731945a289c3f68a2a8d331cc410e43a1998e345c68c85b71a260e8438185590d3222d2398c187024a34dc7a585e48c1f18840928c831ad234dc6958d711cba183a38fc6a9044a165c37f86630cfa1b1c38ac5e50fba16bc9a283770d2d1afe15680248cd3331c68b85591a25087610e8cc70242332a301c32f16d916de9bc8cc6843b048c0928d2282231d8410e8147043a009415785470221067e04c809d0c3a067a10ec21d0ec114ce68182e91a2d087610e8025234e0094022813501e60ab429984fb070e2b9a299c9dd0b46009435482250d9214ae70886fe843b009402292c5043a038c054838701e61d8427d82ad15cd14a614682811d8d13ee13c84fb09ff3b4431044fb84f20a0476484f39da213b63e68ecc89a307fc10c44cf8fd21fac5d24267998232d42db8c88843b0094022821d01ce038c0088019003a02a43b082790d92488c139843104cd120e0918cde885f1fa421743a994ca0d1e3f38a62843b009402292c501c6004405480f3043a2b9c3b08f9f0711087614a8024832b3c7c3e68f1a82b7340c68b8961199503ce602833b067236ca077cee31a2a3c9c3658dae804b009413c80ef01e608740ca8eb123823bdc2a3815b0139087607980ef0a5626220cac0f300be262401d80ef004a09e404a815b838e38e2079c0ef1312226401280ef1cf6056c17090d31a0a09f4758828b1dee133c13c8989015a03cc070415b82b615540778efb21a639ec0128d0504fa3ac41458ef7099e00ac77c870306de0f8401087e082b703bc68280ef1312226407790d31cf6009413e8eb105163bdc2678279131202b407180f3800e4a1c91140ef81de1c5407940f785f63c9a079c0f30b4203bc869802502e615e426782790d920b844c480ad01c213cc00392bb04e903ce07780250efa0a1c4c48c3f274903be012898902b603bc27f8761051e262406e82790a8e02743fd877281df0a3c4c4815b01ba009413c90d302e615e449280ef19de366409184cf09063a42077c279124a1b542aa821d050e345c68c8c7b19961c0c34d871f068e133c4868911122624542b48d11113a238c7ba887b1a26139c4db84ed007219a439883a909f603cc07780f70d7e180c3fb84d1032a14ca0add0d3131202b40ad8528900f050c703425b80be00ec0a3825a8ff7071c1f74529804a14a474c82871a3115e62bc8cef051a3a522bcc289050e3452294c529004a05cc86982290ec21fec74b8cef1b32048c1a384cf1d22139c1d4887511c619a42bc87cd030e3a6c35285e48ff726243b0802502e609e486980ad050e1fec071814b19bd1fee364800724464aec1394529804a05cc13c90d3124a1d820b9cb81050e09ec67c402582e6009468285290e2b0b844c4897d21a514ae0a18e388a5326240b980251a0a00ec77c8efb0e0639ec86980ad028e038c21cc69b0aaa15a438f886f1de903ae4b98ec2804b05cc0128d1901d61d82216c989085a1d82012c98902e6434c01282e1087225f4677443985c2262486982fb12fa345a0bcc6a1007213ec98b8f8c804b2624012856b0ac215a42aa817321a602b414780dd02f2328474b8cef1d261c0c34c871f121a24547c5887b12e63a4423d84391b3247d473384ff85461d8221cc37708722a520bcc02502e615544c4856902f21d842ce82a3085a1d8c29587150d823f3c242890d046a3e2c8fa8dac885b0ad487941799a2e344c4378fce804b05cc8698989015a009468c815b8076051c07140eb8a8e14a472b402582e62624012814b028e337a012c17321a6262405687fb05c2038c01280430076011c6778d1719a6344c4b587030d36212442788531096238c40f891511ca21dc7e789731a2210b467c80eb1a1a0fa40ad817909f247dc27f8d148ff70a3c940803b0efb33bc17d8d168ee7071c703476386820d1c6d047159b623c8c2a7d1f51f6608d2295ccf90a8e3864294c2b5038e2cd227fc0290546344c11a884b10ee25cc68884cf86e227fa242c7031092238c39844339d8a21fc761442d8d820d043984173902615544c4856902e639ec77c8efb1dea1a6c2168ef70a5a1df2216c1731312204c2b0856b1df6155473d8ef90e0610842428da70ad23bd4276869b005608742168eb10d8247d4219885707c222cc45e84ff0ec61dcc2da90111df910b60b989891132434c4c488130ac215ac0b98cab0aaa39ec77c8efb0e06108417085290d92121426785691dea02b457a90071bca10b442888b91f323bf435288a10fc114a61b8847b247110b697e937507c20fa477e8eef085a474a279cf650fc1133e2798d50890b0b8477c87031956434c4c480ad026a221475888a51eca48e4321847b090a076493844218d3647744ad4173902626242b585610ad215540b984cf051e108440e85291d2a3a4c3a48d988a530bec4228f270e923c8a267c9890ad615842b4855505c2037438a8f291d323c94266c52d12d905ce40989890ad615842b4855511060a3c40e842102e63a5c6cc870302460d1c2668e670d8221647b844cd8b4222a20b9c28f131215a42aa802b05f62114791805302461a842668ec91ee2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36c46cc82ef1b49226634a828b247a0f4a444cd0310aa332a442cd031a320d4c6654795869a33e213ece951a2a09f4763469f8b5a1e5226fc4df1c310d26442869f1d960d2477348859dbe3c741a68ec28b5f220c1138fe50b5e4ae43d481ab153e17ac03445af9f4609c43d385ae91073f9494387e30bda3cba433d0f310af165c9b547eda42a29149cd469f86ae0d4475445e38b26253c2d245b38a3a0cc629085a485b33a641ac8d98855335541838e66847f35bc1ac8d2284030cc42f140d581aa3b2c75483531b41035606a9109069a36ca06acee706b23692069ce9305de3b82066ce6705de3aa2051c045234e039c0718ed505c202a438288671b4d009601287410446035477c8627004a1ce439f873b030e0aa42d980cd0402357c30180a30d6a01347c382571da208fa051c0d51dee088c012873f0f3a3be477a842f01a61cc42ce8da70146341401f809d0c3a22fa100c80f107103362d980d51df2088c01287390bea0aa477b868f0f5a09e4228844d07aa008455a9381052a0aac7588d050d7a1b6c48282011012357c301802705b2255417080cd1b4d080665580450fda0af442b80a9040217a644880e28b670354111802505523bdc10893811fa60f5422892171d6247044e543d5842a38e2154c223004a1ce4313873f030e1bb437c82a907aa17a42d986028bd31cec39f81870dda1be439c880f0bd229da1eac6270e761cfc0c386ed20761e7439c90d307aa2622051c0a3023e1a7a069c0250e7e061c111879d0e761ce406a8ef91dee1a3c3138e490e62149c49e88591b4e4054444804d01460b8477a855901a521fe13e8d048987130c6af48578fda04d415e485398c21fac63947d993121dbe0a382b68c4f089411490d28b6325543f6821c87ab02b43db8378847f0ffc7f54211a1a61c4c2eb40d5804a1d0406a8211044600942fa823f07aa10bc30181350e3e485c82a8942885f08944ee873f0f3a1ce431387db0b1e10bc2d845e987fe4c222c7c6b30af61ef42f4858e8b63277431387db044a1cfc39c8257049616c4004858f0efe1f62313c225156a4e1c82685e487ab08944ee87390dda17941ea85b390ae20f21eac22513ba1cec376903b1fd21ce4301880f14ee48dc98488c524b60f5490b84e324ca041438f458f8b42196c2c7423f84222774012873901aa047411190d31312175c0568d61270e3f4c17089c90ff208fc0a5813510a108fe39f80b7270e11e43e382290e761ce43768fe90fb241243bf865a81ab00943a082110446166c2d085a30df200942fa873908763dec2268ab5052a035430181350e3d0356155802108a21be408e87ed047e085466f8e531caa34dc728852d01a908fe3f682ab044a1cec3ce8739270246ac16f8955047e004400c815704ae14949b381fd0b621dbc3dc85fc8b1f02dc059858e88771e7486989890bae02dc0a58147270e1f1c15b843b192e11ec47086150cb5084610880250e8217d4313839b072e2882108c0250e8216cc11186f9004a1e74228873f0436113455a8295055617d443f860304221cc48d5821d10a521fe14a80210e7e061c11280450fda1c7c87580a920b240a411f80e3270208049b39309269e22422facaf70fd62bf22d9c0250e82434c01287130446175c108c79d08a21cfc9c087310422361c2d985f5073621ee3f58a2a8c4f2bdc5748399144d088e111862690df21bc13d82831d2921be73382891d8d217617082d890b7070410c48599da224f242bc73f030e089437685e50e7640ec3db87d92612006416683ff26cd214e17088519ca638647e08d86909f30b4607903d18c5212e55e87eb159521263f58a1c908b18643fd804d0c324d9401f87fa903b3c846d68fc11d89204e2ea8d86901f089480a92aa8ff73b4483c466da02a19b23f6c3131ac11f6639f81870e761ce482983790bc9133e267880a885f0ffc2089308875310bc1d447c5998a23da3d2c73f030e1cec39c825720a640ec2d889028ee7061c11291d722b61cc608b901b12a904863b181210e611d8e6b582831aa91cc66d782831b411c7e38f8da5066e368238fc339168910f621e87a51719120e2418d868c1f399c6cc8e950d223a6a267c60f072e133a307c3a90732183a38ac03f248111862088460822315643b28ef4804b04440128ef90d8e1d82370c01d13ba038a363c7b7107100963b086c70b3a044401286a9055a3be49ca8021082220e22d9cad50b66288a363c111004a1d843b28ef50dc23be43638d5f0ab22c943f48b148dc3009415687608d8f011435fced110711a66267860f94fe2e5a25fc6c1097d04460888025044a1d842ca81871c2200943b081110b420ab439886270746133a132c7c70f8a40ec8bd826504c6138a03dc02700f5044608887608b0740ec95c44dd89ba4a1a27dc5eb0bda0e76369910e84cf113c04e4111804a044413382af007e151c37080f119b61aa43018225073a166c05b8e11004a0abc01f85470dc203c435482250dfe1b2427386c71016179446884dd0c6a18e43208459039606fc3ec439d8a8e1b8404c809d00c2113c2a3866301e21c542d24267804a099c2d189dd0d7e089470880250d521bfc364862711a2133c010839d1f8a13ea273c7631d960cfc6d942678d321bdc2d286990d7e009408886f70d5208947bd87b70f761ed494f85cd0c1e) (ReplayFast.packedGroup 6 0xa0e3a9809f002e09f431380250092268c70842819312168442f427d802e1a62133cef90d363bec2d0813501d2369c1708a9923e904863818357097d02fe0158f6c81370b84070404da12a0a0c1408d14802f02fc00b804d02a23862026c09f002e3ac476480bf19f205cc294827d0d524a7c04f8025009201346aa809b1d9a04847c391b11a72116a090ceb11d920c041478025009209042d0904306c5026e3548e191952104422d81bd0392168c57f404d9d9201142794017817e027c02681210506005c0a88e52802f013413389ed007e027c3138cdb07fe0a1437b87bb089e026c00b908e850b099c0268cdb07fe48bc354929f13da027c05f8121013e189c5bd9309028e04ec2d1860309ce4e54405864125760b2422c827b9e06415a133c09f017e0134090827b100e2622090c1511c71013605f809f040a0484012804904ce0a043108ed1009a01142d086691cb5099e0128ef910720124768804d008a168477a83491abd02fe05f826719f21da470c4267813e02fc7588ec9061614a4133827d8f6e13b2133c6a9013e3ac43138b7b099e023c10b8e18817f0c2c04f80bf024209f414182671e4e27b43e68f2a84fb09f4090426799b61bdc133412182420a0c1408d150f6e1882090cef91a0a0a143638ef68223086c66f40bf8616027c08883650c060db405f87610b1604841d440bf807e1aa42a380990cc6017403080bf182a4e521b2c09f061604441b683a106ca1d821d0c09f246e1d4c3a383132442133a1b6c27d022300941b6811105060a0463e8d150d521d4c66f821b037a072457f85270a7a0e82088c04919563be46828d5f050a3bdc3548e39043606f40e48aff0b3a044472d436d808a0db414084fe86db011435f8ef886cb1d04267430b813e0c2c7588e6702e61da41f7430b813e081418582050ed2381a185c27b04fb1da471c420582e621fc73d407b80aa01ea087c6150c32208206ac6352195027e04f80d5021e0c2c7b98205076a1684662836504fa1a621b2c30b076a48ec3e389dd04521e744538fc9270e1c4c401873f0b1d09f6111827d00923b246aa83639d8a0d262ac8e5a840b0a3c1df836106c60d941eb8a1b042e0ea46998222821f035404f810f0d32272c0248205076a0eec14788a7235a475c39f938111b24c94542420581aa08a40878699139601244d18fc90f5a027c51e820517220db447b90e926660b841d785950d2e01f41a48b9286db28f4114869913463f243ce87ad06ca1cfc1df807d0e622e4c170834981f22442102c049147a1eb40648d6d1aaa35246b58d370e3a1da4486410f81aa08a404f810f076a0eec4ee8cc5051e229413e8fc9040909f64058251044601243cc8660840b054c13e410f8ebe081206ac09f021e0eec2d0828f076a0d243ab814101a90d262fa804917ca1c742af420b8fce316a087c7570416043c04f820106920ebc11289bf10163f241b64577807e21640cf420b813e043c1d78201044a082c4df880b1f921d5c1b6c2251a360ffc121841109f6423a105c75701a9043e1df809f040208941478919041624a41b6810f0aee00fc946810b038e45b22bbc201044a0a3c48c820b1ee641ec80c808f0c6a18f42f685f70d5215dc2a585a492530a3c48c8623077d246610b93ae813f053404f80ad061e1f5489280e100761d7c13e88f7877e0d8444f409f813e0c7414788f7013e0c74481c04512321b7614783bf0c46085c2bf42d181ce155416890eb04fa240402386dc813f1d5c04f48e3801a038a102c27d0ed2240a04fc929013d07365f5804915f9027e47181cd0ebe346c874879d2666286c7f28641126e16742cb8619127a110c3c484e3089e4a2c04f821b22ee2dcc8b78204926f346c49b826704f924de03e80d5210a137a49ac9b50fd626f2494c149077638c2471c1cd11c6202a0e6c3af076a0cd4147875f01ce16742b480d31f7a0732491c21719b11e3e36691b704e600447e98f4c86b73b2c3c78ec306b63682490c145007649da451c8a71015227e50d8698913b32a46508cb5196e05e629681788f2b340c3ca8d188d2b227444f88a301aa015c34a890a8dbb227c45180d30d2a1af429686dc923f1fa473149139e4a3b141ac8dac91133cb476483571e35178654885e1142d0bbe42a8d988443222468c41cd913e228c11081cd0a5a345a110c22105de33ba069c0d31e4524466918da11b5e16446cc490d8b221af444c8cc69217202c3d693b48d2b1a3c34a8e96913f227c79349039c0e386413f8e52920333bc68b82ef85de340a47bc1490afd23d67948ee306a636ba479c639223a483c908805f0f5702640d085450f5523c6138826f0cde001c12448e59ade35541a68d588ff700fc801805f23ca1fea471c0d506930d2479b84de85eb3c8c6b482f51dc108fe471823e859f23fc1378271059e4d1433791bc91c31aec44c423f847e0b6447085918d7a1a5436d917323b509f613e859091c70b6413f88e19e520d646d7478f9ea21e3a46fd3330d2e43a246ccdb11a460c1c6cc48bd9d223c6c45cc3071acd22d61378271002248fa456c23f05b20c1c79683591b6122ae7a893570fc122a679b81fa914f4ccc4b348a585523b221b3c4dd06ce2aac13a48a3819a3b2244fce9505de3b8a13ec27d04fe0a1467741cd9e5a3c9c74b8ee51a2e3b2434a81cc913b)) (q (ReplayFast.packedGroup 6 0xe04f8025002e09e400186031312036c2d180270f5a1be43b085a11ef60aac08e804906ae0384077813f23ae0b841d68879120e3dd4402805500f645f406b8f210d7a1a3c36d40d7a682394a02acd151a261af434986da804f027c0018989002e0aac00b80db0b46047404f8003131208b43018025009209e406b87610b423dec1ab80e101de475c4aa82e104760eb443c8f75100a05e402a802700f206bc7e9845682f3012468b86691a2623ec62d8779181103be070804901de20741d6803310f221dc402880902f201ec2968f271a9a36ba0bccd15201e332a077c5b70602032c7938db11e460cfc67a40e19ad635b466383491ad1036e04f80031312005c155809f0006180c06b87610e262624012801701b616540708451088e113410d81631c7203bc24140e18b2a180c3b08713131209342ca86030ec21c4c4c48d051abe0ea408f80ef1b4d036e06b809f002e000c30187610e262624012827901b608ec070817908a2111c7248597043e058e0248a63149e28640b18a5282f3005c04f800301ae03844c486030ec21c4c0bc8597049b0ea410fc0ef043905e604f8e4881df0dec3b940e19abe0384228821b1c71038668280271dee3be43478025009209e47248527182e032472d40db80920a3c8eb855d1a46357c6b58cc7043a0cfc1d540d7813e000c00b80a3855a2622007c055097d000e04f80250092005c13c8003023a168c00782e101ba028c1898f7b01ae1ccc0a382bd06ae03bc1428fc11995035e05182ad002d028e001809f002e1f64001800f002e027c06d80d705c2051c13c8753014503361418cee8147028c1408178814739ec1338d04801f000c00780450146051c2d08135234e0932051c00f0006028c2d091a68147003c02280030146168407440a3802e1be404f80a9057a202c0ad8386801f000c04f80170fb2000c04f90d313ba02b431380170b422d640079179051e09e4066828110d9003e3a08d608007027c00b8279001e0aa407082e106260aac02280250092000c05180a91762038c2aa82c9043e0cd419e83370615087e02a83a510f221dc3f988e9043e09643328f2685933be476a8ef71dea1a3c382876c8147011400182bd050a3be46d38ed51dee028c34788fd0e0a3e12142c2c901dd028e77c80a30d7a3bda070c00f0552011400b80e121d602b4155824d813e0af41478761002e09e4165805502b61eb42268285049a03bc34693b4859714cc68242a9813e1d8400b90d3056e02b48b0858b0ed2165401280490e8208441c68812801f005c156800e83071f742a8905282b71d0440540039a0a345c6818337074a21e443a88770fe6218c474815b243202a400180e304b21554332400f802e1bec04f8025009209e486980ad001e00ec8b080e105c21d4c216815d1b623be40c18f2c82bb005c37c8b7b013e189c93682e121a61bec3788279085a1f7482987010596202c273843912ad003e00b809f21a61be43788627001e05741bd895516f6179439f84db022d05760078017013e1be4378862702ba2dec40585e5210a25120aed0d30df21bc4313837716f6124a007c753013e005c007815d0242085c37c86f10c4e03c4311880b0bca0e3427384b70bae20341b1400f802e027c00782e104f234140bccd1719de1d4c0148d191a260d0436084850469057637c83a8801f434c05686f90de2189c07380e1001e0ea42f2859502ba0ddc2cf415d8242085c6968623247104862418e38819b1df4682409f813e3b2400b83b9051e033415282a8819b005c1dc83b3077a027c65480e7019a1c5c3ea92390ad6228c23d835a819b005c1dc828f013e3b2415280cc813f005c1de801707660ee4090815d013e05e48eb845b114505e61528db11ada0ee414783b30562345c08f83070eae22b204fc017077205740908179054a027a0cac1951a21027e8eb828f04f238bc158809e82f3048400b82a502f10b461ac93b482f30ee414782790eae236402b8e2f115a1c0c25f415d8242005c15282008243005c1dc828f0766133c13c80e70aaa057491c87170faa02b42a09125008e00ec2b585950b3e228c0bc81211a2d05e648982d9113a0b440bc8dae85a30d541ac847b1e3904860908d1519960d6434780571215057600b83b9051e133c276815d05a113b63ab801707720a3c1d984cf04f20a9434a44cf8566005a22dc8891e6e3952217c1491ca90d96015922b12b50c1e523804914450a0e11a8d1284fb34dc08f8d86832b3cdc66f412192021f5468c409f813e015409088a91179027e6778307198d017602e8cd4802f027c141876104fa065400b802500921cfc3a08b9316ea0d940a38603085e26221b2c049147a1da407c8e191c72361c19b833d0b160d9215ec71f05790fbe01f927e8743290451d8a1511b607443e0927a86171c7c714830b1dbd0db635c8898850b3be47588d051dee01542c04195813e005c142872f004a01245cb873f1726065451e85a30b422e3c8368b90832b005c04f802500920a1413e874116ea1cfc5c9873b0e72268c5cb872f0c4e0d3c07c8b2f18024e045c28b89042213141b183950b621c7c336819503fe18b21b2ce29210a3b7a1b1ce391b4e421477943579df2341477b8ef506931a3c296802d182d0c2e8ca890885933e0410f42858506027c3b040bf9d623b2441180bf1ccd) (ReplayFast.packedGroup 6 0x4d406d80ef16e20e1425b80030d32446427090e90f3a1efc8df87290e4e1d6407987eb134e29044d28b9f17162ccc12a926f0da614845d040f38f3a2e5c4d08b91134628f45c48b2f04aa17443698521172503be06d8385070e03cc0778139025e4362080c86f1d62470477b40ef81b603bc19480f3070e000c394919a81e708140b98eb081df036c1c3828f228a03bc05490f30076167407240ef840a0bac73340eb8fd6290206dc75d000500e6098803880030cec1d2887910ea2134431800081a7229c1b88a1a80f303cc28b403980c607fc94d402b8d9e4b9a012c5791cf634141458ef68007000c077829501a61d0400181010f8a0b8401c80db0f9603ac2d085a3023a1ce439f80ef04f21b340128049131208440a58147071a3f4c13b80510876262401590d526c61a343108079075a21e442691df1d2e1f3474d40799df239ec1ea81af06c900ae07083ad10f2213440280cd021e06bc03c802d00563a4a087c45707c2395497e8e0681c339ec6828ef501c248a2075c0d30e821cfc01c80030d9a0094024810f0f9603ac6a1838d202609da087c0d30e7e061c3a080ef0072000c36680250092089c8698603052e01144dd80eb1a8609dc008801718da1cac11d859d0ac215ac81d85e50f4a3d4c0fc8121075211440b1410181de00e4001829521a503be01c800301a61b340128049084a1cfc3a0827304e21e3c6a187a921a6180c07585a30b4230640778243004241543ef40ef8d9a1d0413980110e7e1ce42a98013084a09c46a18fd303be1ea40038187044e092c345903b0f4a0f3c7a987830cb503ae10b881281c33bd42968ef681b71d4c069c03900061d84069860313120a6435480da81a7000c01c87610542038401c87610006034c06d86a5029618b2070c00300721d8415080d3000600e43b082a3044e24940788e8f0752048410b86231a8648c206dc92501e21b24113903b0bca4ae41b8923081a7000c01c87610d92089c86982990d52034c4ee85a30a55034e01c87610006434c14c80450d52034c0c385950dc1034e36482272076060c95c8c6d244500e601c829b000500e63ab80d300720384001835f01b609cc008934881b7034c070800304da00e4001835f01b50386001803906be0b3a069c00300720d7c051ccc51169027e01f805f0f561c5201cc757013e0eec1d780a3000600e4100875f19760a4c06980e11a2d034e02f8715007e034c04c409f8eae0a3c01c800304020a4c7b982f501463b943af8f271e5a027c07581530b46050468b8db10a5a0d4c5f1804915f103ae001803904020a4c1df809f81463b947968707051e000c01c82010ebe3c9c6b680a5066a0ed41b48919013e36c40f68d17121e014c08f81011239028e3ab80a2817f479445f40a381460eec14781550afd028e05180bf0ebe000c01c820105260ebc070c0e1075e000c01c820105260b0c44140e18402000c07880e121d21e7468d863d0c82090405c85af117e216408780d50b49038600183a911063f9413e84310436072479740a3817e000c01c820105260ebc051805f0e2a00fc04c9003241e186c0d085390d9e305495c40a3817e0ebc170875f000600e410082931a2a331c07092150146112408840a38146202a070cd19044222144358307122a17d40648468817f0a3c01c800304020a4c1df891906d2188a04fc293044e017c67d8ce90cde0d9c9084039813e10bc001829b013e00e43ab83af063a3a5c1708cbb00063cb43af8f270d7602fc68b911d1242034e908920f034215147ea40bf851622643d686988073005c00180390d9a0dac1398293017d00e604f875f000600e41498902817f027c3af800300720dac05f40399e4e039c2aa828f1e5a0a742ce80d3007202fe14d83be80733b9438383350766248401c8d16813f1d5c04f40a39a06028c68c409f80060a6c0a68003013e0da405487ec81470d440ca409f8ebe0534001809f063a0ebc051920f007623cc95c40a385c2028c06d8c6d0aaa15a42ce80e1017e3ca474c8f2505161332070c5e11ab6202a06dc00310ca220a05fc70301b60d4c6d780bf1b31036e7388ee3017f0a2c21040a39a0634541108d19110a1c147f7409f829a1b7201cc25d0b79005e0038ff2800700e43d680031d92027c75880250092005c13c80bf0c0626246aa830101b63b1c051920b075a36840928cf91c32162c84280eb1d95028e34780a2817f02fc06d80e1002d036e00b86f90071028e43c8877120e23a436f86db0a4e036c3324039813e005c05180390556262201cc0a3002e00e4070c14705560aa201cc0a30076000c764809f1d620094024801704f20abc37886fb1cce208c34d828f01c2047406e8fbf0a1a00e476240e1813e000c00b80a3055e208c14790d3015a00ec76480e30ea60572051c0031d92027c75880250092005c13c8cf901460adc76380bf1aaa049418083ad10f23dd49a08ec5075216842d18f7a817f027c00b80a3056e01140018ec91d8e1a3c67c8eb104f202fc75482e90e0a1b2c6d080a9026a2ec40718ec50aaa1db205fd1a70b420152051c09f002e02fc05140db8aaa15647bd8ec4817f000c67c809f1d620094024801704f20ab473380bf1046048c6d08e19210a1d4c01484331d95035e10e84c280d717ec035407b80421f7202ac0ad06264492013d26d0fb9))) (q (q (ReplayFast.packedGroup 6 0x8c0b38f030bde41e422c408b81160a3404b8cc681433a646cc83531ce1014e21882ce8063017c30e9204805b1c3418a86af10790026007829b001e000c004802d029600c489891191f7500ce77e8cb31d3500c61478295180500b6004828f00f6003c2d185a1052a047400191450e1a00b4356872c805b000c0078295051e451438682a11a9e0a7c13c802d006200cc39686ab1a021ebc0668905101222cc06981550142014c20c8d0505f233ba029c03300a6012448f84f9019d014e90d8e5a8063357c6918cc70e9235ba016c0e51ad1002603d800f0542168c2d0829f052a09e408e800305c2002418c869d00f202a4029400980061c8c393807b001e168c2d0829513ba089c86d802d0a1a00242f29053268a0dc416f402d801e0a7c0ab80030e461c9c170807b0542168c14a89dd04f2047411381230bca414c7f287dd20760994368820f03fa17f4111861f009216d4018802d10f20eb477d8d5f1dee39ec682852d22e9048e03d812282e73c947498f2111c2344a070cd0305c633ba00ece93003a3bd2066c6930dbe1b6c29686bb1a3100c66b48e931e4200c477a40a990f221d44268863015208d47928dad10aa3b82054ce9905de39c2029c3a71b4e341402980e0805b21347ba80cd01520f4c749802d083100c6018916882c717ac2fb91d082730a54007405780ae2602080c12f26d503be228821481d7319c0248b2a81972bd40ef40bf8f3a290a054ce95046a3c82045cee305ce35aa03dc74f0005003e001874f001d015e02489f48083068c9b4401d85c63b82007c00f0006007418a86af01b61c3408881550e5a002405692830492168422680cb075100760078003003a02c4088872702a9007600e82790006003c06d870d045203c402082b700f616842d1814702a2022c08e90fd00ae0b840774057851e1cb402b8d4e80f7036c001800f04521c340788041056e02a4393872920a61f7403d903a815308a438680f1008209e41478155015a353c05480578d56015c3d78d008153010415b872d20a616743ee810f08960082020c6a3004d0076001800f01b608a400e82e106321c9c08880f102721eb47088101008201f4273823f1d610106001801d0e4e003c08880f104521c3482987dd2076036c18c872901d604e470885a30f5a0b8408089110d72047419a80a902a20102054c101015202fc44388af10f2399c763884d07a504460888b7b11be0ddc50d41118e1a08a4829919f268a33c2075c003003a1ca4393800f01b61c3411480f120a61f7481d81391c2216cc08f401d8006003c06d870d04520a3c0aa801d015a02c407581110d321eb47088057079105560dc9119252903ae00180db01d64ccc09c40eb81e20a3c001800f01b61c3411482dd1f7604e43d68e110202015c396859d0a92035c0758a3c8273044434c40cb8556035a02bcd4f0d1a1aac68080cb02723ac477d8da700ae0b4209cc2f90c1d043e008912680830104077c8511d6239ec77d8da70a9e3bd2072cef505f23a4a065cd5f1aaa1a4469140bf99de33e44868d14815304047588e7b121a3bda03dc6d30a720cc2030cca119560be4641404d807e02fa007c061009a00fc00780030d5e08943ce807b13ba384427d82ab117d01ee3ce8fe5055615da026c0db001e0184001815d009a048c357822521d218d43e189cb0092268c12a84fb08c241e2026c04d1d62013403d409785ce340a03dc52919f1003e06d800300c21abc11280cb04f2043c05489dd01ca04ec2d0800f04761c8c829807a801f04e404b828f0e5a03bc17387011d523b9c0078d02827335bc6aa8d590982331a072c0a9026a043a04bc0971d6102a6087800300c21abc11280a916f60ea42f2875901ca0a3c11190851a65039635782250e521c8c829811f0fba162481d851d0b4902a60228327015215b4072410f81b604e2065c0db00c204e40aa80cb1016043c0b1813712a5058e06d80030196202c08786990f2a1d6429440cb8006018406d813902aa032c391813b09ba05540018b7b0d5e08940ae811f027e4a7c848845882bb1d6400140cb80c2036c00181550d322794357828f049200fc11180490eb243242d080cb1cb50556001869913ca0ea40aa87290446012472d80c91abe1d643b141558d5e0a3c124839f007e3ac43ac804c81df043c47282e702b9018607780db21b601840aa86f90edd057675483411dcd055603080db21b604d409c4153844601244fa87e713f504e615e83871015047e829839c812f3b5477d84c11a09018606d90db01de000c09c86f921d2114415b856d0076054c0308857216d018631e879d1fca000c15e80f1023e018430c906080c3025c2d280610b25054e01d8387218248840a0c0a9254642da09cc0db0006050409c872910160ea41ca810e8273050406d90db01de000c40582bd233604e20a0c0db21b6000c2b680ef01b6436c1c3919b00062dec0a087270e4602a415b88e3004f414c01341418152039401d81398eb20ada091c44d1a35047e3ce85ef0bf247443698935207503ce9d98d3681df036c077811f16e203cc03e82bd0262137a079c00300fa227c34c82bd021e43a499987bf0eb215b4091872701e61fac0cc40f3896e03cc0ff895282470a3c1ca83931479047e06d800302231d64080410f9d623b541a68efa81df036c1c380ef16e2) (ReplayFast.packedGroup 6 0x4c2c41f883325ae05f44d640e585c212cc07287e700922d8c06b804905c212cc88c8beb088230b49858841111e41cc225869881c3060406740d78092035c0708b6505c212ec25940e18092035c17084b31fa630bc0248c67158a182c88c87ef17d9035e3f382e10966012406b80e116c6039617084ba81c3012424481cf1fa644646168beb261620fc41992d701b7168462c40d780922b0c3e3845d0436298c87c8049039e05f44188835023220a48a78fe7251212dc27e8c5f0b2e4d2c629914d1859034e3098530819f19642e740cda046333205cc053207a29ca054d1ab1155028e07c85ab104a20ac44588cb102e003c8af8341025502863e081d11035025e04b866700ea29ea04fc59b162d025e0d780710ccd022e1fc88c71ea901ee0c984b9079901e61fc88d680a7171c5b0403994ae012451240339466012450f403196b6012456e402d847239341fa8e04804b337471f828b1c0500768eb9170802305bc32b81d1140640940c98073184d003e3cb89aa8013402462240038c9a1ffa000c0db001e0024001800100220074012813b10ce00cc86d402b8b2e0272012cf93242a10947f2813b013d0076007800900020df495d802b202d0046007800900021094008801d242900460018009001e0df4008800113ca109444f87590049004600780090002109426e80030012003c1b990db0d5e0df4000822725ce19f4249400180620044007800900c6089c0018139005a00cc86d929b22ee2dec39f85970b2a291434e82770cde19e48cf872d00720b8413c82230092381c7148e391cae39443508000805b04e4004800f000600b4019cc130e4e1f2c0884031801e0a7c008800f0012018c001829508a2111c0f582770cde19e433d86b90da21b3c019803122624a6c2b691770e5a165c170869d00a601e434f8203143501e637c87ad02e6111c228844d04f21e4c03c93331c4201ec66f8fdb01163bdc44c8e7a81170e6c8998bd080f701ec7ed8c2718a230ec6038415157501ee68a8cef1a0a340c68c8693000101e601f8a6109f229aa029c4d1143500c6007800903d6018c13b866f0062000a019c003001e00240088295088e07ac03182770cde04d4018c11121b50046007829f001e00241be838106e6089c001803105420a545bd87e3092617b42fb86ad0d561c9c2a5828f1cea0044019891f0f5e3152026cb7b0bc900c6007800906fa0e0450d402d826a436a004c0030eba002200ec43111050026016801d0012003c0189211241e1b34368804d101601e47f29349116e38b42a4404d801e00b400e803124221b3c366805f241a483c0048449009a2dcc45b934921b500c6007829f005b000c3ae802d00f600c400e800300a6035c89889e50eb201e401286c480a700241d4802d80061d7403d80f10062007400782270006384401680d7012e44c403c807c805b01ec007822701e2000c004801d0062384444184b726660c1c03c82b9005a23fc012844907422882018c00f053600c201fca690fd6296a018c01d000600c4898807b00f2202c00e8003006244c403d807901e2002400782270f3a43a450d93451fca18f438587c30dd615b4223830709c604840fe86530bd6186434e85e28063002406b81230751007606d815d001e000c00e8031007e279434c802500a6096a01fc00f044e002400e83a900620cd406b805f16f6056c95d8fe504ea19bc36785e50fba0dc431e864121b602e438a803f004649dc0cd861b254d014e8388caa8063003c00e8623053e00241d48217024100760ae8009001e014c00e808b00be3f9426e8a1b0f3a0dc402690db00622dca045c05f06ea48942248b730e2a436a00ec05302ba000c04589e5004a446431192bb131d00460088e750a5a0072045c07b00a60574007808b004a436c1b8889e81170574029807b01e20024007822700061abc88c86232576286c99582551f460dc454f88450b4a1ca44c78217051e022c71c409781ae27940124053801e0a7c02940678e4e039a029c15d001e098c03d80530006089c004856d01e24cac12a863d0d5a058c2f1405380f6286c001800f044e098c03d80f106e2436c35782548023038468240098006002402989e50022051404b91310eb61d44033880b014223d4442828b0d31019e00880030ea2003c0048053012e220c99990e90c8210c413784e300ce04ca04bc3b50023000c004805313ca01ec008913100f2025c0a3802500f9025e008807b13ba0024007822700061b24351858324610046001800900a6279404b8011028e009434c401180f627740298009001e089c00186c90d464aec81d92230fba001c00887a317663574074409780f62774001800900a6279400782272232188c95d8e11028e00944c7405380061d7403d8009001e000c04b85a100a602a405190da81531abc478872d0e164ae2029c09700f6002400788830152014c86d40a9801e000c393807b01e2089c39190530fba40ec36880970012220c7f285a3062a01e403e880b0ff6055c72e84310bea012432b8aa117c62f5c9908bea812f01ec0788009001e089c00192bb012e02a42f2837121b6092400382750b4219e439640a98cde1abc13a90db0022055204bd2bb0006003c113807b01e2002439387230bca414c1b887dd21b618d431e86410f8640ec05c826b253e118401083ff0482)) (q (ReplayFast.packedGroup 6 0x318c58d85a102de06cc62c404b80de1e7401380cd155e29e40508103158218040258a8701b644643f78aa081b729e40cb860101ca2aca025cac10c02169c55d864914f219743ce8489203643045598aa10f820744262804b1096438450c859b157e07842a68b7d21262334118404b95762a4c53c85a11432012c03a88f9103216546478abe819b01bc3ce80270c92028408180cd160e2ba49908b12819b03ec324879d0912036c07e810d208212dc0668c2b0b522d3a066cdf1019904365aa81e7188103f65c48b2f172a249c82040fb8c92182c3ce901b218212cc170810d162625d44bc8b0715d22c6457b80770326150c513859b162e168458a800387f606cc00180fd01f605c40b587f0821b1e7480d864901b630ec61093211711036e324848903a2036c0868c2b184e05bc5e4410d8c92064c50180cc82071bdc44d40db972a28145c240a18f3a1e2430a857b127a42d41fe80a0819f1e2424e40cda6423142050d3850b9a13c4286800d211d01be22c8027887e009a017cf610046040c10d8fd8804f009c007844d18cd009e226800f018e2b1461781b10446064c2568c45140636540138b65098e2b1a013c00f018e06c42568c450f8208ec1dc8649044630bc4fe89fb091201bc013880b0ee21314017871b0fae194449f402f83a21f0446d88ed11de224c419846b086a44ba013c00f185e003c06381b1095a31144fd89fd00de202c262822304760ee420583fd004e1c9c37880cf01a61d8472d8c550e5e1cfc8368852804f3fac4fe89fb2612009c47688da804f07443e083b90326182c32489fd13f61224445889308d60ae401387610e522ed472d806d21c20adc532824f0b3610a442985db26a1009e373926d0df6009c5d987dd0bda146a007c7ad01ce003c220802e80f329143ab81a9148a350c6c889bb0f960422017c10d0f5a1f9c6168797005e031c0d8807914c62c6c2568c4317d619845cb839901b6318c3ba86050142314c36b8075019a1ec2050c489098a02842ce8c588143169c0e887c10cae429c41888351076222c7fa8941085216e43eb85df0aae028206dc7ad0fce01e4531802f17d60e6406381b1095a310c262800f0f822c6c24486170302044462986d700ea036c1488c5910c240c449884a082231f9c01787ad17d6031c0d884ad188613143cb807914c62c6c0e887c10cae12240a78e5b214e20c444584290bba0fe42cb8c5e821b112c00740db83a2429c0648831106e224c40b846b025a0ce409340cd926221841484079801e1f9c3d680c7036200bc1dd807908822fac2568c4316c613243e08b1b13f227d42448c2d09c6437457285e5107e0ae408488331ba501e63d687e7018e06c458d84ad188607443e0865713f227d406b81210b36318c2d08c5318be169c72d80791b69003e3f387ad018e06c458d84ad188607443e0802f17d61224561800f16c613248598191107e21044198895105244bc23580bb0572033453190a7222231642808b96819b12b462187c117d62d8c2648b1b03a21224859883f112a11ac15c8833225e02ec4208829032218444fc89f5077604242f284e3087e2e5c0db80770b46314a007c7ad0fce2b0c06381b1163612b462181d10f8200bc5f58489001e298c10d9399185a1e5c2628193019a314c8a68825104e222c4498833085211ac89790a70cc20ae405d850118b10336616819317d612b462184c50f2e1eb458d81d109124174631814f1cb6429c4188835111620a421485ab049e1984036865e801f166c08887ad0fce031c0d88b1b095a310c0e884891586417463187c1005e2fac61684c5019a05a42d18c5301b619845cb800f00ee20b206dcc5318be0eec58d84ad188607445f589f913ea08ec06d85150f2e13142448193084e0f040918897119e0434235412383261e5c30888c31052223c2d5842900da093c15b86d50de249b4206852f261213dc3ee85ed0b990486205903882234e6409f8d4281af185c0c084a5078500be3d680d7005d0396263899881af1fa43d687e709c2035c2828a630caa317c06381b1058e310c3e08b1b03a2195c4fc89f5066a044463185a7024220c441a83f9118631640ad80e50b3a227c83f8c5282431eb43f380c703622c6c1638c4303a2122427080d70a0a298c32b89f913ea0cd40f490a701763164249815b20f61ca427586a701a904463f389f913ea01ba06bc0c7036212b46218b1b03a200bc56189f913ea122482e806f18c5033606690c4805f031c3f4828f0fce4aec88c874113ee27cc5b18c43185a2c6c08880d7035e195c0cb84c70f82446495d833507c2122457290dd107e210441988951272223c89790c51c4600bc05283c50242048c225898e82471e5c129842882431fdc3fa8869103e48640bb87750fad035e3e08b1b185a2d8c1d784891586085486e80d71086209441890510b5644bc03680bb0b42166c0ab8c5918be168c076925718a5044658d8b63039e4aec6169119188612241d490dd107e20cc8538c590b2a317c314859d18a5039e024822281cb41ec047874107664c62063c0c70445035e26381d30232222c449918d25b6003a063c2e10092195c25980d701ca319c0738b651eba29946ab80c701da44642438bed0e5e1cfc1ca8c6102521cdc40a85d30e21039e02482e10966035c22080e5185e073c244911917da) (q (ReplayFast.packedGroup 6 0x3902099ce0305fe3832097cd351a6e0bdc697412d97363f2c17940f3a76646cc079412b8cb20562094c1cf25b9049e5908bb4821b430c2b88fae81c7006c006822504524a4c0718729065503863e78e44804b00940708cd7051a382a085c27124623cbc337879f269e1ef2084c3551c2903e626585ba81c30094144828719c5034e199832f04863f32017d1171eb62ea2013c7e7024e03e4024810d005e06748258fd32232136c92a8109004e179480d87a301a604a408e84870e7e0aec1ed82a701c2396c6ab88bb0e5e03b4405861718c24224836839918aa1a6428186ef0a3d03860e08da281a7049c243873f021a03e492a81090092009c26d85e502520474017818101c21e2c06985a481f3043408480490252047409381d9004e136c6ab87c71fa6446480d8487034e1e8c39f8257057603e41ed8933054e22ec9ae805b061a0c4422a86f1056d03e63f3810d024e121c39f8049005e000c88c812908961a643178601101600043258c6101f21f3c0854129821a00bc0938f5d0751049e086810900921f9c622410d805e4e04086412180ea323a086c44f009d042622e8109009d03e607c83990e6d042e0f190e28213000c24d8000820b254c81740fb8e0a3dac162402f805e00843a5802f0f3a406c027c0a1000212a45d3402f81f600bc10d93990bb204ac024821b00060004072804f024e1e24226893d0a6e040e04e87cf19cd013e0018001021603940c9816f02420434394804f0ee2438a027c00300020394024821b089a24f429b804e81cb0124081404f813a2eaa017c0fb025204240728d9502562774001804908ba136c499936d20360e342ec82cd004e0f442fd8105026204dc2f2802f20d6090c284804e8257000c00087e7020f012424d8c4481cb168408383bb13ba000c00085b50cb617c407289711b2237c408541298212000c000864b2702110c08581930b42043409081270f12113449e812326420442093c04909363102091c04923d504860b78ae10222428c49e41118092126c61d410d8092126c61e410b8092126c6104109809206d4001800100924e04081c49b156503f61c8881081f701240d8800300690396001867104861c9c92440df8f9e428200ec8c9003a4db206dc27f0b21032e05580ca81af051c43340d580063cfa066c4dd2691031e097860c8187000c06140c18006107205fc0030969028600184b08117000c257407b80063d5a03cc6e3031901a63898378806f451494a8b9a806b12ac0004011930a01244fc400f985a0124584400996c601245714003801e00440048003009200d42448b0f270244649998fd315c62bf439f8b09072638745934035961e12b45784003801e00440048049091226044c2844f14fa000c571844d097a2bb47f1839707462bf4515932b257616842cd80bf006a2c8c5938b1f0ab62ca2001c00900920044007844f14fa117425982e1130625fc3ce84892182110c57e803516122ca40c98607089a2bb40818397163e01ec03b8a2b0b3616845938003164500d622680a080231fac004400f81ce0026008800f0012113c633400980221104008844f001e2c7400481d1001e1f0422e8649018e06c461780110912112c204840d173200d45b290dd098e20fc4208ae5111e0ae401b8bed04a2421c3f74037906607a405d89fd13f60ebc084832d0e521c8c62d9053214e4b8453286350b36172c6308b7d18c900d61fe840d1fd6003c008844b1732102c204800903a21f0432480c7036230bc24483e1033a3e2403c8bed04a2131401b808b14ca0e64060830d0642033462d80350bda40c42ca8c6518c203e488b88f910321674095807518a900d66178b9917da09442628a65019a035406b80691bfe36dc7098e1f006a0afc1b740d78c36072c62a8075175503566178b9917da09442628a65019a316c0e481c700d2035403a859d18a9035667e87cd19fd03360e890a721c235944184069a42e3f9403440c1818238549078024818307240e388eb1e5e09c46568c7906da327a045c3fd08163e240ce844b173210244fe89fb041e0eec2cd90050242035c630905718aa31942d088eb0b4e316c64a84f90176022a01bc00f185e0024244801108962e643e081d1018e1024205840d07fa3fac7c4807917da04f41e38251033a11740d889fd13f648c40668a65073203040e481c7006e1e9c5d9875f1d761f3475c4037801e00442258b99081a102c1f0875f1bb2329c75d8cf7227a01d429a80371d6903365f6819d13fa27ec10783bb0b36401409080d718c231549308c650b420b7c62d850b09f2078475a833b1d5901e65cc81b113fa27ec3a083af0caa382403c80cd0f4e24aa066c4e1033a1f7c31c8641040e071c22f8e5c80f306c4270874113fa27ec80c87a71766023c1eb907b0dde1a9c08585a501be0352037c6012405012e3ce83f70f02122a004c00f018e0022013c22b04520a9c4ea4011804e003c63384430021009e008800f004e110c7e98c44804f0044007802708862b12013c0110886003c3248011004e2d9495d891b17d9009e00789fd13f6117425980790023009c037804b0022033205fc6e9081a02fa066cb631586122458d81e70142318a008c04b00de00449c08c428023012c561802700de1e7424480a10206318c0668a6300222c6a066cb9718a601dc616819318a6) (ReplayFast.packedGroup 6 0x17043c842dba702028216bc5d501f21fac00442c3858635f209ec13d05ae378c1f58de685af0fa464c42d185ae0b4203ec07d058e0b640248b2f170a1d9c5c7402d805a1bd46e342d995a603e4574406380c6460a14dc29b07110b5e16b8e9f07da3a2a16bc3f507d23c4a168cdeb1ba20fac6fd42cf870210f2166cb1701f22b7a165c16b26590b2607c8b1a858f2ccc07c8b96858b2d9c07c8c5e858735d41f48d84857f322c64383e919250af67368dc907da399215ccccf19d90abe3a081e7071103e607c845d01410a6e218838681f303e43f5829a81f31fac07c8fd3001d03e607387eb009203e459480030042012c24480a11cc240f40e68a7d213611445938a0b15d903e600180211d66007c30a82af0141012e00180f900950abe23682a9834e063a0d4cfd3014103e615780030fd603e460686010fce3044050802705521fac00183b11fa62f3c3f78bfc81f31fac00180f90fce304207cc2af004e0aa405087eb00063f4c5fe8197003e0ec40d48bcf01f2301a157c7eb00062c02154c00316961fac5a440e581ca29e2151c71303c10a76621829b80922c3a14cc84f15850a5e14b8b1b091e2c3a14ac4ab0529077e38981de852f012424d8c42852b128c24c8b0a85274544405429184a64db2147c2e117f503c617080f0806f0b8401b401180220a3a096c2e10259038e071828e803b0b8400e40a985c202a202cc059051d0a36170900085170b84455428985c23ee200bc2e1002d0a1e17088a681970b84065428585c222d2141c2e10ff90a06170900683670b840d9427d8a260a3a13dc4eb051d02f605e828e84eb0e3c14741ab83560a3a0dcc2e1037109ce400828e84e30b8460c426f85c244920eec2e103b909b61708af484cf0b841ec426585c248e206ac0d5051d098e170859e84bb3e54147425b85c24a520cac195051d09661708bb684ab0b8454d425385c24d72126c2e10921092e170935683030604147424985c24a72123c2e10e2d09164e4828e84874ab4147424185c24a1211fc2e1250105e60bc828e847b0b8491b423b85c246aa11cc2e120d108de1708fb4846b0b847e8423185c23dca117c2e11edd08861708f64843f08f4147421d86360a3a108c325051d083e189828e841b0c5c1474207863a0a3a102c323051d080e18c828e83ff0c3c14741fd861a0a3a06cc0d9051d07ee170824683f30b841df41ed85c20b5a0f4c723051d079e1d7828e83c70b8439640e985c203a20f0c2e105b9077e17082da83af1c9c14740bf85c202fa0e9c2cd051d037606e828e81a7034c14741d183ae008a0e4c40f082217320dbcd3505fe34fa099c1331caa381c17d8e3882731c4c0b24011802204e2069c01101a5034600880d0823f004408f41838022060a0dac011101d06ce00888a08363004412a408f8022023a0d5c011041906a60088422834f004420b40c5802203120d1c011261106860088d5c833700443cd4069802201a20ccc0110bc906560088bb2831f0044847418d802238420c3c011046d0606008935482fb00443724179802249920bbc011035505ce0088fa082e3004480a416f80223fa20b5c01120a5059e008903a82cb004434540238022008a07bc1651d2a03dc77b416582ca0bdc1828f0482cb3a8c17f8e8082c73a6c75282ff1d0d04de00881c304f5022e355933480eb0f740b2404f826e07ea017c011260e007e02b815d003e257430589c112ee009c8378992803f00bc00f815d02c627ec22889a10de627043ce804f02ce022c2cb80748117089411583af08ce0a3c4ea808b045d01d64f58993044a006c113822b002a26d408d825101fe364c6cf83e91af1013e0ae804f13ce058c4fd879d0c3a19fc00a89e302d627ac292816f0d3e063c0ce8075132505be0ae816313f62704343867713de1e4c3bd909911a505ae0ae8163029e27ea027c15d02c627ec02b802f003e18743798649009e42040b38993032e16544f189eb125e16844a3407582ba058c4fd8977029e346c1d88ab5039e27ac39789b5096e18aa017c01f02ba058c4fd861d0cfe00540dd879d005e013c2ce816b0d3d013e0ae816313f61e7434386770f26489a017c1bb02ba058c4fd879d13821a0c006801b12ee2c448e4814f156a0084254804f00ea154c00084710b86190a00fc15d02c627ec0b786f70f6e1ed4228861d003e003401781bb031601d60ae816313f6187400a85ad029e276a017c15d13c6058c4fd89c100ae003433b843713de1dec03a85a1005e279a03ac9e313420894006822b002a251c04c8075199e343a0b7c15d02c627ec22889a10c3a1a1c11282270cee23ac0df879d0f7a1e4c34f853902ba058c4fd867f002a05ae0a7852482cf057402b802712ed058e3f3805682bb1fac02b415b8eba08020acc229044a4a4c86c415595e601245e740f18796091402286028097303c0248b0280232dec4ee8011009605540c386850d1219d42ca825701e2286c26887eb0c8d05562cb81868097012c1f085be829f008484d404b830e492c278814f129227344bd89c31a7a27c40088601009616544f4404b804e2654344867521c220bc02589d6829f1fac008404b809626fa09fc4e9000104f673c8e8707da372a084cd83021238ea09dc881188904e611488dc826f04dc18283031a7d04de69783091c1904ce09982f7060a))))) (q (q (q (ReplayFast.packedGroup 6 0xb9c03e42bd857a0c041fa83e91d810c066ef83eb1bb50bee05082fb05fb11b49c342fb8006007c30e818e845f4e1c0509387000225c450d82fb045e1cec759870f05fa05c455a42fd8f3a286c80b938705fa0a0c3aa8e2703ca24f43de861d013a086c01f89430f42257c67042fd844a06647eb8ab485f73acc3e18a1b270e028411780a1000225c439d8194845f00049c3829483bf08bc0ef40c18182007a178c2fb06020bf41788e2486034eac71c42fba75234d20dbc1b71caa390417e8d3e836f0bec18481b685f738e41808d3682c7058c7834075845e01d4147416382c60c1417d8efc862b055c0ba803286170cdc6bf42c98592002217acd271b8a24b46e042dd9a3a34941f68d2085a735dc6cb83ed1b390b3e15881f885730ae41678f1507d237f2167c3f507d637b215ccea51baa0fb474642a194f2009c56141a5835a198401381a482c3000c0b0829b88da451c3ef42758142044c460425f85ea0cec19b8ed2806700cc02542518572333c68783f519a1004600884731fd500ce01980f9012d090e02480f9189907560528c66834b2c1c1288af682ff1fa4755417798b601245924113809203e41119381034902f63db91508047008c73080a08047104c16e801f0f22170c0bf81e708ae416c12f80a104d2171405f84d305de2b6405e827500460e0c3a1818502ee07541678113026a090a0bfc4130f2202840bf829b054225bc05f82ef00b10a6e05080bf05de2b643a0829a8543079c19a80bf05de0a4a14dc413053604d4150429b83ce1d843db829a8543079c439876105a6104c00f86a505950a6e14d838705421152183cb9700922bb20fcc1e703f1096e25b934b12bd087e112822905d9030e06080c307bd05b60b68097149e289c07d8217007228cc3e3834714ca11349998e612136485c1838117063635fa0b6c30b012f294c1f08a2701f612a45198a63042e1f9c7ff8a6514ae087c0b680970629087e53180fb1466289c4c684b71569025e85c87c714a6398484d845126663acc52385d5022e28f43fc8d2880ef0c9c0aa403f812e087c18a803f009201dc33341e784b600043a081e725d20a52195c2290099059e319863511a2059c287816b0fb90ca630c87bd24fa05c2193c4a700010936126832706120c146a5432791723a42192c217009d0c0e10d804e835b06b45cb425b817e079a030c25b00c20bf41818c9e85070a0c191c7130e120bb2183ca53147a0944183432186c23eec3b0431d893e175218dc5d50092172201cc49b00710c6624a84a916150c5e3ab8d1a862b212450c4311817e0c541888055000a327218ac56d2749096e18a80608483094c120825b0162188a18acc8105ee31fa189c0c107ce0552188cc9d19160c1464b428b8fca2f0c125424d9d3a35cc1818f1a83bf093432140a9851602a43ef81df0be6274a187c24708f60c320adc15b21b5078e38686af03c50c36123824b1f5a07b2185c04b00010556185815516922c040138c0e82ab0c2c580830d0616303c01083b1029e346c759815518161cbc25b80ff2342084a186c735061701243f58b0283e31a1c0f842af849e0c2a154c61505510a0e8e382ec827308a409c41ab83ca06aa03cc01f00f1047614181fe80cb01945368a3701fe2932069c19503ce034a04bc11d043e012404b425d813a045c2ea8cc9043f14dc2f3420b8416327c65282ff1941082e10582f7060a32ba105ccbb05f632aa0f8c17106b907be0f8820b03de33aa105c2fb05fe33ba0f8cd0b19e60bdc68b41ef860a3412097c1ef025e0bf42be41ef825e38e41818e02835b009c5744181963a009c63341699eba119c92141398d8604e200ec4db003904666168027160d03ee5318027144d02e63528afe814b028407d8fd3014a2c1c05c8c2881f7028405292c30f31029620f87e701f6028458e80270172029463081cf032e47b4476811903e24c2c25b91890ed503ee3f3860918aa107c58e80b90b2e318205cc0b90f32012c07d876b004e02940e784630912132c0cb87e72616193c632816901de082c840876718a903be08c88ed1086414407740fb8096009c05281cf08c6028400184890f32065c3f381ef18ca20fc421811908ce20cc82888ed0f46146448b8169158a368c62d80efa622174c7cd40b9804e029407f876b01422b6407684d9055d02963f38b64807b111c01e821f0d66084480e84510f6e03bc1778003003e012c050845d034e062405c8777014a36e205cc04b009203e405c8ad6814b370c6e28d270d1e029449680fb1b821554288403d88a21edc0018447007a004c00c800b07620794177876100063de415b81811e9a11bc55a41819eb209748a09160807b07943db82ef0ec21ecc3dc844708a203bc001801f23a600f415b86cd035a0624134877f0f0a060413b41ad8f6e07940778451088e1ee43d982ef0ec2000c8e9803d056e012c15f899b088e000c8e9845101de07943db82ef0ec21ee43d9803d056e0dfc55a403d8096000c01e82bf00ba06b42fe8539259a3d1a185cd8f06960d64719402385de000c00f81890b8a09a420281610b8609d401142f99e123b6c1a68eba85eb3abc1a08eec85e711b405042ef8e9e075c0f48003003e05ac9a280a085d705ac9a242e988aa115c0e182b685cf09e447581c308a50b8e08b817485c306a422b42dd8f72) (ReplayFast.packedGroup 6 0x4413686ed274a1b8c0d9820b004611f4448402d885611d4011c3df0d020782008c0030df208f417686e30dda02b40d9821f0f6a0044034818c8023000c37c823d05da02b42cd800b06261b8c37681b304161ed43dd8011026a168432d8271016e276c321840308fa0e2c132401180061be411e82ed015a1b8c37687b5064604e415181f1000601da005c00300861be411e82ed015a04b42d082348007000c05f82ee8007013400180a1005a05442ec40038022002416480030046014425b812a8007004400480f90592073c02c80030016013466d87610e5e02841498fd30e7e003c1628197099603fc0fb862b1086314c2ce905122be396a008c0bf0022008c01e4011817e004401ec2430149004605f82150006013402583b1029e00442d0859d0142027408b888d05ae044c01e93230eee35d2008c0bf00a20854001800b009a0844008801f009614fc050845d08da044c154877703120bd46dc404d80c6012402687eb0591013616d804c80c70134028807b009a000c02884b7029e0ec43ce802300c601f4095800880fb02fc0058211009a008c3ce80030762053c02884b7004243a43978063042a016403e8083022e05d45194083809a000c0a780230762014425b802121d21cbc3ce806300fa2d7c2d185a1006241b45ae407d8c96012c24481cf26a62a8455f80ff234207ca031c00300422c6c56d8af7059a29e407f860b0c490136050804d09ea00b2026c059009a02fc0508fd30526044c3b0873f026e002c10880630b4616840448e5a80c70164025821705c6025a026c003009a1e4400586a90022000c00f802111a201f437f80630ea6059a03ec2ad0015013600580bf045a012c244804d044609d43bc80ba809b002c001804d0ade3e5a026c00b0d520044001801f0142013423681a3268a059c3b28b0480f7136c05040638016000c30986fb1789016602c800b01b60872017c1c10435002e05f800b03520794031400b817e0bbc017801100060b04005807b0352018c22b8279037607140e08223014201242ec91191016020c2da817b0176037409280d900fa3e9472d85a10baa045c6c489a91af9049605f802f00220bbc160800b0142446400181a908ae07140e181bb00c601ec2ce86fb0b460adc636918281bb446400885950b361cfc63691830209036605d880b04460124021800300fa396c2d080d9091a049205dc22300920752041c02f017e004417782c10016028488c880b000600840b08223009206a422b81c50376018c03d801f0f222c348d8918305d21bc40d1825f05f100ce6c1830b1b01002e01780e701ba002c10b80a1005b0044001901b090e0a9c26d91190279002e0ab80030042037400880bf05de0b0405d802f009612240d480630142088c0ea8f9104ea16b430b8083005a006400581db006500b688c85d90096000c0af829b0059057e00880bf05de0b0406e929b005e202c025800321da3edc13b82c3020a1cfc16b4157800600bc17040dd800600bc1708011017e0bbc16080dd005e02840898e5b0b3644647e98f5d1016168c044c1d500fb1f9c004800f058a314c3cb84cb092d00be05f80a100060084874801105de01f47ac822f0f3a008c0258fd3270211b40318215007a00b47f5818904d201ec30a849d02be00bc37e85fd0e8a3d1a03ec0bf00fa022416d803c80fb1e740ab80230006062424e82b300f9055e011800302ae0edc03e4157845e008c025821b05e600b209ed1470e7e0aea09bc1e722a104ae024804b0db22b0a092c1850256062a049c38d03d6121a031c00308a6008c22a4011800602fc050801108de01443c885ad15b24074177820d03fa088c405804d02263f4c8208f510ce61a9435885ed0bf61cbc39f845708aa055c0498da31c9213bc0528009001e0b1462981cf22ad004600880bf203900467e98010809b000c00f804c80a3000c55a4011817e11cc237800303fa083456c813708aa014437386f1002101460018457035e115413c82ef0096202c82085ed0bf617cc0ab82d1057204f41a1833d057a0a7c8c1806304a2014416e82d3024a0d920abc00308ae07040e182e90bb2018c18a413780062ad423780a0821b15a4023823e81b70a940fc40bd86ba0592044c003004601f60d4845280b302fc713402388920bec001802305fa4712019c5e91eb1008e050800305f60164359845103f60bbc55183ef116221f401184492702085c0198175017a49c202cc07d017e0bbc04480590141022604482db004602fc10b807d05f61edc22484510c3a000c3d68113029e161408b85d51a3e35fc6c580db1af9022616d844909c608ba03ec2fb0f6e02fc177831f0ec21cbc16d808900461ecc2248451009600cc03e8025058e0b645428049069e1cfc5c9407d8c3a070c0df803b00f9022605080232702085a03ec2bf20c2067a011c0a11cc2028403e802308a20bec551800700061acc9a788b110fa1ecc9a2807f1cba161c2d18f4680ff4d140ab92af02d1008e03e861d0006007c01180d1089218742288585017e0bec3db807f1c4e23aa03fc003156a12dc17d8451003e012c2448a8505b203e40e7810d034e2e5203ec0a10006007c01182fb08a20fbc044807f02e63c0c09b80bf05de05e40e98e270581008e17d802308a2106c3db87b30892187405080bf0b0a406c0018e270b46)) (q (ReplayFast.packedGroup 6 0x1664018408983022d9403b8bed163a03ac30487ef185e3f4c04440a780ee2fb40c08b65163a03ac053859700ee2fb40c08b6501ea03ac58e8853069e02c42ce8177211203bc1a28212816301dc5f68b1d03022d9407580a78062182405387ef02763f4c6174077a23201dc58e8089820e00f203bc7eb01d5009e05f80b1004e088c058864900ee04640448097006202a499082a0816302c422e80da811302c422e80890162117401e8297004e11341114077816201dc01e40ed83424e9203bc07708ba0a5c01382228163048c14e81330246136c05880bf20363d4426d85fb1e86086c6ab80fb039a03b405b80310e5e1cfc15d8c5f228e4e4c22588d5012e206409040b18162018c56c413389ea0a74091c02702461fac5854123804e4e04111411184b200a205fc0bf02171fac06dc297007902fe9c080e68063036c01840778886001a018c11102162f8c05f807700623f4c61384cb0fce048c62a4131842a0972091c077006202fc58980a9158e2aea088d11902172c4c088803c81b71fac05fc13318a5025e04b87eb060d025e04b8a930d3202a62278006812f1a64054803d0e7e4ccc04b40a9860e06b45978ae90c96073c5c980a9147a2b1c25b80bf171e16845c8906d0e5e286a05fc1ad165e2ba4183864b039e02a42d18a3c815306448529100812f271c091848f15d1022e14f845880ff085407c4079852a00f2037c1310059010e052828f00f90086291826b0da5007e05280430001001e55a8d1b029e0c5c0ac879d003e001c3de818f0df21d34215845300f211d403e80db017d001e01e8155003e069c0af8ab50762053c18b879d005e4e040458007031202a40108117063a36141f28d74804300bc0aa85a3093e055c0378298800f114400f815902aa053c1d8802f27020c5c55a81a70116056c2d0815f02161edc010879d00fe06f40e3800711d626e4542849f032e4c945c890211725001e68d814f02b21e7445f86b3000e168c9a78f470bf901fe0aa801f02b2053c1d8802f27020c5c55a81a70116056c68d87390e761e7404b88bf036a27b403f4097803e05640aa814f076200bc9c08317156a069c045815b021612dc04b82e713720c1c542849f0b46065c037899915d1056e10b815a811711d4203808b00f9057e7e9808882b7045c18e8d8507ca0f8c6ba841b1af905660ac813d827a05520acc61d0c2a17fc3ce815501123f4c9c087c71cc2426c01e815785321f1c0ab8c5d17d24cc45b04157895229e43bd932e82a34ccc0a6c93d027f1cec39c8170827b127c01e4139a30e30b209ac7a90515014e5638b4f03262b1c5d680528267012458f412f804e0a5a054d245005d0226017803c80f7022403d87c70151000e001815a825b000c0b1412b8006087a092c003050501860018060822b000c105411380060c8a086c003064903e6001812e8153000c05440f7800607ba069c00301a503ce001824481c7000c07140f1800604fa06ec00301ed036e00180f081b3000c0ac4037800600da060c00302590076001801c817f000c13940bb8006180a05bc003126502c6001936c815f000c1f840a580062622050c0031cfd025e001901e8123000c86d40898006417a041c003040101f600182ec80f7000c23f407798a6009c589407582920042034c22b018101963e1809080b3000c10f876102fa169202ac05b116e0452025c2a503f2081a022c23d041d005e16581e0800b018c3e3821700b24e941448311000a15d42b287250e4202bc0b5819904de3da423c804a800b000c02c801704da018c10b87c7000a13640f38187008a008a002c003274a005c024929b0b2a17546c38d8d000a0c1402a8d7c80b3000c031821700b20c9406d81b680b3018c10b80590f8e4a843d187a70eba013a02cc00301e6036c178404f8006085c02c804f036e06840f1406380060a4202cc003044a08a40794051809221ea027c003042e04ba01ac003006a25da026c14b0051012e10b802c807f0864016402f974e120418c402d80060b92000c0030016248c000936d0529008e00182170265002e001800b015a0a3401681e703de082c140831304da4e942b5859d005e190423e802300ea10fc220803e805f15ac05681df0f8e2242016c003001602b4140831304da00b49d28265048e088423e856b0b2a098c26b82170622190a005c003040226240f3800b049a00bc11d81ed0492092c05a8dd704b500be001820104a60c9200cc5d50fd20192005c003131208040f3800b03da136c192400b800626240f382010162002c00c823b1b9a0c9200cc0030016080405884d50649002e00180191312079c100804b005e000c4c481e704022174005893310b6000c027402f800608044c481e7016202d400582d509c60c0c0178bd4809711d459e885c8017000c4c481f9062608040f3800b06060c940ce844b088a08e41339067046e19c4001832b0401002e001800b040226240f38757050d002e00587571a3611340fc4029800604ca005c00300160bb408686b7015a087c140826d062600b40cc400b80061d7c00580290f760bb454785cd015a3cc2021c00300161be411e87bb029a00a42d082ed0b9a02b411a403d80060002005c75f001500460018cd88017000c37c823d0dee0bb40568011051a07bc0058449007d002e00186f9047a0bb4056800b0626) (ReplayFast.packedGroup 6 0x47a000c00d04f20ad415882ab053e004c011844b0436001c01e8001223217644058aef07e61cfc00c803322621f446c64001800200ec0148203004e00b43a0922102820052016c00710162bbc4af84e3004a00cc19f8e1a805304dc0928760804f00041f08007007a080c01384e501e238ec7018e151c4a1384119880b0066041439f8100804f01b400380db003b00f43e987e7185e2efc5624001800200747dd802c803b446400e9131007d008e0aa8007007a12a41114013801a00f47e9843f005d0036003803d0026003422a8fd3005d004e00386990072116404e8b73018e4aec6a1805f0b2e202c10c8019073200946bf81f9009607fc1578d7d0eaa09fc6c5400d807614ec00386990396070c22081c7001a016c02f80850026008c0fc805103fe001c405803d0eae0abc3e88e1e804700e4003880b0732008c85c80259b060fcc39f80188047001c4058109004e138a009c05f00b6004c0f38741223248847f2838b0642017405c8045018500360e384410396003401d853b0132008c0f38741223208242cb8fe523e24a9c1c3838b0a8e0c82011c03b0132483c06b80410b2e006a010c7e716c5006e003801900ee088c0248d7f002f1f9c330401583ce4ada006c03b000e005400d8b730132070c03492df22c1002e290811e800f02a401e800d00f6018410a8007002a089c00d8225045225c402b800b0c621fac4da811b13d6264c07f8032800f02a40068061042a01ec3ce803d002e03c400393450fd60a5a003c0070e721cec0b880e0802f0034003844300c202a400b911902a200c40108a8715862abc53c8767154100863ce8007002e4ccc39c873b004615ec221803d004230b463180df163500863ce8007002e4ccc39c873b004615ec0a88031001a110c030844d012e08bc25b80531632191458340178152001c221800d00c2113404b822f096e1e7401e829700ca03940b785a1019e168c59080312642014c583400d800e113404b8443015208bc25b879d007a00e4010800d002e009414b829500ca138c072816f0e8201c4067827b00a645540934025800e44640a886310261003601080a9043600e4003844d012e00f400a800d12e200d44ae80952666038c3e880710ea23392010c15d009202a410d8039000e113401e87eb052e29f49998151027e01ca00bc0072182013c013400b80fa024400b80210016011a010c72500cd002e00380910052002c227819b0046086c371873d00420092023c0070122005c03e807908ca31b4227821b0eb20096226809716e60092014c28901c5008e0b8819b0179005e048807d0296051c3ac803d0046001c2268016804701dc00fd11900231f9c14b400b80fa19e43418681032a0244008806f00150046089838909b201e2005c07d01221a04341867901da07a2000c0a500fa000407b80ad00520a32000c07d014a02b40008047018200440744001804600040058023007a026c00f85a3013d002e011807d0016008c01e812d00c2020454e84ab09461632011c02300d60134052406b80fa029405693a5050219640354023807a026c01180a50b4616749d24023807a0a5408a807d014a02b4018852d01ba0284053889103b2168401140a78d4a00f414a87c903661b8c3c640a18222029204fc0310a5a0372014c1430051026e05082ff01420bdc7504089a68a138c3f1407b81120ef404b807b03ce389c04d803d052a029c2558af7160e065c265809f03ea132c4208843111e21c483980fd00ee1cbc999409f81fe027a053c4ab15b5026e71384a3007902267138fd300f101ee05f8e2680230044079407598be0124593406b9a76086c014405983ae0162020c19d008101460fc8204808301040e8403980a2289c0358039007901ae7e9816c80c3168c013404f8dee24f43ce86190b0a05343c383290cf206c2021c2b508b1005e01280968023005c0088225045201840418043009d0186008801700c219043a890e902a5004600b80610c820044356872102d63da2008c01703ce0184320863b0c6e00443ab87e1061e020c35a8182809f01d40fc404380c202ac0238043002d004603080ab008e005c0088043877a026a008c01703f205241188011008e005c0f380610c8218ec31b87d50a820c341878135023a05141de81730fbe0a140354017809e010c11880170ad2029200bc04f008608c403085730d5a1c8400b8090809f04ac2b980d88087010c39c872100c2190431f871900f6167434086790b42009c065804e80f7010c390873900c2190431f87190d0219e4338863b0c6e11f423d80c500f5020610a802880870184320863b0c6e022439286b50d621a9c283804300fa00040b981dd01020982044c07900c2005c044856901750226030864102d61f7412b819908ee3fac00b85730122104412a40178c8218ec31b81dd016a1d0400b4061816202240308fa70ac5018605880890ad201843a880a6816303ac12a80b10b421134077803c81eb1f6c0cc40ef852a0016002822281d702c42b480a5077a043405fc03d00c60a52058c569046216842b381f90149029e7f2856280c302940308562811300f43e3829480e700c4039810280d319dc11286870f1a01a203bc0e700ee06045b240778112214c03b8bed01fe029c5328b1d0b461684075803102ee192c304884724ad02260538a650112))) (q (q (ReplayFast.packedGroup 4 0x3f940594015828e0002009d119001b001c01e800b802201da001c455011a115a000c023000200e4003803d0006072c22581c7037e110403b82230092002c0068013241e165472d80c9002e34c2009c73f1fca079c88c80d9052a0194069866f0cf244f42908fd5023d00360038077007a007c90781170035002e85c812e8007000400380030e82002c15882cf0ea2116445b8fd31e9a035404182250822095c07a88c48017001c001874110161cec0008013001600e4006869908b20154908839927320092006c00300020aac3a780a48007001c00080130016000c00682b505620aac3b080d90122007408780010026001c005800d05620aac048829f0006202c04388bb07e5003600380031016116445b805521764a1c21880cd0032363a001c001000e079c95d911901b2022c0218459026e0aac001870d002a1674006867301f2016200ac10f0b4a00dc232400b8e7e0054045804308b20ac415580d90b2e1d84048810f0e1a007488c866b006e01940eb800b01a5007638682df0372075c1754015887e00aa009c21900264aec21f8d43148a1cfc02a40138432000401c806d000e116415882ab01b2029404882410e1a06ac0eb8465011e066440582df096e043c2cb810b1cb6004c00e8c2d1586028c62f4013800e0074633400d8a72) (ReplayFast.packedGroup 3 0x1c01e8077044601240018061001a44644058011001e00243cb819709961f3c25484ab02aa166c03a80ff02522104473888f0852093c330844b002709f487d8ac28023001c005c7e700ed000e0038077007a3f4c0084001800e00f40008fd30015000600380130002000c00a801700320aac225807b01221c3406c806100fe075c0b5874f0111006600b800100f6005406c80070006004c01e869908b2483c0e181c70446018425580af03d2075c20883ff02d6068c0444017800201ec00a80d9000e000c009803d0176029420883ff081e0aac7f584590396034411184ab0b36168429f8fd70392066412b865b09c6)) (q (ReplayFast.packedGroup 2 0xe40008bc11082239c4478429049e088c00284a90012112c0aa4013800e01da008c011000e1a64006911910163f4c03b82230092003c0e78e430fce04e2008c0030072001c006911910161a641cc8fd308aa00f424380b70126039c0d284010f9e1d5c75d400f800e00845b24009985a004c22b40038002) (q (ReplayFast.packedGroup 1 0x6aa001c011001a4464001800f090e02dc26d901b00c61cfc15d81ab228d0006003800d2232202c7e980130fd230b426581970f2e00f43e780110006) (ReplayFast.packedGroup 0 0x3800b00220034003803d0002000c09e817f0946)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30740 : (runProg 6 (evenMask 217) (s30740,get4 s30740 0) p30740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6621 := (m.poolC false [30, 57] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h62 h64 h78 h92 h96 h104 h112 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30740 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3339,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z764,(R Z4602 u112 112),Z764,Z764⟩,⟨(R u92 Z1337 92),(R Z5598 u96 96),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u43 Z2243 43),(R Z7294 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z173,Z3563,Z173,Z173⟩,⟨Z995,Z4923,Z995,Z995⟩,⟨Z1514,Z6054,Z1514,Z1514⟩,⟨(R u113 Z2515 113),Z7429,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z321,Z3774,Z321,Z321⟩,⟨Z1111,(R (R Z5117 u78 78) u96 96),Z1111,Z1111⟩,⟨Z1768,Z6806,Z1768,Z1768⟩,⟨Z2681,Z7665,Z2681,Z2681⟩⟩,⟨⟨Z501,(R (R Z4170 u78 78) u112 112),Z501,Z501⟩,⟨Z1193,Z5346,Z1193,Z1193⟩,⟨(R Z2020 u40 40),(R Z7055 u16 16),(R Z2020 u40 40),(R Z2020 u40 40)⟩,Z2976⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3418,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4752 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1378,(R Z5653 u96 96),Z1378,Z1378⟩,⟨(R u45 Z2299 45),(R Z7317 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z194,Z3613,Z194,Z194⟩,⟨(R u92 Z1024 92),(R Z4969 u96 96),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1533,Z6314,Z1533,Z1533⟩,⟨(R u49 Z2532 49),Z7470,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z356,Z3830,Z356,Z356⟩,⟨Z1136,(R Z5166 u78 78),Z1136,Z1136⟩,⟨(R u107 Z1827 107),Z6890,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2763 120),Z7777,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4274 u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1215,(R Z5398 u112 112),Z1215,Z1215⟩,⟨(R u120 (R u104 Z2091 104) 120),Z7086,(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,(R u107 Z3035 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3463,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z926,(R Z4794 u112 112),Z926,Z926⟩,⟨(R u92 Z1442 92),(R Z5711 u96 96),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 Z2327 109),(R Z7339 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z256,Z3653,Z256,Z256⟩,⟨Z1063,(R Z5015 u96 96),Z1063,Z1063⟩,⟨Z1578,Z6594,Z1578,Z1578⟩,⟨(R u49 Z2588 49),Z7520,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u104 Z389 104),Z3879,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1155,(R Z5230 u112 112),Z1155,Z1155⟩,⟨Z1877,(R Z6929 u16 16),Z1877,Z1877⟩,(R u127 (R u120 Z2822 120) 127)⟩,⟨⟨(R u92 Z603 92),(R Z4430 u96 96),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1254,(R (R Z5468 u96 96) u112 112),Z1254,Z1254⟩,⟨Z2197,(R Z7181 u16 16),Z2197,Z2197⟩,(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3512,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z968,(R Z4862 u96 96),Z968,Z968⟩,⟨Z1471,(R Z5771 u96 96),Z1471,Z1471⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7393 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3719,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1095,(R Z5067 u78 78),Z1095,Z1095⟩,⟨(R u127 Z1618 127),(R Z6771 u16 16),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R Z2654 u56 56),Z7598,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4100,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1176,(R Z5271 u96 96),Z1176,Z1176⟩,⟨(R u104 Z1973 104),Z6977,(R u104 Z1973 104),(R u104 Z1973 104)⟩,(R (R u120 Z2888 120) u128 128)⟩,⟨⟨Z676,(R Z4536 u112 112),Z676,Z676⟩,⟨Z1307,Z5539,Z1307,Z1307⟩,⟨(R u43 Z2222 43),Z7218,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3373,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z774 u111 111),(R Z4674 u112 112),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u92 Z1344 92),(R Z5609 u96 96),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u43 Z2247 43),(R Z7300 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z178,Z3570,Z178,Z178⟩,⟨Z1002,Z4930,Z1002,Z1002⟩,⟨Z1519,Z6198,Z1519,Z1519⟩,⟨(R u113 Z2520 113),Z7435,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z335,Z3799,Z335,Z335⟩,⟨Z1115,(R (R Z5133 u78 78) u112 112),Z1115,Z1115⟩,⟨Z1777,Z6824,Z1777,Z1777⟩,⟨(R u113 Z2708 113),Z7685,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z508 u78 78),Z4192,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1198,(R Z5363 u96 96),Z1198,Z1198⟩,⟨(R u104 Z2029 104),(R Z7061 u16 16),(R u104 Z2029 104),(R u104 Z2029 104)⟩,Z2988⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3434,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4761 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1385 u28 28),(R Z5665 u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2306 45),(R Z7323 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3617,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1028,Z4980,Z1028,Z1028⟩,⟨(R u62 Z1538 62),Z6366,(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨(R u113 Z2552 113),Z7492,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3849,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1142,(R (R Z5178 u78 78) u112 112),Z1142,Z1142⟩,⟨Z1841,Z6902,Z1841,Z1841⟩,⟨(R u120 Z2776 120),Z7788,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u107 Z557 107),Z4318,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1225 u56 56),(R Z5426 u112 112),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7119,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z932,Z4817,Z932,Z932⟩,⟨(R u92 Z1449 92),(R Z5733 u112 112),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7348 u16 16),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z262,Z3672,Z262,Z262⟩,⟨Z1071,(R Z5024 u112 112),Z1071,Z1071⟩,⟨Z1586,(R Z6732 u16 16),Z1586,Z1586⟩,⟨(R u113 Z2605 113),Z7535,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z393,(R Z4012 u96 96),Z393,Z393⟩,⟨Z1159,(R Z5237 u96 96),Z1159,Z1159⟩,⟨Z1883,Z6937,Z1883,Z1883⟩,(R u127 Z2831 127)⟩,⟨⟨(R u92 Z610 92),Z4472,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1270,(R Z5494 u112 112),Z1270,Z1270⟩,⟨Z2203,Z7188,Z2203,Z2203⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3524,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z980,(R Z4871 u112 112),Z980,Z980⟩,⟨Z1489,(R Z5802 u112 112),Z1489,Z1489⟩,⟨(R u49 Z2495 49),Z7406,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3739,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1099,(R (R Z5078 u78 78) u96 96),Z1099,Z1099⟩,⟨(R u64 Z1640 64),Z6779,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2662,Z7603,Z2662,Z2662⟩⟩,⟨⟨Z459,(R Z4124 u78 78),Z459,Z459⟩,⟨Z1180,Z5295,Z1180,Z1180⟩,⟨(R u104 Z1982 104),Z7002,(R u104 Z1982 104),(R u104 Z1982 104)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z695 u16 16),(R Z4560 u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1315,(R Z5545 u96 96),Z1315,Z1315⟩,⟨(R u107 Z2226 107),Z7239,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3380,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R Z4699 u112 112),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u92 Z1348 92),(R Z5614 u96 96),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u43 Z2252 43),(R Z7305 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z186,Z3578,Z186,Z186⟩,⟨(R Z1014 u28 28),Z4938,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1524,(R Z6246 u16 16),Z1524,Z1524⟩,⟨(R u49 Z2524 49),Z7453,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z347,Z3813,Z347,Z347⟩,⟨Z1126,(R Z5145 u78 78),Z1126,Z1126⟩,⟨Z1782,Z6848,Z1782,Z1782⟩,⟨(R u113 Z2719 113),Z7703,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4212,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1202,(R Z5374 u96 96),Z1202,Z1202⟩,⟨Z2041,(R Z7066 u16 16),Z2041,Z2041⟩,(R Z2995 u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3451,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z904,Z4770,Z904,Z904⟩,⟨(R u92 Z1391 92),(R Z5675 u112 112),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2312 45),(R Z7328 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3632,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 Z1032 92),(R Z4997 u112 112),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),Z6497,(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2556 113),Z7503,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z381,Z3862,Z381,Z381⟩,⟨Z1146,Z5201,Z1146,Z1146⟩,⟨(R Z1859 u40 40),(R Z6918 u16 16),(R Z1859 u40 40),(R Z1859 u40 40)⟩,(R (R Z2809 u56 56) u63 63)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4374,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1233,(R Z5444 u96 96),Z1233,Z1233⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7141,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z3076 u28 28)⟩⟩,⟨⟨⟨Z88,Z3495,Z88,Z88⟩,⟨Z941,(R Z4833 u112 112),Z941,Z941⟩,⟨(R u92 Z1459 92),(R Z5755 u96 96),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u45 Z2336 45),(R Z7363 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z270,Z3684,Z270,Z270⟩,⟨Z1082,(R Z5048 u112 112),Z1082,Z1082⟩,⟨(R Z1597 u63 63),Z6753,(R Z1597 u63 63),(R Z1597 u63 63)⟩,⟨(R u113 Z2617 113),Z7549,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u104 Z397 104),Z4054,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1163,(R Z5253 u112 112),Z1163,Z1163⟩,⟨(R u109 Z1924 109),Z6942,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u120 Z2870 120)⟩,⟨⟨(R u45 Z628 45),(R Z4494 u112 112),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1286,Z5512,Z1286,Z1286⟩,⟨(R u43 Z2210 43),Z7194,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨⟨Z158,Z3540,Z158,Z158⟩,⟨Z984,(R Z4895 u112 112),Z984,Z984⟩,⟨Z1495,(R Z5838 u112 112),Z1495,Z1495⟩,⟨(R u113 Z2507 113),Z7414,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z306,Z3760,Z306,Z306⟩,⟨Z1103,(R (R Z5097 u78 78) u112 112),Z1103,Z1103⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6788,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u120 Z2667 120),Z7641,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z474,(R Z4146 u78 78),Z474,Z474⟩,⟨Z1185,(R Z5317 u96 96),Z1185,Z1185⟩,⟨Z1987,Z7007,Z1987,Z1987⟩,Z2946⟩,⟨⟨(R Z747 u16 16),(R Z4568 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1325,(R Z5561 u112 112),Z1325,Z1325⟩,⟨(R u107 Z2232 107),Z7257,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3399,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z828 u96 96) u112 112),(R Z4741 u96 96),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1352,(R Z5627 u112 112),Z1352,Z1352⟩,⟨(R u107 Z2276 107),(R Z7311 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z190,Z3594,Z190,Z190⟩,⟨Z1019,Z4954,Z1019,Z1019⟩,⟨(R u62 Z1528 62),(R Z6259 u16 16),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u49 Z2528 49),Z7458,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z351,Z3821,Z351,Z351⟩,⟨Z1131,(R (R Z5151 u78 78) u96 96),Z1131,Z1131⟩,⟨Z1807,Z6853,Z1807,Z1807⟩,⟨Z2731,Z7771,Z2731,Z2731⟩⟩,⟨⟨(R u43 Z532 43),Z4224,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1207,(R Z5379 u96 96),Z1207,Z1207⟩,⟨(R u104 Z2082 104),Z7073,(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R u43 Z3015 43)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3456,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z908,Z4785,Z908,Z908⟩,⟨Z1397,(R Z5699 u112 112),Z1397,Z1397⟩,⟨(R u109 Z2323 109),(R Z7334 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z244,Z3639,Z244,Z244⟩,⟨Z1042,Z5009,Z1042,Z1042⟩,⟨Z1573,Z6585,Z1573,Z1573⟩,⟨Z2575,Z7508,Z2575,Z2575⟩⟩,⟨⟨Z385,Z3874,Z385,Z385⟩,⟨Z1151,Z5222,Z1151,Z1151⟩,⟨(R u104 Z1870 104),(R Z6924 u16 16),(R u104 Z1870 104),(R u104 Z1870 104)⟩,(R u127 (R u120 Z2815 120) 127)⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4388,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u120 Z1240 120),(R Z5464 u96 96),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2176,(R Z7175 u16 16),Z2176,Z2176⟩,(R u92 Z3094 92)⟩⟩,⟨⟨⟨Z113,Z3501,Z113,Z113⟩,⟨Z959,(R Z4854 u112 112),Z959,Z959⟩,⟨(R (R u92 Z1464 92) u96 96),(R (R Z5763 u96 96) u112 112),(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨(R u109 Z2360 109),(R Z7368 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z283,Z3708,Z283,Z283⟩,⟨Z1090,(R Z5062 u78 78),Z1090,Z1090⟩,⟨(R u127 Z1613 127),(R Z6765 u16 16),(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R Z2649 u56 56),Z7574,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z406,Z4078,Z406,Z406⟩,⟨Z1167,Z5265,Z1167,Z1167⟩,⟨Z1962,Z6962,Z1962,Z1962⟩,(R u120 (R u104 Z2878 104) 120)⟩,⟨⟨(R u109 Z660 109),Z4520,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1302,(R Z5527 u112 112),Z1302,Z1302⟩,⟨(R u43 Z2216 43),Z7203,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u127 Z3250 127)⟩⟩,⟨⟨⟨Z162,Z3547,Z162,Z162⟩,⟨Z989,(R (R Z4911 u78 78) u96 96),Z989,Z989⟩,⟨Z1506,Z5982,Z1506,Z1506⟩,⟨(R u113 Z2511 113),Z7423,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z310,Z3764,Z310,Z310⟩,⟨Z1107,(R Z5106 u78 78),Z1107,Z1107⟩,⟨Z1742,Z6797,Z1742,Z1742⟩,⟨(R u120 Z2672 120),Z7656,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z484,(R (R Z4151 u78 78) u96 96),Z484,Z484⟩,⟨Z1189,(R Z5335 u112 112),Z1189,Z1189⟩,⟨Z1996,Z7039,Z1996,Z1996⟩,Z2962⟩,⟨⟨Z753,(R (R Z4572 u96 96) u112 112),Z753,Z753⟩,⟨(R Z1330 u28 28),(R Z5578 u112 112),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u107 Z2239 107),Z7263,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3347,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z767,(R Z4604 u112 112),Z767,Z767⟩,⟨Z1338,(R Z5603 u112 112),Z1338,Z1338⟩,⟨(R u43 Z2244 43),(R Z7295 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z175,Z3564,Z175,Z175⟩,⟨Z996,Z4924,Z996,Z996⟩,⟨Z1515,Z6066,Z1515,Z1515⟩,⟨(R u113 Z2517 113),Z7430,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z328,Z3793,Z328,Z328⟩,⟨Z1112,(R (R Z5122 u78 78) u112 112),Z1112,Z1112⟩,⟨Z1771,Z6809,Z1771,Z1771⟩,⟨(R u49 Z2682 49),Z7669,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z505,(R (R Z4171 u78 78) u112 112),Z505,Z505⟩,⟨Z1195,(R Z5347 u112 112),Z1195,Z1195⟩,⟨(R Z2021 u40 40),(R Z7056 u16 16),(R Z2021 u40 40),(R Z2021 u40 40)⟩,Z2982⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3420,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4754 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1381 u28 28),(R Z5658 u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2300 45),(R Z7318 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3614,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1025,Z4970,Z1025,Z1025⟩,⟨(R u62 Z1534 62),Z6330,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u113 Z2549 113),Z7479,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z359,Z3842,Z359,Z359⟩,⟨Z1137,(R (R Z5167 u78 78) u112 112),Z1137,Z1137⟩,⟨(R u107 Z1830 107),Z6892,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u120 Z2764 120),Z7778,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4276 u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1218,(R Z5403 u112 112),Z1218,Z1218⟩,⟨(R u120 (R u104 Z2094 104) 120),Z7092,(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3464,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z927,(R Z4803 u96 96),Z927,Z927⟩,⟨(R u92 Z1443 92),(R (R Z5712 u96 96) u112 112),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7340 u16 16),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z257,Z3654,Z257,Z257⟩,⟨Z1065,(R (R Z5016 u96 96) u112 112),Z1065,Z1065⟩,⟨Z1580,Z6621,Z1580,Z1580⟩,⟨(R u113 Z2602 113),Z7531,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z390,Z3881,Z390,Z390⟩,⟨Z1156,Z5232,Z1156,Z1156⟩,⟨(R u104 Z1880 104),(R Z6930 u16 16),(R u104 Z1880 104),(R u104 Z1880 104)⟩,(R u120 Z2823 120)⟩,⟨⟨(R u92 Z605 92),(R Z4432 u96 96),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1255,(R Z5470 u96 96),Z1255,Z1255⟩,⟨Z2200,(R Z7183 u16 16),Z2200,Z2200⟩,(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3517,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z969,(R (R Z4863 u96 96) u112 112),Z969,Z969⟩,⟨Z1477,(R (R Z5774 u96 96) u112 112),Z1477,Z1477⟩,⟨(R (R Z2457 u16 16) u40 40),Z7399,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R Z295 u78 78),Z3721,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1096,(R (R Z5068 u78 78) u112 112),Z1096,Z1096⟩,⟨(R Z1619 u96 96),(R Z6774 u16 16),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u120 Z2659 120),Z7600,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4102 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1177,(R (R Z5272 u96 96) u112 112),Z1177,Z1177⟩,⟨Z1975,Z6978,Z1975,Z1975⟩,Z2893⟩,⟨⟨Z688,(R Z4554 u96 96),Z688,Z688⟩,⟨Z1312,(R Z5542 u96 96),Z1312,Z1312⟩,⟨(R u43 Z2223 43),Z7227,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z775 u111 111),(R Z4676 u112 112),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u92 Z1345 92),(R Z5610 u96 96),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u43 Z2249 43),(R Z7302 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z179,Z3572,Z179,Z179⟩,⟨Z1005,Z4931,Z1005,Z1005⟩,⟨Z1520,(R Z6234 u16 16),Z1520,Z1520⟩,⟨(R u113 Z2521 113),Z7436,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z340,Z3800,Z340,Z340⟩,⟨Z1122,(R (R Z5138 u78 78) u96 96),Z1122,Z1122⟩,⟨Z1778,Z6825,Z1778,Z1778⟩,⟨(R u113 Z2712 113),Z7697,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4200,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1199,(R Z5368 u112 112),Z1199,Z1199⟩,⟨(R u104 Z2032 104),(R Z7063 u16 16),(R u104 Z2032 104),(R u104 Z2032 104)⟩,Z2992⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3436,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4763 u78 78) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u92 Z1387 92),(R Z5666 u96 96),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2308 45),(R Z7324 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3618,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 Z1029 92),(R Z4981 u96 96),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u62 Z1539 62),Z6458,(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨(R u113 Z2553 113),Z7493,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3854,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1143,(R (R Z5184 u78 78) u112 112),Z1143,Z1143⟩,⟨Z1852,Z6908,Z1852,Z1852⟩,⟨Z2779,Z7789,Z2779,Z2779⟩⟩,⟨⟨(R u107 Z558 107),(R Z4330 u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1226 u56 56),Z5432,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7137,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z933,(R Z4821 u112 112),Z933,Z933⟩,⟨(R u92 Z1453 92),(R Z5738 u112 112),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u45 Z2333 45),(R Z7349 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z267,Z3680,Z267,Z267⟩,⟨Z1072,(R Z5031 u112 112),Z1072,Z1072⟩,⟨Z1589,Z6739,Z1589,Z1589⟩,⟨(R u113 Z2613 113),Z7536,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4030 u112 112),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1160,(R Z5242 u112 112),Z1160,Z1160⟩,⟨Z1887,Z6938,Z1887,Z1887⟩,(R u127 Z2833 127)⟩,⟨⟨(R u92 Z611 92),(R Z4474 u96 96),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1278,(R Z5500 u112 112),Z1278,Z1278⟩,⟨Z2204,Z7190,Z2204,Z2204⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨Z139,Z3525,Z139,Z139⟩,⟨Z981,(R Z4878 u112 112),Z981,Z981⟩,⟨Z1490,(R Z5808 u112 112),Z1490,Z1490⟩,⟨(R u49 Z2496 49),Z7408,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3756,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1100,(R Z5079 u78 78),Z1100,Z1100⟩,⟨(R (R Z1646 u16 16) u28 28),Z6781,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨Z2663,Z7608,Z2663,Z2663⟩⟩,⟨⟨Z463,(R Z4136 u78 78),Z463,Z463⟩,⟨Z1181,(R Z5298 u112 112),Z1181,Z1181⟩,⟨(R u104 Z1984 104),Z7004,(R u104 Z1984 104),(R u104 Z1984 104)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z697 u16 16),(R Z4562 u96 96),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1316,(R (R Z5546 u96 96) u112 112),Z1316,Z1316⟩,⟨(R u107 Z2228 107),Z7240,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3388,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z825 u78 78) u112 112),(R Z4700 u112 112),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨(R u92 Z1349 92),Z5617,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2270 107),(R Z7307 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z187,Z3589,Z187,Z187⟩,⟨Z1016,(R Z4942 u96 96),Z1016,Z1016⟩,⟨Z1525,(R Z6250 u16 16),Z1525,Z1525⟩,⟨(R u49 Z2525 49),Z7454,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z348,Z3816,Z348,Z348⟩,⟨Z1127,(R (R Z5148 u78 78) u96 96),Z1127,Z1127⟩,⟨Z1784,Z6849,Z1784,Z1784⟩,⟨(R u113 Z2720 113),Z7710,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4214 u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1203,(R Z5375 u96 96),Z1203,Z1203⟩,⟨(R Z2048 u111 111),Z7068,(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R Z2997 u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3452,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z905,(R Z4774 u96 96),Z905,Z905⟩,⟨(R u92 Z1393 92),(R Z5682 u112 112),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2315 109),(R Z7329 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3633,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u92 Z1033 92),(R Z5002 u96 96),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),Z6499,(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2557 113),Z7504,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z382,Z3866,Z382,Z382⟩,⟨Z1147,(R Z5203 u112 112),Z1147,Z1147⟩,⟨(R Z1862 u40 40),(R Z6919 u16 16),(R Z1862 u40 40),(R Z1862 u40 40)⟩,(R Z2810 u56 56)⟩,⟨⟨(R Z587 u16 16),Z4376,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u120 Z1234 120),(R Z5449 u112 112),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7142,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u92 Z3082 92)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3496,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z944,(R Z4839 u96 96),Z944,Z944⟩,⟨(R (R u92 Z1460 92) u96 96),(R (R Z5756 u96 96) u112 112),(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7365 u16 16),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z272,Z3686,Z272,Z272⟩,⟨Z1083,(R Z5057 u78 78),Z1083,Z1083⟩,⟨Z1609,Z6755,Z1609,Z1609⟩,⟨Z2626,Z7564,Z2626,Z2626⟩⟩,⟨⟨(R u104 Z398 104),Z4056,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1164,Z5255,Z1164,Z1164⟩,⟨Z1939,Z6944,Z1939,Z1939⟩,(R u120 (R u104 Z2872 104) 120)⟩,⟨⟨(R u45 Z634 45),(R Z4496 u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1287,(R Z5516 u112 112),Z1287,Z1287⟩,⟨(R u43 Z2212 43),Z7195,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u64 (R u62 Z3174 62) 64)⟩⟩,⟨⟨⟨Z159,Z3542,Z159,Z159⟩,⟨Z985,(R Z4904 u78 78),Z985,Z985⟩,⟨Z1497,(R Z5844 u112 112),Z1497,Z1497⟩,⟨(R u113 Z2508 113),Z7415,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z307,Z3761,Z307,Z307⟩,⟨Z1104,(R Z5102 u78 78),Z1104,Z1104⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6789,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2668,Z7652,Z2668,Z2668⟩⟩,⟨⟨Z475,(R Z4148 u78 78),Z475,Z475⟩,⟨Z1186,(R Z5322 u112 112),Z1186,Z1186⟩,⟨Z1988,Z7012,Z1988,Z1988⟩,Z2956⟩,⟨⟨(R Z748 u16 16),(R (R Z4569 u96 96) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1326,(R Z5567 u112 112),Z1326,Z1326⟩,⟨(R u107 Z2233 107),Z7260,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3401,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),Z4745,(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨Z1353,(R Z5633 u112 112),Z1353,Z1353⟩,⟨(R u107 Z2277 107),(R Z7312 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z191,Z3595,Z191,Z191⟩,⟨(R u92 Z1020 92),(R Z4956 u96 96),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u62 Z1529 62),(R Z6274 u16 16),(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨(R u49 Z2529 49),Z7459,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z352,Z3823,Z352,Z352⟩,⟨Z1132,(R (R (R Z5152 u78 78) u96 96) u112 112),Z1132,Z1132⟩,⟨(R u107 Z1815 107),Z6854,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2734,Z7772,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z542 107),Z4232,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1209,Z5384,Z1209,Z1209⟩,⟨(R u120 (R u104 Z2085 104) 120),Z7079,(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,(R u107 Z3028 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3458,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z920,Z4788,Z920,Z920⟩,⟨Z1403,(R Z5708 u96 96),Z1403,Z1403⟩,⟨(R u109 Z2324 109),(R Z7335 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z247,Z3641,Z247,Z247⟩,⟨Z1044,(R Z5012 u96 96),Z1044,Z1044⟩,⟨Z1574,Z6586,Z1574,Z1574⟩,⟨(R u49 Z2576 49),Z7510,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u104 Z386 104),Z3875,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1152,Z5223,Z1152,Z1152⟩,⟨Z1873,(R Z6925 u16 16),Z1873,Z1873⟩,(R u127 (R u120 Z2818 120) 127)⟩,⟨⟨(R u92 Z594 92),Z4392,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u120 Z1243 120),(R Z5465 u96 96),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2177,(R Z7176 u16 16),Z2177,Z2177⟩,(R u92 Z3098 92)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3503,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z960,(R Z4859 u96 96),Z960,Z960⟩,⟨(R (R u92 Z1465 92) u96 96),(R Z5765 u96 96),(R (R u92 Z1465 92) u96 96),(R (R u92 Z1465 92) u96 96)⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R Z7379 u16 16),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩⟩,⟨⟨Z285,Z3710,Z285,Z285⟩,⟨Z1091,(R (R Z5063 u78 78) u96 96),Z1091,Z1091⟩,⟨(R u127 Z1614 127),(R Z6766 u16 16),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R Z2650 u56 56),Z7576,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4080,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1168,(R Z5268 u96 96),Z1168,Z1168⟩,⟨(R Z1964 u40 40),Z6963,(R Z1964 u40 40),(R Z1964 u40 40)⟩,(R u120 Z2879 120)⟩,⟨⟨(R u109 Z663 109),Z4524,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1304,Z5529,Z1304,Z1304⟩,⟨(R u43 Z2217 43),Z7204,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u127 Z3252 127)⟩⟩,⟨⟨⟨Z164,Z3551,Z164,Z164⟩,⟨Z990,(R Z4912 u78 78),Z990,Z990⟩,⟨Z1507,Z5993,Z1507,Z1507⟩,⟨(R u113 Z2512 113),Z7425,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z316,Z3765,Z316,Z316⟩,⟨Z1108,(R Z5108 u78 78),Z1108,Z1108⟩,⟨Z1754,Z6801,Z1754,Z1754⟩,⟨(R u120 Z2673 120),Z7657,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z489,(R (R Z4152 u78 78) u96 96),Z489,Z489⟩,⟨Z1190,Z5337,Z1190,Z1190⟩,⟨Z2012,Z7044,Z2012,Z2012⟩,(R u62 Z2965 62)⟩,⟨⟨Z755,(R Z4578 u96 96),Z755,Z755⟩,⟨(R Z1333 u28 28),Z5587,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u107 Z2240 107),Z7270,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3353,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z772 u111 111),(R Z4632 u112 112),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1339,Z5605,Z1339,Z1339⟩,⟨(R u43 Z2245 43),(R Z7296 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z176,Z3566,Z176,Z176⟩,⟨Z999,Z4926,Z999,Z999⟩,⟨Z1516,(R Z6106 u16 16),Z1516,Z1516⟩,⟨(R u113 Z2518 113),Z7431,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z331,Z3794,Z331,Z331⟩,⟨Z1113,(R Z5124 u78 78),Z1113,Z1113⟩,⟨Z1774,Z6820,Z1774,Z1774⟩,⟨(R u49 Z2688 49),Z7678,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4172 u78 78) u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1196,(R Z5353 u96 96),Z1196,Z1196⟩,⟨Z2022,(R Z7057 u16 16),Z2022,Z2022⟩,Z2986⟩⟩,⟨⟨⟨Z35,Z3432,Z35,Z35⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4757 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1382 u28 28),Z5660,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2301 45),(R Z7320 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3615,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 Z1026 92),Z4972,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u62 Z1535 62),Z6334,(R u62 Z1535 62),(R u62 Z1535 62)⟩,⟨(R u113 Z2550 113),Z7484,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z365,Z3847,Z365,Z365⟩,⟨Z1138,(R Z5169 u78 78),Z1138,Z1138⟩,⟨Z1833,Z6899,Z1833,Z1833⟩,⟨(R u120 Z2772 120),Z7779,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4294 u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1223 u56 56),(R Z5409 u112 112),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R (R u104 Z2097 104) u112 112),Z7098,(R (R u104 Z2097 104) u112 112),(R (R u104 Z2097 104) u112 112)⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3465,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z930,(R Z4808 u112 112),Z930,Z930⟩,⟨(R u92 Z1447 92),(R Z5714 u96 96),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u45 Z2330 45),(R Z7341 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z258,Z3656,Z258,Z258⟩,⟨Z1067,(R Z5018 u96 96),Z1067,Z1067⟩,⟨Z1583,(R Z6715 u16 16),Z1583,Z1583⟩,⟨(R u113 Z2603 113),Z7532,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z391,Z4008,Z391,Z391⟩,⟨Z1157,Z5235,Z1157,Z1157⟩,⟨(R u104 Z1881 104),Z6933,(R u104 Z1881 104),(R u104 Z1881 104)⟩,(R u127 Z2827 127)⟩,⟨⟨(R u92 Z607 92),(R Z4450 u112 112),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1266,(R Z5476 u112 112),Z1266,Z1266⟩,⟨Z2201,(R Z7184 u16 16),Z2201,Z2201⟩,(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3519,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z971,(R Z4865 u96 96),Z971,Z971⟩,⟨Z1487,(R Z5776 u96 96),Z1487,Z1487⟩,⟨(R u49 Z2490 49),Z7400,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z296,Z3733,Z296,Z296⟩,⟨Z1097,(R Z5070 u78 78),Z1097,Z1097⟩,⟨(R u64 Z1629 64),(R Z6775 u16 16),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u120 Z2660 120),Z7601,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4104 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1178,(R Z5274 u96 96),Z1178,Z1178⟩,⟨Z1979,Z6980,Z1979,Z1979⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z692 u16 16),(R Z4556 u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1313,(R Z5543 u96 96),Z1313,Z1313⟩,⟨(R u43 Z2224 43),Z7229,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3376,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z776 u111 111),(R Z4697 u112 112),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u92 Z1346 92),(R Z5611 u96 96),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u43 Z2250 43),(R Z7303 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z184,Z3574,Z184,Z184⟩,⟨Z1008,(R Z4932 u112 112),Z1008,Z1008⟩,⟨Z1522,(R Z6238 u16 16),Z1522,Z1522⟩,⟨Z2522,Z7440,Z2522,Z2522⟩⟩,⟨⟨Z343,Z3810,Z343,Z343⟩,⟨Z1123,(R Z5142 u78 78),Z1123,Z1123⟩,⟨Z1780,Z6830,Z1780,Z1780⟩,⟨(R u113 Z2714 113),Z7700,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z511 u78 78),Z4206,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1200,Z5370,Z1200,Z1200⟩,⟨Z2035,(R Z7064 u16 16),Z2035,Z2035⟩,(R Z2993 u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3437,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z883,(R Z4765 u78 78),Z883,Z883⟩,⟨(R u92 Z1388 92),(R (R Z5667 u96 96) u112 112),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2310 45),(R Z7325 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3619,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 Z1030 92),(R Z4986 u112 112),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1550,Z6474,Z1550,Z1550⟩,⟨(R u113 Z2554 113),Z7494,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3860,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1144,Z5194,Z1144,Z1144⟩,⟨Z1853,Z6910,Z1853,Z1853⟩,⟨(R Z2785 u126 126),Z7791,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z559,(R Z4350 u112 112),Z559,Z559⟩,⟨(R Z1227 u56 56),(R Z5433 u96 96),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7138,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3052⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3491,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z934,Z4823,Z934,Z934⟩,⟨(R u92 Z1454 92),Z5740,(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u45 Z2334 45),(R Z7351 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z268,Z3682,Z268,Z268⟩,⟨Z1076,(R Z5037 u112 112),Z1076,Z1076⟩,⟨(R Z1594 u63 63),(R Z6748 u16 16),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u113 Z2614 113),Z7537,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u104 Z395 104),(R Z4032 u112 112),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1161,Z5247,Z1161,Z1161⟩,⟨(R u45 Z1892 45),Z6939,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u120 Z2867 120)⟩,⟨⟨Z613,(R Z4476 u96 96),Z613,Z613⟩,⟨Z1279,Z5510,Z1279,Z1279⟩,⟨Z2205,Z7191,Z2205,Z2205⟩,(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨⟨Z141,Z3536,Z141,Z141⟩,⟨Z982,Z4886,Z982,Z982⟩,⟨Z1493,(R Z5823 u112 112),Z1493,Z1493⟩,⟨(R u49 Z2505 49),Z7409,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z300,Z3758,Z300,Z300⟩,⟨Z1101,(R (R Z5083 u78 78) u112 112),Z1101,Z1101⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6782,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u120 Z2665 120),Z7630,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z471,(R Z4142 u78 78),Z471,Z471⟩,⟨Z1182,Z5300,Z1182,Z1182⟩,⟨(R u104 Z1985 104),Z7005,(R u104 Z1985 104),(R u104 Z1985 104)⟩,(R u113 Z2937 113)⟩,⟨⟨Z724,(R Z4564 u96 96),Z724,Z724⟩,⟨Z1317,(R Z5548 u96 96),Z1317,Z1317⟩,⟨(R u107 Z2229 107),Z7244,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3392,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),Z4735,(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1350,Z5619,Z1350,Z1350⟩,⟨(R u107 Z2271 107),(R Z7308 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z188,Z3591,Z188,Z188⟩,⟨(R u92 Z1017 92),Z4946,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u62 Z1526 62),(R Z6257 u16 16),(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨(R u49 Z2526 49),Z7456,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z349,Z3817,Z349,Z349⟩,⟨Z1128,(R (R Z5149 u78 78) u96 96),Z1128,Z1128⟩,⟨(R u43 Z1789 43),Z6851,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2725 113),Z7728,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u43 Z528 43),(R Z4216 u96 96),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1204,(R Z5376 u96 96),Z1204,Z1204⟩,⟨(R u120 (R u104 Z2078 104) 120),Z7070,(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,(R Z2998 u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3454,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z906,(R Z4779 u112 112),Z906,Z906⟩,⟨(R u92 Z1394 92),(R Z5688 u112 112),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2316 109),(R Z7330 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3635,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 Z1035 92),Z5006,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),Z6574,(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2558 113),Z7505,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u104 Z383 104),Z3868,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1148,(R Z5212 u96 96),Z1148,Z1148⟩,⟨Z1866,(R Z6920 u16 16),Z1866,Z1866⟩,(R (R Z2811 u56 56) u63 63)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4382 u96 96),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u120 Z1237 120),(R Z5454 u96 96),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2155,(R Z7173 u16 16),Z2155,Z2155⟩,(R u92 Z3087 92)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z953,(R Z4844 u112 112),Z953,Z953⟩,⟨(R (R u92 Z1461 92) u96 96),(R Z5758 u96 96),(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,⟨(R u45 Z2338 45),(R Z7366 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z273,Z3688,Z273,Z273⟩,⟨Z1088,(R Z5059 u78 78),Z1088,Z1088⟩,⟨Z1610,Z6762,Z1610,Z1610⟩,⟨Z2628,Z7569,Z2628,Z2628⟩⟩,⟨⟨(R u104 Z399 104),Z4072,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨Z1165,(R Z5258 u96 96),Z1165,Z1165⟩,⟨Z1943,Z6950,Z1943,Z1943⟩,(R u120 Z2873 120)⟩,⟨⟨(R u109 Z657 109),(R Z4514 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1290,Z5521,Z1290,Z1290⟩,⟨(R u43 Z2213 43),Z7198,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u62 Z3176 62)⟩⟩,⟨⟨⟨Z160,Z3545,Z160,Z160⟩,⟨Z986,(R Z4905 u78 78),Z986,Z986⟩,⟨Z1503,(R Z5854 u112 112),Z1503,Z1503⟩,⟨(R u113 Z2509 113),Z7418,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z308,Z3762,Z308,Z308⟩,⟨Z1105,(R Z5104 u78 78),Z1105,Z1105⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6791,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2669,Z7653,Z2669,Z2669⟩⟩,⟨⟨Z478,(R (R Z4149 u78 78) u96 96),Z478,Z478⟩,⟨Z1187,(R Z5330 u96 96),Z1187,Z1187⟩,⟨Z1989,(R Z7037 u16 16),Z1989,Z1989⟩,(R u62 Z2958 62)⟩,⟨⟨(R Z749 u16 16),(R (R Z4570 u96 96) u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1327,Z5569,Z1327,Z1327⟩,⟨(R u107 Z2234 107),Z7261,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3412,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4746 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1358,(R Z5638 u112 112),Z1358,Z1358⟩,⟨(R u107 Z2278 107),(R Z7313 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z192,Z3606,Z192,Z192⟩,⟨Z1021,(R Z4961 u112 112),Z1021,Z1021⟩,⟨Z1531,(R Z6278 u16 16),Z1531,Z1531⟩,⟨(R u49 Z2530 49),Z7464,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z353,Z3824,Z353,Z353⟩,⟨Z1133,(R (R Z5154 u78 78) u96 96),Z1133,Z1133⟩,⟨(R u107 Z1818 107),Z6884,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u62 Z2754 62),Z7773,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4234 u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1212,(R Z5385 u112 112),Z1212,Z1212⟩,⟨(R u120 (R u104 Z2087 104) 120),Z7080,(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3460,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z921,(R Z4789 u96 96),Z921,Z921⟩,⟨Z1412,(R Z5709 u96 96),Z1412,Z1412⟩,⟨(R u109 Z2325 109),(R Z7336 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z249,Z3649,Z249,Z249⟩,⟨Z1045,(R Z5013 u96 96),Z1045,Z1045⟩,⟨Z1575,Z6587,Z1575,Z1575⟩,⟨(R u49 Z2579 49),Z7513,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z387,Z3876,Z387,Z387⟩,⟨Z1153,Z5224,Z1153,Z1153⟩,⟨(R u104 Z1875 104),(R Z6927 u16 16),(R u104 Z1875 104),(R u104 Z1875 104)⟩,(R u120 Z2820 120)⟩,⟨⟨(R u92 Z597 92),(R Z4402 u112 112),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u120 Z1246 120),(R Z5466 u96 96),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z2178,(R Z7177 u16 16),Z2178,Z2178⟩,(R Z3099 u128 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z962,(R Z4860 u96 96),Z962,Z962⟩,⟨Z1466,(R Z5768 u96 96),Z1466,Z1466⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7380 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z289,Z3713,Z289,Z289⟩,⟨Z1093,(R Z5064 u78 78),Z1093,Z1093⟩,⟨(R u127 Z1616 127),(R Z6767 u16 16),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R Z2651 u56 56),Z7579,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z429,(R Z4082 u96 96),Z429,Z429⟩,⟨Z1173,(R Z5269 u96 96),Z1173,Z1173⟩,⟨(R Z1965 u40 40),Z6967,(R Z1965 u40 40),(R Z1965 u40 40)⟩,(R u120 (R u104 Z2882 104) 120)⟩,⟨⟨(R u109 Z664 109),Z4532,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1305,(R Z5532 u96 96),Z1305,Z1305⟩,⟨(R u43 Z2218 43),Z7206,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩⟩,⟨⟨⟨Z165,Z3553,Z165,Z165⟩,⟨Z992,(R (R Z4916 u78 78) u112 112),Z992,Z992⟩,⟨Z1509,Z5994,Z1509,Z1509⟩,⟨(R u113 Z2513 113),Z7426,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z319,Z3767,Z319,Z319⟩,⟨Z1109,(R (R Z5110 u78 78) u112 112),Z1109,Z1109⟩,⟨Z1755,Z6802,Z1755,Z1755⟩,⟨Z2674,Z7658,Z2674,Z2674⟩⟩,⟨⟨Z495,(R Z4156 u78 78),Z495,Z495⟩,⟨Z1191,(R Z5342 u96 96),Z1191,Z1191⟩,⟨(R Z2017 u40 40),(R Z7053 u16 16),(R Z2017 u40 40),(R Z2017 u40 40)⟩,Z2970⟩,⟨⟨Z756,(R Z4580 u96 96),Z756,Z756⟩,⟨(R u92 Z1334 92),(R Z5588 u96 96),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R (R u107 Z2241 107) u111 111),Z7288,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3357,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z773 u111 111),(R Z4656 u112 112),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1342,(R Z5608 u96 96),Z1342,Z1342⟩,⟨(R u43 Z2246 43),(R Z7298 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z177,Z3569,Z177,Z177⟩,⟨Z1001,(R Z4927 u96 96),Z1001,Z1001⟩,⟨Z1518,(R Z6170 u16 16),Z1518,Z1518⟩,⟨(R u113 Z2519 113),Z7432,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z334,Z3795,Z334,Z334⟩,⟨Z1114,(R (R Z5128 u78 78) u96 96),Z1114,Z1114⟩,⟨Z1776,Z6821,Z1776,Z1776⟩,⟨(R u49 Z2694 49),Z7683,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4180 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1197,(R Z5358 u112 112),Z1197,Z1197⟩,⟨(R u104 Z2028 104),(R Z7059 u16 16),(R u104 Z2028 104),(R u104 Z2028 104)⟩,Z2987⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3433,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4758 u78 78) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1383 u28 28),(R Z5663 u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2305 45),(R Z7321 u16 16),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3616,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1027,(R Z4974 u112 112),Z1027,Z1027⟩,⟨(R u62 Z1537 62),Z6354,(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨(R u113 Z2551 113),Z7489,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3848,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1140,(R (R Z5173 u78 78) u112 112),Z1140,Z1140⟩,⟨Z1837,(R Z6901 u16 16),Z1837,Z1837⟩,⟨(R u120 Z2773 120),Z7787,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4296 u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1224 u56 56),(R Z5421 u96 96),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7109,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3467,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z931,(R Z4816 u96 96),Z931,Z931⟩,⟨(R u92 Z1448 92),(R Z5720 u112 112),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 Z2331 45),(R Z7344 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z261,Z3671,Z261,Z261⟩,⟨Z1070,Z5023,Z1070,Z1070⟩,⟨Z1584,Z6722,Z1584,Z1584⟩,⟨(R u113 Z2604 113),Z7534,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4010 u96 96),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1158,Z5236,Z1158,Z1158⟩,⟨(R u104 Z1882 104),Z6934,(R u104 Z1882 104),(R u104 Z1882 104)⟩,(R u127 Z2828 127)⟩,⟨⟨(R u92 Z608 92),(R Z4452 u112 112),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1267,(R Z5489 u112 112),Z1267,Z1267⟩,⟨Z2202,(R Z7186 u16 16),Z2202,Z2202⟩,(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3521,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z979,Z4870,Z979,Z979⟩,⟨Z1488,(R (R Z5780 u96 96) u112 112),Z1488,Z1488⟩,⟨(R u49 Z2491 49),Z7402,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3735,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1098,(R Z5074 u78 78),Z1098,Z1098⟩,⟨(R u64 Z1634 64),(R Z6777 u16 16),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u120 Z2661 120),Z7602,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z455,(R Z4122 u78 78),Z455,Z455⟩,⟨Z1179,(R Z5293 u112 112),Z1179,Z1179⟩,⟨(R u104 Z1981 104),Z7001,(R u104 Z1981 104),(R u104 Z1981 104)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z694 u16 16),(R Z4558 u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1314,(R Z5544 u96 96),Z1314,Z1314⟩,⟨(R u43 Z2225 43),Z7236,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3378,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z808,(R Z4698 u112 112),Z808,Z808⟩,⟨(R u92 Z1347 92),(R (R Z5612 u96 96) u112 112),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2251 43),(R Z7304 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z185,Z3575,Z185,Z185⟩,⟨(R Z1010 u28 28),Z4934,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R u62 Z1523 62),(R Z6242 u16 16),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u49 Z2523 49),Z7442,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z346,Z3811,Z346,Z346⟩,⟨Z1124,(R (R Z5143 u78 78) u112 112),Z1124,Z1124⟩,⟨Z1781,Z6837,Z1781,Z1781⟩,⟨(R u113 Z2718 113),Z7702,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z512,Z4208,Z512,Z512⟩,⟨Z1201,(R Z5373 u96 96),Z1201,Z1201⟩,⟨Z2038,(R Z7065 u16 16),Z2038,Z2038⟩,(R Z2994 u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3439,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z894,Z4768,Z894,Z894⟩,⟨(R u92 Z1390 92),(R Z5669 u96 96),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2311 45),(R Z7327 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3620,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1031,(R Z4992 u96 96),Z1031,Z1031⟩,⟨(R (R Z1567 u96 96) u126 126),Z6478,(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨(R u113 Z2555 113),Z7499,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z380,Z3861,Z380,Z380⟩,⟨Z1145,(R Z5198 u96 96),Z1145,Z1145⟩,⟨(R Z1858 u40 40),(R Z6917 u16 16),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2787,Z7792,Z2787,Z2787⟩⟩,⟨⟨Z565,(R Z4352 u112 112),Z565,Z565⟩,⟨(R u120 Z1231 120),(R Z5438 u112 112),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7140,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u64 Z3063 64)⟩⟩,⟨⟨⟨Z87,Z3493,Z87,Z87⟩,⟨Z936,(R Z4828 u96 96),Z936,Z936⟩,⟨(R u92 Z1455 92),(R Z5744 u112 112),(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7362 u16 16),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z269,Z3683,Z269,Z269⟩,⟨Z1077,(R Z5042 u112 112),Z1077,Z1077⟩,⟨(R Z1596 u63 63),Z6749,(R Z1596 u63 63),(R Z1596 u63 63)⟩,⟨(R u113 Z2616 113),Z7544,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z396,(R Z4052 u78 78),Z396,Z396⟩,⟨Z1162,(R Z5248 u96 96),Z1162,Z1162⟩,⟨(R u45 Z1904 45),Z6941,(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u120 (R u104 Z2869 104) 120)⟩,⟨⟨(R u45 Z622 45),Z4486,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1284,(R Z5511 u96 96),Z1284,Z1284⟩,⟨Z2206,Z7193,Z2206,Z2206⟩,(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨⟨Z148,Z3539,Z148,Z148⟩,⟨Z983,(R Z4889 u112 112),Z983,Z983⟩,⟨Z1494,(R Z5829 u112 112),Z1494,Z1494⟩,⟨(R u113 Z2506 113),Z7411,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z304,Z3759,Z304,Z304⟩,⟨Z1102,(R (R Z5092 u78 78) u96 96),Z1102,Z1102⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6784,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u120 Z2666 120),Z7634,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z472,(R Z4144 u78 78),Z472,Z472⟩,⟨Z1183,(R Z5304 u112 112),Z1183,Z1183⟩,⟨Z1986,Z7006,Z1986,Z1986⟩,Z2942⟩,⟨⟨(R Z746 u16 16),(R Z4566 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1324,(R Z5554 u112 112),Z1324,Z1324⟩,⟨(R u107 Z2230 107),Z7246,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3395,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),Z4737,(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨Z1351,(R Z5620 u112 112),Z1351,Z1351⟩,⟨(R u107 Z2272 107),(R Z7309 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z189,Z3593,Z189,Z189⟩,⟨Z1018,(R Z4947 u112 112),Z1018,Z1018⟩,⟨Z1527,(R Z6258 u16 16),Z1527,Z1527⟩,⟨(R u49 Z2527 49),Z7457,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z350,Z3818,Z350,Z350⟩,⟨Z1129,(R (R Z5150 u78 78) u96 96),Z1129,Z1129⟩,⟨(R u43 Z1793 43),Z6852,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2726 113),Z7769,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4220,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1206,(R (R Z5377 u96 96) u112 112),Z1206,Z1206⟩,⟨(R u120 (R u104 Z2081 104) 120),Z7071,(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,(R u43 Z3009 43)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3455,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z907,Z4781,Z907,Z907⟩,⟨(R u92 Z1395 92),(R Z5693 u112 112),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2317 109),(R Z7332 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3637,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1038,(R Z5007 u112 112),Z1038,Z1038⟩,⟨Z1572,Z6582,Z1572,Z1572⟩,⟨Z2574,Z7507,Z2574,Z2574⟩⟩,⟨⟨Z384,Z3873,Z384,Z384⟩,⟨Z1149,(R Z5217 u112 112),Z1149,Z1149⟩,⟨(R u104 Z1869 104),(R Z6923 u16 16),(R u104 Z1869 104),(R u104 Z1869 104)⟩,(R (R Z2812 u56 56) u63 63)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4384 u96 96),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1239,(R Z5459 u112 112),Z1239,Z1239⟩,⟨Z2175,(R Z7174 u16 16),Z2175,Z2175⟩,(R u92 Z3093 92)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3500,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z957,(R Z4849 u96 96),Z957,Z957⟩,⟨(R (R u92 Z1462 92) u96 96),(R Z5762 u96 96),(R (R u92 Z1462 92) u96 96),(R (R u92 Z1462 92) u96 96)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7367 u16 16),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z276,Z3707,Z276,Z276⟩,⟨Z1089,(R Z5061 u78 78),Z1089,Z1089⟩,⟨(R u127 Z1611 127),(R Z6764 u16 16),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨Z2648,Z7573,Z2648,Z2648⟩⟩,⟨⟨Z400,Z4076,Z400,Z400⟩,⟨Z1166,(R Z5263 u112 112),Z1166,Z1166⟩,⟨Z1949,Z6959,Z1949,Z1949⟩,(R u120 (R u104 Z2876 104) 120)⟩,⟨⟨(R u109 Z659 109),(R Z4516 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1301,(R Z5522 u96 96),Z1301,Z1301⟩,⟨(R u43 Z2214 43),Z7200,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u62 Z3183 62)⟩⟩,⟨⟨⟨Z161,Z3546,Z161,Z161⟩,⟨Z988,(R Z4908 u78 78),Z988,Z988⟩,⟨Z1504,Z5981,Z1504,Z1504⟩,⟨(R u113 Z2510 113),Z7419,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z309,Z3763,Z309,Z309⟩,⟨Z1106,(R (R Z5105 u78 78) u96 96),Z1106,Z1106⟩,⟨Z1731,Z6794,Z1731,Z1731⟩,⟨(R u120 Z2671 120),Z7655,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z483,(R (R Z4150 u78 78) u96 96),Z483,Z483⟩,⟨Z1188,Z5331,Z1188,Z1188⟩,⟨Z1994,Z7038,Z1994,Z1994⟩,(R u62 Z2959 62)⟩,⟨⟨Z750,(R (R Z4571 u96 96) u112 112),Z750,Z750⟩,⟨(R Z1329 u28 28),(R Z5572 u112 112),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u107 Z2238 107),Z7262,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3417,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4751 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1360,(R Z5644 u112 112),Z1360,Z1360⟩,⟨(R Z2294 u112 112),(R Z7316 u16 16),(R Z2294 u112 112),(R Z2294 u112 112)⟩⟩,⟨⟨Z193,Z3610,Z193,Z193⟩,⟨(R u92 Z1023 92),Z4968,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u62 Z1532 62),Z6302,(R u62 Z1532 62),(R u62 Z1532 62)⟩,⟨(R u49 Z2531 49),Z7466,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z354,Z3825,Z354,Z354⟩,⟨Z1135,(R (R Z5160 u78 78) u112 112),Z1135,Z1135⟩,⟨(R u107 Z1819 107),(R Z6885 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2757 u56 56),Z7774,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4236 u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1213,(R Z5392 u112 112),Z1213,Z1213⟩,⟨(R u104 Z2088 104),Z7084,(R u104 Z2088 104),(R u104 Z2088 104)⟩,(R u107 Z3033 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3462,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z922,Z4793,Z922,Z922⟩,⟨(R u92 Z1441 92),(R Z5710 u96 96),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 Z2326 109),(R Z7338 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z255,Z3652,Z255,Z255⟩,⟨Z1057,(R Z5014 u96 96),Z1057,Z1057⟩,⟨Z1577,Z6590,Z1577,Z1577⟩,⟨(R u49 Z2586 49),Z7514,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u104 Z388 104),Z3878,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1154,(R Z5225 u96 96),Z1154,Z1154⟩,⟨(R u104 Z1876 104),(R Z6928 u16 16),(R u104 Z1876 104),(R u104 Z1876 104)⟩,(R u127 (R u120 Z2821 120) 127)⟩,⟨⟨(R u92 Z599 92),(R Z4404 u112 112),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1248 u96 96),(R Z5467 u96 96),(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨Z2180,(R Z7179 u16 16),Z2180,Z2180⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3506,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z967,(R Z4861 u96 96),Z967,Z967⟩,⟨Z1467,(R (R Z5769 u96 96) u112 112),Z1467,Z1467⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7388 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z292,Z3715,Z292,Z292⟩,⟨Z1094,(R Z5066 u78 78),Z1094,Z1094⟩,⟨(R u127 Z1617 127),(R Z6770 u16 16),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R Z2653 u56 56),Z7597,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4084 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1175,(R Z5270 u96 96),Z1175,Z1175⟩,⟨(R u104 Z1970 104),Z6973,(R u104 Z1970 104),(R u104 Z1970 104)⟩,(R u120 (R u104 Z2885 104) 120)⟩,⟨⟨(R Z665 u78 78),(R Z4534 u112 112),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1306,(R Z5537 u112 112),Z1306,Z1306⟩,⟨(R u43 Z2221 43),Z7213,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩⟩,⟨⟨⟨Z172,Z3560,Z172,Z172⟩,⟨Z993,(R Z4918 u78 78),Z993,Z993⟩,⟨Z1513,Z6042,Z1513,Z1513⟩,⟨(R u113 Z2514 113),Z7427,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z320,Z3773,Z320,Z320⟩,⟨Z1110,(R Z5116 u78 78),Z1110,Z1110⟩,⟨Z1756,Z6804,Z1756,Z1756⟩,⟨Z2678,Z7663,Z2678,Z2678⟩⟩,⟨⟨Z500,(R (R Z4169 u78 78) u112 112),Z500,Z500⟩,⟨Z1192,Z5344,Z1192,Z1192⟩,⟨(R Z2018 u40 40),(R Z7054 u16 16),(R Z2018 u40 40),(R Z2018 u40 40)⟩,Z2975⟩,⟨⟨Z758,Z4592,Z758,Z758⟩,⟨(R u92 Z1335 92),(R Z5593 u112 112),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2242,(R Z7293 u16 16),Z2242,Z2242⟩,Z3337⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30740 ok30740)
