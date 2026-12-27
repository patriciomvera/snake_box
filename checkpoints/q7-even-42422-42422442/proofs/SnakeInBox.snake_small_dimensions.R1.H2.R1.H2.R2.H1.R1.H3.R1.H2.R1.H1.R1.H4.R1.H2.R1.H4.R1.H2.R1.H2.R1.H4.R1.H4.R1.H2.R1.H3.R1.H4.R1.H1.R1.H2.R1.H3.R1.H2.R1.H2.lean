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
private def s29802 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359091) (lf 1098992666072973372) (lf 57349)) (node (lf 129205167055019) (lf 6420241649148895789096) (lf 129205167055019) (lf 129205167055019)) (node (lf 8560262142083443753096) (lf 15033958520) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 130307833233580) (lf 1062927584633257998) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 109962438189190) (lf 954870334929666092) (lf 109962438189190) (lf 109962438189190)) (node (lf 3288719405) (lf 6862972516317008347180) (lf 3288719405) (lf 3288719405)) (node (lf 1728707) (lf 116009483075620) (lf 1728707) (lf 1728707)) (node (lf 112434676543674628493180980) (lf 801730897652367396) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10671546503) (lf 139651064529022) (lf 10671546503) (lf 10671546503)) (node (lf 135802102669491) (lf 95665833541678) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826971) (lf 1071984268823871592) (lf 1826971) (lf 1826971)) (node (lf 1148555360443678942) (lf 6789194546121779052586) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 6715398561535624495238) (lf 123156980547630) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140750441873584) (lf 1144030862041055284) (lf 140750441873584) (lf 140750441873584)) (node (lf 15906709733) (lf 828737102388068360) (lf 15906709733) (lf 15906709733)) (node (lf 3359035) (lf 8707800048277673082928) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204359) (lf 3473789) (lf 1062977062656868414) (lf 1204359)) (node (lf 59927477723173) (lf 783718702192640040) (lf 59927477723173) (lf 59927477723173)) (node (lf 130305886871749) (lf 1008922878454431820) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144045712696983758) (lf 9002749779680795328532) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1417349) (lf 107214061633582) (lf 1417349) (lf 1417349)) (node (lf 63225610018867) (lf 94566053478444) (lf 63225610018867) (lf 63225610018867)) (node (lf 9002984002601856041108) (lf 1004399485335765034) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783927) (lf 1062939679261163556) (lf 17114783927) (lf 17114783927))) (node (node (lf 12550660251) (lf 123159530725460) (lf 12550660251) (lf 12550660251)) (node (lf 3825639465) (lf 900815591307804718) (lf 3825639465) (lf 3825639465)) (node (lf 1810645) (lf 6789068426640514777096) (lf 1810645) (lf 1810645)) (node (lf 3252619) (lf 8560118005998136262698) (lf 3252619) (lf 3252619))) (node (node (lf 31339370061861) (lf 105565331374134) (lf 31339370061861) (lf 31339370061861)) (node (lf 125908377215173) (lf 7822320307239519846454) (lf 125908377215173) (lf 125908377215173)) (node (lf 6912794663) (lf 882780298319216648) (lf 6912794663) (lf 6912794663)) (node (lf 3342661) (lf 882803388063383602) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000343173) (lf 112163273556044) (lf 9445795929609149972560) (lf 10000343173)) (node (lf 61026184060971) (lf 1008906383363850280) (lf 61026184060971) (lf 61026184060971)) (node (lf 131405666967755) (lf 15033401464) (lf 131405666967755) (lf 131405666967755)) (node (lf 7315726417) (lf 1098959680723976212) (lf 7315726417) (lf 7315726417))) (node (node (lf 927837190347636870) (lf 10939727924) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 64325255864371) (lf 1008908582655574060) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728663) (lf 1004417077924724784) (lf 1728663) (lf 1728663)) (node (lf 17114816755) (lf 8781713118765142343716) (lf 17114816755) (lf 17114816755))) (node (node (lf 1400995) (lf 783718704742776872) (lf 1400995) (lf 1400995)) (node (lf 67624059232299) (lf 123157516566580) (lf 67624059232299) (lf 67624059232299)) (node (lf 942181) (lf 9445471630853560107016) (lf 942181) (lf 942181)) (node (lf 3178789) (lf 9445669807928862441514) (lf 3178789) (lf 3178789))) (node (node (lf 128104984289447) (lf 102265185599546) (lf 128104984289447) (lf 128104984289447)) (node (lf 1646665) (lf 100063880609846) (lf 1646665) (lf 1646665)) (node (lf 7047028777) (lf 9003074032256896827400) (lf 7047028777) (lf 7047028777)) (node (lf 3391829) (lf 1062950674377441336) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355786375) (lf 918841537642201128) (lf 13355786375) (lf 13355786375)) (node (lf 97318524510351) (lf 9371846801737359360040) (lf 97318524510351) (lf 97318524510351)) (node (lf 663631) (lf 1004417075240370184) (lf 663631) (lf 663631)) (node (lf 16577896691) (lf 765702100767555620) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 107215270133818) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 927836089292013612) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272265) (lf 129757338239036) (lf 15101272265) (lf 15101272265)) (node (lf 114852565098911132447113276) (lf 8560118003799113007142) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1026915284114751620) (lf 900814494077878316) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 68723570860077) (lf 954873077803057204) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925315) (lf 8707628889501600137224) (lf 1925315) (lf 1925315)) (node (lf 3162419) (lf 96761184485424) (lf 3162419) (lf 3162419))) (node (node (lf 8560081976655523119240) (lf 112160790216780) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455614601) (lf 123157785575482) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726091) (lf 8560054940210190172174) (lf 15906726091) (lf 15906726091)) (node (lf 3228003) (lf 9445831945212029468728) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 155655) (lf 3375481) (lf 1099005860212703292) (lf 155655)) (node (lf 8633913990596238000266) (lf 864785697729773608) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13758980235) (lf 139650862661752) (lf 13758980235) (lf 13758980235)) (node (lf 130307430383788) (lf 7674728318260832927758) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 2885902347) (lf 107213927415852) (lf 2885902347) (lf 2885902347)) (node (lf 401453) (lf 7822203208151649861676) (lf 401453) (lf 401453)) (node (lf 64327135043605) (lf 1044957720103157796) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706416615636) (lf 828752495416639524) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 466965) (lf 954875282128011340) (lf 466965) (lf 466965)) (node (lf 135801968418983) (lf 1008906383766503470) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056395) (lf 1153051261945249900) (lf 2056395) (lf 2056395)) (node (lf 8658083961) (lf 7674638261661448142890) (lf 8658083961) (lf 8658083961))) (node (node (lf 8486322024707295297670) (lf 100066161770548) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140750441873584) (lf 8322482228) (lf 140750441873584) (lf 140750441873584)) (node (lf 16443613413) (lf 8707691939896383438856) (lf 16443613413) (lf 16443613413)) (node (lf 3244349) (lf 8707908134668730171440) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1335435) (lf 3408255) (lf 1071986461069115454) (lf 1335435)) (node (lf 11611234469) (lf 837761893560385576) (lf 11611234469) (lf 11611234469)) (node (lf 14027432133) (lf 112158508515404) (lf 14027432133) (lf 14027432133)) (node (lf 1144045712428351662) (lf 792714902304587796) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1171471) (lf 102265520603188) (lf 1171471) (lf 1171471)) (node (lf 92487031319405306755432466) (lf 7379517379178834346028) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 729111) (lf 122606955495466) (lf 729111) (lf 729111)) (node (lf 66528306077753) (lf 1044925280483262500) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1810581) (lf 1144030866671910996) (lf 1810581) (lf 1810581)) (node (lf 11511308765289750364200) (lf 927837189072076846) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1843423) (lf 6125057697579801018376) (lf 1843423) (lf 1843423)) (node (lf 3514795) (lf 882798990016872490) (lf 3514795) (lf 3514795))) (node (node (lf 57728185999397) (lf 954863187164561462) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172896167502018) (lf 7822338321638029361206) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 1071931485487349768) (lf 15638257831) (lf 15638257831)) (node (lf 3457353) (lf 1153019369732145202) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1351813) (lf 15033983134) (lf 9003074085033454960744) (lf 1351813)) (node (lf 34637904994319) (lf 7822257249148155150376) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405532717255) (lf 1004392885984198664) (lf 131405532717255) (lf 131405532717255)) (node (lf 7315529777) (lf 9445831925420820168724) (lf 7315529777) (lf 7315529777))) (node (node (lf 3288457225) (lf 139648916504628) (lf 3288457225) (lf 3288457225)) (node (lf 29140480991253) (lf 900825490133680172) (lf 29140480991253) (lf 29140480991253)) (node (lf 1630359) (lf 1062972119417978928) (lf 1630359) (lf 1630359)) (node (lf 16846250171) (lf 9445831934216913190948) (lf 16846250171) (lf 16846250171))) (node (node (lf 55528894308389) (lf 900812295054622760) (lf 55528894308389) (lf 55528894308389)) (node (lf 94905178124558541550665754) (lf 105565598990388) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 747672308961034248) (lf 942187) (lf 942187)) (node (lf 3309861) (lf 9445777894319919530026) (lf 3309861) (lf 3309861))) (node (node (lf 101716705222821) (lf 113262583857230) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729796874309) (lf 105565599531066) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108541542600) (lf 6272631653468280750094) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539285) (lf 1062950674377457720) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11208417415) (lf 107213658980392) (lf 11208417415) (lf 11208417415)) (node (lf 131403519221903) (lf 927833890537193512) (lf 131403519221903) (lf 131403519221903)) (node (lf 663625) (lf 950349690858405902) (lf 663625) (lf 663625)) (node (lf 16846315699) (lf 8781415881189735350308) (lf 16846315699) (lf 16846315699))) (node (node (lf 7748434236364146507923) (lf 102265521111098) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 954857687056285740) (lf 1499191) (lf 1499191)) (node (lf 1007709) (lf 140751649374268) (lf 1007709) (lf 1007709)) (node (lf 115457138711704186634747998) (lf 936839987327369254) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 88859811120685952419553314) (lf 123156846329900) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1423205656064114732) (lf 927853678659469364) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1597603) (lf 792708305234821128) (lf 1597603) (lf 1597603)) (node (lf 3375413) (lf 1062946276330930224) (lf 3375413) (lf 3375413))) (node (node (lf 1400875) (lf 113260301877326) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 1144016568390221882) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943787) (lf 7674638246268285353998) (lf 16040943787) (lf 16040943787)) (node (lf 3309929) (lf 130849266188348) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548883) (lf 3473785) (lf 1153051255569743932) (lf 548883)) (node (lf 33538393350187) (lf 774711503206318120) (lf 33538393350187) (lf 33538393350187)) (node (lf 59928551710789) (lf 918844283200045128) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449731119) (lf 9445669792535699652622) (lf 7449731119) (lf 7449731119))) (node (node (lf 1400971) (lf 1144021519279570988) (lf 1400971) (lf 1400971)) (node (lf 106114751783081) (lf 9371729710346070769708) (lf 106114751783081) (lf 106114751783081)) (node (lf 102762974708232082422267924) (lf 1153044111160246308) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147507) (lf 8707691955289546227748) (lf 8121147507) (lf 8121147507))) (node (node (lf 10330573028832359645192) (lf 112163273277516) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 1107986675685179542) (lf 1008908582789791790) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1810525) (lf 6272532570977943535624) (lf 1810525) (lf 1810525)) (node (lf 17249059008) (lf 9002803834970951778346) (lf 17249059008) (lf 17249059008))) (node (node (lf 22542605918217) (lf 112160789856308) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 7600896327959819272246) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 74770951929864) (lf 16443547813) (lf 16443547813)) (node (lf 3244351) (lf 9003074054247129382960) (lf 3244351) (lf 3244351)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 8707908145663846449220) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 927833887449972776) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832738501) (lf 1144027563506466894) (lf 14832738501) (lf 14832738501)) (node (lf 7449976881) (lf 801722101559345172) (lf 7449976881) (lf 7449976881))) (node (node (lf 113810124955787) (lf 109964249595956) (lf 113810124955787) (lf 113810124955787)) (node (lf 837769598262853778) (lf 1008906383632285740) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038938879508502) (lf 1044951123436044330) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 113643749955258445950812216) (lf 9445615761434799013924) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 122056462221454) (lf 139653010710654) (lf 122056462221454) (lf 122056462221454)) (node (lf 12886417590) (lf 1144037462332391470) (lf 12886417590) (lf 12886417590)) (node (lf 141302345474257) (lf 6789140484234552836104) (lf 141302345474257) (lf 141302345474257)) (node (lf 3457297) (lf 1071950177185005610) (lf 3457297) (lf 3457297))) (node (node (lf 57727649128457) (lf 1144014371514466358) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670172895966150788) (lf 9371873831031705026614) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 8707800026287440527368) (lf 15503777959) (lf 15503777959)) (node (lf 3440973) (lf 9002893911361545863218) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13221798021) (lf 92362466721827) (lf 9445831971600308535400) (lf 13221798021)) (node (lf 34637770743823) (lf 9371783751342576058408) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781650092566125297806) (lf 950360685572194312) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8657707057) (lf 747687702123823140) (lf 8657707057) (lf 8657707057))) (node (node (lf 5436219407) (lf 954870335600754742) (lf 5436219407) (lf 5436219407)) (node (lf 33538930286613) (lf 123158188621868) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973385289) (lf 1098976173398679602) (lf 5973385289) (lf 5973385289)) (node (lf 70926889558077) (lf 8707628905994274553894) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 88255274414891845003001860) (lf 123156577894440) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 102816283967642) (lf 112163071557684) (lf 102816283967642) (lf 102816283967642)) (node (lf 1990885) (lf 8707610875103090622472) (lf 1990885) (lf 1990885)) (node (lf 3227943) (lf 6789203556619568693296) (lf 3227943) (lf 3227943))) (node (node (lf 128105521160357) (lf 12886196348) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485877828) (lf 918836586887086138) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108541313192) (lf 8560027918612425900046) (lf 128108541313192) (lf 128108541313192)) (node (lf 3359067) (lf 9445669815625443835960) (lf 3359067) (lf 3359067)))) (node (node (node (lf 335881) (lf 878297596391964716) (lf 335881) (lf 335881)) (node (lf 131403384938639) (lf 123156577583144) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085556937) (lf 1062965520066510862) (lf 123709085556937) (lf 123709085556937)) (node (lf 66528306159669) (lf 7231916400593078714404) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10182981059645083369476) (lf 109964250579016) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339772698647) (lf 1144037462198173740) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608356753915930) (lf 129756532932670) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358985975) (lf 1153012772662378534) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 100617059377319) (lf 95668115243054) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216705591) (lf 112158508154932) (lf 69823216705591) (lf 69823216705591)) (node (lf 7852597349) (lf 8707655911099364409352) (lf 7852597349) (lf 7852597349)) (node (lf 3359031) (lf 1044931877553029168) (lf 3359031) (lf 3359031))) (node (node (lf 90068884478223274941366282) (lf 116558836760660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311039013001) (lf 112163071918156) (lf 119311039013001) (lf 119311039013001)) (node (lf 8389501005) (lf 9445525677347623534606) (lf 8389501005) (lf 8389501005)) (node (lf 3342701) (lf 1044942872669356092) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 936856480001851454) (lf 1204357)) (node (lf 59927477723179) (lf 6862972514117985091624) (lf 59927477723179) (lf 59927477723179)) (node (lf 12249124497688531386436) (lf 109959485259848) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 140203773485231) (lf 6567779561946705330196) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11476885643) (lf 918841538044854318) (lf 11476885643) (lf 11476885643)) (node (lf 105564995961000) (lf 900814488306352172) (lf 105564995961000) (lf 105564995961000)) (node (lf 134704470204565) (lf 950373881725190182) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800631) (lf 90164114718756) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269899) (lf 123159128334414) (lf 1269899) (lf 1269899)) (node (lf 66524279136309) (lf 123158188638254) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305045) (lf 7674485120582419595272) (lf 15101305045) (lf 15101305045)) (node (lf 17248813248) (lf 828755793951522858) (lf 17248813248) (lf 17248813248))) (node (node (lf 57727649128487) (lf 10604183604) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115941660810297348) (lf 9371783759039157452854) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 1062924286098374664) (lf 7449944167) (lf 7449944167)) (node (lf 3178821) (lf 828760191998033970) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 12886237342) (lf 8707908152260916215888) (lf 2483200005)) (node (lf 1433647) (lf 92367298658344) (lf 1433647) (lf 1433647)) (node (lf 61028331806735) (lf 1144037464882528340) (lf 61028331806735) (lf 61028331806735)) (node (lf 8657952849) (lf 9002839851673342902292) (lf 8657952849) (lf 8657952849))) (node (node (lf 113811198697607) (lf 113262784528436) (lf 113811198697607) (lf 113811198697607)) (node (lf 8929061901273685835922) (lf 7379535393577343860780) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023641) (lf 1153037514493132842) (lf 2023641) (lf 2023641)) (node (lf 2056315) (lf 9445669804630327558180) (lf 2056315) (lf 2056315))) (node (node (lf 352291) (lf 139651063988344) (lf 352291) (lf 352291)) (node (lf 34638710399027) (lf 900819985864507444) (lf 34638710399027) (lf 34638710399027)) (node (lf 1153045214564942040) (lf 8560027915313891016712) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408153) (lf 7674728333653995716650) (lf 3408153) (lf 3408153))) (node (node (lf 92919941079177) (lf 927843788423544890) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503794375) (lf 9371900852629469298742) (lf 15503794375) (lf 15503794375)) (node (lf 7047274569) (lf 8707908112678497615880) (lf 7047274569) (lf 7047274569)) (node (lf 3440975) (lf 101159230996536) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4765048839) (lf 837761900606865448) (lf 9445831974898843418734) (lf 4765048839)) (node (lf 61027123585063) (lf 105564391571496) (lf 61027123585063) (lf 61027123585063)) (node (lf 5436465229) (lf 122604673794056) (lf 5436465229) (lf 5436465229)) (node (lf 13577380158383141290032) (lf 8707610890496253411364) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 663601) (lf 107214598504502) (lf 663601) (lf 663601)) (node (lf 64325255864341) (lf 9371846803936382615596) (lf 64325255864341) (lf 64325255864341)) (node (lf 729161) (lf 1071972722139840568) (lf 729161) (lf 729161)) (node (lf 114852675792889672658419804) (lf 8707655927592038826022) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 774711505958748292) (lf 783720903766032428) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1126002723126591642) (lf 12885884980) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990887) (lf 765686707604766728) (lf 1990887) (lf 1990887)) (node (lf 3195179) (lf 7674674293757002055728) (lf 3195179) (lf 3195179))) (node (node (lf 128104984289417) (lf 109961766993992) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455614661) (lf 954865383637680186) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742763) (lf 6494019603950962294798) (lf 7315742763) (lf 7315742763)) (node (lf 3490139) (lf 9445777902016500924472) (lf 3490139) (lf 3490139)))) (node (node (node (lf 110512261111941) (lf 918841537910636588) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071953480082866318) (lf 1144006672785539112) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 123159329734856) (lf 950352990869733412) (lf 123159329734856) (lf 123159329734856)) (node (lf 66528305913909) (lf 8781442902787499622436) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1237015) (lf 116561320345684) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 819750793317351470) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056413) (lf 1044951125986181200) (lf 2056413) (lf 2056413)) (node (lf 9445881521099734106334) (lf 8707800042780114944038) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 100617059360903) (lf 900815593589506094) (lf 100617059360903) (lf 100617059360903)) (node (lf 11732696719070832541742) (lf 1144027563506122804) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 7315693605) (lf 801715504489578504) (lf 7315693605) (lf 7315693605)) (node (lf 3522871) (lf 7674728336952530599984) (lf 3522871) (lf 3522871))) (node (node (lf 129204361732267) (lf 139653010407550) (lf 129204361732267) (lf 129204361732267)) (node (lf 7969930299079227113608) (lf 123159530963028) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 110016824868412175078228012) (lf 78069486813198) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3441009) (lf 1153029265336860732) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 90117) (lf 3277173) (lf 1153035862406725692) (lf 90117)) (node (lf 6862972516324592599178) (lf 774711498374479912) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302231115) (lf 15033958524) (lf 5302231115) (lf 5302231115)) (node (lf 1067481769849749676) (lf 1071934784022216718) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 109962438189188) (lf 123156846370860) (lf 109962438189188) (lf 109962438189188)) (node (lf 3288719401) (lf 7379481350381815316524) (lf 3288719401) (lf 3288719401)) (node (lf 1990867) (lf 122606552842276) (lf 1990867) (lf 1990867)) (node (lf 134706416615636) (lf 801730897786585124) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12282224791) (lf 954873085252239432) (lf 12282224791) (lf 12282224791)) (node (lf 101717107859607) (lf 1144009971319865390) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728715) (lf 1071986467847127148) (lf 1728715) (lf 1728715)) (node (lf 2105473) (lf 792726996932493354) (lf 2105473) (lf 2105473))) (node (node (lf 8486322024707362447522) (lf 95668115800110) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 17181450424) (lf 15033368628) (lf 17181450424) (lf 17181450424)) (node (lf 16443580645) (lf 7231952413996934955016) (lf 16443580645) (lf 16443580645)) (node (lf 3391803) (lf 8781587024572645507120) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335431) (lf 3506557) (lf 1071984262045827134) (lf 1335431)) (node (lf 97318390292645) (lf 783718702461075496) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980293) (lf 954875279242330188) (lf 13758980293) (lf 13758980293)) (node (lf 1144045712696983726) (lf 9445471637450629873684) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1679493) (lf 95668451377198) (lf 1679493) (lf 1679493)) (node (lf 92484965266054652776169490) (lf 94566321913900) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9003002017000365523092) (lf 950357389318963242) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 1071946878650122276) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 123159530987604) (lf 12550627475) (lf 12550627475)) (node (lf 66524279119913) (lf 918829989548884014) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810637) (lf 666607515668217864) (lf 1810637) (lf 1810637)) (node (lf 3318163) (lf 8707691958588081111082) (lf 3318163) (lf 3318163))) (node (node (lf 26940786647049) (lf 900819991636017206) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111478853765) (lf 1008916279908171830) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040927463) (lf 936823494652968968) (lf 16040927463) (lf 16040927463)) (node (lf 3375433) (lf 1044932977064640562) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11074084997) (lf 116561320067156) (lf 9445804936808404729936) (lf 11074084997)) (node (lf 34637904994343) (lf 819747499211669544) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858300559) (lf 139653010145400) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315726385) (lf 1153002877057728532) (lf 7315726385) (lf 7315726385))) (node (node (lf 927837191354310794) (lf 13087211572) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 33538661834789) (lf 837764096744439852) (lf 33538661834789) (lf 33538661834789)) (node (lf 1827015) (lf 1044951123838697520) (lf 1827015) (lf 1827015)) (node (lf 17114816747) (lf 9003074047650059616292) (lf 17114816747) (lf 17114816747))) (node (node (lf 1466531) (lf 92369580359720) (lf 1466531) (lf 1466531)) (node (lf 34638576115755) (lf 100063611633716) (lf 34638576115755) (lf 34638576115755)) (node (lf 876647) (lf 6272640657369000624136) (lf 876647) (lf 876647)) (node (lf 3195173) (lf 8707908131370195288106) (lf 3195173) (lf 3195173))) (node (node (lf 101716168335497) (lf 1144016570537721914) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259987013) (lf 1144014369366933558) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 9445795890026731372552) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424597) (lf 1071957873766400056) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10134610055) (lf 954870334661230632) (lf 10134610055) (lf 10134610055)) (node (lf 131403519221931) (lf 1008918477991936040) (lf 131403519221931) (lf 131403519221931)) (node (lf 5436448841) (lf 1044957718224109576) (lf 5436448841) (lf 5436448841)) (node (lf 16846332147) (lf 7674611236765148987428) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013707411) (lf 927848738104918074) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 927836089560449068) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 778333) (lf 130856044576828) (lf 778333) (lf 778333)) (node (lf 114852675792886373586534460) (lf 8707691956389057855526) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1368103) (lf 918828892587393068) (lf 1368103) (lf 1368103)) (node (lf 68723570810925) (lf 109959216431156) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925283) (lf 8781415865796572561416) (lf 1925283) (lf 1925283)) (node (lf 3195187) (lf 882802288551755824) (lf 3195187) (lf 3195187))) (node (node (lf 8560118005452542083208) (lf 112160790249548) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147913) (lf 1144037463137697850) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 8707628892800135020558) (lf 15906726059) (lf 15906726059)) (node (lf 3309923) (lf 114354578505788) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 548871) (lf 3408249) (lf 1153049056546455612) (lf 548871)) (node (lf 8633913991695749628042) (lf 7600833269868454576168) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893197963) (lf 139650862661756) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 8560226076996030562318) (lf 1957999) (lf 1957999))) (node (node (lf 5033517067) (lf 94568939749420) (lf 5033517067) (lf 5033517067)) (node (lf 401449) (lf 1008901985585709100) (lf 401449) (lf 401449)) (node (lf 102762974726248130400632900) (lf 1062965521542905892) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706416615636) (lf 828752495550857252) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 729109) (lf 954875284275494988) (lf 729109) (lf 729109)) (node (lf 828762948696850582) (lf 819750798014988334) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1663131) (lf 1099009165123027054) (lf 1663131) (lf 1663131)) (node (lf 8658067577) (lf 8560081977201117233194) (lf 8658067577) (lf 8658067577))) (node (node (lf 1384489) (lf 102265185058868) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 139646433427508) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 8781478916191355863048) (lf 15906676933) (lf 15906676933)) (node (lf 3277117) (lf 8781695110963702595632) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1597579) (lf 3441023) (lf 8707800059272789360708) (lf 1597579)) (node (lf 130303739125925) (lf 105564390981672) (lf 130303739125925) (lf 130303739125925)) (node (lf 14832771277) (lf 1144026463994839116) (lf 14832771277) (lf 14832771277)) (node (lf 7449976937) (lf 7674638249566820237332) (lf 7449976937) (lf 7449976937))) (node (node (lf 3154239499) (lf 12886237236) (lf 3154239499) (lf 3154239499)) (node (lf 102816619585683) (lf 7527091331768779194412) (lf 102816619585683) (lf 102816619585683)) (node (lf 974919) (lf 116009885745194) (lf 974919) (lf 974919)) (node (lf 70926621024313) (lf 1062939679261179940) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14765211796) (lf 15033720952) (lf 14765211796) (lf 14765211796)) (node (lf 106115288719529) (lf 9371900848231422787630) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827023) (lf 6272631650169745866760) (lf 1827023) (lf 1827023)) (node (lf 3547567) (lf 936842186350624810) (lf 3547567) (lf 3547567))) (node (node (lf 57727112224777) (lf 123157517418550) (lf 57727112224777) (lf 57727112224777)) (node (lf 7822338331541218279556) (lf 918834387863830582) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577847527) (lf 7674728314962298044424) (lf 16577847527) (lf 16577847527)) (node (lf 3490121) (lf 1062947375842574386) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1613957) (lf 13087522936) (lf 9445795942803289505896) (lf 1613957)) (node (lf 34637770743847) (lf 1008908582387138600) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405532717199) (lf 950352988990685192) (lf 131405532717199) (lf 131405532717199)) (node (lf 8657903697) (lf 6272640672762163413028) (lf 8657903697) (lf 8657903697))) (node (node (lf 5435940873) (lf 139651063988276) (lf 5435940873) (lf 5435940873)) (node (lf 64324987412517) (lf 918839888643194924) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023575) (lf 1071972721602969648) (lf 2023575) (lf 2023575)) (node (lf 1144052310303654074) (lf 6789167522324991524902) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 88253503491431971867082756) (lf 918826693564137512) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 94905178115550791936065562) (lf 954865381221548084) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 106994141370981130044981282) (lf 747672309095251976) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326245) (lf 8781713122063677227050) (lf 3326245) (lf 3326245))) (node (node (lf 97318121808009) (lf 116561118740564) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120437257) (lf 900822188377571386) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541542568) (lf 6789140487533087719438) (lf 128108541542568) (lf 128108541542568)) (node (lf 3359063) (lf 8707746009480191049784) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13356032135) (lf 107213659013160) (lf 13356032135) (lf 13356032135)) (node (lf 96218744414351) (lf 9371873823335123632168) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858317001) (lf 950352989393338382) (lf 114912858317001) (lf 114912858317001)) (node (lf 9224480056519836713138) (lf 9445498667844487168036) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 107214866939962) (lf 1220629) (lf 1220629)) (node (lf 34638441930803) (lf 9371900847131911159852) (lf 34638441930803) (lf 34638441930803)) (node (lf 761883) (lf 140746079068220) (lf 761883) (lf 761883)) (node (lf 115457138711704186634616894) (lf 1044926379994873894) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 88859811084653856798556166) (lf 94568604172332) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11658900734477227950124) (lf 954875276826345524) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 8929278100447367282850) (lf 7231916385199915925512) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391797) (lf 1071953475719888944) (lf 3391797) (lf 3391797))) (node (node (lf 58827831877675) (lf 1144027565653999694) (lf 58827831877675) (lf 58827831877675)) (node (lf 128107668906181) (lf 123158725656648) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846250155) (lf 8560081961807954444302) (lf 16846250155) (lf 16846250155)) (node (lf 3342697) (lf 134148203724860) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 1099009158747635772) (lf 77978150488493595035746308)) (node (lf 59926672416811) (lf 9371720700947792756776) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928820162629) (lf 918844283468480584) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438324303) (lf 8707908115977032499214) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1663115) (lf 837765199141748782) (lf 1663115) (lf 1663115)) (node (lf 106114751766697) (lf 819749693805723692) (lf 106114751766697) (lf 106114751766697)) (node (lf 102762974726246480931749908) (lf 950352991003951142) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523817079) (lf 8781478931584518651940) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269787) (lf 1144026466477916236) (lf 1269787) (lf 1269787)) (node (lf 1107986125593821334) (lf 9371783754641110941742) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241820749) (lf 6789041405042750504968) (lf 6241820749) (lf 6241820749)) (node (lf 141304291655872) (lf 9445525692740786323498) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 57727112241189) (lf 113260301500468) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 7822257256844736544822) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 882780298319200264) (lf 15369543845) (lf 15369543845)) (node (lf 3277119) (lf 9445795912016963928112) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1089541) (lf 94568940027948) (lf 9003056050843736145988) (lf 1089541)) (node (lf 15906250925) (lf 954855485616848936) (lf 15906250925) (lf 15906250925)) (node (lf 15906480325) (lf 1144027563506499662) (lf 15906480325) (lf 15906480325)) (node (lf 8657952873) (lf 9002812830075578630164) (lf 8657952873) (lf 8657952873))) (node (node (lf 113811198697611) (lf 112161125400628) (lf 113811198697611) (lf 113811198697611)) (node (lf 1089973376620322978) (lf 819749698234925100) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1777875) (lf 1062965521945559082) (lf 1777875) (lf 1777875)) (node (lf 113643491687329514818043960) (lf 8560226089090658467876) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 999886538786652302) (lf 10939760760) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12416630952) (lf 1144009971320422446) (lf 12416630952) (lf 12416630952)) (node (lf 141302345441489) (lf 738665109706276872) (lf 141302345441489) (lf 141302345441489)) (node (lf 3277077) (lf 1098971775351881770) (lf 3277077) (lf 3277077))) (node (node (lf 57728185999369) (lf 105565599809594) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630279) (lf 1008922876978036790) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 8781587002582412951560) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457357) (lf 8560226096787239862322) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1105927) (lf 92369915904040) (lf 9003083094431732973676) (lf 1105927)) (node (lf 61027123585067) (lf 954868685393788968) (lf 61027123585067) (lf 61027123585067)) (node (lf 8781650092566125265038) (lf 828737104602660872) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577380159482921549904) (lf 747687702258040868) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 401417) (lf 123157517459510) (lf 401417) (lf 401417)) (node (lf 64325524332597) (lf 105564659974188) (lf 64325524332597) (lf 64325524332597)) (node (lf 8120901717) (lf 101160640282680) (lf 8120901717) (lf 8120901717)) (node (lf 70926889492541) (lf 792724797909237798) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 88255274414894044026257412) (lf 92369580916776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 137451504287914) (lf 113262583201844) (lf 137451504287914) (lf 137451504287914)) (node (lf 1876163) (lf 6494019600652427411464) (lf 1876163) (lf 1876163)) (node (lf 3260711) (lf 801737494722134064) (lf 3260711) (lf 3260711))) (node (node (lf 128104447385737) (lf 139650862923902) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135164195684672269221896) (lf 927843785873408058) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108407095464) (lf 8707601871202370748430) (lf 128108407095464) (lf 128108407095464)) (node (lf 3391835) (lf 8707908139066776682552) (lf 3391835) (lf 3391835)))) (node (node (node (lf 598025) (lf 900814494413422636) (lf 598025) (lf 598025)) (node (lf 792729753094504590) (lf 123156577615912) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 114912791199944) (lf 950352989795991572) (lf 114912791199944) (lf 114912791199944)) (node (lf 64329148440629) (lf 7674638258362913259556) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 14295408787) (lf 112163072270412) (lf 14295408787) (lf 14295408787)) (node (lf 65424767508519) (lf 94566322470956) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827037) (lf 130856044576830) (lf 1827037) (lf 1827037)) (node (lf 141304358985967) (lf 1044926379994890278) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 96218610196615) (lf 819750800296689710) (lf 96218610196615) (lf 96218610196615)) (node (lf 69823216705583) (lf 1144026463994478644) (lf 69823216705583) (lf 69823216705583)) (node (lf 7047258181) (lf 9002803816279254106120) (lf 7047258181) (lf 7047258181)) (node (lf 3408183) (lf 1062946276330946608) (lf 3408183) (lf 3408183))) (node (node (lf 90068884532266470469812234) (lf 1144030864188883028) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107132035209) (lf 112163071950924) (lf 128107132035209) (lf 128107132035209)) (node (lf 8389500973) (lf 801718803024461838) (lf 8389500973) (lf 8389500973)) (node (lf 3285391) (lf 1062957271447273532) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1044942872669356094) (lf 1335429)) (node (lf 33538393350181) (lf 864786797241417768) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124504285802504266) (lf 1144024264971616328) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 140203773452495) (lf 6789140490831622602772) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13624500363) (lf 954870335063883822) (lf 13624500363) (lf 13624500363)) (node (lf 105564995944616) (lf 918828887084269612) (lf 105564995944616) (lf 105564995944616)) (node (lf 9003002018649834406084) (lf 1004417077253636134) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783987) (lf 882795691481989156) (lf 17114783987) (lf 17114783987))) (node (node (lf 1532059) (lf 113262784872526) (lf 1532059) (lf 1532059)) (node (lf 3825655849) (lf 105564794191918) (lf 3825655849) (lf 3825655849)) (node (lf 15101305037) (lf 8781289765007005958152) (lf 15101305037) (lf 15101305037)) (node (lf 3187075) (lf 828755794085740586) (lf 3187075) (lf 3187075))) (node (node (lf 31338833174537) (lf 10604216372) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115943859833552900) (lf 927847088569040950) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 1071931485487333384) (lf 7047274535) (lf 7047274535)) (node (lf 3195205) (lf 828760192132251698) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 12886196291) (lf 8781695128555888640080) (lf 4630683653)) (node (lf 26941189349415) (lf 1144006672784982056) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929465414) (lf 116556555026516) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8657952817) (lf 81368021696532) (lf 8657952817) (lf 8657952817))) (node (node (lf 113811198828687) (lf 116561319460916) (lf 113811198828687) (lf 113811198828687)) (node (lf 33538930286643) (lf 7527109346167288709164) (lf 33538930286643) (lf 33538930286643)) (node (lf 1777815) (lf 116010288382000) (lf 1777815) (lf 1777815)) (node (lf 8523849851) (lf 8707908128071660404772) (lf 8523849851) (lf 8523849851))) (node (node (lf 417827) (lf 139648916504700) (lf 417827) (lf 417827)) (node (lf 34638710399019) (lf 918834384642424884) (lf 34638710399019) (lf 34638710399019)) (node (lf 1153045214564942032) (lf 8707601867903835865096) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424537) (lf 8560172049193664806954) (lf 3424537) (lf 3424537))) (node (node (lf 128104447402149) (lf 954865386187817018) (lf 128104447402149) (lf 128104447402149)) (node (lf 13490512007) (lf 123157517107254) (lf 13490512007) (lf 13490512007)) (node (lf 7047258185) (lf 8781695088973470040072) (lf 7047258185) (lf 7047258185)) (node (lf 3457359) (lf 882806686598266936) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9597689991) (lf 105564391890984) (lf 9597689991) (lf 9597689991)) (node (lf 61026049777679) (lf 7822320299542938452008) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465229) (lf 936823494854443016) (lf 5436465229) (lf 5436465229)) (node (lf 1990771) (lf 6494019616045590200356) (lf 1990771) (lf 1990771))) (node (node (lf 1225023082331226120) (lf 107214598537270) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 33538661720085) (lf 1008918478260371500) (lf 33538661720085) (lf 33538661720085)) (node (lf 991321) (lf 116012436029500) (lf 991321) (lf 991321)) (node (lf 114852675792889672658419772) (lf 801731997163995174) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1026915284316102818) (lf 94568603615276) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1126002723126591642) (lf 12885917748) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892547) (lf 7231889363602151653384) (lf 1892547) (lf 1892547)) (node (lf 3244331) (lf 8560118009296671146032) (lf 3244331) (lf 3244331))) (node (node (lf 128105521160329) (lf 1144024267119116360) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147973) (lf 954865383906115642) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960491) (lf 6789167509130851991566) (lf 7449960491) (lf 7449960491)) (node (lf 3318163) (lf 8781713129760258621496) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92368171745412) (lf 927836092177694764) (lf 92368171745412) (lf 92368171745412)) (node (lf 1071953480082833550) (lf 1144006672785571880) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 696403) (lf 1004396186398179364) (lf 696403) (lf 696403)) (node (lf 68727329169461) (lf 9002803831672416895012) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 450583) (lf 15033983168) (lf 450583) (lf 450583)) (node (lf 93696104703966975552176150) (lf 900815587817979950) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810587) (lf 1044957723055947856) (lf 1810587) (lf 1810587)) (node (lf 1153061709118619870) (lf 9445669805729839185958) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 127005875364007) (lf 918829992099020846) (lf 127005875364007) (lf 127005875364007)) (node (lf 1432213954964668462) (lf 123159530078260) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 7852564549) (lf 7674647250169005228040) (lf 7852564549) (lf 7852564549)) (node (lf 3178809) (lf 8560172052492199690288) (lf 3178809) (lf 3178809))) (node (node (lf 102815948431499) (lf 10604216440) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560226109437932765320) (lf 116561118429268) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307900154029) (lf 882783596854083598) (lf 130307900154029) (lf 130307900154029)) (node (lf 3457393) (lf 1044949469739221052) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 155653) (lf 3309941) (lf 1062977062656868412) (lf 155653)) (node (lf 8633913991695816810658) (lf 6715389554328785485864) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 13893214411) (lf 139653010686078) (lf 13893214411) (lf 13893214411)) (node (lf 130307833036972) (lf 1098956382189092878) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1138699) (lf 123158389948460) (lf 1138699) (lf 1138699)) (node (lf 401455) (lf 7527055302971760164908) (lf 401455) (lf 401455)) (node (lf 1728659) (lf 950373881590972452) (lf 1728659) (lf 1728659)) (node (lf 16443654372) (lf 9002812838871671652388) (lf 16443654372) (lf 16443654372))) (node (node (lf 12282159239) (lf 123158725681224) (lf 12282159239) (lf 12282159239)) (node (lf 135802102669479) (lf 7527091332868290822190) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056403) (lf 1099008065611399276) (lf 2056403) (lf 2056403)) (node (lf 70927023841401) (lf 792726997066711082) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8486285992611741450374) (lf 95668115832878) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17181450416) (lf 15033401396) (lf 17181450416) (lf 17181450416)) (node (lf 15638241477) (lf 7674674271766769500168) (lf 15638241477) (lf 15638241477)) (node (lf 3440955) (lf 9002947953457562779696) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597575) (lf 3359103) (lf 1099005860212703294) (lf 1597575)) (node (lf 11879686315) (lf 9371729708147047514152) (lf 11879686315) (lf 11879686315)) (node (lf 15906480331) (lf 9371900864724097204300) (lf 15906480331) (lf 15906480331)) (node (lf 1076488969238724782) (lf 6789167512429386874900) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1679533) (lf 107214061666350) (lf 1679533) (lf 1679533)) (node (lf 92487031319406406334308386) (lf 1144008871808237612) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 778329) (lf 950360687853895722) (lf 778329) (lf 778329)) (node (lf 1144050111280365750) (lf 1098968476816998436) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 12550627467) (lf 116561319755860) (lf 12550627467) (lf 12550627467)) (node (lf 8120639541) (lf 7822347324439237607470) (lf 8120639541) (lf 8120639541)) (node (lf 778319) (lf 7674512142180183867400) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 8781478934883053535274) (lf 3350935) (lf 3350935))) (node (node (lf 57727649128485) (lf 918834390145531958) (lf 57727649128485) (lf 57727649128485)) (node (lf 125907571875973) (lf 900819989354315830) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577798375) (lf 1044909887320473608) (lf 16577798375) (lf 16577798375)) (node (lf 3408201) (lf 1062947375842558002) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13221568645) (lf 15033679907) (lf 9445831958406169002064) (lf 13221568645)) (node (lf 26941189316623) (lf 819747499480105000) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858267791) (lf 139653010145404) (lf 114912858267791) (lf 114912858267791)) (node (lf 8657936465) (lf 1098959680723992596) (lf 8657936465) (lf 8657936465))) (node (node (lf 927837191354310790) (lf 10939760692) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 33538661834773) (lf 837764097012875308) (lf 33538661834773) (lf 33538661834773)) (node (lf 2023647) (lf 1044957720908464176) (lf 2023647) (lf 2023647)) (node (lf 17114816699) (lf 9445795905419894161444) (lf 17114816699) (lf 17114816699))) (node (node (lf 1351717) (lf 837761900271321128) (lf 1351717) (lf 1351717)) (node (lf 34638576050203) (lf 100063880069172) (lf 34638576050203) (lf 34638576050203)) (node (lf 942183) (lf 6494001586253917896712) (lf 942183) (lf 942183)) (node (lf 3227941) (lf 8781695107665167712298) (lf 3227941) (lf 3227941))) (node (node (lf 128105521160359) (lf 109964048973896) (lf 128105521160359) (lf 128105521160359)) (node (lf 40136939708425) (lf 1144014369366966326) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751456828358694338600) (lf 9445831918823750402056) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473749) (lf 1098979471933276216) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11208351879) (lf 123156577935400) (lf 11208351879) (lf 11208351879)) (node (lf 97318524477583) (lf 918826691014000680) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448841) (lf 1062965519663857672) (lf 5436448841) (lf 5436448841)) (node (lf 16443662515) (lf 8560054952304818077732) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 123157785894970) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 9371873825534146887724) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 761939) (lf 130856849883196) (lf 761939) (lf 761939)) (node (lf 2089087) (lf 9002839861568947552294) (lf 2089087) (lf 2089087))) (node (node (lf 30239724216359) (lf 927836091842150444) (lf 30239724216359) (lf 30239724216359)) (node (lf 1423171021246464044) (lf 109959484866612) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1990851) (lf 9002776794681489833992) (lf 1990851) (lf 1990851)) (node (lf 3227955) (lf 936845484885508144) (lf 3227955) (lf 3227955))) (node (node (lf 8560118009301034123400) (lf 1144026466142371916) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119311039013061) (lf 102262903865402) (lf 119311039013061) (lf 119311039013061)) (node (lf 16846282987) (lf 8781415869095107444750) (lf 16846282987) (lf 16846282987)) (node (lf 3342691) (lf 127550328651836) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 155659) (lf 3424633) (lf 1071986461069115452) (lf 155659)) (node (lf 1417261) (lf 1008900885805629480) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 7600977402648716738632) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8523735119) (lf 8707800029585975410702) (lf 8523735119) (lf 8523735119))) (node (node (lf 1171595) (lf 107213927448620) (lf 1171595) (lf 1171595)) (node (lf 97318524526761) (lf 783720901215895596) (lf 97318524526761) (lf 97318524526761)) (node (lf 102762089264516544363790356) (lf 1062972118612672548) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443539668) (lf 7674674287159932289060) (lf 16443539668) (lf 16443539668))) (node (node (lf 3825377289) (lf 112161125761100) (lf 3825377289) (lf 3825377289)) (node (lf 1107986675685277862) (lf 9371765740242601426990) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 2056347) (lf 1153052361456877678) (lf 2056347) (lf 2056347)) (node (lf 141304358772929) (lf 8707655929791062081578) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 26940786663461) (lf 12886196276) (lf 26940786663461) (lf 26940786663461)) (node (lf 1614019) (lf 139646433460276) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 9002839845076273135624) (lf 15906676901) (lf 15906676901)) (node (lf 3162431) (lf 9445777897618454413360) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335443) (lf 3473791) (lf 9002947964452679057476) (lf 1335443)) (node (lf 15906218155) (lf 900812289283096616) (lf 15906218155) (lf 15906218155)) (node (lf 15906513101) (lf 1144026463994871884) (lf 15906513101) (lf 15906513101)) (node (lf 8657952877) (lf 8707655917696434176020) (lf 8657952877) (lf 8657952877))) (node (node (lf 5301985295) (lf 13087801396) (lf 5301985295) (lf 5301985295)) (node (lf 133603213631667) (lf 7600878308063751618604) (lf 133603213631667) (lf 133603213631667)) (node (lf 581655) (lf 950367284923760682) (lf 581655) (lf 581655)) (node (lf 113643749955258445950943320) (lf 1098968476817014820) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 122056462254230) (lf 15033983096) (lf 122056462254230) (lf 122056462254230)) (node (lf 105565532897448) (lf 123156980236334) (lf 105565532897448) (lf 105565532897448)) (node (lf 2089183) (lf 6493992579054663139336) (lf 2089183) (lf 2089183)) (node (lf 3375377) (lf 1044928579018129450) (lf 3375377) (lf 3375377))) (node (node (lf 31339370061833) (lf 100066162311222) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412634141899923931268) (lf 9371864823832450269238) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 8707745983091911983112) (lf 16040911015) (lf 16040911015)) (node (lf 3375437) (lf 1098976173398409266) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11074183301) (lf 13087522940) (lf 9003083092232709718120) (lf 11074183301)) (node (lf 25841409253391) (lf 837761897721184296) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125297862) (lf 1004399483054063624) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8657903665) (lf 6494001601647080685604) (lf 8657903665) (lf 8657903665))) (node (node (lf 401423) (lf 837769597188259894) (lf 401423) (lf 401423)) (node (lf 64324987412501) (lf 927847087897952300) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002143725928598) (lf 1153037514895786032) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727732019261) (lf 765703200144965670) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 88255274414894044227608610) (lf 927833892818894888) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 102816351084699) (lf 123157785034804) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 7674593206973476683784) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 9003074050948594499626) (lf 3162407) (lf 3162407))) (node (node (lf 128104984289445) (lf 15033958558) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259970569) (lf 7822338323837052616762) (lf 57729259970569) (lf 57729259970569)) (node (lf 1049465172316979368) (lf 738668408241160206) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3424599) (lf 8560226100085774745656) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7305658333200028598407) (lf 1144021519011135528) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384971431) (lf 954855488033030184) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709085573325) (lf 116008006680590) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007157) (lf 6789194542823244169252) (lf 2007157) (lf 2007157))) (node (node (lf 46732801122323) (lf 102265521143866) (lf 46732801122323) (lf 46732801122323)) (node (lf 31339772796967) (lf 123156846018604) (lf 31339772796967) (lf 31339772796967)) (node (lf 680011) (lf 140752454680636) (lf 680011) (lf 680011)) (node (lf 115457138711704186097745982) (lf 1062940778772791334) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 88859811120682653817520134) (lf 94568604205100) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1423205656064065580) (lf 123158993141812) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1876069) (lf 7674638242969750470664) (lf 1876069) (lf 1876069)) (node (lf 3506485) (lf 1098975073886765104) (lf 3506485) (lf 3506485))) (node (node (lf 90067113590792198824411146) (lf 123159530684500) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128106595131529) (lf 954875284074168396) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 8707655914397899292686) (lf 15772246187) (lf 15772246187)) (node (lf 3178861) (lf 140746078797884) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 1153052355081388092) (lf 1106053)) (node (lf 33538124898341) (lf 783718697629237288) (lf 33538124898341) (lf 33538124898341)) (node (lf 59929625468997) (lf 927851482723237960) (lf 59929625468997) (lf 59929625468997)) (node (lf 69826438094895) (lf 9445777878926756741134) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 11476787339) (lf 107215270035502) (lf 11476787339) (lf 11476787339)) (node (lf 97318457409704) (lf 837764092583641132) (lf 97318457409704) (lf 97318457409704)) (node (lf 134704738771093) (lf 1004399485067329574) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121147447) (lf 9002839860469435924516) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302683) (lf 954876383787122766) (lf 1302683) (lf 1302683)) (node (lf 1515577) (lf 918839888777412654) (lf 1515577) (lf 1515577)) (node (lf 8389369941) (lf 639585917903945736) (lf 8389369941) (lf 8389369941)) (node (lf 141304291655872) (lf 801734196187250730) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 31339370061863) (lf 116558836432948) (lf 31339370061863) (lf 31339370061863)) (node (lf 46734412161093) (lf 1008908583326662710) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041038983332) (lf 936823494652952584) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3350935) (lf 9445804919216218685488) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 107213927727148) (lf 9445795923012080205892) (lf 2483101701)) (node (lf 15906218149) (lf 123156577026088) (lf 15906218149) (lf 15906218149)) (node (lf 15906611405) (lf 123159530373204) (lf 15906611405) (lf 15906611405)) (node (lf 7449944145) (lf 828743699323617300) (lf 7449944145) (lf 7449944145))) (node (node (lf 96217938911367) (lf 112163272884276) (lf 96217938911367) (lf 96217938911367)) (node (lf 1089971177395601554) (lf 819749698503360556) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1827033) (lf 1071972721200316458) (lf 1827033) (lf 1827033)) (node (lf 113643749955258445145505848) (lf 8707800041680603316260) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 303139) (lf 13087244408) (lf 303139) (lf 303139)) (node (lf 12886417576) (lf 1144009971320455214) (lf 12886417576) (lf 12886417576)) (node (lf 9445746397716005191888) (lf 738665109840494600) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3293461) (lf 1153014971685634090) (lf 3293461) (lf 3293461))) (node (node (lf 97318121824421) (lf 900822190659272762) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302198343) (lf 954863184614424630) (lf 5302198343) (lf 5302198343)) (node (lf 1908841) (lf 9002947931467330224136) (lf 1908841) (lf 1908841)) (node (lf 3490125) (lf 9445669812326908952626) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2617319431) (lf 92363473453096) (lf 9445804952201567518828) (lf 2617319431)) (node (lf 61026049810447) (lf 123158188589096) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092016033906830) (lf 1004403881100640264) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380159482921353264) (lf 7674593222366639472676) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 663561) (lf 123158390030390) (lf 663561) (lf 663561)) (node (lf 31339638464533) (lf 105564660006956) (lf 31339638464533) (lf 31339638464533)) (node (lf 729173) (lf 1044951124375568440) (lf 729173) (lf 729173)) (node (lf 68727329366109) (lf 7674638259462424887334) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 95119098552453) (lf 92369580949544) (lf 95119098552453) (lf 95119098552453)) (node (lf 137451504287898) (lf 116561118134324) (lf 137451504287898) (lf 137451504287898)) (node (lf 1876131) (lf 6789167505832317108232) (lf 1876131) (lf 1876131)) (node (lf 3326247) (lf 8707664940288851722288) (lf 3326247) (lf 3326247))) (node (node (lf 101716705222793) (lf 954873082769211464) (lf 101716705222793) (lf 101716705222793)) (node (lf 99135754527527676485877768) (lf 9371873833230728282170) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925227) (lf 8781388847497343172622) (lf 1925227) (lf 1925227)) (node (lf 3440987) (lf 8781695115361749106744) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4899282953) (lf 900827139401121836) (lf 4899282953) (lf 4899282953)) (node (lf 1071953480082866342) (lf 1144037461929738280) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 123159329751244) (lf 1098959680724262932) (lf 123159329751244) (lf 123159329751244)) (node (lf 68727597867093) (lf 8560081973902582349860) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295408773) (lf 112163273834572) (lf 14295408773) (lf 14295408773)) (node (lf 34638307680295) (lf 1144008871808794668) (lf 34638307680295) (lf 34638307680295)) (node (lf 1810643) (lf 950373883738456132) (lf 1810643) (lf 1810643)) (node (lf 141304358953199) (lf 7674728331454972461094) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 100616656707719) (lf 837765198806204462) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823216672815) (lf 954876376337989684) (lf 69823216672815) (lf 69823216672815)) (node (lf 7047258149) (lf 9445525674049088651272) (lf 7047258149) (lf 7047258149)) (node (lf 3424567) (lf 1071953475719905328) (lf 3424567) (lf 3424567))) (node (node (lf 90068884532267569981440010) (lf 15033679992) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107668906121) (lf 113262583578702) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315497005) (lf 828740400788733966) (lf 7315497005) (lf 7315497005)) (node (lf 3375473) (lf 1071964470836232252) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1044949469739221054) (lf 1597573)) (node (lf 59926672416805) (lf 7822203205952626606120) (lf 59926672416805) (lf 59926672416805)) (node (lf 12249124504285802504260) (lf 1008919579919499340) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 140203773452463) (lf 738671706776043540) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1417355) (lf 123158389964846) (lf 1417355) (lf 1417355)) (node (lf 1466419) (lf 927836086473228332) (lf 1466419) (lf 1466419)) (node (lf 8117540287063797563540) (lf 1044957720237375526) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880247) (lf 936838887815741476) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671579283) (lf 113262784905294) (lf 10671579283) (lf 10671579283)) (node (lf 66524279136297) (lf 105564794224686) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843421) (lf 9445372551661757775880) (lf 1843421) (lf 1843421)) (node (lf 3219847) (lf 7231952432688632627242) (lf 3219847) (lf 3219847))) (node (node (lf 57728185999399) (lf 139648580960308) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111747322053) (lf 123158188703798) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 1098953083654209544) (lf 7449927719) (lf 7449927719)) (node (lf 3227973) (lf 9002839868166017318962) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630814725) (lf 13087801502) (lf 9445777915210640457808) (lf 4630814725)) (node (lf 34637904994347) (lf 6863008542915004121128) (lf 34637904994347) (lf 34637904994347)) (node (lf 100949364644900102929465358) (lf 1144030862041350228) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449747505) (lf 936830091722719252) (lf 7449747505) (lf 7449747505))) (node (node (lf 783713206178758790) (lf 15033720884) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339638579237) (lf 7600896322462261133356) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728711) (lf 122607358148656) (lf 1728711) (lf 1728711)) (node (lf 8389615675) (lf 8781695104366632828964) (lf 8389615675) (lf 8389615675))) (node (node (lf 1351843) (lf 139651063988348) (lf 1351843) (lf 1351843)) (node (lf 33539064487979) (lf 927841584031383604) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 8781388844198808289288) (lf 843877) (lf 843877)) (node (lf 3490073) (lf 8560226092389193351210) (lf 3490073) (lf 3490073))) (node (node (lf 101716705222823) (lf 123157785854010) (lf 101716705222823) (lf 101716705222823)) (node (lf 13893165191) (lf 123157517140022) (lf 13893165191) (lf 13893165191)) (node (lf 8121032777) (lf 9003056017858387312648) (lf 8121032777) (lf 8121032777)) (node (lf 3490127) (lf 936849882932019256) (lf 3490127) (lf 3490127)))) (node (node (node (lf 10134560903) (lf 900812295390167080) (lf 10134560903) (lf 10134560903)) (node (lf 61027123585039) (lf 900812292504485928) (lf 61027123585039) (lf 61027123585039)) (node (lf 5436465225) (lf 950373879711924232) (lf 5436465225) (lf 5436465225)) (node (lf 7852679219) (lf 6789167521225479897124) (lf 7852679219) (lf 7852679219))) (node (node (lf 1204243) (lf 1144021519950659638) (lf 1204243) (lf 1204243)) (node (lf 64325524299813) (lf 918828890037256236) (lf 64325524299813) (lf 64325524299813)) (node (lf 15101272277) (lf 122609505796156) (lf 15101272277) (lf 15101272277)) (node (lf 114852675792889672658288700) (lf 801731997298212902) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8412490009117514285188) (lf 837764099294576684) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 33539064504365) (lf 918844280247222324) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892515) (lf 7674611221371986198536) (lf 1892515) (lf 1892515)) (node (lf 3260715) (lf 8707691961886615994416) (lf 3260715) (lf 3260715))) (node (node (lf 6789194545579406164104) (lf 954875281792467020) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 110514274869385) (lf 9371900854828492554298) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 765690006005432334) (lf 16040960235) (lf 16040960235)) (node (lf 3514795) (lf 9003074058645175894072) (lf 3514795) (lf 3514795)))) (node (node (node (lf 109960357789828) (lf 927848737165393964) (lf 109960357789828) (lf 109960357789828)) (node (lf 1071952929991475342) (lf 783720896652492844) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 942163) (lf 950356289404665892) (lf 942163) (lf 942163)) (node (lf 112434676557187077582389300) (lf 9445525689442251440164) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10671546515) (lf 13087801464) (lf 10671546515) (lf 10671546515)) (node (lf 101717107957927) (lf 927837185984856110) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827019) (lf 1153044114113036368) (lf 1827019) (lf 1827019)) (node (lf 1153061709118554334) (lf 8707908129171172032550) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 127005338427527) (lf 927837191353778222) (lf 127005338427527) (lf 127005338427527)) (node (lf 141300197695665) (lf 116556286296116) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852564517) (lf 9002812823478508863496) (lf 7852564517) (lf 7852564517)) (node (lf 3211577) (lf 8707746005082144538672) (lf 3211577) (lf 3211577))) (node (node (lf 129205167038635) (lf 139648580960376) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262138234951729288) (lf 116561118462036) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 130307497500845) (lf 936826793187835918) (lf 130307497500845) (lf 130307497500845)) (node (lf 3482023) (lf 1062963868517138492) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 90119) (lf 3252619) (lf 1071984262045827132) (lf 90119)) (node (lf 8633859947400709554314) (lf 6862963506918730334248) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772262603) (lf 12885917816) (lf 15772262603) (lf 15772262603)) (node (lf 1067481769849749676) (lf 1152999578522845198) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2885804043) (lf 94568939716652) (lf 2885804043) (lf 2885804043)) (node (lf 3288703017) (lf 7600842279266732589100) (lf 3288703017) (lf 3288703017)) (node (lf 1744981) (lf 1004417077119418404) (lf 1744981) (lf 1744981)) (node (lf 16443654356) (lf 9445534696641506197540) (lf 16443654356) (lf 16443654356))) (node (node (lf 172041) (lf 109964250021960) (lf 172041) (lf 172041)) (node (lf 100617327796375) (lf 7822239238048180518958) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728667) (lf 1153051261139943532) (lf 1728667) (lf 1728667)) (node (lf 8658083965) (lf 7231916403891613597738) (lf 8658083965) (lf 8658083965))) (node (node (lf 8486322021408760414342) (lf 1144009973467955246) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140750441873584) (lf 139653010145332) (lf 140750441873584) (lf 140750441873584)) (node (lf 15638241445) (lf 8560117987306438590472) (lf 15638241445) (lf 15638241445)) (node (lf 3178813) (lf 9445669811227397324848) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1204363) (lf 3383707) (lf 1153049056546455614) (lf 1204363)) (node (lf 130304007577771) (lf 819747494782468136) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323589) (lf 123158993535052) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144045712696787118) (lf 765693304540315668) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 112161729888388) (lf 1144021519413788718) (lf 112161729888388) (lf 112161729888388)) (node (lf 92487031301390908245950482) (lf 864791195556429868) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 974937) (lf 116009885728810) (lf 974937) (lf 974937)) (node (lf 70926621122665) (lf 1153011673150750756) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1269909) (lf 116561319788628) (lf 1269909) (lf 1269909)) (node (lf 8120639529) (lf 927837188803641390) (lf 8120639529) (lf 8120639529)) (node (lf 1040479) (lf 8707529810309797806088) (lf 1040479) (lf 1040479)) (node (lf 3482023) (lf 93462649602090) (lf 3482023) (lf 3482023))) (node (node (lf 31338833158153) (lf 927841589400289334) (lf 31338833158153) (lf 31338833158153)) (node (lf 125908377247941) (lf 9371846809433940754486) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257863) (lf 1062924286098391048) (lf 15638257863) (lf 15638257863)) (node (lf 3424585) (lf 1098976173398392882) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1220741) (lf 15033679939) (lf 8781713156148537688168) (lf 1220741)) (node (lf 61026184060967) (lf 9371765736944066543656) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405666967695) (lf 139646433460344) (lf 131405666967695) (lf 131405666967695)) (node (lf 8657936433) (lf 9445795896623801139220) (lf 8657936433) (lf 8657936433))) (node (node (lf 122889) (lf 13087244340) (lf 122889) (lf 122889)) (node (lf 64325524299827) (lf 9371783753541599313964) (lf 64325524299827) (lf 64325524299827)) (node (lf 2023623) (lf 1062965522348212272) (lf 2023623) (lf 2023623)) (node (lf 16846315707) (lf 9445804912619148918820) (lf 16846315707) (lf 16846315707))) (node (node (lf 29140078370853) (lf 105564391850024) (lf 29140078370853) (lf 29140078370853)) (node (lf 67624193450027) (lf 1144014369366392884) (lf 67624193450027) (lf 67624193450027)) (node (lf 843843) (lf 6789149491433807593480) (lf 843843) (lf 843843)) (node (lf 3260709) (lf 9003056036550084984874) (lf 3260709) (lf 3260709))) (node (node (lf 128104447402121) (lf 112163072229452) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259986953) (lf 123158188736570) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474212521) (lf 666610814203101198) (lf 128108474212521) (lf 128108474212521)) (node (lf 3490133) (lf 1153022668267028536) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13355835527) (lf 92369916461096) (lf 13355835527) (lf 13355835527)) (node (lf 131403519221927) (lf 927833890268758056) (lf 131403519221927) (lf 131403519221927)) (node (lf 663629) (lf 1098953083654496264) (lf 663629) (lf 663629)) (node (lf 16577880243) (lf 8707628904894762926116) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013756563) (lf 123158390063162) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593222676) (lf 1008922876306948140) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 761931) (lf 140746078969916) (lf 761931) (lf 761931)) (node (lf 70927023726655) (lf 91263626346534) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 88858040197222780681601030) (lf 954857689606422572) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11658900734477227950124) (lf 1144024264971190324) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1990819) (lf 6789194527430081380360) (lf 1990819) (lf 1990819)) (node (lf 3277107) (lf 1044931877553012784) (lf 3277107) (lf 3277107))) (node (node (lf 8560118009301034107016) (lf 113260301844558) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107132035269) (lf 1144016568390189114) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 792711603769704462) (lf 16040943819) (lf 16040943819)) (node (lf 3178857) (lf 129749620342844) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 548875) (lf 3449251) (lf 1099008059235991612) (lf 548875)) (node (lf 26941055131685) (lf 774711502937882664) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 1008918480139419720) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 8781587005880947834894) (lf 8523735087) (lf 8523735087))) (node (node (lf 1269899) (lf 1144008874291871788) (lf 1269899) (lf 1269899)) (node (lf 106114751783085) (lf 783720901484331052) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974726248130400632852) (lf 1153037514090479652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 8560118002699601379364) (lf 2023543) (lf 2023543))) (node (node (lf 466953) (lf 112163273244748) (lf 466953) (lf 466953)) (node (lf 1107986675685277846) (lf 7379535394676855488558) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224371956932425629850) (lf 6051171642093026263048) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249059040) (lf 8781442906086034505770) (lf 17249059040) (lf 17249059040))) (node (node (lf 31338833174565) (lf 109961766567988) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630403) (lf 7527109351664846848054) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 9445561702846107680776) (lf 16443547845) (lf 16443547845)) (node (lf 3211583) (lf 8781713125362212110384) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597587) (lf 3506559) (lf 9445669822222513602628) (lf 1597587)) (node (lf 11879686309) (lf 918826688061014056) (lf 11879686309) (lf 11879686309)) (node (lf 130306960629957) (lf 9371900865823608832078) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976913) (lf 6789203541226405904404) (lf 7449976913) (lf 7449976913))) (node (node (lf 96217938911371) (lf 109962102112308) (lf 96217938911371) (lf 96217938911371)) (node (lf 133602945163411) (lf 7822239236948668891180) (lf 133602945163411) (lf 133602945163411)) (node (lf 974871) (lf 950373881993625642) (lf 974871) (lf 974871)) (node (lf 113643749955258445950943288) (lf 7674728330355460833316) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 122056462254222) (lf 15033983100) (lf 122056462254222) (lf 122056462254222)) (node (lf 105565532897448) (lf 123156980269102) (lf 105565532897448) (lf 105565532897448)) (node (lf 1826975) (lf 6567779555349635563528) (lf 1826975) (lf 1826975)) (node (lf 3408145) (lf 1062942977796046890) (lf 3408145) (lf 3408145))) (node (node (lf 57728186064937) (lf 100066162343990) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670170696942895236) (lf 927841587118587958) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 8560226073697495678984) (lf 16577781927) (lf 16577781927)) (node (lf 3391821) (lf 7674728338052042227762) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221666949) (lf 139651064250494) (lf 9445804950002544263272) (lf 13221666949)) (node (lf 61026049810471) (lf 837761897989619752) (lf 61026049810471) (lf 61026049810471)) (node (lf 8191291231262545068174) (lf 828737103797354504) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7047094321) (lf 6789149506826970382372) (lf 7047094321) (lf 7047094321))) (node (node (lf 663567) (lf 107215270101046) (lf 663567) (lf 663567)) (node (lf 33538930286629) (lf 954868685662224428) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777753) (lf 1153044111965552688) (lf 1777753) (lf 1777753)) (node (lf 70926889558125) (lf 8560054953404329705510) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 88255274378863047984037892) (lf 954855490583167016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 138001260109995) (lf 102262903357492) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925349) (lf 8560036922513145774088) (lf 1925349) (lf 1925349)) (node (lf 3211559) (lf 9445795908718429044778) (lf 3211559) (lf 3211559))) (node (node (lf 101716168319113) (lf 12886196344) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874249) (lf 918836586618650682) (lf 57729796874249) (lf 57729796874249)) (node (lf 1049465172316979368) (lf 7674584203072756809742) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3490135) (lf 8707800052675719594040) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122313) (lf 783720904101576748) (lf 1122313) (lf 1122313)) (node (lf 131403384971407) (lf 9371900844932887904296) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709085573321) (lf 122605076447246) (lf 123709085573321) (lf 123709085573321)) (node (lf 66528306159701) (lf 792723698397610020) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5704687637) (lf 109964049014856) (lf 5704687637) (lf 5704687637)) (node (lf 34638441930791) (lf 123156846051372) (lf 34638441930791) (lf 34638441930791)) (node (lf 1007691) (lf 127557509644350) (lf 1007691) (lf 1007691)) (node (lf 115457138711701987074490430) (lf 1071947978161750054) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 88859811120685952352403462) (lf 1144008873956327468) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638576148527) (lf 112158239719476) (lf 34638576148527) (lf 34638576148527)) (node (lf 7315726437) (lf 8560081958509419560968) (lf 7315726437) (lf 7315726437)) (node (lf 3522869) (lf 1153018270220517424) (lf 3522869) (lf 3522869))) (node (node (lf 90068884532267570048622626) (lf 116558836727892) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 128107668971721) (lf 123158994092108) (lf 128107668971721) (lf 128107668971721)) (node (lf 1941613) (lf 8781442890692871716878) (lf 1941613) (lf 1941613)) (node (lf 3244397) (lf 936856480001851452) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1153055653616320572) (lf 1138821)) (node (lf 59926403964965) (lf 6715398561528040243240) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947140) (lf 954873080487510088) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773485263) (lf 9445795893325266255886) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 13624270987) (lf 900827139535339566) (lf 13624270987) (lf 13624270987)) (node (lf 105564995961004) (lf 105564659417132) (lf 105564995961004) (lf 105564995961004)) (node (lf 134705007206549) (lf 122606687060006) (lf 134705007206549) (lf 134705007206549)) (node (lf 8523800691) (lf 9445561718239270469668) (lf 8523800691) (lf 8523800691))) (node (node (lf 1269907) (lf 123159128072270) (lf 1269907) (lf 1269907)) (node (lf 3825655861) (lf 927847088032170030) (lf 3825655861) (lf 3825655861)) (node (lf 8389369933) (lf 639585918038163464) (lf 8389369933) (lf 8389369933)) (node (lf 141304291655872) (lf 8707664936990316838954) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 26940786663433) (lf 15033679924) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681079912863791333380) (lf 837769594571014198) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1044909887320457224) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 9445831940813982957616) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 107214867251258) (lf 9445831951809099235396) (lf 4630585349)) (node (lf 1062946280693907620) (lf 92367030222888) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898132676) (lf 123159530405972) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449944113) (lf 8707691946493453205524) (lf 7449944113) (lf 7449944113))) (node (node (lf 113810124955783) (lf 113260637044788) (lf 113810124955783) (lf 113810124955783)) (node (lf 1089973376418857106) (lf 9371765739143089799212) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1777863) (lf 1098994318964588586) (lf 1777863) (lf 1777863)) (node (lf 113643749955257345633878072) (lf 9002947946860493013028) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 319523) (lf 139648916504696) (lf 319523) (lf 319523)) (node (lf 1531963) (lf 105565330522164) (lf 1531963) (lf 1531963)) (node (lf 1013431976714764496) (lf 7674584199774221926408) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375385) (lf 1062942977796063274) (lf 3375385) (lf 3375385))) (node (node (lf 101716168335525) (lf 918836589168787514) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893181639) (lf 954863184882860086) (lf 13893181639) (lf 13893181639)) (node (lf 8121032807) (lf 9445669789237164769288) (lf 8121032807) (lf 8121032807)) (node (lf 3359055) (lf 9445831941913494585394) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617368583) (lf 107213658423336) (lf 9445831973799331790956) (lf 2617368583)) (node (lf 34637770711055) (lf 105564391538728) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 116007604027400) (lf 1712209) (lf 1712209)) (node (lf 13577380159482652917808) (lf 8560036937906308562980) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 5436219401) (lf 100066497855542) (lf 5436219401) (lf 5436219401)) (node (lf 64325255864357) (lf 900814491527741484) (lf 64325255864357) (lf 64325255864357)) (node (lf 8120901705) (lf 1062965522885083192) (lf 8120901705) (lf 8120901705)) (node (lf 68727329366077) (lf 8560081975002093977638) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 125905692598437) (lf 1144006674933071912) (lf 125905692598437) (lf 125905692598437)) (node (lf 137451504222362) (lf 15033958452) (lf 137451504222362) (lf 137451504222362)) (node (lf 1925351) (lf 765686707470549000) (lf 1925351) (lf 1925351)) (node (lf 3162411) (lf 828759092486406192) (lf 3162411) (lf 3162411))) (node (node (lf 128105521225897) (lf 109961766961224) (lf 128105521225897) (lf 128105521225897)) (node (lf 99135754527527676485861384) (lf 1008922877246472250) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449976939) (lf 747675607495917582) (lf 7449976939) (lf 7449976939)) (node (lf 3473755) (lf 9003056044246666379320) (lf 3473755) (lf 3473755)))) (node (node (node (lf 110512261111943) (lf 918828892922937388) (lf 110512261111943) (lf 110512261111943)) (node (lf 8781442908838841073806) (lf 92367299215400) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123159329751240) (lf 1004393987374891044) (lf 123159329751240) (lf 123159329751240)) (node (lf 68727597867061) (lf 8707655926492527198244) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 116558232961156) (lf 113262785462350) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638307581975) (lf 1144008871808827436) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810635) (lf 1004417079266902084) (lf 1810635) (lf 1810635)) (node (lf 140204578889967) (lf 8560226090190170095654) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 127004935774343) (lf 105564794503214) (lf 127004935774343) (lf 127004935774343)) (node (lf 1432179320012849198) (lf 113258019799092) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 7315693637) (lf 6789203534629336137736) (lf 7315693637) (lf 7315693637)) (node (lf 3506487) (lf 1098975073886781488) (lf 3506487) (lf 3506487))) (node (node (lf 102816082665643) (lf 15033679996) (lf 102816082665643) (lf 102816082665643)) (node (lf 8560262142083443769540) (lf 1144027567935701070) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68726792233005) (lf 8707691943194918322190) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408241) (lf 1098986069003108412) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 1153035862406725694) (lf 1138823)) (node (lf 59927477755949) (lf 1008901985317273640) (lf 59927477755949) (lf 59927477755949)) (node (lf 14027432139) (lf 927853681746493516) (lf 14027432139) (lf 14027432139)) (node (lf 140203773255855) (lf 8707601874500905631764) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1679499) (lf 95668451344430) (lf 1679499) (lf 1679499)) (node (lf 32439284441139) (lf 123156845461548) (lf 32439284441139) (lf 32439284441139)) (node (lf 9003002018649834406036) (lf 950356289807319082) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783975) (lf 1044925280483246116) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671579275) (lf 1144027568137027662) (lf 10671579275) (lf 10671579275)) (node (lf 8120639543) (lf 1144019870146347054) (lf 8120639543) (lf 8120639543)) (node (lf 14832804045) (lf 6272559592575707807752) (lf 14832804045) (lf 14832804045)) (node (lf 3227907) (lf 7674674290458467172394) (lf 3227907) (lf 3227907))) (node (node (lf 57727112241161) (lf 837769596852715574) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840344261) (lf 105565331062838) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798631) (lf 1152996279987961864) (lf 7986798631) (lf 7986798631)) (node (lf 3293509) (lf 97860696113202) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1122437) (lf 109964250300488) (lf 8781713142954398154832) (lf 1122437)) (node (lf 26941189349391) (lf 7527091329569755938856) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929432590) (lf 1144030862041382996) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8657936489) (lf 1062930883168141332) (lf 8657936489) (lf 8657936489))) (node (node (lf 927828394254614662) (lf 15033983028) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 31339638579221) (lf 7822257251347178405932) (lf 31339638579221) (lf 31339638579221)) (node (lf 2023635) (lf 950373882396278832) (lf 2023635) (lf 2023635)) (node (lf 8523833403) (lf 9445777891021384646692) (lf 8523833403) (lf 8523833403))) (node (node (lf 1368227) (lf 774711505488019496) (lf 1368227) (lf 1368227)) (node (lf 33539064422427) (lf 954863182198259764) (lf 33539064422427) (lf 33539064422427)) (node (lf 876645) (lf 9002749773083725561864) (lf 876645) (lf 876645)) (node (lf 3522841) (lf 8707800044979138199594) (lf 3522841) (lf 3522841))) (node (node (lf 97318121824393) (lf 102265185566778) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503777927) (lf 1144037462869262390) (lf 15503777927) (lf 15503777927)) (node (lf 8121032745) (lf 9445777875628221857800) (lf 8121032745) (lf 8121032745)) (node (lf 3375445) (lf 1044936275599523896) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11208302727) (lf 900827139132686376) (lf 11208302727) (lf 11208302727)) (node (lf 97318524510375) (lf 900812292772921384) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436465225) (lf 936823495659749384) (lf 5436465225) (lf 5436465225)) (node (lf 111830139851395719213236274) (lf 765702100633337892) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3422724115) (lf 105565599850554) (lf 3422724115) (lf 3422724115)) (node (lf 64325524299797) (lf 9371864818334892130348) (lf 64325524299797) (lf 64325524299797)) (node (lf 14564368585) (lf 129756532932668) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672121417788) (lf 828753594928267302) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1026913085091496068) (lf 105564660285484) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 68723570860085) (lf 927851479636181044) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990891) (lf 8560054936911655288840) (lf 1990891) (lf 1990891)) (node (lf 3326251) (lf 8781478938181588418608) (lf 3326251) (lf 3326251))) (node (node (lf 8560118009301034123428) (lf 123158993813580) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035271) (lf 123157785542714) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846266603) (lf 7674611224670521081870) (lf 16846266603) (lf 16846266603)) (node (lf 3195235) (lf 9445795916415010439224) (lf 3195235) (lf 3195235)))) (node (node (node (lf 900812293645844612) (lf 954857689941966892) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1450033) (lf 6715398563727063498796) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 1004399484933111844) (lf 1745107) (lf 1745107)) (node (lf 112434528969722038816768052) (lf 6789203550022498926628) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12282159251) (lf 13087801468) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957911) (lf 123156979679278) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056415) (lf 1062977069569114216) (lf 2056415) (lf 2056415)) (node (lf 1153061708850118878) (lf 9445795906519405789222) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 127005875298439) (lf 954858789118050350) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953518256) (lf 116556554731572) (lf 12953518256) (lf 12953518256)) (node (lf 6778560549) (lf 828737102253850632) (lf 6778560549) (lf 6778560549)) (node (lf 3277113) (lf 8560226095687728234544) (lf 3277113) (lf 3277113))) (node (node (lf 102816082649227) (lf 139648580960380) (lf 102816082649227) (lf 102816082649227)) (node (lf 8560262142083443769480) (lf 1144030866470584404) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 130307833233612) (lf 1044913185855340558) (lf 130307833233612) (lf 130307833233612)) (node (lf 3506545) (lf 1071971067906097212) (lf 3506545) (lf 3506545)))))))
set_option maxRecDepth 524288 in
private def p29802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfec6d886d714722d942e18b88a26304f40af512f8eae1c6c3c38364a25b16a42e5512b890e12241d88daaa2530e341d851278b461732892c0650309448604a8628a21b16a46d743bf8b22056e09e815a80174434875910d077e002c6da8d9522020b7c6ae8d2520c60efc0058337027a024410450b7827a42da886c3bf001608a46ae91079b2a440619d8da28fe3038c86547258e4a1fc286dc8170e990efe09e8137027204ec6a68d5d1af644040db8d8521b6055c6ca82d105a634946da80e3219619940fd81fd03ee0d3c1a683bea1b704dc6a69101036e361409e91071a4a01340b0859121b5440609c91011ab9056609e8158a20308a48774159841a0562005c00b027a44042c6815f009a365469282df058a36d487b8d7aa203002c09e91011b621cd46b685872219447e09e80510b26057a88ec13d0b224406024815ea173168c2e5400ba17235ec88091250452002a87fc16b00ae3462005d125223e07446d781b71a9a166c88e90b91af6062c6ae90ff21fa0a843ac871d0e9e05ac00591271b6215bc8905127846a449602490b91af604f40b085911b6a0b1c6ca51238e421d42890d10f0bb21d7c3f2c54b0e4a1f9288fc20d2209447685c8d7b0e6a447485681b7220344046c2511d84721cd46b6813d220236140db8d4d048e09146d98d190bd20254885c229040d440615d8d94a1731cd46b6813d22023494026910b02c2161c2c690b91b5d446e10f8d94a21f17640f7510ba2023494071804d03161cd409e910b1aba443c88d8d85036e074487f8d4d215a36bc17490fd0b3641743ac85650d8e1c743a7816b00a600c40928356a2374404692813d2236417433290dba1b636d288dd10f02ae0ab46ca82d30d0a36d288cc5ff222f177c2f0850ea22b1c446db5113873236aa87ec20d21f944462ee8622a21f442c8808d2501c604f486582b11b6a0ba487f90db1b0943fe6ae820d03161cd487f510ba2023494071813d045636546d8910b21960ac46da82d30dae36141958bc8a21708ac6d88d9502ae1cd46b6834f069a07dc0fd81fd221619946da82d31b0a0744886c6431b5d442e39a8d6d1b2a368c6d8813d20ba0efc6da82d30dae36140db832b1a9a090c58e43bf827a41746d180e3009a317463083bf02fe0e4428784970d1505fe2b5803102fe15ac01886a32213041418843bf827a4174071804d0e6a35b462e8c61036e0cac17f83011a9a03dc1218495112a13342b583bf006144068809107a1ca16446da82df1b2944160e88daf0e6a35b485dd0bb21c9440e09e85910cca058400c82b4a203055c6ca82df21f143fe0db81d11a9a42b46d7859b02d21d3c38e875921fb07bc2ec90fb846a36c287ccdb521ef199434250f58e9e43ce40c8758a1e3097c10250ef827a05660248158a17f092c85f8d5ca1db046c1aa50bf8472096412b90bea1d7164487250e9827a0582873c22f21cb04f4871c04902c1435e1778da2a1930e34028859307591cd686b822f219241a2391c7230e69438609e858702b5437e40b8756a1af08bc09e804d21ae36c42c68160a1bb1d3c86cc8190ec5435e026822f2192361409e81610b2236d486b8d5d21b2436e1698d94a1b336d46ca86d704322a8a86bc22f027a01340b085871b5e418c048820704c643563158db2a1a7002415350d1803e081a867c4df219b148424f479d900e1e72865c665056d432602481c9218f04f40ac50c5900e1d12861c5790072054a860c5ed0136082285fcd191b66025485ec5e9040d42ee2c690b98c8636c285bc2b1056600642a881608c13146426e85368c0b18142a78608818b04e402b824d02d5030e061801f018942d63328688a16334dc6ca82db1a493036234846708c230326d4cda9216142ce0a1811702360ada6d4cda9209218b482850b19b52413282cc07316c5414e02a859b02d536a66d4863f0c5641626d4d0530c66415a68dc1e503ba161c2e44d178136143a3d4c5830d051ca639487a91a3609446b147a984ba094c68847299ab2345c12a8da88e4f29f40778a888ba7174c4a485bf13ad12b640888130e4e1ca43d4873d07aa12b408850af8ffa1ea2856cd4d1ada08ec6ae50ab931e16f44cc45d38b8216f44a945d18ba615342e850a98a5211fc26e84cca14f06640c68d38a10f14a42368405089d0fae295908687b70fac1ed84cca14b17a431250a38bd6081a850d0a10c9e19247e950a19eb619047ae509fa12e188284ec6c90d8e15aa08fc11f006110062cd816c87f7100425b83faa1370e3424c858f0761426609e859302c1425e2f385e50a1d425608b81190061424e40e87c0a123102c22a508f827a04fc0f1508d8a5a1334378850e8f7b1ca43de508b8a560edc202846b089d4226294846f210f0edc2295085876e14a4237844ea1071b1437e50818a5211c428d85348c5317a410546278c52155c31343538406081c08d85eb0bda143a1a8c3530a1a0d4283fc0fd023a04ca83ec6170c32030283dc271031141e62c185c8a0ef04840965075853e0be2839c0fb01de0442838c8c3118215aa837c4db063e1ac2836c6350c5e4012252c47b094a138c247506b822a04b25cfcb9f062e2d62834cd2520cf04246c250659b6636c43188d6c8127023c049850ea0c7158c2a79061809a058282fc13904a60cec0f7505d81c60ad282dc135029d) (ReplayFast.packedGroup 6 0xde285dc05702dd426e125833b03de07b42a1800702dd200e0178019004e31746308487091236ac84d88031ab9426e11283792182153c2f583b10862143a401c4891b56002c69b81350afa00e40a98745100e1e243f788030b1636c436b910106d5200e2448dab090e00bc00c800b1a6e15f41d89133081e36c436b867f8bb217e233ec143001634dc09a867d0416009c04a82b91a320ba402b816c8cfb002c69b81350472098487f4379844a0822124c65b0abe15440058d37026a15f401c81530e8e1fcc401867d0cfe1b5c2448db11b5610cc2ff4241871612241cc423f9ada002c69b823f031a35340c582fd066508fe6b6837905fa42ec19b82490472446c6ae823f2136002c69b85590b5a16a46d98daf0aea090211fc33700ca08fc68c511b9ada0de485d824904da36cc83286371b5e435e2c081c52259092617e81430492435c0c08189038a16b48a18dae8483050c0058d37026a083c12085db03de1d6c4038745029e00e482e8d24a1af0bf40a180210569092619b82fd028631842ac818900d2019468c823f1aba0d3438d8da3026609244b8423f801634dc09a823f041e021c0f6875b100e1d1486b50bb86f20bf40a1911b226e156485d8188a26f050c17e82b2a2370de417e8143226e42ec88d513786f20bf40a185590565446e6b6837905fa43ec0a18187038a44dc6ae909b9b2a002c69b820f05fa050c84d8741102e1d5c88d80871a3241ec6d98da320bf176c82f51379b5e35b41bc912b84da450a88dc00b1a6e440487c50fb828608e487d801f004e06242ac82b8a1f708e40a1911b0312008403282b91a32157c11f90faa23708e42ab85ad041636cc1208d5c86f335b46a683790486368a1bccd6d06f2205c3a090d79b2a426e0058d37026a086c8698db50cca426c6d88579029a053c858803d1b56163c24c8688a137050c332909b001634dc09a8c5d18c21624830814b029e42c42bf857520ba36ac6d78301071a013c24c83db075d41862c4800b1a6e00cc01e80391b5634941c6849920c1434e09a857d05ba05321bccd4d1ada435c3c687570e9a050c0058d37026a0ba486981670b2e150c2ce8da3000e015c6d98d19220e07c46ae85e904de0254105833706f21b9431151078016444c69b50d79a9a35b40a1800b1a6e435c15882b50aa2157c3328db52226002c69b857d066e04d488d8d5d1b2a0b740a68745100e1e248838db1045a180288dc7570e9a07bc0f68543000e05aa883c3371b2a1b5c1b350d79ada050c0058d37026a009c00c802f01ba039c0718d250072435c88382b30aa2157c32d86690cca36d42be82e102a21d143a388070fe61fbc3998803223636540058d3705c215f489b8db10dae44ac2fc5137801634dc170803918ba31840788487091236ac21083b0a237002c69b820d041e08246ae5107801634dc883911384363652883c337001634dc6928039026a365485891050295435e0058d3701c6349401c87570e9a35346b681350a7e150c0b5800700ae346486b83371b2a42c410d8151220b1d1440390fd8f120d9287cc135041e07b286bc0271ada050c86b90f91b61435e2ea85d921ae43ee1058d5ca1f3002c69b81350baa43946ae820f220e07b2872c22d0411435e2ec85d71aba09bc6d950d3801634dc09a82e905fa35340c68168a1770084158509b85fe039415a50678b0643da68dc4df09992a4e0058d370ada15f487c48058b52002c69b813502a6052c2b687358316172a390c4990d191c76027909a8e3704fc0058d371b2a42c416182dd1af636d417e85478cca4172005c7351ada201400581bb1b5e151c32190fa824b023405e4123824a048c01845478e6a35b4402800b037642ec6d741618bba1802005c8050e6a002c0e88daf1ada190c6d88235100a4414005c00b1b0a2a4c39a90ad1a9a357409c88050316368c17781690e9e1c743ac816121fa0cec6ca42ed8b0e43920aac00703e1002e6c28d4d21ae20140b08d4d0e6a2a4c8568d5d0272062c005800702ce1d3c38e8d950eb2440487e400b900a05840aa8d4d0b2e151c2a1853d226e2a4c39a90ad1aba04e488d818b027a002c0f88d7b0eae1d6438d871d0f321d3c0b3800100a6419c69280e301ee346c018848707820e34889416180921cd4402813d03ca161c0b0400b95261cd48568d4d1aba04e488d88050316002c2a185450b3607c46d787590eb6074438e87211b0a1d3c3b282ed21a6059a8a5c75b2246031289bc735226e35b28a4c5db1b65451e2af8622a1c709ac03282070aae0622549c229027a2a4c2c390e2a283178c3004a93a28e08a48a08d852236201400587351b5e07940b88da315260bac6bd91031b6a1aa4550514784521cd409e8091040e178c2f49064a28b19946da5141900a45040e88daf0e6a35b48a1c6371b65450640281d11b5e1cd46b685e90452190c6d8913f8b1a1802885c5e9027a0254137910aa27b201c3c4511b8e6a35b489c858d223636c289dc239026e0bbc0b481670b3a015c6d9826f1a3144e610690e4a26f023489ac0cd1a3144ce24384891b5644761c6906188660ec2217c13d20c1108621784210a1d2016024911c8e7f205c3b0472b86760d92391c72b0e7d1a0634080f10e462012895c681081e44aa0afc13d0b0e057a88ecd95223a36d4005813d223e057c2c3858d1b5e)) (q (ReplayFast.packedGroup 6 0x1c6e177909a810b08fc6c2800b1a6e365416782331b6215e42ea82251aba083409a808502a6000c6d1833b225e07ca042cd95041a1d0440b87570e361d1440387890e82205c3ab823f1b0a002c69b8d95059e08cc6d88557041a050c04280871a32019413281850526368c82f833b06ce36cc369907d22291c6e2ea800b1a6e04d488081f28dcf083411f8d85001634dc09a8153029615d40c78daf100a3532340c519093d10861ed85c886d304d40c7825902d109260058d3704be35346d1818f227508fe11f84210dce1c6c340824906fa36dc6ca82fd1a9a0ba419b8369044a35721b4cda3001634dc09a9161102e1e1c1198db10da60da2373c71b18c21a0412482ff047e41dc6ca82fd1a9a368c1748337028642fc3738d5d12b21e3c8af46e782861a0417e8d4d1b4642fc38d8c6104920bfc11f842120ee0df46db8301069e1bec4ac896f04c61b9c6d94a7d812a453238dcd950492002c69b8c5d18c2083411082151b6235741a6834f0c07200c30244219b2a1a0417e8d4d1b460924174823f0286002c69b813518ba31842108d25216200e48aa8d5d069a0d3c53e871b041a088485f8db10122200c2f1820704c609846d98d190b3a180c02b858102de36bc3a68193102e1d040a8471ba2aa357438d8741102e1d340058d37026a2a4c6d781930b3605a411290be94fb002c69b857514f91c6e0058d371a4a00e438d5155801634dc69280391b2a04d410a9161102e1d0438d4421847e455411991551b2a09240058d3718ba31848ad8dab0842357410a8c6118ba08fc124915522b636ac2108d5d02861a0417e8d4d1b4642fc6ca82e9066e002c69b813522c2205c3a0915d0e371c6c53e515d801634dc09a800303da1e3e3ac88190f1e0dda210c58b069a0d3c2f184210c0d456e8aa8d950d020bf46a68da304920ab4174800b1a6e04d41c9857f007a45746ae821522b61d0440b91618e9a1d5c84d515b9b2a002c69b813502a6053c38d82dd031636bc6da858122b5457e0058d37042a04d482f81ed1b66021c1348d18a2bb45541248c5d18c20d341a78803008e450a8aad1551b61455e2a1816ea2ab36540058d3704421a0417e8d4d1b46092417f8337047e04d48ab88070eb645541128d5d0496443a8adc6890b96174424a85a707f1455e34082fd1a9a092415682ff047e1d446ca800b1a6e08846d182e9066e04d46309155044a357484d8757102e1e1c08d83570d8a0d941b482dd0da636d46db87130c121a1a8aac00b1a6e0884630907712bd450e04880a694fb2a4c6d74681801634dc53e8db10d02432e1108d948d0329f46d8800b1a6e1a048aa8db50afa092419b81351b2a450c36b90cb14fa36c411f9157044a35742ec868122aa36d46ca86d72286002c69b8249066e04d400181f322b31d5c40b878706cd455e53e8db10d0245546da8d9522861b5c5515153a1be1d0253ec24922a6046c53e51558286199415a51538d0245460a18669056929f662e8c61100629f28a7c7db0f3d4536130820694fb08fc1198a7ca287050c0058d3705ba451415a51378b0217fa899d0db0e811c6e0058d370aea04d438d51218286154415a50cb82a61d14403878906d51c6e0a9814f0e36100253ec68102860ad42a8855f0c0d1a06013801901ce1a046ca820d0492002c69b8c5d18c208541108d5d1b620d3c0538803884a10d4287468181c6002c858823f02860cc419981bd05220a4c6d18d4d217e29f2200c1931a990ec62c48684849344cc11f800b1a6e0ec41be8d951b6e09246d781d708020bfc18090671b6a0b7434046a78b061a12340c00b1a6e04d462e8c610afa1b441b68789100e1d140a9803d0ba20f6c6d544019b2a050c0058d3705660ac432d866501ba039c0718db51a4a42c42be86d10072200c3404249847e0ec41be8db71b2a44cc0a1800b08020acc158866501c636d469290b10d4e0922200c00b1a6e15d46ca8da32266050c09a82e905fa35342cd819308021d0440b874d0eae432c0b6909b00ae357404a8d188803002c69b8135029a10040a750cb801634dc09a874d0eae05a484d823904b235743148db2876344cc0a1800b1a6e04d419882e905fa368c6a683b10802432c6d785750b36064c0a78741102e1d340b6816900ae08e412582591a3235748908db2a19708fc549c1d7066910060a1800b1a6e00e469280e32196365416e8db487630cc417e8d4d1b460c0417f82e9226608fc0a1800b1a6e04d462e8c6107620adc86585510aca19a46da857d0802054c0a68033007a00e40c98dab1a4a36bc1ed8129024e0eb433ec4230a1d10062af800b1a6e04d43a088170e9a19f46d7859b032610040b480570472092c68c8d5d012a082a33ec5590aa2075c2e543b186620bf46a68da306020bfc1749133047e002c69b8135003200bc06e80e3055e349401c83b11b6a19f4345848701e21ccc3f987471526054a33ec00b1a6e04d42a7856d0b06054c6d787410b36064c40b874d0cf90ec60058d370072050c09a857d02a61d043a388170fe61d3439980f1090e12246d583b10a9e16146d7859b032619f633e8169049635721d8c00b1a6e04d462e8c6107620ebc1ed8daf0b36064c0b480a5217d44ce11f8143001634dc87f8d5d225b08546ca50ff9b2a002c69b822121fd446e10a82211aba43fe6d880910bc6) (ReplayFast.packedGroup 6 0x165c6d18239010a35ec0058d37026a18a46d9826304ce09a46ae8d4d1a320d0c2cd8057010e36bc0fa85830eb6201c3a8873502cd18a62cb859d0b3235346d781c10493160c2e541dd83ba36c430182491b65180e6d18239010a35ec0058d37026a098c13382691aba353468c860305ea015c3ad912302dd09260ee8db11b4608e40428d7b001634dc12488190e861d643b186031aba18a43c4c3391b2918a60058d37219602146bd8da304be353417a800b1a6e18a43c3c2c31b2918a609a82a3000a054a301c1350686085c88742498e9e368c0058d37049236bc2c186031b0a0da48978d4c8c07160c2a3c1d7068b172c183c5590d0909260ee862b1b6107768308da3047202146bd800b1a6e04d46ca833903ba08546ae826104be34646a6805705ea05bc11fc751100e1e441bb41dd810a35ec0058d370586368c19c8239026a054c3a088170e9a1d5c0f787891aba353413082f5217634620aac55f0d09052e0b7800703e902166d181dd04720c1c6a6814b0f0e18a41248741102e1d5c3a6823f1b0a002c69b80851ada068409a82ef227605a40b38d5d0a8605520eec23f1b0a002c69b80851ada068418381dd0c0642b40a5878714290c1e6d1823f1b0a002c69b80851ada06840a5830705d243ec314878702860d1450a81e70a8e44d2314c085220e35b21a2c08502961e1c1248741102e1d5c3148d5d0f1e346413883448f1f02140668d6c8c53052c04281430f1d0c1e042814b02860c1c3148d5d0f1f09b4832877d8bc602448724629860e02146b6814b0f0e002c69b820f04921d0440b8757068a09c489a43459ada002c69b820f06890c1e0428d6d02961e1c0058d370c06357410782490e82205c3ab8307068b36cc82f8d94860f08fc6c2800b1a6e02146b681a10c06357411e820f02961e1c124874310321df419487490fb61e7c3a088170f1a1d5c0a1813518be317462d8c610c1616b43148db10af2190c2ec910f0c8e36bc0f88345068e000c007808b010e34642a3830706120dec37286930c461ba42a788290b9220741e083db0fa636ac2788415072d18a62d680851ada180c6ae823d001634dc107814b0f0e09243a088170f1a177431186e506f5180e048814b010a050c314820b0bc641920a5c23f1b0a002c69b80851ada0cdc6ca82cf043644140a5436985de16741b445478b524532124c23f1b0a002c69b80851ada06843f8414b847e36140058d37010a35b40d082cf0295026604c850e810b09242a38085001634dc62e8c610f1e35741a6834f1b2a08843018db08f1f151c005912d1a6d151e11f8d85001634dc3c785468f1308e412f915f1ab9151e1248547066e021411f8d850286002c69b8c61023636541b28789100e1d143f8818f035235346d783070dce04cc4ad4547849220140c5854690ab44f43a24547866e151c3f88745100e43f46ca4547847e36140a1800b0a8e34da402c085100a08fc6c28143001634dc2a38a02900b08fc6c28143001634dc0c781a91a9a36bc2d4818700420ad42a885ca8fe3052c6ca454785aa0b5c2a38d248f1f0b3c6ca472b8b5a17a486881888493368c1248d950f0e062c0a1911b02961d144038789047e002c3c781e3010a20146d887f10e563572402c7870316050c88d814b0e8a201c3c488551aba0cec4024855847e002c3c781e31b5e02140a190f10bd243523f8c5e321e11e3e0c581c11a9a36540a18085217e08fc6c282ef0f0e002c69b81352236052c3a088170e9a45840b48d5d0b3a44ec6d985e9040909266d1823f1b0a050c0058d37026a09240c781a9221a35346d78d5d0dce346412880871b2a446c19d81ed06361e3a309c55f0c0109266d18085028609246ae8d9522360cec5034249810a08fc6c281430c2609243f84613828602148608787047e002c69b874f10321f7c83480e30e360adc6da855f0cb619a4333857d040a21540058d37026a318412f826104c635346d984510b3a28c4380854b0c2628ea886c085047e36140a1800b1a6e063c0d48d4d1b5e16a4886514d80ca062288dc00b223634da8a2c581225f16a488ac1c10b95443612f8203003e06123f8c09104051e1e11f8d85001634dc16a82d71a4a36d438dc1430fe10d9e2ed8255010e07c2042c71b1a9a0214032826506ce08946ae820d047e36140058d371b2a0b3c0a58745100e1e243958da28dcf09942d481c122490d9e11f8d850286002c69b818b035244340c24085844a357468c808504a2368a042c2251aba021c11f8d85001634dc6ca82cf010a0d9a0a5c00b1a6e04d40a54367841a002c69b81351b460cec0f6875b100e1d140a68579046636c2042c23f1b0a002c69b8d95059e1c6c6a68085044a35741068143026a06a46d785a91b460cec0f6875b0eae201c40b87450f0e1b9c1b3803d046636ac6d8838d0b0a1b5c8a2856a8e3708946ae823f0e363612880c057049a04d4880816b0a7a150c0a691531525440609a874d0e9e205c40c87410eb2053429f8a928e37002c69b818f041a1c6a0a5c14d21a6052c2bc8db520c236c2858c0bd00c613322a3c5471b691e2e3f9878aa137038c158c14305612a4e043824d03e1021610682251aba02146a6823f1b0a002c69b818f0e3704d41198db10af23654167814d0e82205c3a687570e36368a402c23f1b0a002c69b82cf06c9))) (q (q (ReplayFast.packedGroup 6 0x1df2373c13f0dcd43060a090c0a1031384840507f8a5e41fa89ec51d0a7314a42708538a27702042e88d6ea26b016c03d8017017d44be08a8103026714bc099506b8a5e41aa896c4f9025544ae01080f6a2370484097c52f025d444e83286b0940b14b4502510d807e01ea3a2c677152d1a7e34f8744a20f0b641708e88a1fb14a487e50cb8516195a3d3d0cb0f4d1ed63ee87b4a1ff1f1c41147c18b0e173239cc7c1095e207439c8110a1fb146c2388536a1f7146c2368436a1f3202c35650f5901e1e9a412c6b51012209c29388250dd543c635f852706e21a6437550e5890a133218ec31d21bb1a5435a40858a5e0212246c47b091943562948538a1a30ed41ea50cf8cb2433640690cb901e1fe2073c52d01cd35060d98d40a17f11a47bf50ad8d6a183485688108f8f1f743e347b7904e1eda85ec5a30c411e360a0878ca1771e243fa472188fe1c82856c6570ff71ff43fd481b8d620c36186881a9413282435850778b7a0f5283ac4050a1d283628a8a0c861b2074405430b8616132c1864a0d8d761a4c23d84d30cea283282fc6bd0cee284e1af86dc940f281c3564a1189f213ec1aa4a0f88f619d4247474d8a5e1d32500c447018524fe500893e941b123c3e087c7103a1f74405882910461ab4374862b0db12826849880a940314bc5008a05820641aa3c1c47f219d1dce17c83490ee620743c14a01940224fa501c03f014d1dc64138770940328242978a01142628c425d8a0d0a3a1c3429c4a0194221aec82f8a0f140a1a54501906f1012209c4128a009407284450786771405186630c9060a0d3023401850658f1220223e5c8270f9612c2830c69b0d3e15aa82fc703141e2834294851d0a7212ec5088705142628c449f4e878a5a28c426586fa9b6b11fc8664db38c6e1ad26d5c82d0f771ff43dd4d7b8d2a0c6483a4d4d89ae16f435a4767a13a1d9a692c1150f3d1d9e1aa8357055a1d9a68cc5a90b99282e0578030940f12ac1ea4a018a5e149c34c86eb0dd20dc41ba860d140e28045058121017604ba630c52f20ed131626284cb20ed1a0623f868098bf0b747434c5d85f21dd640787748e77203c39d4c5b8a5a1bec286812c946314b483548178d861b042b5480589061b0433547f18a5a1b14380449f88fe127a3f0c5810c01126e23f849a81070eec26640818102005404147db8b0217323e1c6190c3a15aa3d2c31705f11e7e297810302591e4628e812a8ef31e5c3bc478d8bc6081a3c4c82710491e1e090852f20ee0d5407e810305691d9e100856a8ecb05ec1894763876e0ffa3b0c81d10351d763e186dd101e207a172c29f05c91d661eb87578f8220743d24751901e1f0a3a6c10320ed1d162d186f88e7b1aec36e46098a5218220a7c03d029d1cd626f852109391c8628f839d0939180e048826d217916c62d885af099905262f4862281cf1b14042c6a10df500462af856301ce0ada002c00b1a6e00146b69113002200146b68239010a35ec0058d37026a1c843018d4d029236bc0d287f10e82205c3ab87610e7a0aa400690f90e691cf639080051ada002c69b81491b5e06943f88741102e1d5c3018d4d002208e409a854903de44ac6ae47359aba09ac89a43db8fba1cf20a4c721002200146b68da3047202146bd800b1a6e05246c282eb03421fc43a088170f1a0dda0a4c0851af61d146da865d001634dc2be87210c0635340e285a9027e00440028d6d0e6a07142d480851af6002c69b813518ba31841748303060a0a940a487671b561fcc01e83da8e8b1c843018d4d038a16a41244735830e019489a4721810a35ec00587871a6d180e0028d6d001634dc0c680851af6368c17a8011047204d43f88741102e1d343b0816700120a8a2cbc73f0e810f6e3a38152854f163c39041dd8b52052e2c085ca829316141ed85ce802302146bd87891b4500166d18239010a35ec0058d37026a05246da82cb0afa19740088337068635740a0826104be098c68c8d4d1b66015c17a859d02de1d343a7881710321d043b182a7000a43fc0a94011810a35ec0a48db50cba002c69b857d059608e409a81dd1aba052c6a6826704ca165c6d98d19010e07d43ad88070e8a1d943f082a9000a00440a9854b042e16646d891451b5d052e0ee8d5d010a35ec0a48db50cba002c69b82cb1b4608e409a82f5054a1d9c3f987530eba180c68c82691b66176c2ce814a8c07021c02b915703e907760428d7b029236d432e800b1a6e0b2c6d18239026a098412f82631a3235346d982f500ae167415290dd02dd05260058d370c0607742b685791b6205242a0c2272281052630181dd1b4608e40428d7b001634dc6ae83430e6a34641328d4d0a820bd43ad8807029115066d180851af60d0c11c915f1b2905262a0853d026a1d443b2816902920a9239ac735001634dc30181dd0aea36bc2bc8db10152451413e47358c06077429e8da3047202146bd800b1a6e04d4131826704d235746a68d1906860bd402b808702de43d40fa46039b4608e40428d7b001634dc09a85d50a86165c6a682f50e6a36cc13182690c06357468c8db10686015c043858902de1d3c40c875903da1e3e10686008e6b17542ed85d71aba36c411386298b1218022cbc25f04ce45246ae41dd9b4602146bd81dd0b2e18a417a82eb1a9a361413381bd1b6616641248dae8c53) (ReplayFast.packedGroup 6 0x476e0968bdd81fa2e6602380f68ed30b9487887890ed12e065cc8b8117722f7433b906f05ca1dbc40a4b9989a619d428a895f091e1a543a88b471732207c82f51d98f8e1db25e8cbe121fa2f426bdc3711af52f0e26a91830f921dbc5e182e50e0e2f9a172c35f05c92f0e3838bc2a3af01cc60c853918812df65be86790cee1c2461f4b7d96fa19d43848b8ca25b143489651d5a0de317683290f097b32f046238c5d17c9206e40d905e976b2f645da8c3d18bb43c41b880fb053e1a6462e51d3976e30fc61d8bdb01f61a548788371053e317662e882a96fb2df45c0870516fd46de08d91b6a3a30e8c07a8734a37f46fc1fb51cf8cea1ac28e6c60f0ddd472e142860f0cad472614283751eed1fae04a87eaa38f17c420d51c5878a1f2a89fc5e3227d470e0488206a383017c88651bf808a44a28dec3910a1d282633b8a0887870f0c35951bb8c3e1bfa376c3730dd9284e35e8a128a97152c8a78396a3731a8430d91b0a36f1b141aa51b584ce18928d9c3270b7e1ada8d8c8170df546be00a8186a35b1c2c57751ab82a61e863d0874a8c2f186c30b856aa353147486a51a7903e1b628d2c48b0f661072417c7b5105d1c7e38f8812a347160c1839078a343198c342519f86321ac28cec3b7089946162f89185082d466e13790a4a333012c1d540b5815e02d401842a580ca0a928cbc523212a04aa8cac43f0192195a335c2ad0cd5456e2028454a293164c8944ad389ea04aa568c4ef08352b3e25f850e95970e4c2464ac9872619b424d4a09864a1ac23acc3950a261d64246495f9412123a3a2cad112be147408a874508ae2b4a3a2c74509aa13645678acb15912b4e29b8a97897604b23a2cad10a3a2a5c56784dd21aa1c0c5658ac900e62b4c2de8745102242bc1eb8393093a03ac8a484ac95ab03ec18b8110959b012c1d64acb95a2147426e90d50e06182456a90fd08de2b2c56685170be2100c569915b0e89464e334905c952f2b54569870b152d464687f86d8a31f149c07d86990e3e20bc3744a978e8a202c8499183152d1d164af811515aa1d14096518d819a19528c5c08d014d4626265812ca30f14742708536a30b13bc36c51838a2a03bc33d848ea3031a84380517f80b601f28bac70b0d761a4c8ba517d8d8a1bea041c063010545ee21680a68ddb183c3765179895e1ac28bbc6bb22eb18343745173886e012c1d75171887613bc374516f83fe0d5a8b6c093014d203e26e880ea2d71aec34986e8a2d30d3c2875167824204ca8b2c04100f91d5e1eb87570915458e01f80a7003e01f2225d0970896103286ec31f21b945861db844e954f027c018474582061d145534a078b7a281a8afc4070a1d4576264844e901b0414406515b90161ebc20d47b38f661f12553d06f154d1ef63de87fea0ef0ed483b515781fa00c28aac6930d761baa8a9c5f10ca945362c783aca2930c9454b468d880a1132343c68d0aa21a1a887c51d0a6d44262ba905aa20f03f407450e3a12e1892861c6a10df5429e2c283aca13305d4884507b8d5a12ac1e85073880610ea829c04f07592a4e30783750ddd28360b8830a904f0104022849c903b041440cc0610999203e28c8534901b03fc01844ad89b212b21a9c14106a5201e3848a0c9003012484c47fd89aa41ca3f9c2df220d053e2bf814e8fd70504871437982820de23f1c13715251cae0a0872a8fbf065c85347dd833e414a3ecc139221d1e5e09a90c282cf04dc0b342a5827e41ea09dc13b05490aa609d82a8854704ec151416b826e05aa0b7c13702dd05a609b816883e304e40f841ed827207b20f9c13903e507be09c81ee83eb04e40fa439787160e5a1ccc38b07310e6e1c5839a892311ec248414d826a05320a9c13502a5123e23d848e891711ec245449388f6124a375c5270dd51bb629386ec8dd3149c374443f8a4a10fa21dc525087510f6292843c82a304d40a8476f8f2e1dba3e8c7dd0fa11c7e3ee871e8f571f743d54013900e004a3eac8190fa91e6e40c879a8e8720643a147b38ffa1eca398c7fd0e6112c640784b08faf203c40647cd903a1f323d7c81d0f5d1dae40e876a8cbf209c32f47cf904e1f3a3c0c8270f011e563ca87ea8f431e543d047938fe61e4a3bfc7f30efd1cce3f987328cbf200432f454b8fc6152a3eac7df0a9513c63eb84f08fa71f5427847d18fb213c23e7c7d109e11f363e984f089631f34258471f8f9e12c2009c71f002545062cd816d826e05b2377c5270ddd41be34a906e8d3f14b434f473588fe1cd21b3c13906cd29f60a08a7ca24b04fc89246038282180a851c1412145420e2969082a12314ac84843a9871a0ea21d7c38d075d19ae241866a81d31214074415d827a05720c3c13f030d062609f818884070504101453b8a5214ea29bc5290a6d14d62948534830b04fc0c24183827e060a0c0c13f0301128e23f84a2893b11fc24e44a188fe1282206c39108190eae1c683aa875b0e341d6444f8a56113a105c141041508160a082048413050410442078282081a228c52b08a11136295844c88a714ac22944558a561152380c52d0e011be629686f88dfb14b437e4d37801634da15bc143056d0ae60a182b8856b050c15a42b382860aca82ec14320b904c62978130825b14bc09646fb8a5a1bea37fc52d0dfd43f627090fc900b1a6c402477d8282)) (q (ReplayFast.packedGroup 6 0x1c345bf91f713e526a607c8b4b13de0cac07c89a9169626624d4cb4b0a3a1ddc18a868709aa26a45c0867b13f52e0628e90d509720c543bb8b4b01de39245c086fb0a1a04aa5c0c0ef178627ea4d4c70d13512df67198a138562045c09543b386560ecc07c8b4b135926a63818a1317b10ece19580f916960ecc4d44b4b8a3a2b2e08a812a876703e428e877706560ecc4c44777823604aa39ec513072a46921d9c0f906561a1c33c89af133e0d7c0778e4081f303e43bb832b13560ecc3bb873d01d60c5426d89ed13ee145433a848f0f9226f44cb876f05c91f4633b89bb053e1c2c7db476d8fa2208a07cc76d07662b2c33b80f90e1a147486a84cf0a721ddc343912b06561cf484d80eb22ca2d2c4cf89a306be01cc6ce4b4b8cee0c5434a8b4b136a26ec07d83c300e6319a5a5c35f053e3e9a565c76d01f21c3428e85390eee0ecc343912b06561cf484d9165135e27044ec89f1053e01cc33c8d7c8edb1ddc3b6899a90631c2c35b476d8eee0ecc075832b062a2624385876c8f8f0a441c2476d8d2a478c4ca4491a3c6206c5eb43b381f20cac1d9849113590ece39e83b30eee26fa1d9c3b301d61ddc4cc89ef062a145433d82e50eda1f1c26a848e8eef124407c44a5a3b20b921d9c3b3188112465ee8a30876703e428e870d21aa12e425d8c5b13f503e639e80eb06560c5407c83b317ca3ec46238c3b17822e2414f83710e06135434c80fb05f21ddc1ed811123ae03e4195873d0766147462043b387661c1c5da43c797060b945ef43b381d60c545c58c3d0cf62f0c41840f987661c2c07c851d07661c0c86a84e1099e0cac39e80eb16fa1a1c84d83150ed20f1c2488c3f178a2e3460d80fb053e33441e144918e120eca1e3c769172e2fa45e58bdb01f6149c1e143b381f21a1c195873d213603ac18a84a516fe134c3b483b3172e2d3c5f480fb0cf2149c4af83c30a262f445e543b38ed2134c23d8491171a2d1429390f101f620a441590930fae1cec25886b502220ecc2da806f078e2d9487e84e116e20ff42898aca8ed31a543498bc4892319e4269895f0d6213a4404880b0f12424c2488393185a04544ff8723a1e226ba252c73d01d60cac18a8b81094a136c18a80eb17021a4c8f18b4b0cee1da439189a896970c540758b810d26478c59f872323e1206e33b881a894b0c54075869323c61cf41958b93094a04544dd40f986561cf4075831509b630e408a8b8701f22e5434a8be117024784252c73d169619dc8ee40f9865603ac39e8b87062a30e408a84a516fe2e1462286790d7e03e2252c32b01d61cf45c384db062a2e0434984a521e220ac3eb86b10cee19d45bd44a5894a477c5d94b87862a47d49038705170e2efa903c709188947d69038be0987347d461c89c1240f1c145f14c3998722ef43828bbe987327dc5c3c4db0e0a2e1c61c867705ca47648c151f5a3ea26f434a91f509b627dc8f8cb8123e247de1b891f6a3eb2ef48fa851513d94816107821d04363cba901c215042e3da2895c0152255480602691ff8b2243a28edc97306e6267a40ac81506e225d240ac36f06ea270a3dfc5bd131d1c8e08a91da8d67005c01380f6894b2ecc33c8b40878711ec1e187bf0f92424c3e58723101604441e386b2878b419435a43c388f6129424883c502221cdc39187cb102a0f0a1e2c3c5079a1f2c40486b2a3fb144c24743df87de0f7c26645a78b4e169426651d388c61d6209cc139041e053a42ac21504363c4a1b6c14d10aa0db262fd1d323fa317c7d451fd858e0b2c75351d39d92474c80b51f98b1a08d487451ef8e122e1a8f4c4d312ff19e4289895e8e7b011c07b80e118c2038c013802123de47a408d80eb06560c541aa835109fe47e44bf81f70e7947c628a91f0a3930e54246473d8d0e029c39e89fb13de26644b5867b23f91cf68e4873d23e227c239ed1f1132a27cc4d489670cee0d8c837830d0e7947268e48515132a259c33b91fd85120d8c7b651c993e227dc4cd896d21fa19e44ec807d051201cc6b9497f808e03dc2428027025203ac1a980a512fe47244f8851313c5472628a851713b925fe343897f13f627f44f789ad1332260c33d91c892ff25fc8f8d1f10d2647ee34a89b0a3e3134c8f8895f0cf2266a4bfc9f1132a27cc4d4897f0cee47228fcc2930522428a8fad1f513d947de4ca89f3222719dc35d91130dd547d626991f312be47c433c8b84a3e71a4c34a8bbea3e319d44af51efa36e038c5cc46678cce41728f6c66520b947ae3828c38a3d31c0c08d838505260a4402380f7004e038c8f3c35521460d422fbc3630bee403a8f2c22d0f19474e1618fb6a38b07dc1ab4bb5a38a20c618a8fb1176a135450981151061284e5da85150cf6460c3a8881f142626fa8e2d1c5022a26628e2d1db133120c618a8fb1176a135428a867b23061d4440f8a1323b626fa3bcc77910613ec65ec8b8896ff474c5bf4c2d88f6134c07c8b8d178a2fa434a80fb20de0a7c4af8809102633447d885130f960f6c6228c2d15aa43f41e28c1a81f3134c349895f0d62144c404880b10261e2484983db0dd6124407c8b4f06e22d1207cc7890a4e11ec07c90f115aa03ec5e887cb078a2f2a07cc527177a2eac87e89af174a04b407c91c50221478e26991e18cea477e28a895ea3bb47748ea8b4aa3bb03ac18a87691376) (ReplayFast.packedGroup 6 0xff42de885e96bf03e41994b5d887a0cca5a7c263168f17a41024b43833e393259cc1cb218d2c065c18bdf053e2eea57cc31f064a2be257dc58d02b50a962d682a4917b146426e90d4887b10f445e4a978aaa159c34248cb8aa6159434240b1816e02c401848c9809a128a250c4fb152e128245bc04d00a2127245ac54f0c4922c6290849a915f22bc2f985f1153522be5b885f5154522a629087768dab050c0a08351115110f607c84dd0a324354386843d1196232436a899c887b03e421e88c31182266436acb4b0cdb0474835811501ea0404834812e887b0c5419580f909ba146486a870d16721a641be87030c12115c21e846f0cda2d942de8d4d00e612b436a899a8cdb03e430483150a32137486a837d0e1a0cac59c843d08de11b434c870308ae19b45ae85bd1a9a01cc25689910dab03ac5a5466d8be2145c35d80f90c120c5428c84dd21aa0df4386832b167210f4237846d0e06115c336880b0f5e1d8458086d88cdb1a6426e851921aa1c0c6a688af116241bc336849b093e03d41d6854d0a9e1b54505898e8dab2bec311828506ea183c7ba443d89ba146486a87030c12115c2948b430daa43f421e88b7105220ac3d787d7116a2da483785170be22c06336849b0726107245ac4dd0a32435438188b7105a1fec415873b0fae182422b860d082e22cc45a80fb09b641bc336849f01d604444c880d30caa1b5c7b58a0b0c4d105e28b8416887b11fc46388c516ee2dc48e8860d08062c0441687bb087a02a408f899a96031a6487886e90dde2d3c35c837502360d5c2878b0103fe08042064b438d32353440487b70f1222dc5bb860d076a45c2277c4ef087522de34c86bb22ea1bac45b88b913260dd45058afc8dab1a6426e851921aa1c0c304845716ca2d7c26d860d22ea2e2c416866d0f761fec24d86d5082e10a45ae46d589ce1b548c6843c9673137428c90d50e062d0c5a28b470d262ce459e917517ba20ac28b8bda9673136c26e851921aa1c0c304845708de2ce403985bd1a9a12b440880eb215e12741c983d697bb1a4c26e851921aa1c0c8ba841710562f6e59d87d721fa353459c44178d7617c426e851921aa1c0c3048457080645d441487af0ec2105c56486d8905f100c306841b105e1ba25ecc6650761282e08e83c720d6045409780f50202282a5ebc6850b1e12725e8c4f909f60d5a5c5c7050d761ac635890650dd12e162d881888817102c018472189be1c825bdc5e108192b2e2ab85c8917b03e456588bc96db011c025849c9597265c023852115952d061b08b84917b22f44cb48bf86ae464c1a848bd917e22f408e811f011a00c4080906a823f0474098812f0202047a490d0610dfd0f1e290906b023a045425d8101025e1274046804b00610ece02491f881f30ecc1e38997078e0ecc07c8b8316f60cac5a08b850a2a19d43858b8b12422db25d9c08d01812e2e837880b0f5e1d845c584ef08ce471a5c5c5f10db124ae40b86198df6186437e4921822a148c09547c98a1210da3b7c12106a9181e25d84c907f917de2af8688892343c43bc8d7a823b047407e812c878f0ecc07c832b09220c545dd89f5186a1354077892b125a04543438c410cf6460c3e4876f078e31845c98e41020204bc1b1808d15da02840184491876603e419584db092224844918bd1022a1a1c61b8677171631845c98777020204bc50882b50a4602342a8855f184200c40508ae70c0e17da5c5cc370cee04545d9869517ae2e2c1af812b202e1dd48f54bd1876612444f64bcb8f420e5a248c32b076612444d580ef0d0e19e407c8e410766124418a869513ee0d8c8f183b312d2234e3818293070912460778679076603e419584910d0e2ef44698b9506be3902469cbbd022a234c46a8c6117263904080812f011a0d8c01880a1156112465e5869501de19e41d984db01f20cac18a868717a20a4c0e48e211c8212441618121172638cc09782b50abe1b1c53e835697a30c5433c8491070a1c0c4af85110eed12465f081150256145424884f90e063a1c8fa4bcb81de19e407c832b066e0a7c3438e330562039408e812c978704748834bc1841e3d4a5dac115025d2e4e07e8c6097170c54381812b0a22206c61b4b878d8a131437d4b81888e11d25bfc40308792df6080915693531c343e84831985e184459547d18eea435425c84bb18b51dd627d84f923121bea39ec5bd16cd1c7e35e85f10dbd0f0e05d812e876703e418a8b4b076626a434a877509a60f0c3e8871f0e061c3439e880910621ac239ec78921e2267238fc0f916960ecc4d487750fa21c7c343851d0a72103c8cc851d0a76115c29c84d3131e266c1ca86751fee40dc369873c8e3f0f0c269869516960c5438f87030e1a266c28a86750d7a1ac4404880b0f121d8487886d916e617cc0528aa48e3f2d2c28e83150e3d20c633a899a8e3f14e429d84d308f61a544cd898f132219d407d846d2156264c4188525076a1c7a3e8c32b01f20ecc4d48775078614743bb8679053e03bc3438b7c87872d2c28e8777062a1a1c4c589c10cf2134c34a80ef01f631d48f183c30e0614e44da477593520ecc07c8b4b0a3a1ddc1958315132a2dfc86a84b90eea27cc34389f10df61b0415987d08eeb03e45a5851d0eee0ecc4d480fb137626546bd8775105643c438289f096ff136c4dd86950e06)))) (q (q (q (ReplayFast.packedGroup 6 0x49f629690c10122143c3618208a4f716242c584a2a4f315442af85fe9c6f38dc0838d88a4ef178c1025275864a206a939c58d21d107ee0fd8356a4e3164489851138d26444a864c5210f064322937c5890d0549b679a8f13043639aa935c3bd08a949a6290850e92ff0c944bf526783ee09d25ebcbd71b69499605c8030a4c713dc285812aa4c308dc053525f80e62e928fec0ef0cf247f259fc6750cee2cfa92ec141046d490e9218f42a1430454835812f011a428292dc4b922f9467e34a919ea4b306fc92bc05f00fd49562c88684a4a70bf413a525188a211541db8478a49f051c750524d8a5a1b1468b8356a193432425150cf88ce184486787bd1941433e3088b7e95a3005400b80bc8ec7138423787628dd7433c35a44e98fea1fdc3c487af0dd613a4568524b81e603d401852498cee17c436d47ff8f6a1ffa923c6ad061b0c3436c4b99973204aa922ce7721ba3c328e2cf4d201e08547614fab8d8a378a5aacfab0cee19d45aa4fab96b619e45fe4d03998e33fc31b8d029bc7046c8e24dd39c02374c10a8de29e2f3c5c79b8fab067a3f9a78bd2451e5e0ce478b524586860cec7d252439e461aa47a652418412153c874523f871e1204266523d8bea195291dc2670e0148e67b18e7104423df20bec17d030d48de7b18f6d091238a21ffc3ff07f21614894523580b648ce01f807e9f6b3d047da833d200548c638890d4a15b2dfc3de86568d5f1a4c85644a78d5e129c35b475988c616f43ac522f8d261834377c6ef245b36ac5bf4ca989a632a22fbc0b321210f5e23183d6891b153c2fb43d78a260e5426d8d4d0b7a202c4089093215e123408383d6a4571a8434d82b4a4071384237853692ff136c077897ea3b712dc29b51c98a264722850c10101c200c261fd0a1187d2e2e3498b8a8e3f145c38f51d389a2474a8d9c4db23651d66268875882fb04fc0be4ee183523b82549c69915252f762ba8bdc9e930b647a450dd841e480a40ad1db0dca205232fc4db21b911f623e865e8ffb0c5c3fe46e38b1e1b8a914c1bf2381460e2d1814a987717a461d4b3980862ce268dc4d52305053e09a814e8e5709b439548078a4e201a641c4dd1905114e34986ea8817114c22883bd0815112e23f8d1a812f11fc290850f012e112a90cc38d0aca154c29092189fbb3cfc7c082111ff922ee45d8fdd05a60b747484fdd9f82403c16b8ea0918f489c44685f5122122ee7ee8ec3059e403a3aec75d117619d4463475d8cf219dc493448f8cf61d7424752278be217cc43c50498b922dc482452259052488e3b086d8a44317c4417c459105d43ee1c6839121f5487e26e8519093548761c685650aa6137428c9218a437146c86a52198d0a126a90bc6cb0a1d48562a985612077180405285fe995319d46544ed7a0723dfc318903a9caf188c22a4d4f839605725a1c49509991f7e5a18ed70fbe395c0d18d4ea4270a3c1c04bc197823a0276bcb431ade39d40c88ed6a417073487051918a4212728a9c10306210de604883788f4f117486887a70cb138be66885ff0bbe1be2654c5152322123a650c46722a5320e28c849c8dc712641d746db8db613a43714c7f812a17a47174c5d89b6317486e4c7b98fe320c654821b18f5320e1088c8298ff32f463f82151941447600a801f014d32369058c8d043608846644c8d98fe087c6464a598096162c88e4a5394ae294c33a8a58a4230d844de4b698a5614a45b4520f8c1a2532906cb310e122cb2684c0ad13d132466848ced044232428f2c09123c931360a1814106b11f7609b87dc8b2f44cc0a842a98b2e0aa2624cc491899320e1078c82a417338465e821d190548260488202a40f16a40c151f98b0e074c021815ca3d7071c8f551f783b20a6a644c52d0a521c52631c50109fe4712624cc4918c6068c6444c49834a3122662c3f300fd05f62ad817d0061313663f8c4d0356331213bc05f00b609da8fac9cb072a27128f8c52d0a5e47c48d289d2a3e314bc4d051eb8b52017c0c351e18bb207c2624c1b118912ca63068b28a3bf16b40c151dd80ca060264bcc83197a063464b51d980be061264ec05f030132562d4818498ef32548ec8c77034a32728ecc199031a322264acc7f198a064c64a51d7a266096a8d2c3711365464e02a9106a31b16b40c2465d8cba04ea8c4c2ef02d145c6128808703e1455e02a816ca2ab14ac297808d1f61096e02b825b220f16740b550ab8bf615aa834c08d017d3ede02b859b02d53ec602d80be9eb316b48924f4985a20b54752495d86e62572770c1a50356359a743c09504d6081a53ec03520b5089e2f1822714f939361f490c89c5f09bc1034d7b9af638bc16d8e7e9af70b141618e1a9a8b1a4c38486e899a317742ff4c758e0a4552633c3ed0b0a01141d746ed8d7e1bb2105c0910415316e022858507da0eb261fcfcf1eb2190c7e64c3d8d261ac261dc263040d30e661b8e8f1cae066c69c4c37986e063c0d38d4e986f361c0c88ee0986b0f042e44a2d8b7a28b25a1cb43034a06640d88d2896872d0c0d581931a892d0e5a18d2c985b30b47968e9f041e3d9a616cc2d0422086c7324c2d9cea08547854c1b8bd2470a5f4c02705692f7e227862497bb064c0a64bdb9e92085475f4bbb832606647374b71925a16f44824b69885a11d242fc5b5004a00741c6886900f6) (ReplayFast.packedGroup 6 0x29dc2f985f1127e029453243d394e20f4c52e90fd0f5a2994414840308b629dc3d78517238d0f4e52b8a7112a626a453c8d2514861a6407d852709b201cc1da83d30f9612c439b882b087629b43fe8a368877295c4a98d25148629c44d48a7910d2219c99c88bd149a1c0c87843d388be0ed41e98a5714e2254c4d48a7909da183421d43d394ae29c44a989a914f23494521869901f6149c3dc87bb21ea1cec41687ad14ba136403983b508be12c41e9847b072629b464180eb15aa28da3d6ca5714e2254c4d48a791a4a290c34c851d0a721c0c8bb8a7688371eb420d534380b62eca33fc2170cfd4d066cf83cd1ff14cfe015801d014d4cf6014801b014d4c5631b864320a94c16362870ea45f116491751e9947228dc51d880714652a463858a90a31325542f8894a9b571a4c8f44c49a556060c2d48c48952319dc98a4a8f827a4c148984a898086057a542ca851f1a18d47c34a858c7a18dc81e4a838cca0aca21fcdab087d2a062b987dd14ff0e5c438c79b0e9d21be362852d24991c9e4d48a9110de2a243938807151d21be54789590e12136c438886f0d762a1454185bd267234945408a7f063e0dc44124a858c1243f42378a84832b06548c44f9d8bd6082274ace951d0a3e9c1678f9c9d2b3a5475282bd1f893a5615d82c31d294cee38688bca6731474336533780ae09140b542058bd6081299ac47f09061a2a5aecb5d066119b608a8b930eee19b45cc53338d8a1be2998c583060e173a71cc3cd072d386e04381ec950f38d471c82dd1c3517b62f68206950b2a1420b8a86a5ff046c04f80a523cd205e40b92fea65f008c01480bc96bf2d7c198466b8d3a19aa8e4c4d123914656230919490bf0e3c42f475789a21d5a8d8c6a123611e1e98b878694b71b5c6b9441d80e6296a1d3d1ff074e43a2156c2ad08394cb60398a5ca657121424182b4a643422c1349320a653101493552f180924bc2993c4bb06254c96362811b0a5a0d5c68b8c1b097e1fc28dec48123792f268078f3304263db25a2c35d179111462028450967f2cfc5db867916894bee20292fb08a91b7e35e85f30dbd41d62959074a647400c36b9040a4cb10b4212844c816702cc932523d851248f2503c073140d4c86202846b233928fe193831f147d36be6d78eb303223bda95dc5d11fb1170e2e183230d6945be091916f00610c762df831c87af4aec1eb4c4d82363132515c325064e28aa98fc0350af20542371c04f0dc54c760ba806c904b1a4c412531b809a431a98cc19723254c5e0a1814106a14c56253880b0ec24922989c58b0b12126a8cfc677233d1ef630887bca48f1aec3499246a623155c30046ad90561f5c356530f8ac6180236fc3610dbd123e28a848ea61b016c01851cf89a6473a83dc67520f5461628b918483eb09540fa530b806a0542984c3bd210d4c1e2149198a60b154c01843a7874e128a981c57f02a54c0603280bca5ff1f0c8c052fd8d420c42507c515141d45968959164a5f712f428752f9873a0fea8edc51b08da476c34652f788da14da97ac3a7243d4b3e8e892cf24954bce343850909f246841d38589086d1ef632b87bd087d45e60eb85d09c6f0e4c71b44a9895245e21e8c5bd09ae1f5c1e884ab1a9941ee231907a894f0c8c253507b8a260e542de907aa49b493428752f18452450a977c20d22d94bb635087f0a0f7135c83d417182e20782975c4e108de14d283dc48b0f8a424c857880b20f5129e2df84a6a49b1b1492692e986ae4b9e2f6840ca2f31f5c8bc47b590461ed420d465f8b7a197a972c2ff09991a0626e8680a5c713841db846f07f12cde192831f166d48c61ff91bf80960fe2564c51d159138de0758c82959313745b68e368ec7138428e92308d6f11bc1db84e1237e1d8a1e8c7d721ea1adc56483d0a5c3027440652df88ce17d420d448f81de123a96ec20f1d4d345e68b8352a5b716042e4417382e6078296cc5210d0d4b5e2de84630cad4b5608c850ea5a712ec90c43078a9a0c1a968d095259f203422552cd9f8a0b6c74a4d7b9af63a247cc82c91c694b2e90c8b6d21294b262d88186a58f154c2ad85ca9dfb3aec7e9818f1df9485e2b285610722485a962c5530ab6172272bc55b071e15841c88e56a58715542ae85ca92bf134c4af52c1802a029a95fc08d00b602f295ec31106161a7415b529f81f24a7a8a4c05122914aee084810f0eb11f4e25887d2a573153c2ab85caa56f16fc37552b587e61742959c11705714ac60269272a55f153c2a886ca88a7038c15b43c58d26114c2df83c4a55b1984342854d0d494aae0c0818300d216c28a6d00f1f22086c7614e3789ba1a048a68c8288970eec22544e78d26139a358c21b1d89139e26d860f0d6110760a182ab02fd106620c84e70839349e6938e36a4b71c3492d90d4945b16fc51650a787ce429a217c593085d4aa6148837e941f134c50752a782364a963628356a547049c28752a1a5020e1294fc29307110d162c18344a53b16042e485570bfd4a6e02680f6a5330a3c1bf52978dae412a0aac54f02a94a5693c83b0a527016c03d50c38e1a430a948c70d07054a3e7e98e9103563622693c109021e349a946c1091c7d4a2e118860481ff0c2c18880ff056d4a267ae8fd30c6e3f6a943c22522854a1693c926ea5071a8437f52818466181293fc4b50a1d)) (q (ReplayFast.packedGroup 6 0x2a260e98a889577141427f84cc9573178c7434ab797ee184458f47178d421c5a55ad1170fc1249616b8924955b073c9384aab8462482a554c70b20f52a968ca90d0954735a454dc0cd1a292a6604692c1176525b63829112832f34cc0cb8e5092c3258471a810f1a45258608481071afd22468f382070abe0ad23bcc3710d321de487848258b7a2092446c81d104e01ea277c3b508ba18342778d44911731348b7487d8a1e107c8b6487b8a1610da3d2c7a510f62ad23d2c87d12d91de63bc87a490fb2a8c3a28aef15e603ec446888b235a26a457b849126722b123d2c0fb053e1e9243dcd2512d912ae134829688371aec28b85f108ce100c30684ab08351db63b6871e90f302ec88d4417882e1d1243bc269176921ce8998a7c882f21cc20b89a921fa46b4692887b15ba2aac43c887715be03ec99c8abb09222a6a43dc417135246b428e8d25240621ec57b888b111a2bcc571933926e248bc0548bb490f7145c69289a9235a17c443d8af515662b8435d8699105d21ee28b8d25135246b443d8891111e2adc26d93390d2a0c7c563881b154921ee28b8d25235a1a4c43a887b10fa2ab499c84db157a206c54e48758d261aec53348298a2e20ba20bc4e121fa46b44b689630a3a46a428b920312d617c4386896512de105c8ba86bb12ce20a433a922290e72b5c4398875235a25844d48d2526722b645548ab901f6124454c51ada70a4e049b48703235a4e2e28e90d5271312ec8355385a7024e1457a53878e0643529c2c70715e54e063a291ad135225ac8d689a927014e0e25c86f8955b0c7c55653818e1625b245bc8b723fd4dfe4b585bd12c1203e407921f0b0a0f9c2e6537d87e611e2187c5590d460adc187537b890e1a1a71cc0371c714de63818382894b19ec0778d1b062e12929bbd1711a913b760b28edca6eb121423f850717314dce02080f6a6e32ad41b88ac4a6df04c409784cb0a1a1bea9b6c18323ba06042ad8015023d3b761b78edca6d7011c09544658a2611929b4c96f0e0a25b28d6d1ad15d94d9e28e853aa59322f407c50a78852429a566c58515994636133918ca2af133418292c88cfb012c33e916c8fd3436c3f49157063e1712120c3cd006e17d4540403b807609029b2c05d00f54d8e1f4807c9a33070468c478380960eb43c191289a9f075419a46718086353a23ec3c100f90a8634a8671054211f29b0c26526011e863d0814ea6bf00fc03e48c980a223228c0c79f0a1a46029aecb7d09994d6e416873101b54d6631886431a014d5e02d910ca6ab1c0c45e5169869a45a29a9c51924054d4645e86871fc14d3e99d870d16be0e1a9a6cad5078d4d2e2238626a69325141b98956a68f29d41b98375128a349451e430b828604fc1854e398ae638e2952c121254915162a2816c83e316742ed824f03e1150e86d90df018a150c3f153459e5a3bac1268dfea6234c4472a819f1b5d4c460a281ab1b5d357679c83cd1ab94c2e28f839d086d4bee80a8f35049e3bc297bc52b0a464bea966c0bb0e0214242868455099204ca94bd32b20ba19a4287495f823a02d233cc679064a257a865d0c10bc6026410448c38b7e432a357c4610d5d1ef6011802901811e167ba88c28ee7120c15b44a9815a1ef21a4c69506921dcc2548784a4f70a243a24b758cea2dd2910c0c71ae1308e33d8c22a3af3dd44cc48c3a3ae266a3aec75d11853dd67ba89fb0cf627ba7bac6770cf227c2206c52d0de6024c206850e9ee33dc47ba862b1ee5475e33a899496ab045441e883921292a362a6931095171234314495996aa301c5fd867b16b124962be930a91872494461867b1269103684b844108191c9e5458a8d0e8a1c9c4ac4b4781ce08145a386f8a0db475c8368ffb0c563ff28ebcfff200e190480650dda3ae481486e8f02a3af39bc75082131cbd471e18d8071022145de94b9050a2e3069c0cd8e50a2bf3ba40c78e9c950f00f48d583968fe72a1c3f992cc9cff0b7473f514b858e3a52839d07305820b5c74050739d120b2c7cc4b2f8e162cba0fdc031024607ea3abc52d0d42133428286fa88cb11941ca87569d0b01040ea9292887f183421f91749c67183423086bb19421fd4255c7b70f1241cc25586e895ab011c8504a6d8a364bda533c5172441299625c90d494bb457c2b54a4d80d606122a5d0111d4e085c79a45498d761c1c374453fa62e1b1435083572132048a154c38b0a95020e1348b81088e14cc5d9862708e61bd404141eda2961f8a006c1ed03de000c006853f0a920aa40a9449fa4f6128c24f843309be2b32521c26b0b52449220ec0710839219e2ec917087bf0f7c2e847fd98021c24602479784421e5a0f9c5d903e50b368eb8150858b0b143fe886705ba0b0c71942c594860b1475282cd1d010b1616282df1d09290e70c8e1d058e3882433c7fd1c620b2c72047fd85c20b6c1648fa68f5b007c00b807a8e770fd4040473787de1742293c57502a113b60c7815089631d543af81f182d6001c0f8443b89c214d21e9ca7114ae254c4d48d25022a29e452183d314ce0f0c510843b0fea1e24549870714ed10ee538851d07a6299c9018a5d08d210ec52b8953022a0f4c53383c3144229c44d48a790a3a183c142853b08da29dc532845f8e0e328221dca5712a604541e98a670786288453889a914f2183c14287030caa) (ReplayFast.packedGroup 6 0x141c0998c6b04ce32d425f8505247610e46578ae312ae06a40d38cb118962bbe1f9923295c7000464982670c1a32d2570c0011926141c28284c104ca04cc25e850304ce115465a84bf15bb48ec4e4860d13a52b1e1e083cd079e32b49838cae8e7f00046498637019232d41388c6a8adb031c635453d8b064cd2276c0d31895035e06b8cae854715b42be9335196d000623f80010afe15e4656813b94b232ca000c0010e9e1d0c25f83150982058c18882a3031e11fc276814d007a32b452c8ac7194d000625f83150982058c18882a319560bbc0c7847f02761cfc3a08001228205b4658853d09da00f401a8cad18ce312a000c18f08fe000402a84ed0a4e312c2bf8cb118ce32b22a2c05704ae059a151c2bd2656328a09dcca719560bbc25f83150982058c188818f0a0e14142418485059e0d5c15c8ca306720a8c09d80090a892b6601f8481090a02349864ad7958e322c10c8c78958f088410a8cb291ef12cc93f48dd8a9a153c31148a788fe49a2452c025005602f244cc467181d1fce3f988991e92387416b8e409137226c8398e94913b22745ac48a18042009c05e489d8e162d6a44dd14b11ed22663f98f49059e0b4c7104897837e237244ac8951f1618fc7c748958c5a18cc7c443d7825e22741eb8897113211b428d853b0e1a225244bc89d025e2294450851d243a480c44d8aa9112d0f5e097889d071e0e442b0855b0c461134237889708da226445388a10e121a4c1eb921d11352b161e68db0957b0a1444a4aad879a0e6248cc08d088e019448c4aa58e0e38ca540c0371501246e142891a91cf00f44734a758d422d1a33fc5790cfd28263269314920715fc481422b845644fa492c1a712491e5e2ee87e08e770b6c3cb457b83b61cea01dc57b0075281e382916a927b198435349319cae04ba494c0431559249e117920a924708d457d409b81364b9a2f6c09b0bd9247e87d812e923b135c503417f861605fa48dc0ad219d245622c90ac8a3f46e494143a78a3e0e9a2e1c4d70b852446233923c8303136c504417d82fa0602483c70b24911d963518764920700f41cd417b82f60c42335c6c70cd5240629185212251239e2bf8bcb029d237602f918c84e309c47ac48db8af2416a3f6c7ed0fde437c86291e10006054a46ace8f033e393a468c24f04b23c6a465d1ef170522e6239921b08ed21d643a88b91ce6066475948b9832606347bf48759dee3b540d28e5490bf14bc28784c10259213e0a080170056025408f484d8cee308a424c57914f920f60838e2a906f20ac51d8a29146e3174513482b82064af23ddc115009a04f408e852f025a12ec07b90a10a42154c1c691bd2342126a3c3c61f2599060e11c81831db91afe42f892e887f40f4820862b20850e1e2df82870cad04be1c3812f087e2382303c481242d10fe41b8387025e239c28e81150a5e1204303412f906e1afc097892f1a4a318446a84bb0d2a0c7c90c8923087e03ac8f187030e0a2e1c498443f906e15943bb84f90f0d04be41b874d106e048435f88b9105612ec28e91a91196486429b87030d721b1422b812f0eee02a4075843f11b624f449384db0c1a233c23d882d231e1eec1da8b7f120e43f4488443f887e237440388d0887f136c34a831f23c624a4306843f10ea30f41da890b21fa20f2415cc61106d1ee63dc882b09dd210e34a80fb0f95210625d8c60907b210448147f1898a1fc241bc849107a0e1c41b86bf243a1474421877724b621340758807109d106e383841a91d706bc0d48d2c919f183434c86e8915b122471f484b853a0bea35fc38711d624b490e811b0a3a00bc5cc4387870e24b41c386bf1095217e33a8922908319d4483483f9e623c3c10d8e6890473cac784821b1cc51afe35f81150a5e0cdc240851d0c0f26a490b43878d7e0cdc24083870a52147430389a91045181e35f8387243a22e42b085650ab6154c421884d0d061c2c33a8607107e4b142de90510e1a1884427860d2099181e426870b0a3a14e487e870d1082106c427438790921afc0158025271248645da838701f222b41bf43878aa6156c2e58387242a28c49c48337005e159469282b9071a0074012807b0c0e11dc4718c0d10be40747d983391ff5217e2df885e8ebb1c2453a43878ab60e1c2a985cb0a5e4e242b08621066e0454240870f242e486429185530ac217fc2b286830eb90e1e9c492190d7e1c3c07c802b004a2ed41c388ad852203023aec75d1b511db626f88b08a4b1af429284030ed9208e08a92168f573cd47b7821320211d8e33a88f88dbb320c900921e8d7f22e435f852d11f623f41c6838f11fe1af4385921d11f21b742da85bd11e213841fb847111ea17c465480ef11591b7647e88ff0e16487447c86750a2a1af426d8461119e1b743b18823103e13843d587d7140e23c2467c91511fd1d8e26d87630d1e1a5491f88cf020620f23b1c6dd0ec243e235fc8fb117223f448087090c1a1afc6a2882b21ea20b43dd87fb12361d8c478491b88c2135c2de83b51549246613880c0922b0d7c45648f79d2a23dc73f907291ef3a54169907291c70e341c88523086d232e294851d023646f245cc8f7123a246445c891b071a15942a9851d24b61ddc48f80eb0d0a487c4038914917322e4471891511960e3490f891891c7238c48e835f0d7a246c269870b091d))) (q (q (ReplayFast.packedGroup 6 0x4d1c286808494e70a4c6258a731a4a2542539c29306fa312c69283d314e6430c5fb84f90e1614e46074a7387a6255c3848c2294e329cc5384c4b85260cca539c70b14e5308e4a8913d181f17442e9902697ef29cc4d48954924315342ab8920835b2fdc0d381ad1ce92fde7ad81a31d1d2e1e388853a8ca7152485d8652970711b45bfc51b0a750d6e362835a968f25dc4d0836f13651a0690f90530d012c7e137805b088e02540604b1b888e11ca57bc5750356416a579c52d0a56189a210c58508412b8e025890095bb161c0e685ca95a7177489b4ac796361c2c58e492b825e18944958620952b08dc86e91ac8d871b0436187c312411f9e31486010b1a226a3b9c67713e91cce3f9845311351b3e6ce8d9f0d9e366229ecf3504963bc2276cfed1f520d0c79a43bf877e3522151c3170545120618b82e4887316142c1849a877f0efc775442f89ba2f5a1dfc1ab1ca10ebe242877285d311b4202917285470a7c7cc4195a1fa1c3a0b6ccff1a0a1aa466b413b86521dfc3a940f18486065206fc5dd0c5100260e8815e8003002464f84ed0012327c0008c79076632cc54486431961035e23f8485253500260008c79045e000463c80d7077e0024625800118f2035c9008c730392043465240d78012000463c8cb701ae037c0c581b5039207346498ca5196215c4354842f1962166c6258055097a12cc65683fd079a17143f390db02da0c5c5b140df80024c6c63c40d798e600240838c4a8013000463c8b39000208bc63c400188fe121406b800126e631ca000c0df18d600040668c9e8003141c26080df0266002465b80d70872000465285050a0612f425f813b1926225c65a845501e20a3c56e40f180be0754241847f01e2061209dc0df18d600e429e8cb10326166c02b82a30e82436c09d40f18a9a1a2206fc009196e035c241847f05d21a22004c439041a00e429e8cb10aea0b840a9874121b6035c0008ca5001232b406f8c93075e075407843af8a7a32c42cd819301ae01143a090db08fe327c99b8c6b05d20ebc1f4864f195d0ba62aa8ad881e314f4658859b032603c46358057027705ac12b8caa81e3035c022853d196211fc02d807f07d232bc320813a81bf120424280d7008a04fc02f8031013a10e2004c439041a00e429e8cb10aea0b840a98749229e1d1c399874121b6035c0008ca509061214244803b078202040c581c3192603c400480df2282328c17482b48a7b035c21c820d0002329423f81db18ce32b401e857f152a31cc29e8cb705c2054c3a4914f048e00ea54acaf301ad15b62838ad2848f0f0404040d781ae327c0008ca5048e075c57b8c4b006a141c28284bf0ada1b9c6498cab03220a8c3a090db15c60a641be86fb06ae4d1c50f456d98d6031c6254247989632c45638cb101ae327c21c856d195e091c65a862b152915b606b8c9f16fe10e2123cc4b0ada32c462581ab15ee2d1c5c040d79896035c6258247019231aa123cb1f048e0f0457b844708ed091e6258b1f158e32c41e0803503460a8c3a090db0002329465a8247192607142d487db0c6232ca58fcc4b034600d415180c918d61d0486d8af70002329458f8cb1168e2e0465a82470c62324c86b8cb2968f10e41068b46963f068c01a82a3019231ac3a090db0c6e32d448c8c93050a1f7257bcaf7163e312a5a3c40f0852239c6564b1f81a6327a123c24726312bde62584390002329458f8af703ae0a346588b47195e2dfe3208a94968f10e41198cb30a0e141428184f50c56031c65a8c6b088e217c0614b1f89ea12cc1be90d495ef312c14c8af7035606446588c930dce15b257bc03505461d0486d8ae30ad90a8e21c820d0546416a571c23904d2099465a919319252a561198cb288732a540c58ae3053610e254aca95006a00e46258af318e52a565718a95087200046528af719620a6c14b81d5037a08e46258c930fba1d3c3a1852705ba329a57bc1d705352b1e23f8ac695e711fc242937295030f345404ae3952a10e40008ca50a0e141428184f506fa217c65c8ca70da20b744cd4a95996e11fc34344398872327a39fc67b0cee2ba221cc43919620694653821b08fe000439f8ca48873329c10d8001194a11fc21c8c93031a1cfe49f80f90e8910e6653821b000232942838505038a24fc0d18c4b23d60bf4655835719460b0c19c8a948003000464984390e7e327c09f8ae318d6034c56c8c4a95c703240688c4b195e2b8601f805f038e331239fc439193e0004649813f0e7e312c56c80cd18d51cfe6588439193e0c540a2806f03ce1cfa535c5dd0c4910e60008c93087232d444b8ae28873182c5358ae10002324c21c84bd0a0611543738cb103522bcc2838505097e47743cf870112ad29ae570843915ee2c7c62581a714d6182c28284bf0e012c7e5708af70c1610e40008c930a0a12fc8ec85a9196206a43808a6b94d618445124af78002324c579c1bf15c7043c6254ae19956182c21c85070a0a13041ab812d15c20dcc571860d12f92b8e0008c930a0612f422a808d26c12b8630789748873000464985070a0a140c25e84bf0982099c91d826508aa04cc1ab843913722b8c4e144398002324c24185070a0a0d5c2428ca719560ce465182b902f22b8414784c104ca04cc25e850304ce115421c896506c227a221ccae1052213040008c9304ca) (ReplayFast.packedGroup 6 0x2de69281150eea4dbc710809d025602dc1c28383023a00bc1498047045e3a140be8ea71b3e06447784cff88ce400a613c9c9015a25da5e6c0cd01a6381c91a8d9e94470a144c048218022143a40fc67b202d19665118da919fe26f4613881f10421f5c3fd89f7179a38844ef8467200611d44fa84db1b6626041428f6f0cb238962df802e9b67484c14791bb0c3e0c547b7868f1b664052710c60515b640426d8c475183a11848014da99a3e2732682c9c70be22742511ca231a0a347e45e913d16d746645b58ff89a0b288c67fccb52022181445e929f227a4a742e9900a996b22f489e8cb7253e32d40408cc59ede034c6cf4cb7996e1e9465cc5f513c532de2f885f312c532d601788bd253e44f4659c0810ba208bc5254a23939a4a845114c2793ee1c7c4ef4a23939a404456d8c271ede0a3c5114c2781b2033431890031c0e2e0480a4bcd8be2277a56dcadb179a309a56dc5f30be22b6a511ca231fd91c8e39189c09963487c21386088c27154430946cb8bd61b2a5b5d1f5138d1a8e5b590c082f71a8c0bd4bf39d420af47d24be78be617d45f94b958e1e0e0a58bc60f0c1a2c5a57ec37306ea2e52377c60f0c1a2bf230ac6bb0d7a2f9a22dc61508b602b43774caf8be22fc20bac17503c10c7634991cd20ca0c723dbcf2d1fca092c77544ef8d523d9a1e8c46907a10ba646e82e888bb11742de84ee8caf15fc0a844ef8c1a195c3fa87b70f1213ba3f6c2170fd932b63c291d69957487499c440b946a102a556c573155913d627a937495ef00d457b4ca98096429a500c26914012f5604e86048d5f1c24357491d88d22472421c4db10852cd609f936c92bf01bc98844d58282257a247c4d5091d19e607786788dbb200436e4b13930602b44f346c3871e0e4459a46198d861862446c47f1119297684e8a5c8c232c4c3088bd4994f11fc98991188417082c54a4ca5827e05041394ca3a22e180264fcffb1d3a064c7744c93803e0622174c51b05d131e6236868c949b02e498445b1899a16c452645cd8b0a17322fec5fd215530a62fa85f3185131ae2658c6a8f0f1a848a9411f8f0e0474097811e8f0f1e1c05d84cb026131ce2d188b5217131ae38c86fe98cf45f4265916698bb107c215850e989b057c11b4c218ab230823e1c61f025e1f0a619c617018530967cc8edf05ea3ee2611ceeb0c7e3bb2610c55f0c49299630a845b245a281a488c4f914c91ffe48887ff25bd1ee686d87dc895311a43dc90f509b601cc83b43b5876a12a2607c18d1d392fde2748ca090531a4c2f886bb0e0e20a25f6c2850c1e0dd42748654979b17d43d24831906218343078b249753494423a4b6b8a12142c1aa4b598c6a3d9a254c28509512cd622a812e93bb02046c7490b81f24aa2484cc2112122cd43868bec92132cd438189dd121624246128d2526722ea45e6877916d52cd69c589dc90a7214c53b4b29836606a469d4a798326351a539c51909ba468c21c868094df29bc6198611166929be3078b2894a3155454b86808cdb4c5c33647a18f42240a0afc04902bd293e0c98ede9497367c75381ab201529261b1924e948f36340cf8ee4948b28ac5cf4a3d94562d6251dc12f0a5646f2411c823147a085451d4a3d947a3a72352c6610d49290610a8f068b6712dc25c85b2947b208c1088e7294773cac1078f6490ab49b442a92dd1edd215642a82111cf928d61c78391089a04ba517d0dd145e28d4108821f1ccd28d673b82191cb528be86e920504424912513c1d121c128960488208944726f44c0837313f1047e05a811e872b118c1ca8418943f287c08381091aa9287e68f810f1c4922de45b849a8b9f169c2e74a1d8376438250cc02f06fd285e017893e942b4e0c9554857844a2f42188c6a102060c448c082710261214e2de8a5e906f44f4239475d92ae2554403894e8a3f22f407b430f8eba0f4a042c559228d00be1498085262e00bc4a18857267228d2017c51f061e00bc1478293014a252c4aa89510a2e1c0c94883d30cee25048c489570d76183c9128d448a3f021408e81210e9a089418cc35122a20d5a042c30f005e0a3c149827f010a08bc18c4085942a214c042894326da147c3868a348a3f289c3818a3b0c1e2a4c85d8a35146e04743818a39106e328451690fd145d0216042894286330a4c147802f061e0c6450c851f010a285c3868a1c942f291c5fb8a16943b287c1b78a408a3f147c38689509433286450e808512892876523870d14950c66017828f052620ac1e98a23023a02141588a1d147a0c6474582c31f352876415835f1439288e0178293105625541af894490573ee474c882b05ae0b547f5871b1c7528765278a4506320a7c7458fb91f360b6c16e909b15063912415cfb91d320af47cf430f805e0e0a042c11d020604c4415830f224900be1be8085117a29cc18a828f05262d7c0178687143a288c51d8a7914de29ec33d870b202e0d7c4ab874d14a1288e1b98a23144a253c3a68a48944b289433a867b146d28961e984d31441288e4aa874d149d28863078b8a943b28545108a251446287407788068a3f4d244a0402f917a0a4c861868709f2143429c853b173202942e8919908e600b4017822f0466165428f4bf786e22892523cbf706e60dbc5234bf7947a0dd4528408594e60df41478293143e0ccc4a8874d0f3e)) (q (ReplayFast.packedGroup 6 0x5760a0909d1f39040e0648e0081bb031c6f340b7800e02dc7b4862d1ed502de00386470c764032009c14f1fe5001e00380dd002605f433882310b1a367c905900b016e062c0cf815d1de200548c640b7800e004c0be80b70ce2367c2078433124e248c7fc900b036a072408185731c723bc47e38799229e166c3f4417d81ba001c00980b71d4e0bcc0c5817d1b3e225c77881932306402a0becea70bba01bc0c88a4b02fa3bc42d186e7211646d2179c01301ba001c05b82f31b3e0f5479a88971de23a9c11985cd1c0e1e5c805859b0aee21c406245cd846609a4255829503aa0e0a179c2f301aa400a1eac01301ba001c13191e485e70bcc009c0dd000e02dc808801320160f54753822f0b9a2ce46cf45cd87aa3a9c11785f91de217342688f35081e10a47fc8a81049a381c312c269088e28049a58bb3020228c22fcc267036a0a521eac4d11e6a085c1ea8d9f112e3bc40c988971de2166c2688f35042e17640f68e0704d2016c5d984470b9b190480143d5881e2bdc3a4914f1c723fe432084292005004e06e8007016e0f5477885a32022103c4938ea709a23cd42ec82170bf2062c0c88d9f26ae381c02b80870fc61d6c00985cd1ff1004e01e80128bf3249c75384d11e6a085c2d185f91c0e150c3a08849029e367c7fc81d90b9b0fb42e645f984d217e480180d51b3e076450b82988bf309a44938ea70b46103c21484471ff21894473854f1869134613185e90b3d0f5606e8007016e099c0e080a50529037605b901507aa134400383d515560372268c4d1201515de2ba840f085a10cc8018ff9007a1f0206ed01501ba402c1ea80b709a310b431a900281bb3a9c26883d5202a001c05b840f228a3bc406e92fb085a10cc8018ff905e2367c0ec80ec85e315fc01e819100aa0f2c53f910681db0a549ab827c81bb0f5426882f080271e748628135071615fc481801302a6121c06e80ed26e6390a268c3d50466001a1ead015000e0f5480884d118950f5680a9011000e0f544938c4a87ab367c80a90111d4e17e47788c4b202a16740c8901107aa085c79a80350af2083405b875f1c0e0b3412d874f0ce63fe421485768ce71e6c8088579026a175c207838b12061f5424386730cb61ea480b475f800e09843af81d705291d7e1308383052d17e68088ea7202a312c1ea820d2022085c79a8091000e097c10385570a9e44521ead01520220f54625459f844a470a1eac3d5124e001a1ead011202a001c1ea8d9f09a313442bbc62f200513460ec92b487ab3a9c2bc9015000e02dc1ea8f3509a23bc497d805503221674439816a89a300d42bc840f0dce070470383670eb61d7c862879d0e4a054c317867f200610a47fc8903072e19ec1e09331202d0f562bc8007044a0f54778819114fa24fc3a081d721b63f1c1b48fec87ab02440038225016e070412f893f0406481c0d38fc705fa4bfa003c00719fd0bde106879685e3178c3f0400785e6001a0e3c1c71485001e0038c6a848b010c02f81b900f508ee10690c6800f001c5448cc480b30fcc3ba40079ede32dc8088f6f198a02dc20784291ff232d4753803d20223dbc10e8ce719d616d45708ef1031a236c47387a10e82134486d90df0c6240541228f35046e08ec49f91e100b2076c00382f11f8d091622b806f19ce33ac58f8e07048a015c99b805902ce167c1ea87a30f960bdc7f642f3885a02da178c5d90aee1d043a4874b21b6437c8a7872502ce47843ec839b0bf20bcc17880890116145435e87d287e30c1426643e1a6ca01fc1f083f122ad33fe7b78cb781b2400a65ac643201532ce0da90c685db08341764c6ba022402c3218f6e989718ac8054c2780964a1a5f1c20d100119c62c682310ce12f361068b38977f064c511c5430e82053a463c20d24e51f061e483968eeb168c0e987c085370834302417d9b3e3a9c52581910b02346477840b782fa02dc3ba8a230c0a40444638bbf053649ec7b74bbfa62e4ce465a4a23977e288c0fb8239066e08cc79a820d20221f643ad90c5227a08340408d9f045e3a9c42485d11495288e51182951ede0e1493d4a2394462efe7b7913d1799288e14c913d196600ba3bac17d016e288c3e387751a3d2cc6362924c944705f45118b3116d74b241c44b3194463dbc05b817d0eea0a144bb4a23816e05f43ba851d1662288c05b817d16621dd445e8b6a8207072c0e6810296631dd41498605196e4042511d2eb0186309c70348418d8a1bf48be8441097214d23bac841235105f651180b70e9a02dc5118e210eea05f408d80bb03ee41fc18c417d96622fbc5ce8b1902fa0a148018bbf180a183c549882d0ff632846014bbfa1062e046334b319c4234941c18c4b070901662d0805902d52c46223919a9447288c4e64b0985162952511c3851c42288c14789cc944727347108b0914463dba584c293005e3fb45848e0715a24a4c0388d9e9613260412882251e692bf610680a68cb3083414d4103a682402a05bc65927161dd432c8103200602dc0bec46717dd040e08180bb1769040e58480b7022a05f4081813316322e0480a860f180905f67f6817d15fa2c62584c0b7161233fc5f74b09816e2ed48358b8118d502de05b877588ea400c2338db0816f02dc08a83c31a4a2c247f68afd0ee92c260be8fec8eeb2c441b88b0882fb2f8c5df836f1661) (q (ReplayFast.packedGroup 6 0x1c18284d1014d082e841820a860b33ac05b8291000e01ac05291ad060a09a453887e9165e36a2182c291014f312c95a8c6714e101ae05b806b045e012465980b700d60c141178049124e4bc4053808d000e308c59693450c7e0c3e797824d1c010c160358049016e08bc00390c7030b0a44420406b800e02dc2c28ceb0bca0fbc26885ad00d60a4c0e081bd235a4474424876d03121aac042cd2513e901ae2f2858507de02dc03584750a5611e41db8295014216b40c28069004a477c05b8897027e001c2f385ad030a01a401091df010a237418785cb14a60bf4182844b0d12232c07b82c487df02dc035847919d6161400383ef0526070468c91ad1092140e319863f20190fbe2f280b700d611d429584790b0a001c14a809d1b662ea428185090b6248a41f78b2c8b634a0c50a43ef861e1f042d48c95240e0fbc12480690b620c14184889b1195179e35091b10eae112c1f283ef0ca1179605b806b08ea11e41db8ceb0b0a0a3c1338265175217dc407406b99d6161400380b71556312c32286e70382179c2d6827123be0614350806b0df614242f28bde9b674774692936095570a3c12f8265155536c68af8fbc8bcf168c313862311ba179c8b0912694fb011c931476d9e323f0410b8e888b0b33ac00380b70b0a11e43b68b2d14fa0a4c8d68db10c4a13443f481031b3e09341f98f2f0c7e3cb26d8c47904a6346694391d101f20e0a53ecd19052a4df41128db1170229f26d8cc67005d1db623c8475076e0a44538828f0eda18942688b2f851e46b414881030fd22cbc95a884918e718fc0c98ea0965f031c544476d8bee280c633458599d6001c05b8c4b0c8a13442c2829303b2347c8d64585800e312c6d880b709a20a540508ddd2526001c32285d1189642e42c285a304921db463983b711ba0ffc6d984bb09f2143451888a117312cb65978b2c9bbb001c3228c4b217223749b78a7d000e2cbc4fa4db387fe12e437d4db1800e312c05b84d119d60a3c1348aab955646b26d4c0cf02ad367e54480c70fd1346614a82251a31347e0ab80d51511346614a80a114e229f494983be99ff0a449ab83bf14e133ae420800699cf1f4c8584cb785ae400265ac469113131ae63593771dbd31ae635819122e23a22635cd33031e35fa633cc670c5a3a8477681911b31319e7778ea30322366a322c6451ffa18fc7fd46458c8a192c8024c4b98963ffc3168ffc989718e4322900c95572aac0ab4b6b9dd23cac1258fe2942f094c58c45c78b8e285c7df818f1d3d2ce674481911dbd2c4675182171e612b3e2a681848f831f048038dff04ba3f9254aca951fe20f3c6c94a9587920f2c6cb4a7d952a29f2563cdff03263732555c0cf0fd12126424900495373fec74e81ab1b292a5654a8dd70496377254ac25704a23b32544cd331b32085c6ab42bf94fe3a0415f8e1c94ff0af416a8e3094fb37e4773824d1e4d285e50b85c682af055c7fe4a5394a63a7c69981b31d11294e52981a70352365a529cfbf035635fa12ad0071e5a09546ff4a4b818e033c0024a439e4e3a6410b8fe6942f06740c98e888f831f040d58d9b1a2a09746c847c19d46373412e8e98877f1f041df49218df24ccc1024873a50624840c3410382063bb2424ce9f042e3cb23e0c7c10326067c699480f89ee142c9b580a68fd338043f1cdcd042e37723e0ce9f1b2e064477542538f82094c777824b1e611f067938fe9049e3b9a340c79d0a5a4a0c37f84b92555194634385948b8f3bac72881a91dbd094e12c82531d99082e7ce86fc82af3cac10b8e9c8207394410b8ecc816f040c0038157016d06360c88d6882af0e147b4818d0ffa18fc7b388fb02ae1f8c2c381bb0c323b4c58c87c1034b3c0c1258f6082af3da431f8f670b461ff447d86451eca063454a8e6f1622055c30f826d0c323b4c23b83f30b8e35a40c88a5482af2a543fe81571836319c0528d04831b04f40a08a9482af2a542f4820a829305240c681991d3d052672881a51dd5040e0038103014a055a081c103016e001c0a48849029221cc54a83850c8e19443f48ffd0b461a0412492b504da203c807819714a521ce0a48385161121c630f883726cd05263f485a30292161c0e885c9227a0e24420cc010e16300a0a4c5a3152a05042f4838502921a0430f892b0b8e11cc9b346818a3a2a542f485a3214a082c08d86c50a5a2104567917c8293191c3288ffd08ea0a1430f8ac6820702dc003814902061a04424c7e90fc7161c85c4681952a17a413686810a3a1fa42d185d125d61882340c64714e23a840c68eec8207040c0abc2892359040e0a48681046e055c08187e90b4644f42e441038c8e19443f48ffd15122e040818d988d0309bc32383ac8293189c46e80850292012489887e324aa14749758b6b0d02191c4ac900e82932a540a485a30fd3191c32690048fc70a1490647d38a5e4d723e5cb7d02611f061148c1a82672df4099472b94ea1caa3d4d1a909ba1a1a3d1c049014a431a3cec4bf0a0a1be20bed12b00f5025604a817c8eeb44f4040475f80920022339d0df03e119c60698a9a8bf3087480243e180be00fc1f045cd8b9a34cc0d88e9e8b9b06940d18d96832f065c0d1818d1a9115de1e084728ae703647fe438183860e021eac3c122fd0eb60668e0085e7148c1a9423187820eb20bec26b2601) (ReplayFast.packedGroup 6 0x28ec17f82ab05fa2e64052877709ea4b3c453809724962cc4040844900d9007e00f87df18ee4d9440c807a89cf139c4d5497383ee09cc0468bd118c600c45478553223208da42bcd25061907f608d885703fa22fa42bc8570eed1aae08d86c506ae07f60fe859e89cf1a1c1ba8283195a3dda186c163066507ee34986bb0e0a19d418691ce803f327462440178056007c00b802703f5058e0b180f926aa03e40b184dd24324c5c149843d0656046c99c934f1152029407588bf045a07dc27389fd135a27ec4c189e106ea0a1435544e78a320c5446989eb135e25cc33b86bb09cd27ae18a851911a61a4c26d89eb0cee1aec0c0896d10160dd43b0897b0be2145c36c49eb8d260c544c289e3095a0dd422d89d926a627a2469d1fb05cf27944ff8987123612b4173416391a6058a3dbd22b01e61eda0b1c16301f2212e2908c6125a619b20b1c9f5065610f414989eb062a27e44fb89ab23e6136c35d896d0cee03ec8cf8c3d06ea202430589810ee2499c0fb816310960d424f5c9f5087a0cac18a89f713563eac8db84db233e03ec34a8981053a0294404881113be1dc43fd82f905f6096612c824319411e8e3d1870b0e1227fa498c8a5126124ae5168a370b822d8a0fdd31703f524862ee86208ddb262c4b886ed1339232e55d87009123183c4b9487b85160a1450d47f18c563e0a3dbc4b90d362f5a3d3c8910631169e3f885a725491ce63d387b687c30c9439c41c383860f82022c04526c5029e11280a68b0b09bc2c24873859e29fa426c10526391176384845c8fdb15e43f641838316060a329c7070ca5209e04f8bd4876b11a41da480f815a2992217c519085d02d605d812f01690c761ba831c80d701ac7b747e98e0601aa3e0cf1b021e3562244ce2d1efa12247c846198c321f0409747cd8a4641d4871447b88f614543e645258a2e149232fc9af0cbe2762053c091014d0626484867503111f0630f92828dc31b8487f8d1a8f6f30243838c068f4f1c2c3848c0a8f4727ec38389fc830b14540c2473989b6145439c4797904e1c843abc72b00f91ce60778d1b0e7219e2395c05d00c242a237bd06b00ba4d7a361c0730f4d1aae2f88f728d132cdc5cf4681939e0c944c6467196fa41aa328d2211bd919161b989768c7f153c5654639962e2ada1f8c3f113a5179e7a880d31aed12b623485bd00e612b46a645a798fe446a1f8d1a513410e0623892f885cf276c90189ea854b1dac1734271983e43f460a425589b647f20c4c84d16dd061628b890881db147483584bb0a6d032e0398a60800f001c035c84101da032c0c2826500d609c48ee92830bc901ae07680cb030a0994032806b05261794546818925060234152420b952a169a0c2c3851081032e06580ed24520e02065c18501da032c10586810bc9082e065818500d6082c11982948417460c3228a708197032c07680dd038206140358b2d0bca21041499283210618141058255085a18e2065c0ed01ba07040c2806b0bba16b45358623165a210414986050e56422c31f80cb0c963cac6fe82511fc5032e6ff8d9701963fea0c2c84101da0e0413386c3027e0a440c2805f10e617920c2c38105220a3c07682670bce01ac3028923085a29c40c28a9a8703179c076806b07020e144918a5523821732181c30307e10e0642080ed07020372322c9230b99179e2f3806b03ba03b22f3c84101da07042f3463f885a11e231cc1850c663ffa01bc037155903b6076884085630c7c5ce40ed80d603b4158838509a208cc9408797085a2cb43db864b16d518767948e2709123cca158c5e500d603b430f861d05620e141488269051e1e5c31c8a710c7e191231cc06b070a0a3c21686048563177409e858d1255039607282b08b4f3fec6ca83cd1fdd03b603580ed0bca420c3be42538122280a0cbc235011a45ea076c06b076603b41c28a1704ea03b60768252830b192c31c900681db061453880ed031a00fc03593650292063464b92c3256a169c0cb8ad918da034465d45a7829617441fa85a682fb01040be40ed80d608cc07687e10aae052a076c0ed077d065e7b28c0f1dd105260a48ed317763d9a0c6c18d032e3b4a322cac71bad18fe0678c9e8417082c49045cd8b9a39bc6b481ab1ecd179e0e28388837706ec1f9804324ad0376551867101b916be1e084788b5703547fe45858b46111c852457b80ba20621f7c57b26ca169a187c4fb10f506360cb818d1cdd0c1684b85ab0dee1882105c5af1926080a05bc5a915b9029e268820a80d702dc053806b014a0c1414a81c9000e0e0c4204305816e001c03580a710820a443d140a780d6029400380b7014e0c1412f84d1052a07041f74305816e001c03580a5014e46b404f8305112e0a946cf4305800e01ac05291ad016e029c1f78c4b0dce2b846cf42a5a6c2349415240a780d6027c0528523000e02dc053830f09a2482485183050236345c66f862d19c50c3e05b806b014a029c00385e7235a040c14a8b2d0b0a076442486450c7e189418745858b0a46b22f3c007014e094e1298b2c8bcb1794621870718811796384870b188916c633290b3025516166cf86251a3d0fbe28183ee860b33843168ce4814f33ac05b8291000e029c18284d114e2308c63983efa00a18b48034305816e001c67580a719fe0a443228b2f14e1029e67580b70522)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x96600b8a188307062c18d807113b9039600b802f0711030606080e504b2212c14e8521022a04ac84d80a1013a0a3c297847f002e28c45da837f09761324265802f2432339c2ae88e9113e230446b829f030509664fa80e58182096414e80a110960274147852f08fe005c5188bb506fe12ec26484cb02020a4c017822f046648646738b3500f60c9c9618a97061a4a3c072834b0dae231212cc259053b005c5ca42599356096438589f684b327dc07d831f0d2a005c4cb81810cee202440887710ff609644de835f1f8a2a0c1514259a36e3eac14e80a513020be417d825913bd0a3e00b92988183005c0608b9481cb291c7eb40c1802e0e0c2478225046608bc04e80a1014a00bc149828f0a5a13d43438017254e0d2c2488115176a28c408e8b3517324a4c25d84c90996039403184f90e02201483e80c10106186c1ff85d1233224ac6d78595186e119c8388a3f1d1d1246343822f0696265a247c01706fd0dbe3208f668697226c84d87f286931c2c3838b32861b2ce46bf42e59d7e3f640d38dbe8543183c8e590bb0a91048e362812306ad095634986750d5a31d2088c0b10f95025e6ba80cd1a39005e04b802f002e34945af852101420454095809d09ea0294297906b0f7612ec26484cb2432329c92e87d2812f062c00b8d250665005e04b89fb012e0a8419583d30222147404b82a10656005c12a8703117a435429d913d0eea1a1c39b8071137e32b4186425584aa26fc172835f13310b9645e837d065601c41458481010235a212ac999137e0b8c4f7411193ea025e150832b05ca147404b81110e0622f486a853b227a1dd439b89550d0e01c43c285d31b7904461508097065625541728111117a0df499d82a1012e136c195831500e227fc2df828b0d5e27a49a9913a82230a8404b832b12aa0b9404b84db062a01c44f8899b0f0a03bc253880b1026424c1ed82550222278c25790fd095a276204bc70b012d0c366de8d9d06be24aa04bc4db05ca0a841958017062a0c3499d88bd0c120df41a480971286255c33b86931716206c3068517129a11b44a5409788ae136c04b899d0b7e0a2c34986af0dd6264c2f8846d13210d264a2845709b6270c2df828b0d261abc37589b90be211b44db430d85420cac00b830d0692253c17189428693005c150832b061a1af415086870f0a46cc40587610692265428a86d90be202944c8434986560d7c04b837d202d0c364dd898b09ce251204bc5bf051619dc1af809685cb27dc1508017065626f44cb895106be2a4405289de85c71af418642a1854226b41508b5f05c6005c99d88bd0e0626fc4fe877916b90b8e4fa82a196be005c18a82a105c64cec45e870309b626bc4cf89b116ba1a4c33b881b1716145c305860d134a476c4d342e393560a865af8521002e0a8499d88bd0e0603ec5ae834505c6270424889fe85c72d7407d88bd0e064cec26e8695062a060433b880910161e243b5876105c60a7c1af849105ca417c7d380eb020e145c9568d790f2e2792171c60908ae1a5418a89c322ea26e49a9846d136a0b8c71b84ac85c741bc40587610f5e0b8c8ea918513c90b8e8c289b685431a5400b8315041a03ec26d89f7137a211442386bd0e160ccc0c5843d0cee206c14f835f233e138c27584e506922024405884306de1dc43c082a10ed61d8417d834b05c61b6c2d085d9096215e43f244818a3a43f489e920313c21c34224c9e7154a27f21a2d09b14250c361af848e85cf03ac240416386be207a04bcf6d068a3d9a00fc6d31b81005e00f81f706a22f441479317002e058c08d812b014a378c07180a10a0a22fc17f830105fa25cc5cc827300ce42a200fc01702c60c5404b874d024226a498b84c518c212ec26093391956147417380a50256154c2ad801d0f76172c00f886b10d221b443088630a2e17c40fd4097802e058c05282e7012e255428e811b025603ac92d831512ae254c4a0894b0d261c1440c880f129e25349a984ad12910b9e28e811b014204ac1be822506a20a0e071851e812f005c28e925b062a025c4ff828313f626144f884db0d26182445e84570e06183c2df88c3219a1ad2141c0170a3a496c04b80a5023604ac07589ff062a0e1438189fb133636ac4f14097802e147408d925b013a04ac052852902c60c5442b830d262e0e1427a870305ce025c4c189e113de01c414185f1123613746538d7113ce4d4c0404097862a136c349809712f60a2c224409780e21a4c26d831505061a3c3048457012e17c495b4097812e2642347c9950d0e05f47ba8d7285cf24c4075851d0a5227cc92584dd194e27f428e852900e227944c382e7050617c4347881d1ae1215e00b851d023604ac075925b02c60c5424383850d0e05f43818857103201c46568983050635ca42bc9fd09ce267240cc6930e0a478a0fecb79171a2c0c48d8b72802f215c00b828f1f561c3c1c2401782c6254400b81fd0a42206407389f513f227dc38286aa9033005c29087030d5727d44fb89ed132e139e03883e083fb058c4a880170d56139c0fe838489cf14841be898109ce27e2355c0170a46148440c86ab0709206618a870313ea26044fb89ab13be27b4141869509a611262df85f108ce1baa00bc30d002e0c544c089f5132e27e44fb84db012f19dc5104017a62e046c0b1852d0d8a46dc35092ed002e) (ReplayFast.packedGroup 6 0xdc4075837309520ed4447896f14161c9a1b9d1ad15ca2a74349832509590dc6304842919050d2657387a506922bac35d888110fe46b420b8ae909ae259c99c8d25157e2abc1b8831f10490d2657387451352259a156c27f055a0aea18ec21f04263cb479986a91e310c6e3d58211043e3d3a186c54b061a3b1410c8e6a861b08541108f4e861737d46ff86a91c090bee315862f20790be65428f95209e193c82142d185a23dfc7c4862f1f150b4616886410c6a3e3a168c7f11f010aee76b863d0c92411a156c6370c9e40fa14ec63b0c8e411a149c95f1b5e100469b428f8432372212cc2610529059650f8d2704322582088d209145d039640088b6818335ec43982d105763862042cd77058634c2017d32f114a30ca00bc0170182349404292910f4600ba056c5c1183100be01780170182021494892990a3a34944fd89ff130a1a4c142860f014a278c056920313b24b5c3fc82590fae170c4cd40ad818234940178085002e4a6494880a513c627fc4c2860f050a27ec4f480c30c4e02b448a8e251bdd00be00b80c1010a4a4469287a3002e03040428d25091e09fc149802f01ca266424083210ba202041ed40e581823494042801725324a44247802f014a24c426d832701ca044434985bf0d6a202440587890ec21bb4503860f12ea05944bd4111938626744f2835f152103960178327002e4a4428e809d2532349408d80a1044a08cc1ab83510d920aac1568b9911ba137421c80e50b7e3f547e9860f0be225ea072c9e50b7e039207dc6770221021607d8085018107f608d835683070284970416586be1c7a07dc0fb002e4de2088c32506be3f1207dc0a501f611e400b837f04b20a4c2df85d101020c9c7e68d8700ea226207dc29d0182005c692852d0d420c2c12c80fb0d56137c04e9219259d03ee00b80c104b20c2c350852d1a4a028404e86ab0a421cd4095838d25a103962f88fd28183030428e80fb01ca0454095811111b2235c56a41118182147404e80fb01ca0294147811502560284088913d0e060592088c0eb135204440c18ba524be2eac3ac8bb68307060c34988071742242458385bd08d217c4307865283072e9c5d68aa917710596060851d01f60394052828f1352480c1e2816516162eac5e28769175e2e5c1b9845a82cb136c4d481650d26060c28b8829167a49d45c8418389b62e3c5828b3b06e60c944b64165975a2c3448d8bb081cb005c06080fb02ca1c0c89e88bd01ca4a7c3ba85d1135a1c2c19385bf24be361a0b2c0fb135a03ec4d780c101f605940fe89b10d26060c0758989064a12b44d14183802e05944d886bb0a3a1ddc94c818283fb030400b80fb02ca147487e9203253226c40fe832515f22cec48d8b3c83fb1aec26d845f0cee224461e418389b60c34193825882cb005c99d870d227a039494f83270b7e4aea07dc01726f203040c180fb135205944998935188e4ce45f28779171105960608183014a147405080fb022a04ac075809d0d2a0c7c26d8165022212b434a8c13182e25fc5b241658a3a0454095828f1352480c097862702ca0be453781fc85f3228c56a41fd802e0a1418e802f1ebd0596097893b15a903ee0c1828f018226a400b80fb0e060d248d488bd01ca4a7c3ba84bb02ca0c6c038813123ba351a07dc0c10a3a060c08a812b01420a3c4d480a5013a14a407d81fd05f20ffc17d860706ea227c56a43758be2119c1ba43ff982224344878b2300e611a43e58285152602a49ad42f9926e24e456a41fd81f6147414789a9014a138490183c50a6e185422b81fd07fe145c34c85f1105e2f4c5938371050a0be21ffc0a513520a3c0fe8bcf0ef22dba0fecc2b1666246c61840fb8a3a045409580eb0142029404e8695063e07f408880fb01d6478c2568b60822348743048a5101e6044423941fd8a3a045409580eb0d2a0c7c8f184db051e26a405280170a52138490183c50c4e07f407d83ff0a3a0a3c4d48115014a005c29488290be2124465386ef1fb512464188b251fb60a141198f5e87ff04bc4598ad483fb03ac8f183ff0a2e04542f88491194e07f47ed881b0c211246617891b16550ffe097891315a90dd61ba82850c1e1a645fb42fb8a3a0454095801705f60dfa1e2c51d240604bc98b93388307005c060852907fe0f144fd83c50182147434a831f03061c34248865f13fe276440484ad0f1203ac3bb872289231a5400b851d21fa480c4ff89e313d2124494c898489230dd422d43c5802e030429483c507ff1c0c9b391a9227a22f4072929f0eea12cc25c84bb07be0c6c1edc0710ba6361a1e2c0c1014a060c38683ff078a27f434c8017253227844eb898308d217c45f643c587fe0304052851d078a0f6c3bb8ac9030a12444c7899115522652248c6950ef219e44dd43db863e1a5407580fb095a263a07dc4db0d2a060440983db01f609621ffc0c103061c34052851d24060ffc4fe86990d76278453389e687ff0304052851d24060f1400b929907fe117e4c88971101e264a1ffc6bb09b60c7c34a818112da20241ba8789119e25f21e2c6950182060c38680a5078a26740c0880b13ca270c3b0835f120d0f1618f80c103061c3405280170a3a4a643bb80eb11a5060e00b913d03060392186c01706fe20541e2802e81f703ec8e342fb844a22fa17cc4e90c1e117a151c7fb08bd)) (q (ReplayFast.packedGroup 6 0x83429080e509be095483192b124021b7414f42a5a33e19dc152880a853f08344008b010bf20a7c5f08677144a2f222fccbbd174619dc8048d9d079a3fda121cf531f3e3e846bc8edb1f4600dc12187b90f31170e07c843d027a0d741b1801d138117060238127100645b22d0c071265915ae7e086a9200915a610c8f0489df13bc2b48f8889df084410f8f42878f0f1c2b58219179213bc7ab456b9e223c043548f0a8ad308647854567a1b619ca2b2ce2d1c7e01d410d90ef1c3d15863f490108abb04a4951455b9ffa3a7410e8f64803b00749a64183803a060a059c01d016502c600e80b08aa7007440b415d803a05722a6c01d0f9504ce00e81328a97007452e4549803a17f229fc01d267114f600e8b7c89ab007426a4519803a14fa276c01d111513ae00e866c89d3007456a44e7803a492a272c01d1019138e00e919689b3007430b44d7803a1d9a262c01d20c112be00e90948953007484e44a7803a15aa018c01d0061129619381fa815b16fc056449186c60d84514448f8422490a1e3cf89078e3d72240cd2b1c96066c72e4479844211e46c4818f1aa111e60d381911dc50ebe10a83ae88cb119475d82151e85119611082191cc9117e22f81a9149d117e728819d1d110dc67df83711d3d116e81c8ef9033a3f3a091c01d024510e600b860485cb0b9421c81a90356363a21ccd411d2d105e5dd8e50880f101c74f85f91ecd101e203821b04423e22203cebb043e39d2200c01721dd0ffe7528ec3043e39ea088c017022201d21f0c2dd1fc10f6e1ed8cb71d390f6e16782d31d6d0f5e32289d287a328ac52b43b591ce40da1d7c1a71abd0e4604f80a307190e3e2bf803d03520f245e58526871b0074338435b875e2082175c9bd06ba265a164c1a71ac10afe2f98cb88503186453a423788c2119c60e417f978602d2052c1410286046c1ad4029814a01d2012c0251156159c09e801b0aaa050c011883916aa1e7c19880288183030415f402d846e28bc03a40258ace04f4016801b0aaa050c140802502fe22f428f868b058905fe1da82810ace04f42aa814306fa00a6342889a804b005c03a82810282050c1a883d10ac604f42aa83b5004a0e3c1648e81042e180478b4025803a05040a183510ace158c09e802d003600a409f8555071a0e44449802506fa20ac0bf88cd05d63092012c7e9028204fc29e802487a30d8c1ae88ec878b155498743b5802e01d42b18141027a15543008a2e872305040a18351002e01d409e801b00460a4442c814700f601c4699438d8282050c1a8801700ea04f409f8f9f1e2a3b6c740824b071a051c449829110b10b261c78281002e01d41ae814102860d4409e802d00360d0c4158e9906fa0b24012851f1c750e3e140801700ea0d740a0813d005a006c0a18f151cbe0af41648f191c4e0df4276851f0fd10e3609e814317810a0636a801700ea158c0a0855502862314300826f8be63c5a04ec09d00e904be6f1807480fb153445a402f89f21f22015cbdb201500963f48fec803b0074015921d11f5007600b802b003a15842ad8553004a486490e83d109be241403e86010b922dc40398db8805700ac01788fe805700ac017c3d7002e15842a98601123e4cfa015c02b0ec623f2015c02b005e04bc1e288f4825f0f5c09785610aa6146c48f846d0c02005c5c3402f87ae15942a98683025e15841c7826f005e247c84380bb135218048f2828104664a947b68f771e220cec470426f84de00ac1eb85650aa61a0c2b088f50bfe005c386922720ad09be015870304de1c2c487426f876a0f5a015c40f07c200ac1e283da8057154c2b085ff07ae04bc1c6801d072200ac971846f210a1adc51a826904de4b1c0e9926087c3154c20785610bfe0f5c2b28683025e0e341e283db0be24b8c35b8abd258e07647c843db91fa23e455488f087af23ec1e8892d0d7e005c2b285530d0604bc2b0855b078a1804471846b20910f4649780170be601d21e3c6a91f210f1600b933e805f04bc2b28569071e154c63c90870f8600ba1dacb83025d0e9e1e48da48693088473e431b86361eac78982191f250a061eb8abd002e0a0403a42a1880e445c21b41e58662079212ac04921d60e9c8644181822a0f0c0978a0a80eb06041a482a10f4a01d40758a0f2126202c3e290af0cea105c8d6891c80eb060403a851d025604544b781810a3a04ac08a88351066045c3bb87a506920a8433a83b5082e0f048d6807326fe095423284a912ba258c4b2872701462934553434992d60f141a481811112221c3d281150f3e4ce45598ac3094a2a821e2c181110e01d457a91ad154225ac08a879f19562acc3bc8ac2876b060426c841685cf047405a8bb480eb1d140c0851d267626a4386925b12b60d2420b87a5235a1cfc343816315860f84192807526a24b2449f418183022b044418885235a1e941da8ab115da136c54f84a50cee467c1a4896910160f1c3b582e6876b34944b44373a54e1c3a0c0c18115e2169c4b4418195da1a4c3d28a9f15da46b40c0880b2126346c1a4884b12d10dc60c78eea85430d2420b82a126761d12150c0730b7a0f043d283710c0a29cc1508adf12de17c437b8db885431e941e08a5109ba486423485bd0a3246b435d869305421c9c505895b12c619dc19285170be20f448d3437189ba29b409785bd235a) (ReplayFast.packedGroup 6 0xa54306851d0bee2bf4023812b0a1611540c183878536005c186838704090f1637f89110df90e1e38485bf12ad0a8e00b829b005a094c34780910a3a1fc402580471032320c3bb82090abe12341bf80f921660b1430e8107078903fe18a837f002e147407f8291062a1ad43b482a302561ddc257804b007e320c1c3841b807e0a6c12f85650abe4ae424687330ff6124430e85c2870f0a6c0b242a3802e1194386860d0836147407f829105361c0c13f8529008e4a1c57e86cf01261ae415185bf064608142e884e10a6e115c1c387f50f1235144ce42a392ae351441689550546252a306cbb51696011c3c0441b802e1ad42e0851d01fe0a4400b829b062a106c12988190d1e024412f811b024e012c1048c830abe4ae424687330ff6250a20dc51d01fe0a4400b829b0836480c2e885598ba6081220dc0ff08ca0a443868327129a18344ab40ff88ca1c3400b829b01fe147490186270ed22ecc5da85a5057e374c2ac862314de09744c3897b083625f2311cf4b201a085476045c9864a206a2d2c7070236206229fc10f1b3103fe00b84650e1a14fc28e8acd2346487c07f8777008e1acc57e455990423f9a07fc325159a487c14d863f0b3e1b3c14a81c103b20c5430e91c50c4617242ac85a501fe0c7c59f46238a524abc97785ad808e059229fc5ad262e005c14d851d0a7e046c40c82050b7a0c944c745ad802e1194386829505360c5429487290ca61b3c28e861503c616b43119097024e0592394c0170e0e005c14d82050d6a16f42e08769024a18540878a890e522c841b08b0e88cb0c541c1420588ca2122101c6dd002d02662f682050132080a41ac76b25b520ce8c385d0905f43f414d482b804e006457e48298476056c00c9120904b06a472c82191c9520864108219042a3aaa410ce6104423cda40fc43d06fd1a662a8905c8223005c34c8110903b2d045a64491892228e23d9cb57101e2632356c4e521ca00c2155c2ab0d591dc65c98d25022a005c2758bd1109e1dc204dc09b16f600b21cad1c90f660e5240dc971101e2bfa40cc12b008e1a3a40bc6a91fc920563b4910c894b145425246cb815a214a0dbc1b7002d0a060a0828085f718b417d41fb8a2a07ea351c6a3002d19a633486ca902700f498147e7827e1f9a0cbc049032d199e180866689af4c5c26b48118286199425347cd95e61f321f7c1db07dd203e5a5880d804a13a2405c0011016084410c8cc6901732ec1098cde9013064c6a5413b827605a2403cd091309201668a82191a2120067718fd315023f2a3fccd89043235523b6c76d0ff239741108f228ff3085410c8e908d970d3c36547eb93a20d844d946d18da231f4645821f19011b46368821b0442331a368ccdf043a32ea367cad70002337c10b8c80803f1b3c368801f1b891b4636886d71b8511363f5844c86971fe47c042af8e660d2c157889a8ff730e422f87fb08f2067c0d98e4e8ff711e461c8d31033a34a2190c32114791fc63fd88010fe234b2400c21d043e34ca3fdcd711a76086c6cc47f9844239ca3f8c2211ad11fae25b910e83eb076414c40878bb6021c0fa47e7811a019401843d189724c9a190c32107a1173e2c185ce8fc33d6c3158f5e8faf06846b747d3892a1a1a3e5c06517091f160d687c5035639b23e4c6a106251f160d881ac816b02d42a647c384c22ed23ddc5f313ed1ee601283908f5f03a401847ab8bd208223d3c58d0f1d15a63d385691ee6084479b4569843e15a23d3cfe71e4e084c7b047a59ee63b641258f0c871317a410342d18b1a058215dc017036e0e22156c2d1055a190c15d479797c610da3c6c7e919d11e1621693668b8313a45a5420d841a17022b2c20d14490f16106856482c308340b04281841a0a0212cc20d0789095610682548307083412c4075830601d2072c20d01c9005e00b80748f0308348c54771841a1e9a2d3c20d0b4d1dae1068a8c8ed3083488e4253841a094a351c20d0d451d9e1068ada8c27083430942f3841a0bca0aec20d02b91b7610686dc8a93152403a4763841a328a3a6c20d0f191d1662680748e7f08345134735841a43aa393c20d14391c8e10690ca8e3f08343f04707841a482206fc20d01bd1bbe10687e68ddb083493d46db841a2ad236ac20d26351b4e1068a988d93083455c46bf841a21f233ec20d0cf912ae10684aa8d77083454546b7841a3e72102c20d040917b610685ec8d6b083499e46af841a47fa314c20d0c511ab610691e68d5708349924699841a49da347c20d22851a2e106927c8d0708349204673841a47e2338c20d23ed19b610690e08cbf083460d4653841a2d3a322c20d187518ee1068c7e8c3b08344574619841a2bea30bc20d2401185610691628c2308343f54603841a180a303c20d2181181610691028c03083485145fb8bf601d22fec20d20c508d611a80748bf308348744229845201d2117c22f00e908ce1198074845b08b403a40a1814201d2111c22300e90896112807483f307e403a415b841a056a14ac20d0529080e1068202852f083414b4209841a0822103c20d040d0d4e1068352851b0a3403a41f783ee01d22e1c03f008e36640838e3e841f00042e18211041e32022e1ccbb042a31f214fc42d080d090e91b861d042622b47f941b7839207440e781b7041a03e421e832b100242dc24385c30486))) (q (q (ReplayFast.packedGroup 6 0x43c7e941fb9b72365c10c8d5e834f005c19489610d52185c6ce41659fd6205c7dc413b876610040da81cb039a062c076805706fa005c0b28617009a04ec0d382190f8207ec3fc8781018e376a0fdc017021e35946af8d4305a61aa43c082ef065234443bd90db0a89069e0d38fb9021e36420d3c13d034e3b7c7df8d7f1e32092c1208be31f75069e0878d491aae092c27485f512f504ee0d3813b030b14fc7e0413b802e061409d810f1b81069e7e4810f1b4d04ee00b8185021e04ec6b0824b1aa106166c48781018e37da09dc10f05a636e46a886a905de166c09d414b916203da098c4a1094503b602b80ed002d0426630884f0a7903b62cf80bb8a9e44e205bc457046e0fac65a405780ae115c05b80bb01da0424230846708d209c2084c05708ae02dc05d823708c2245c1c840ed81da015c05b80170be6042205dc0bb078604c4285915c82132ed43e180bb046e0e440a1931711ca096478b40ed816e015c22b80ec816f015c22b8703016e1c34304810908ce11a40d3814b030a43f44ea89db094a275a0c2c609121206144f289e10b7e134c33a9246829702dc02b846908ce115c0a591871825069e00b85f3057e052e87e89d882130a4405b83d300ae11a44a490fd08360e1a05bc291016e2542080c46714c502de20d80b7002e27dc4cb85f3149102e61de80b9089d02de00b829b0202052c05b829106fa005c99082f70e3e178c2ef827d03fa44d41644101816e0df400b85f70b8d015e02b81010aaa005c1488619034e02dc1be829b072204244fb89510b86171a084c1010aaa015c00b829b072216241488619034e17bc05b837d04fe1c0c38680ff25ea0204084861d187104264ab83d30d26136c2e986eb02121d72080c32700ae005c3c785df03fa02dc0b0827d05360c4412c82e70c260a4430c81a70bde0df413f842d08664d5c14982c9000a0fec386860923b610744ab86bb07a604040fd8733145a18fa193c01700ae0c8e2f1878e8623005c02b80a305350b2612c829b072225444fb89bd06c231aa0d3c057052202b400b414b8522005c3b587da81ff20bc00b40ad8ed6052a02bc41b01fe09840568291176a015c4a8419b8d6e143a036c4b7097601b20b7c11b260a143a02bc0ff04c2098c05b829104720df402b816f08be0dc495a8db082df0df411c8291016e03fc131826100ae005c0b7819b04423f3c77192b503263bf20cdce8d1d263a4495a862b034d05be07f8261015a2ed44fa8323132d015e00b8c6b0ff611e495c837900ae34c40638dca80af0cdc02b810f1a51015e0cd8d351a7a343c177859d00ae08fc0b740ad81fe02b4148816d07a5040652f8a6914ee117453d40ad81fe098c05b829106fa005c080883320da0a4c22d8253044217cc87e80ad1d65040600b80b706fa0a4407f853105921fec130814102023bf401f85f3012205b42a689fa8593174495c90fd1032046c1bc41a79dfa0dc41108e8e820305042da87fb0122094c01f90fd0a9a174a07fc01702ae04041be80170eda02dc14881a707a603fc87e85d1040a16f442e861c8203005c0ab80b705220df408082c9064e069e3b681a701020fcc102845f033a2092185c82114850a3e6e987e304420a3a164c01705224d5c16481a7834e1db2164c95110ca0e42080c37d002e1db405b829108ea04049ab80bb12a2069e6358479089212040cd82191cb1040600b876906fa1db405b8291176a2544886810118d60864110848082af055c0d382190442398a0d3cf3f042a3ad2080c1a70922085416440b786160404132825f05220df400b83af016e1db49148bb512a227dc23985f3034f2a240d38ea0816f0ebc185810104be0a441be8017016e04fc12283110092047a188c95113ee11cc2f9831089230a3c06384499a56086469d428f851e374a1d7c30b0e1d0c9e5da89508617040412f813f0522005c18590fd0ba2106c30e8204862340146cc81b31f810c2e080837d0e1a48a412f8291002e0c2c2e8841b0eda0e1c10283d318522ca2185c01704ca2ed4133829104fe42240ac8187870e278422489fa8203005c14d80170ed64514132842d0522248c0c3837d002e04049148a5312a2182435d83d314960c2a0c3c26504ce097c09f829106fa005c18884910ed60a6c0ee90fd23b6020430e8327020218fc1d78071124634e2080d12f026204040c3463f92ae043c9078dba8c3b0e442e94491802e12442fbc9f70b870d8c4cb449184ca2ed2188c25f05220df400b870d0ed611cc09f811f062246ba239c9f7254e484220dc29108010c9e7908fbf042a248c747416d86fa0e1c87e870d0a36005c0b691e50efa20d421684250bc60a4412f87770236182429b80eb010223dc33486ef23d228b461c416d870e13448ed837d013e43f4386851b002e14a420d83270522167c1a9854f0abe18fc342816d0be629bc68086a91a150c9e20d838702820e4419383251285106e1c3814107220df404f90fd0a36005c294841b0522097c2e880810ff6174c7e985f312a9106e268859f06a618fc66b8cd90c5633521c3c01701fe0a8c1c3837d05361db4347851d0096011c2d28c830eee0a4420d4387870622f4151801701f20e1c1e2846590e20a521c3c8bd01f20a8c00b8295227a18342e8846504c60e1a232c01726ce44f423988bd01f217448d484b70546) (ReplayFast.packedGroup 6 0x86c75a40158a42005407a8372816702cc935803086e74b2c09540cb80e2032a1b8c0b308150d160248780865b2a242248221042a3582194c78d191e088468343279caa088477c419f833e392a188c4c50df10c2e2148c2685d70bac76781911abd0bae0d581931a850ba61748ef303223692174c1ab10110b667548e53033e34d2169cb110c450b263cf832c836706740d98d2882cb015c14b40a78fa2029c28d816500da0a5c2369081078a0b2428686c50d821fac0368267117a435409584bb05a6114c3e442d38d0e0cc434489591f890b2637d84b9117109be8028a811fe505965bf80a7a6ce0f1403682970c3e20da036d291002e0b24036826f2522005c1c38165014e00fc02580470fe2320c07c8281a27a16820b2d291117a03e41e2806d08ca005a053c06d04de005c347802c80db0594948806d00fa420428d826f1352005c05388bd21aa14ec07c87370ab10596036807d04de005c0168281269d01f6024816480db2dfc23685552102146c13792911352005c2968385014e0f1445e90d5140201f407c84b3097212ec13383df010201b42ac88bd01f2005c02486d509c50b261018049058303e411d42938b4209c600f86cb03f509be3c2843884bb0d8c5a240c1818235ea12bcf631ad23d9c5408ed284a317a42ee802c849703fc1c1423f80b600c20c3c5070af612ba0b7c47f14b2202a0b6c09d0061035e06b856c82d31fa480b41658bf2005a09dc8551046192c61640df8002084465f40c3918e1e5a056c1b311d5018e02b801700c602b414d842d104618a42ef876b0186037c1078c7b041a1aec3909079185a03b6327863501d903fe02b837e815b015c056837e81db20fc7b582151cf102b600b806300ae10e40568cb101fe03e441a80ec815b015c00b806318f6083c21c842d1046109406180ad087a03e40b789f5093e0bac09386db13ee30b433b864f1ed902b602b801700c602b461680f793ea16fc4a840ed8ba630b2061c4350535023e051816880c700b402bc0ed00ae0df400b813b018603dc047816500c62ed483584bb099205b40ab81870f0232d401f91be830f41ac26481150a46101434686f310bd05b694082590721018e295806302da4a0412c8523080a028c228844f0de612f41de820d09c5018e14a852b011a049495f936100c61da41de81e30a46101434685a305ee1bd43678421086d023e09d870f0496005c02b8457030e03dc061852b027603b41be827f0e06094412b825d0c16110437a861b047e023c04f92810d9e143c28882bf0caa1fdc3b089f70dbe26f211fc01704a20a541378523014610b436787cd024e00942719099068a08fa137d28115fa00fc2d6425d8e02131c848915b08aa29f457e4257802e0234450812526c21894222876900c64bf438092650d360ae411f4251976a41ac31284cb0e01092e27c850d02562034284818701ee030c09d870f0de6092c046809f24a1092e360850d09f204ac023801715fa10b42298017047f27dc13789bc830f03dc09d837282d3027c01840f780ae005c3838771002e024402b8601018614ac2f687070236229c268813b02d222840928ad10ed2148c07b877682d34bdc92840c3802e015c0b2813b01da0df4061870723ca1aac29181688187005c02b80c3176a059409d80ed06fa4a9c0c3876d051e201c589830b01860a3c5da82eb0b9217cc1288f2e830f005c06180170c264a9c1d88733176a265a0b6c16d02ad030e06186d282db033c14741698da611d411b8bb502ae0afc2d282530252349a0b2c70f027703b402b870d0276005c0b282950a3a480c0b48769070e16943068c29061604941478983018e094412b8d61037e3b420b4c46d23b618241744165a5021dac88891da82771c34076805706fa1c0c00b862702d2103c87e80c3176a05b42f791e5027610b42198835099e137435d8187100e2c4c0b2823f1062145433a824b0b7a276c3078978849740947a3924704a2261a11fc23f1e8a085475e423f86c61efa0b2c62702ca08fc7e190130d52401a11fc25d106219d480485bd12f1061e3138187047e08547018e051bf637fc6fa8dfd14de20c433d838e847f37546e886351b9d061e6f28de10c6a377a061c0c30f7a0e420b6c0ed0e1a015c0b4809f21fa1474313852904fe005c5da818702da0d4c5898c7118d20884636418786160a3c4038b130be6188c12e8979130e11744be416984fe005c306818682774a0428d842d0a6d03b61be801701da10040e583b3027605a40d3c7f91afd05a600b805701da10040e5837d076609c409d81b5052605a46b08d591aae069c40d86410c56095c0058d630c4a20120d3c2d30e6a35920b4c271002e072c0da82930b36062c11f8d991b220bbc125816900921d4c3bf81a722721cd42a88d9d05b20b046918d790c56114c07182b51b36146446e423f802e0a4c2cd82191b4e0bbc125833b047e05a2149cd511a9208646a1413b86fa100409d83b3036a073400b82930592043c10c840f1dc63f241258be310010b26149837d01da100409d83b304e206d400b810f1f823ee476f824b04823eec21486411f790a4e00b83b301da0df4200813b04e206d40878f231d960a4c3208f1e85273c6c2148f1d0482234412b8f250c4a376a138c1cb039a005c0fd8271021e3c82138c271021e3efa138c0170432)) (q (ReplayFast.packedGroup 6 0x55400888bd004a1344343817d0aca167c485825f0496056c28d908121aa17445af85b30cd6129a0bec24b0bd6004445e8017028e051489c81550a5203e414a820104be056c28d90d506b60f445af415b802e0e1c1298281185236620aac011070905160a28131802e1b740988158828b05140a3c4390022146c00b821b0a7505160088147117a147434381450b29051e45e851d0a724c1c29d4145802222f429c85d1026303e41254111a08240f43218f86821309745a4836116b503fe07f8da320320f3480e40ff81fe36841e7901a81ff0f2c1d3407d80221c4a03dc03d0a4d018e303819a8067323436882f28023005c02b806306960b0401980ff012200fc129852300fa004464686d10d460bcc173807b0102017c13990fd0eee27dc04090fd12a205f4084930b028e0d8c1f98417053d042604090fd132d03fe019806300ae03fc0e7803f0582024400b8c8d002203e423f834b04a6148c1a98109236e0f0c13984ae8213005c160803301fe094c01f80f906561c3c87e86090eae137421492ad116103966819359198618ac665403380660b04031805700fa024400b86d1191a00441a580e5008e1a3c1798129024e1a8c1e1850f0d6e1b1c48584e702e61a9c084921f0e1d042621486090e1d0396019805700fa0044072881f018222a407c40e58066015c03e801105820394162881e81cb055400b40338582018c02b807d0122005c3f880110696039408882e70066011c0258145058a0074098815b0aca175495c8109080e0f4c4288a330ae216f42db80d3091219bc91c85f50551056e50884ea828b015c07282c100fa0044031809102220d2c1738047225a015c07282c100fa0044031809102220d2c00b876f0aca06042464111802e0444300876e81cb0514160806300ae01f4048801701ca1adc36391a10d0e160c203801701ee10bc023868f0702174a0a2c0ff0666005c03e806300ae0b04048801101ca11e435b86010a1a13e43f8834b1032028c2728765095205142148450828b16540ca85d081cb018c03e82c101ca2544031807d00ae005c3f88109058201f400b8091002243b41044109850e094495c8407035639dc3158e7881cb01b402b8011002e43b41518565032a4ae42e9840680fb03fc0a282c100ae018c1a5801700fa03e419581b717c60424630804d097604c407286051421051607f814500fb005c36a82c100fa056a0a2c0ff062a051400b870301f210f4195820317c61cd412a88b101d6133c4fa89f706c60a944d5437f98ca087c62b43199e1208647b242c180ae0b041bf42e9878a0ba2160c05700c600b402480170582046c0db823a8583015c031802d0632005c024812b0a420b0218cc017024e1b5407c832b036e03cc18c42118422358222dc36f09de087c10c86411e110dbe22d864906dd116e7fd86431ec9112e06c8f68878f3da4802863720190c761e383c5063a123c2b542e997920ba47c843c59792087c1088f4c85d30864788406388721ee417483b300c50ba61e2877d05d246dc38780570efa0ba421c843506fe10b487692f3236e0504023810901d6178c8f28433002e487c8c385370e3e2d7c07c808107a21b2422582870c3a292c6f5444b81f21d741e9407d80fa153c29187770ac901f6024801700fa164486482c0878b10e421a87770ef90bfe567815a85d30ecc008c45b012200443328057002e2f6464686d1078a42cc22580e30e3647b40948047069e0dfc17f835309da0ba41ff8667077a2d0a225c0110cca42cc96c812a878b015c00b801108b62f643688c8d078a050c051801701220bcc173852301c61c6c8f6812700620d3c1bf82ff05fa44ac62e866706561254304844b111a25442e787de88b7050c02b802d00c60e4421c40118286004421c845b0722018a22dc01700220d3422d84390a462e6400b8011069a10e429180e30255116e00884390a46005c23f845f00c60d3422d849b096a11963be834f1005117e21c85230a5e04546928425252e127a22dc43308710d3628685010a0e13ec1a6872287ff42cc09580e3173100761ff914c8023005c02b802d0122117c008806d08f200742918766803b005c0a1845b003a1eea008c01700ae117c00883fe88bf005c02b914d005a0244646846500da11cc23c835b0b4e117a23cc6c50d6d116e00b8c8d005a0d6c22d877688e713e4291882b04a648ac14487010c761942232c01700ae4534008c6d1191a00b40a186690022148400e835b069a19f490f845f932e1dcc4fb435b8c0e0d6c2b2401180ae00b4334801708b61c3c28e812b0eee00442b2445b8da232340718047024e04a49b986bf0fe2114606a80f488930b7c1708ea087ff0ffc110821d1ed905560aa856488373dc420d86430c62408a20dc41b2041111601280b4836730e40d481b2886f13dc2918ba88843361c7708d30883b075432c441b8c6e40a2036c70d00d902c6058854c8817046c291854a87d7075c32c43df8e5a036a1e2c5230b610f0e8db868a875f13943e4427b89aa41fa139c05b00be09cc3d5827a8707139418942c78afa15fc81942c385863ab41638e8285870b741618fac86fb0df46998d3f058e34ba1bec37d1afa0b746bc437d85860b2c6ce437999de33cc3158cf0869704f40a0802c85d34ba428742d985d20b6210dc42d053503d62ad834b043e) (q (ReplayFast.packedGroup 6 0x4c6cc804301a63da2009c0430c16004c02081d3078d0106020805b0086182c57783c68083010c07880131ed2010477681bb008901067008f691e5e176c02080130b3a03440f640f1802608a400980431ed2034633980458c6e4012021c0130086088c0228d9903960aa432c40458546004c021804504c201ba022c2970445010e7978013008a004c02480371b3207340da8eed049e031c700808d045e2bf401d840f04dd00de00981cb006d0106020818b008a004a020c18b00263da40208d9903620a1c80282290e8901060098f69008238040c5824501023bb40cc900507e60342020c013008236640c580431ed20116152822e8087062c0d8815f20090106009818b00864a4a01bc2a90cb208ba009cea1008a004c01b80411b32016c0c58cdf19c22bbc80281930352070c77640418356068c0c88040806f00dc078804506963da40698d990412047495f40f1829a00dc0168f690696004c0228ea10c1609ac7768fe701a63664104811d01e21d3c3a1814f1fe632a41e340f19ed2034c6cc859d002e182c0788fc1128e076c1e3414d808a00dc0168f690696004c01c805b0412094c01f811d20d2021e235917e8073034c6cc4037806e00e46cc80131d42021c00b825b044a1d0479785671dda0a640de8184810f0a8c14b40379d4200e46cc80350026011409a823904ca09847768f2f0b3a464c2ed808d0e9e1d0c12d803b1fe60e2c2bf87d502a2196c01282a3006e22ec32c8fc103c62fcc16a85831c7e011c82e871b216601ee272817b09ad00de75082390072366402282651dda464c3a787430026098412d803b05461d543ca8f2f0bb6167401b90110c660fac80240379fe60e2c3cd8743006a04d4381805707d640142ba852704de0f3401b85130faa17143488678807710a402587808073011402d8013007240140ec8aee8073011401c8fc1053a182c04380131d4200ec32c81bf1fce3bb41b4808d007e2bf43a784290e8601ec7f9403b9d4215d402280391f820a743058087029a1d0401d8299037e3bb42b3827c807709941308eed0ace3cba01cc60b010e004c0228ea11d0a075420e8e3f00720a6413282611dda3cbc2b392b50e8244248024013808a182c2d58d99002601fc0ea803b20d901fe2258ffc80773a847428e3f0072021c20e8cdf19c20a7c7f9857f007e48d41f783c10492403c22491ab0075004e0228ea11f82004c0d081a9031e01067b490050dce3bb2009cfc1251a01142d58d9900b63a843058041055640140e3874103e200b404381d900fe19641f6801283e316ac6cc80451ffa182c0f8863d1ed107c6043826103e9071e15590050b5636640228fc11d42436c0f881c71dda0da47f341f1a1be436c022860b1e5e00b404386e703b23bb432c81f0855718d47fe429d9d422fcc16a80251c7e038c104427d844a3cba12dcaf7029e40146548ff28387070c7e040d181a23ff2022c045075a3da2022ce011d42337c670806f1b3200fc02282251e5e0d9c3ad90c5224609f47fe829d04b63bb45709259038640141f48fc10aea3fcc0d4803d20b50a760c581bf0539096e12d8193256a401213ec06f1b3201141128f2f1c020d9c31a900503b21d6c862860b010e00fc7508cdf19c20a6413e85a923d649641f183f507da0c0c7f982491176204a13ec60b04f90116305806f1b32021c32c804503b241b2043c057055240440ec8503200901160378d991c023a8409a86710cb21074802818b037e3f042ba85991dda096c3a790f30556094c41587691e5e01142ed80871fe60cdc1c5803d0faa0b3432d82b717e50aae0c58e011dda096c3a7879b1f823a8420784291fe600f41cb8903059a0f0424382d522ca38fa037c06f1c02031c6cc42a980ae1dd42b042a58cb20a8e02b80cb0ac10a7e1f69178853b096c77642938b062042143c1b1034640143368ea08507140c325862708da3ff2140c483041e05042f184a684e33ae480182151e8108ee38a87fd10a90726024823b05da09c40e48bcd1f7e043c6cb4273818e37fa138c2ed05123d9a0aec58302ba20441aa425d80221c620a5c047024e04a487688f701c6052a04cc4fb0a0e046c04c423f9d8e088482a41b3836608fa12ac7c5084108fe61c823f14f234c211fc1ab11a9082601f808d047d080e08e8fb083372254326829c809b0134827904b0c623e320cac017139901365048f930c56190c7ca4009809a00220c0cf6516b23daa0bec5550ac617fc1a5415b8852012c3474155813a139c1b941458bfa081a098c5890645032e0088017019644f40a3817d051204c45c49059003e1bdc4cc4131802e051489c8387013e028c008936708da051c0be91a9099e13d489e851d019622f403680250a5204c4384830d06a60b9c4cd898f0be611745ba905682632e345b38b790e7a17cc38586c2819704c400b80cb06ba0d8c00888bd02aa0ccc3438d25002246a425d851d117a051400b89c10eee046c33586b317320aac26b83ff0ec905560be8180826304c400888bd01f20554343889a82ab004445e80f90a3a0ffc33281808197004445e8145002e44e40a3815502fa060407c80cb02b5060600b81452272004444d87f3008e0a0a0bec0110f51056e00b838705021dd419640cb802e0c3403690810102174413882050526032c38286ca82ab051c00b81452272) (ReplayFast.packedGroup 6 0x24040ac847f0a5e045488c410187d60234080842d053602840be838d02b104061f5818f03360fec2c0810100520dec1a4cf6501aa35a2080c18f03360fec08083f90772172a080c4e102020d247b243eb857608ca0c7c18f07c703640698d9487af3eec7de83c91f7d0f4e7b28f6707923d8a08cc1190092046c34143d18c6218ac7b34331866215a21e3c07d203d082e1fd820b03350f1629484f50ab901de03b819a876f00dc45e43ad876e066a1d3c4e103350e4621d819a8477203c1224011802208ea1c7c01107d504260088108870f004443d42c980220b221c2c0110e710e060088a4486430044190437b80221bb21bbc01107ad0dce00883f086bb0044340435b80221a221a9c0110c710d3e00889d2869b0044682434980222c221a3c01117cd0cd60088cae866700445c3433180222d1a197c01111390cae0088716865300446a74315802212aa179c01112b10bbe0088c88858b00448f842c18022295215fc01110b50aee00886588533004414c429780220a5a158c01116a10aae00889c6855300445f842a580222fba151c01111e50a7e0088b52853b00444e4429580222e6a148c01117fd0a1e0088bf8850700445fd427d80222fd213dc01117f909be0088c0684db00445e3425b8022237a129c0110669093e0088b56849b004458e424b80222c52124c0111631091600889ce847b00444d042238022272a10ec011136508460088976840f00444e84203802226320ffc011181107d60088c0083e3004460241ed80222e720f2c01100ba01a40f241eba646411204cc5010131074e5f1802c82ab14840aa41c780221eca0e1c2ed005906ee1fd819a836f43f40cd41b1880a46740cd4191802206420d5c09d071906a6050838c834b004419841a180220cc47ab409b813a026a092c029085a04920cdc19b002206844e241a386c2004a0d0c01111de17020cdc01117d505b6050816c8327004438c80068323146c5c3418f9eca35a41e58f62830b296c6b4418382364aca0bdc27b016905a672182e102d103e607c80f682b300444a3414b895e1eba0a3c26d005903e616e82db1c9103de7648ea705be388a065c011065d020e296879d0df2445c262405780222102015c0111399005e6018011802200ac00b80cb00ae020c07b81ff070a191484185e481ef020c06580570056005c2f2917d2106039c8db869b17d20e22041c0cb0106005c07b83290106005c07b802b019603c426880570282051c07c877709d227dc2f985c3002503e6015824b002e148421b80f90305051e041801701ee00ac06580f109a2092c0a385230a4203e414a81830f8602dc15f9040828f005c065808301ee03c401580911922015c0a0877706a613a413089f70be641040678e1681ef032c02b802b0282020c00b843902620c8c29183910b161ddc212814b069e317c4cb402b82b2051c02b811b06ae1b142f2808302b210e4291801700ae046c12586130eee0d5c27f85050db609641c8802b06a2417419580f682b3020c00b830d02b2032c02b4159a62e2f44953877709d21e8a078c17b01e2056475340f181e21ac20bdc06b01e23e4a0afcdcf04423832041c083080103460688de6810700443e38017010602ee04880bb040d020e0af835104960cac041415f836e092a041c01717c6181441480f90a42232425186990bf1015e00b814d0fd2015c04180111d4e2154035877d02b308740094083802e015c041815880af015c00b8007029b20741b1835d17c1008e8869357004615320a1c143042235c20a1c219043e354a092c5f3002501360cd804c81e3087c1a440d19bda08646ec40c59aba3cf2041c011057501fe7fd8f3d042a3aca037c40925a901b604f80a301690166216802c80870d342324039834a3b4a01bc0110e21004e01b8f69075a004c806806d00de00dc2238b8108ee103c1e080391d4200b448c8585163e18ec21483bf008500e6009900d221601b4009900d00de2e0401b842912323bb40468f691fce3cbc11e8447081e0d2c01c826f1b32080c104403980da004c80680371ed2016401c406f806e3da41d68037069617040368013201a111c01b8f69011a3ec401c406d80fe00de009900d006e005c02b856120224d9c036913d008a38040638d99055218540ec829105064012022c2692695010e4738ff28083045c0184037802640342688f2f006e3bb409b827f008219640c580431c02033c063824d1b3219c401f841d03960a5c8028fc11d42166c2ba8fe7018a0bbc3a787530f260ddc1bd81eb1e2e0d1c372814305ce20ec3ea8697008a1c0c32a90bb0dd1011639c90108087010400984ab2019010601b8eed002640340208d9900863ff40678e0100de40142cd822f1d4215d4134804500b604945d9803f053207547e0829d17ba1d2c3ca80831fe60f547e090051ffa033c700803f0b8a15ac807858f15c645fc9018d250561020e233838e80df09a40fa404583160a62021c22f1d42004c80684d11e5e010c700804501020fcc1f49005177e3fca022cea1031607542a191011f821d0445d82d5029e38fc7f983e90dc5010e02d8269088e2eca020c013201a337c67080d5018e3ff4700802917022c6c041913c806f004c80688971b3200dc48c806e806f004c80688970b563662009c0131ffa010401b80d51b3101067b485730027))))) (q (q (q (ReplayFast.packedGroup 6 0x43a08cc02d0bc2177c1e28054821b094413c405580aa04342b1801909f6028404e853d0259043602a851d00320652060c021090a41a4295911880ab157c008812b022a060c00881a50182080a013c03f04ee12ba00cc02d04a2158c00c8027007e09dc4138030804f03a41288054803300b42ef85e10a9e155c1408c7b0aba158c01080270032138c57e40e9805a177c0fe406781a63e1a008c5570a9e004408d84d68023157c2ab854f0ac6154c07480670a4600a4199801080cf094413c8563005a0a6c03a80a1013a177c2f082510abe019c13b8ad904124554257855d222e229c3cf814b0a3a49bc92982af132d019e2a7802d05360284074855f0aae158c2a985e104a23494086816d06e2019c0878c0d046e13841dc410f805a177c2f0800501a6330465f855d107904360109069089a467402b807d033632d40398db680ab042402a40e9805a09442b1821b16d2028403a827904ea157c2b185df0bc205e43f384af090a229c2ae926f01d20bf415781c6815b095405681ad0fae34e2083c05704ba03c2081c11b06b103fe6ae8219158a40aa077cdb9079640c206ac3cf079236b410c8d5a819f03fc0dd408d86ee087203dc1af002500e67bc83cd1efd00d601c8035019e249c10582bb036a062c09b4035807200d403d8267052d01ee046807a81530354196408d807200d426882f7065a0c54077407b819e082c10d80cf0072052401a84d100260cb4102810304823a6c10b8f28806b00e402a807b006a098414b407b8072015412f8296806b00e406780350416052410d8013019e041a01ac0550122050406780390576062c0eb81c1006a364c6998d9b1afe352401e857f052e098468a82cd05aa0b5c15e8d231b3a35e4023858323da1c6c093807a806b00e402a80cf052e0984139829704c200d40638dcc806b0aec0c581d703820a5c11c8261031a086c0098091011a464c3a78743263e031c6368c6f1bea00d416b82bd008e38146f98afd02521c6c20f9168811b031c6eb4035806a37ec6eb8df51b8e15fc8c982d50b2d01560678039021e04d40468d9b1fea02a42bf803505760a5c14d818b03ae070411c840f085a3f0c7778fff00aa0f2c08c83968153033c0ce8134811b04d408780cf011a06740678d93007a15fc62c8c5700720aec14d818b03ae070421a8d7f1a921c7c2ef820d1a460b540a8874121b60da46c8408d826a043c067803902ca082c04682bb052e075c0e082390536103c086815a811b04d406781650416160405480d519ba336c6fe8e3d011a011c57e8435024e1d8a054c0a90319059610d8135821e033c01c8013065a0b4c10b8f2903263cd40b280ef04720aec0c5838b0026085c2bc85d7026a099408180550482167488382050e9e0e3c3a187d50eda196c49286a71e65064e3168012821f3a8c0c981a1007234cc15d81d7021e1db20d0c193002618ac1024193832634ca0cec21b0415064e06a821b1d39059e19b845282b73ef47dd8fc305e23b7a08cc799229e436c3a48167062e0542067c03902320a5c214815b04c2033c0c6c0d5018e37f20adcbe30232018e2148063065a03540ab411997c6012c3c0868f00c60cb4077c0c7051d0256009906d09a2055c32082048103141427f850d0ec5018e219829a80770ff40cd40398102086c06e8289012a018c07780390e4e00ec0d0819b0102064c1a2403b810200ec06e40ef9976034c1bf4063851232f201cc0950026018c08c80dd01a60bb404a8345081e020401d803901dd018e04a804901020244978852300c6046c35f8479070a00dc66240ef8512095a04ac7f101a600b407780dd012a349430840ef81de1fc4039819a81df1fc40c680131cde15e4040802d02b63d8c04883c1033a2bf402391d11c5217d401a83971212453c3a480ef02a10676040819388e2064a061c4fd018504666b482131aad018e048811900c5065e975819a829308e414b4107820e052209bc00f045e012410d80130be604f409b8197013e15341034197845e086c1a38012826f003c1178297047209a40cb803b00260724083c62b1b363bbc1208ff4801f07740ce8229046a004c15f8d691ece3b4c781856f026e166c2ec80391ec21f74258874f21e647843ec800f066e0d0c3f28f530cb6114c0838e28857f07740ce82350026190c0698d9683bb067406e80490512065c3c0803b0026103c0d782570c7600e20d7c3d11ed6190c80341a19ad20e347b3419d83c2008a0ccc4d908a9063e380831306e5040608086490c5e3daa080cf650c623ffa067cd95019e345205ac159101e0b02040c3e30691008e011808100520aec1bd8d6901aa3d942148f63032643f40cd85d1079a3d9a040c023016a04040098347014202741a681150f3e02041c080cb0342034c6bf40b5827e04f496183bf057d020614c811d0169008e886805f031e077401182530b8d008e040803f0f5a008c01590fd102a443402f818f26ae077411781af033a094c0cc41af9ece03346ff419d835e067476941999f7e3d5c0cc8ede83bb077404043b9a1fa18249184273818e380a0a4c2731b2d040608083eb029203721c6c3cd1ec505261f58923221a020402f818f029207761f983f50f5a00fc011910f0055063e3d6803f00460562080c10107d6248c9ab85cd03ba0632080d35702022964219804b0b16) (ReplayFast.packedGroup 6 0x35fc0068d31044208546c48d55044e4794689821b1495003600681a7016a0aec0e6928b04360362006c0b5057607346c3822b1b1213440104003816a35fc0668d890006355400682bb044234c40e684d11b0e00863158d8a801b000c6aa82250169000e0668d891afe07a40748d31001a163c001875b218a1cec6908499026a361431786411b16361c24680208007021400180450e8d000e04580cd1b1203a469885791afe086439d81531a42000c38d833703e501166bf80450112022e006858f01d234c46bf82db216a126469040898f1603346c48d7f04320d92042c0cd1b1203a469885791afe08646bb8085067a07cc001910502a5003606680e91a6236246bf8219016a09fc6278c531b06022c2098415082204e46bb8085067a204c3a0874721be1e2c00681f306d6022405586cd0f9e0f7a09cc0cd1b12360c04584131b0a03a4698803d1afe08648338d87038218ac0c581e31b16236c48c87411a26437c4338d808117360c06680e91b1204e4698803d0af235fc10c80b504fe314c6bb8085067a204c54387410e8e1d2423490df0f16453c00681f306d60e6c04480ab01161b3423d872f01b504e68338d83019a03a46c481390383361c6988d7f043202d414c862b1b16099c1348d470366288c689413981d234c40668d891afe08640c5937b0f4103a60668d891afe086411780b4819b02d42c490e70199036621980e8819b162405a80cd0a823552066cd31016a35fc10a8232816b359c05a80cd1b1603643188d8881b3359c05a80cd1b1603646c2828905160a146bf8ca9085a08d41168d831a62355409c85db0e82437c89b81ef00220b1206cc0d91acd03a66c28d871b060f240dd40b59ace02d40748289046903a66c38d670c86362205ac1e7015a02d2022c33b1b0100866bf8d311aaa08542d180e903820a4c1268021008a344c11c8d810676386c3ad90c5102632a46c1424d8596033210fcd7f042a1d2c39282331b121b5c33f41c19aaa35fc6bb833d04b503a66988d7f05ba02141498d8c808b00846898d311aaa35fc10a80cd1952360c14c818b0382288c6a34021819a35fc50086e704d2111c2c280450f0e4a946108d55043a2ecc19e8021057235da066cd6705a60b5407480cd1a261614569802c81d3359c14282cf1b120b54074824b0be20932074cd671afe0b3c6c4821f0452355407482af1b0103a61698049059e36246b3828b0c8e363c09e85a318aa314403e8531019a344c22390bd213e3604173855f023642cc07442d585a6359c6bf842d1b12087c01442d39ace36143248d8905ee0b3c69882d3081e10cc145846911ce360a169cd671b0a19245698d88859f0bdc11a42cb9b0a36341658d891afe249c69882dd0442119c6c682cb1b1235fc36b8d3109a2355433f87ef0fda431411c90d303160a62165c2f704650b2612e82f8858f162c3c742c5850a206c1af824c858706047fd86371ffd0836234820c857f0b3c1f04137826e06ea105c1a506b630fa062c0c504150af6014846901e90a7e7078e0b0c563832080c101002503fe3da86d8819f07dc10e40c58376033c23482af018903be101835f040d035606a80ff01dd029e0538384826f11a409b427d84fa0d8c14f403b80ae00ec23485af026d0ace199807c855f0cec147d2a7043906460c8807c84970a1412542818a3a0e9c29b426da5da087212dc351043b09b410e825b0b8109e60c1839084ef0e9c0c1853684eb1a8429686ac84ab101412a4273821200d2132c0290461095e98b85c084ab0eb42274095812a05fa019c74d0065061e280818682bf057c6fe41e5820a0792042c0851afd08fe11f90148087010c11642518bde116a120c3271dd108de09082c8818713cc061408189f20202078c05701e1050e0a1803480df148c03740df81be336a091d317024504d60258134803715d416340158036005210bc3c10751084e1e083aa83370fdc0cd420d87f2066a104c3a303350816235819a83f70f9c0cd41f987d2066a0f8c39d033507761ee819a83930f640cd407980f2066a0d7c3a1033506b61cf819a83430e940cd419d87da066a0cac3e50335064e26f819a831b0eec0cd4137826e36da0c1c471033505fe1b7801282f34a243f086310c863f520b4c30125c90596046856882b713bc0098f6704263cb20a5c289217d00e61fd819b0296056c01c8d6c82b70f241e78d6a82970fec0a5819a82a30f241e6800482973dfc6b783cb1ef505264118c2d07920f4c5208e70826f40f41e6902e81ff03fc01a4135885244a208cd04b1b860f3481a40ef9e7a40e410c8ffa81ab00d406a81fb01de0f2c10c8f3a821f0c647ee410d88de066a07cc2c31fd63a641658f9e81ef07e400840e9811a0dcc50681588183015c0f8826d0ef207b2059c05701ee03e40b4405581a6031c6f840278e021bf425c84c704ba0ee496d401998be071a008c5570ac6157c016801904a2015401385df04ee05b424285e1002203a42a480b30a1e1474015810d0aae158c2af802d0032094402a85df04ee05b424285e1002203a42a480b301421574159817e816f38440668f86816714a42968b69058a455402b80b7078d015600c85630aae157c01685490a9e01540938129021a02cc24280c10a5e4462059c1190ac6155c2af802d00321524050809d0bc20944059823708ea)) (q (ReplayFast.packedGroup 6 0x317200fc035081e081c2f99177003e40d45408efe80bb00d410e805986c2081a028c11d00d9013612b82070066046c29480d718ba1b140c1804f085a10a45e682bb039a17cc01b8118806710b4019804f061a00dc953821d009a1ee4103404f8e06029c02b404d8be6068a019c0110f86008610381c706c60492008c29700220084024801180b2024400840218176231c01081430066015c12e831a806701cc0c140218a46027c21680110042141c405814502550086216809f002219cc010804d0066060c12e4033814610b41a5847d00ba01840108033009e027c2a680110ce601342148523048e073c028812b0236026410e816506621a843578207030e128c17483610a66090c4f64051813e00440a2809f0022185c093842d009a107c291831d040e27d4299908d051217cc1a98f8e809f0814994847c8067028c04393428043027c00880210ce610b41c4815b0066111c9a14033885a027c1c4834b01461534019818308da16f41448b1301a100ce04f8389085a27dc14485f30f4a0842010c1b900be0bfa008c03300b1000e1d38002801b04846528132800f292c14f400380ae0b22000c00f001a06540fc81c903f6001c0c1810d00ca00440448531000202740018021069600b4072809b009607dc0bd815902e205cc257816d0256106c070908d06e50086032828d000e000404e8159169604740278444800700040328003051a21dc0ac4003801e01940088051000e000400681fb03f20d2c0f085c102b100060088065001a07ec0fc800f0002000c10e802100a3099c0a340218fbe0efc16c82630676022a001c001001a062c008806503f607e400781f7005a099c0104001801e00340fd81f900020b640038089000214c40328003098212fc24185050a0e04b4097812b08a6063a001c00d03f207ec003800f000206cc0c580650a5207240ca800303ee0d440b480ca80070efc3ef821d0676089404540018316001c008800d0a5207ec0e481f9032a003c00080e500a202b2000c18b0022019400681fb04be000c282850706f200041ab821d0676008a001c089006e003c025813f000e02240068529039207e40ca800300d2027413a40038316032c1c08071000502260068007032a46a2008c00d000e060c2c58065001e08b411980110bfd019600680070a3a01940ca938680eb046c437406580ca203c0034065801a001c086818300c901a608284cd0d4200da032c20700ab0844155891b0539001e04482c1011a00340f881af08fe07240ca800f000e071c01281a500ea015c23a852b02d21334195869d0d0a317a003c00d011a07c40fc800f03f611d4295908f03c608240d7847f03920654003850b022e049c25787e70f0601a44268177099a19840cc86a4800f003404681f103f2003c0fd84750a56423c0f1809d0a42082423f805503920654003844300ca1f9c28784e7017a03f45e18abb06121f2a003c00d011a07c40fc800f03f6423c0ca81c90a420554095884d0e3a0d6c12e8006811b0234014845707260a944f682070a2617c420c87b10ea2025c245810b0925025e103867b132d02360068135034215540d54055811a089400681fb001e07e4044805503c20b0202ac00d03f2023402b826b04ba0152046c08d01120a34160408d801e10a407b802d0b1617fa045c2eb1a56067c73240898316015c00681fb03f2003c12e825305c9014618180ca8043094c0d9400780ae001c74b82bf038d003600680290b5d005616e81c6801b00342c584270462085c26e8014801b00342c7804b04c90036006804b0052084a006c02909ba36d402782310aa200842bb80f3004a003c185809d117a02c400692a7006d003601282b7001a0a341018733034a06f41d7808d01f10036123832104a601cc0064021801e10a4025821309ba08c42c78db5117a049c1a5809d09ce03cc23f8551195214742bb80b101121034028802102e60d74129817880a3091c02f872b00a2077a044c42900960edc1094021840e022401080d3070e0df40ba82b48113206c142802180e60082033c2c30302193c31e900680ab015404b40518d420692007c00f04ba003c033822f046a00a4026807b1702014203dc057010a0442028c00f00ae019c11a802900f6022402880851c9a4102044c6430c9240f470a8e4d019236fa03dc00f00ae08bc01480851f0e393402a8d7480a301440648dc30c9a36e2028ce170c9a384a007c067013a08bc11a80292292164c02882310326240488f813d001e393403b81dd041614d413a8036801f00a42c9805104620a042c9911f031601444808029229208c411a822f00ce003c1148193027a072445e803702aa079485487b70dea1bc4350810308360d6c0d2821d0672179a007c17f00f6003c48c80dc80cf164c0288029046207ec62d8281045e015c12e808500ce002a042c4670549011667e8ccf0c7a3432010c1851ae1003600680b5045e000e00680b5000608946aa4003804236240228d8b0c5e36143158d87000636346bf86d71a620b7400680b504fe313c6298ca91b06204c3a08747043e437c3c5841508220d9c1b580db06820cfc39884f0808b36040018d8d1afe00846c486d71a620b742be800d016a011414c818b06d901160018d8d1afe1b5c00680b504c609a46aa8d13067645644334021801a08cc05a400d816a) (ReplayFast.packedGroup 6 0xc0068005002206ec0d6801d0046098c191804f036e097421f823f05f618d48254023803a001c008800500c606ea00ec011000e00145f181ba800f000c00682bb000a0044234801d0396008c13082630456001a011c003057600740e580050022008c5f180d48047004400182bb003a072c0278005086610d409b80c5056500760018469000a004400e8cf91ff633ec03f8eb3009e088481e90390322010c038809a803b000c0068469002200740a8802302ae013c01f843504b209c4159811f004e081c1b0828e804f0044006801d02a2000c234802302ae00bc15d81bf03aa0e4c11c818b000a3a7477483d7007a009c32b874121b63edc6fe402f807e0f52013c0110c260ec41ed402380060aec008800d003a05440df81d5072616ec234818b000a098413180231d3a3ba46fe906d1ffe0f5c01e82cd02620f6a011c003001a050415d8011003a05440df85b908d208e40c5804f007e148c028847d040e014c1b083630042009c01e86570e82436c0b58c9b1df632640118240804f00340a080510022081c2f985231d6a32146438eb90047010c1e182b2803b11a400e802300060034131800500223fbc017906c804711a400e8027004500be2f182c6804f00340a085bd00960b9c12240238006003400e825f04c208e415d818b00223abc67a8cf71c12406477a82211f6e40ac3a785e30262029c02190d9205a3ebc16e82f50cb90076008815708663abc79c82151fdd003614b8003851200742348011000603d4024810f0122001415680ab0cbe18ec00680331f010076008800500060ab400e804b0046024432f863b0156003401980230022001400182ad012202ac00e804b004218ec12a8603084610c41a5828919923e046638ed91ee6032428784611eaa0c1417a83830529008e00181d3003b0044002800302fe0a2400e815b021e094432584611f26008c1d6827c803b000c0088289000a00e401f802f055a0d2c048863b015602c400e803101c6138a00ec011000a00e403080dd0046015c7c68f930c8202da001c289000a00443b58433084a00e400e807123ca009c03080b9006a066c01184b900060224490403580220a2400284330072009c02f805b003a479411c8131045611a40a583d31f0a39cc7bc8de910ea3b5416e803d1f6e44cc32b402780220a240028433007200fc00e809104b200c423e801d0bc601c4219876b000a0044013819b004612e400180890c7609543104027800a0044242801d00e2178c21a876b09860eb4021809b0c420acc13b805705f100760088289000a10cc01c803f086a09643b5801d0276052463d820f104630b40768023031a0eb449086f3012601044014023800a004406e825c803b00441448005086600e401f84350c2609643b587a705a2163406180d70542019c065811500b1001601a800500520e3c00e852300221cfc15e86d101ea1184013819d005e0c3c83a827d0045009e0028029071e0074008873f004d00d60028029071e007400881d103b6009e15e802d01ea00d423080a8803b00a403485810a46001400882890ed6019417b82590c2601ac02b807d00de0aec0228027003a032a037c1d703a22152035c0690b02148c01b8c3504f101a62c0806904ba00a43b580e080d316040348161005101a62c080690ac640ea034c79d0a5a148c034850d0db600a2034c5230b0201a4002869f062230d42fd85cb04f2075c013406980ba008404e808280173e5c7b786d71f250016014800b0576076406d80048017002c002802900224d9c013c289019a01aa00ec4b3199a14d402b400b804e0074014852304ba002c2348276801701941448011104637a433980c70015009e177801d0052019412c8027002212cc25e816f01be2b641064027803a1604014808104b20584291800500221b6c0378117022a009c34683bd011d009e05f805b00b200d200ec029000a004404f81c3015602ec080400580520014234846100220a240138065012201a40548013006a04047ab85f30ce6067431d85a30bd239bc187825516ee02f416b801c81530044054863b01cb095413e40a9802206c413e4069804e11a42308011057613440ec81b104fa00d2013c02703860aec0e681d90151009e2c082590ed601a40564005802200a41448005198232fc0138823021e04f42c386130ed6032a013c029004e01962c08322804f00a4008800505da03d2002c011057607340028027009e09c2002c011052e0aec0ec8005039a0194130871f018e057a013c2bb03b2073400881570b021dac17b8081004e0642070c51b186a09da06ec3a7033500460088028801b003410e407580ea087206dc33704e50366091821c81a3040c10e40c1866e0302066c3370299032e205821c819345a410e40bd82ba087205dc337021102d611b821c816343b410e40ad83fa0872055c3370f55029e19b8564814b1ddc10e40a390f2087204ec0a50439026e8db821c813319ac10e4097a62e0872046d11b0439022e097821c811345f410e408797a20872038c3370ef901b6073821c80d312a410e40658402087202ec6c5043901361aa821c8043046c10e401fa2ee402a008c0a3003e10b41a5801105ce0082019c5f3040d007e0088239057600cc09e80d7036a2f340e68429085610b4027805100ba046c026812b0c2e007c177807d0d8a))) (q (q (ReplayFast.packedGroup 5 0x4c82b80151d89002600380090016007c00790371ff20054758400f800e0024005801f005e003c75f8ec90c9e00b475c400f800e0024005801f001e00bc145803f003600f40a78749229e01041cc8487007604a41ff801880830284234803b08fa44ac02d8027016d00ee0e38c5f016642cc3c8400f8012002c003800f005f3dbc7cb80151cf9003e007801f8b16000401782f8801f001c09b802701a60bcc6e2400b8012001c0058235003d002e0038029045e003c1d990570016193c0f5802d804e0bca014c009000e17bc2f9801f0c86002c1178007001217bc00f85ef0c8207ac2f98001004e17c4014825300a6062c1da8ec8805317c42de801c804f22c490f80670325002600380090bde17cc2f88027001619240f580010ebe00b4145802900c2033c1af81631d4e1e847fc402783ae00242f88007038e009c1af80b500a1009e80b867b004e22f40084009838e001c0049057202e010c2f185df007500260038009007e010c2c085e30bbe00ec6768ce90766317c75390b305c201147218167010d00ee1af80ac8013004c16e82df1d8a00247234025800214da003c0070b06151c34380070b060c1c61a81930a42172c0e88b6d007200b404881c521ee24f402f83830349001e1298007054e1f4c01280390d0e010402b825d007601ac19481368077018c03383ad007624a40ea807701e20552020c0070d0e06940798127092e11fc01c80470a3e182401b8041140a09b407780510025001e02580390d0e14840038735020e019405240078d0e00e4025825d00ae094c003806b03aa04dc2c790f7234201a4038400780ce0004003407180ae01ac1128fb501a1012e294851d0d0e10bc23f84dd093a198c049804b0a6d01be2c4803508fe0112032c2bb03aa036a025c00100960192001c00300e90156001805480d7000c03d406980060212033c0030b5d01960018afc80c7000c23a40618006092a01dc0030075017e001817c80b3000c14d405380060622028c0030699013e00183348093000c653404580064462021c003226d0106001840c807f000c93c403980064a5201ac003250900ce00192808063000c717402f80063342014c0030561009e00189088047000c155401d80060aa2008c0030549003600182a2800f064c8c840058c16232a001c0290006003400381b7000a184c12c82bb003a01dc03c81cb03aa014404784e301e6038c937889b132d001600182bb003a072c003800d000a004402781b70046055c131825d087d008e0038003036e004415d801d0396001404a804f00ee01e423080cd00460c3406c807c8047000c003800d00220984072401d800e) (ReplayFast.packedGroup 4 0x3c00b8015053a0144008800b069e081c00282230a3a11fc001801901de001c1ae8cd30a49006628e8529022601240778012800b002428b840308b2147433a8055000a1af407f40058012017404580030ffe130425f84bd0009005e11d8000802b002400083a709ba003c1038aa90445004600782450e16081a007c80f0003002402b80008017003c407800f1a4a002400b85f10dca0e1403e800f002a002c0084015802e1b941c2800903da0dd412440118012119c051808d00c6025c057904100b206a2007c0090dca0e141228037001e00060008016801f002428e88bd21aa081c1118aa9074d003608682808017030412740098022008c00685c08003001c12e85f103ea119c00080091fbd00060fa800100130c940e3400180b200ac08a852f04ba3f4400080090a4201bc013400983ea097414380350cea3f82003c00904ba00240d28037140a080c005800700b217cc1b18012800f1374003921f0a3a0092005c0090e06069401b8a05000e088c28e82e30042017404c83ff00990026003800900ae1c2c197800b001e004c1c281a5003a01b435085170d7a00c42c5921f05e61b84141400f8e16013a005c009065e0d7c1c2806d03490026014800900b2004c1b181c6801300a4003800b001200cc0074009801600a40038009001f)) (q (ReplayFast.packedGroup 2 0x1c008823c800f0144103800304da1104003835d1f9d004618f8695095a03ac052400f8e0622f400480030a3a1c0c0cb8011048a0a0c5a580eb001e09ba008c51d0e06065c385807304f600243ac80eb1696081a002c80f0009003e2f88394800b01441038245040603bc00380fb0072004a001c0090002) (q (ReplayFast.packedGroup 1 0x2c002834f03fe2d2c075800d0b7a01cc8e983b705210016001800d0012003c4078003000a0914103805d0042147429584631552088c26e88a70092) (ReplayFast.packedGroup 0 0x80090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29802 : (runProg 6 (evenMask 217) (s29802,get4 s29802 0) p29802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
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
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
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
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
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
  intro h8 h12 h16 h56 h70 h76 h78 h90 h94 h95 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u15 := (R u16 (R u12 (R u8 Z782 8) 12) 16)
  have u32 := (R u16 (R u12 (R u8 Z794 8) 12) 16)
  have u48 := (R u16 (R u12 (R u8 Z795 8) 12) 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have good : Claims4 f s29802 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3833,(R Z7785 u94 94),(R u1 Z3 1)⟩,⟨Z1083,Z5313,Z1083,Z1083⟩,⟨Z1889,(R (R (R Z5780 u32 32) u48 48) u124 124),Z1889,Z1889⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7141 u94 94),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4348,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u8 Z1204 8),Z5420,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6314 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2971,(R Z7435 u94 94),Z2971,Z2971⟩⟩,⟨⟨(R u107 Z556 107),(R Z4588 u32 32),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1390,(R (R Z5519 u90 90) u126 126),Z1390,Z1390⟩,⟨(R u109 Z2321 109),Z6678,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3263 u95 95),Z7568,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z983,(R (R Z5230 u15 15) u48 48),Z983,Z983⟩,⟨(R (R Z1673 u94 94) u95 95),(R Z5642 u90 90),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u113 Z2549 113),(R Z6840 u95 95),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3589,Z7674,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3877,(R Z7808 u95 95),(R u65 Z25 65)⟩,⟨Z1113,(R Z5337 u124 124),Z1113,Z1113⟩,⟨Z1975,(R Z5823 u48 48),Z1975,Z1975⟩,⟨(R Z2834 u120 120),Z7200,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R Z4412 u124 124),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1258,(R (R Z5440 u90 90) u124 124),Z1258,Z1258⟩,⟨Z2205,Z6404,Z2205,Z2205⟩,⟨(R u107 Z3044 107),(R Z7457 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4674 u48 48),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u12 Z1427 12),(R Z5557 u126 126),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6754,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3322,Z7592,Z3322,Z3322⟩⟩,⟨⟨Z1000,(R (R Z5248 u15 15) u32 32),Z1000,Z1000⟩,⟨Z1771,Z5674,Z1771,Z1771⟩,⟨(R u49 Z2591 49),(R Z6856 u95 95),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3641,(R Z7698 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4224 u15 15),Z7839,(R u65 Z63 65)⟩,⟨Z1152,(R Z5358 u48 48),Z1152,Z1152⟩,⟨Z2025,(R (R (R Z5866 u48 48) u124 124) u126 126),Z2025,Z2025⟩,⟨(R u56 Z2852 56),(R Z7263 u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4458 u90 90) u124 124),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1311,(R Z5459 u48 48),Z1311,Z1311⟩,⟨(R u107 Z2234 107),Z6472,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3143 109),Z7483,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5194 u15 15),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1475,(R (R Z5593 u48 48) u90 90),Z1475,Z1475⟩,⟨(R u49 Z2492 49),Z6792,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3488,Z7622,Z3488,Z3488⟩⟩,⟨⟨Z1022,(R (R Z5266 u15 15) u126 126),Z1022,Z1022⟩,⟨Z1837,(R (R Z5705 u124 124) u126 126),Z1837,Z1837⟩,⟨(R u56 Z2647 56),Z6879,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3708,(R Z7737 u94 94),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4284,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1177,Z5389,Z1177,Z1177⟩,⟨(R u56 (R u8 Z2059 8) 56),Z6008,(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,⟨(R u113 Z2921 113),(R Z7415 u95 95),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4516 u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,(R Z5491 u124 124),Z1327,Z1327⟩,⟨(R u107 Z2273 107),(R Z6588 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3183,Z7526,Z3183,Z3183⟩⟩,⟨⟨(R Z934 u90 90),(R Z5213 u15 15),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1528,(R Z5619 u90 90),Z1528,Z1528⟩,⟨(R u113 Z2516 113),Z6814,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3553,(R (R Z7652 u94 94) u95 95),Z3553,Z3553⟩⟩,⟨⟨Z1038,(R (R Z5289 u15 15) u124 124),Z1038,Z1038⟩,⟨Z1870,(R (R Z5745 u48 48) u126 126),Z1870,Z1870⟩,⟨(R u113 Z2713 113),Z7102,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3769,Z7768,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3858,(R Z7789 u94 94),(R u1 Z9 1)⟩,⟨Z1093,(R Z5317 u32 32),Z1093,Z1093⟩,⟨(R u109 Z1925 109),(R (R Z5787 u32 32) u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2786 u120 120) u126 126),Z7152,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4360 u124 124),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5425,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2175,Z6332,Z2175,Z2175⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7444 u94 94),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4626,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨Z1401,(R Z5527 u48 48),Z1401,Z1401⟩,⟨(R u109 Z2325 109),Z6700,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u56 Z3269 56),Z7572,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z988,(R (R Z5235 u15 15) u90 90),Z988,Z988⟩,⟨(R (R Z1677 u80 80) u94 94),(R (R (R Z5650 u90 90) u124 124) u126 126),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2553 113),Z6844,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3601,Z7678,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R Z7812 u95 95),(R u65 Z29 65)⟩,⟨(R u70 Z1127 70),(R Z5341 u90 90),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u70 Z1982 70),(R (R Z5835 u124 124) u126 126),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R Z2838 u120 120),(R Z7229 u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z300,(R Z4426 u90 90),Z300,Z300⟩,⟨Z1279,Z5445,Z1279,Z1279⟩,⟨(R u43 Z2214 43),(R Z6416 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3067,(R Z7463 u95 95),Z3067,Z3067⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4692,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R Z1435 u32 32),(R Z5570 u126 126),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6779,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3337,(R Z7598 u94 94),Z3337,Z3337⟩⟩,⟨⟨Z1004,(R Z5252 u15 15),Z1004,Z1004⟩,⟨Z1778,Z5681,Z1778,Z1778⟩,⟨(R u113 Z2605 113),(R Z6860 u95 95),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3656,(R Z7704 u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4236 u15 15) u48 48),Z7844,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1156,Z5367,Z1156,Z1156⟩,⟨Z2034,Z5972,Z2034,Z2034⟩,⟨(R u56 Z2856 56),Z7292,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u8 Z359 8),(R Z4466 u90 90),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1315,(R Z5464 u32 32),Z1315,Z1315⟩,⟨(R u107 Z2239 107),Z6480,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3151 109),Z7488,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z898,(R Z5199 u15 15),Z898,Z898⟩,⟨Z1489,(R (R Z5598 u32 32) u90 90),Z1489,Z1489⟩,⟨(R u49 Z2499 49),(R Z6797 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3495,Z7626,Z3495,Z3495⟩⟩,⟨⟨Z1026,(R (R Z5270 u15 15) u32 32),Z1026,Z1026⟩,⟨Z1849,(R (R Z5715 u32 32) u126 126),Z1849,Z1849⟩,⟨(R (R Z2675 u120 120) u124 124),Z7069,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,⟨Z3715,(R Z7744 u95 95),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4304 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1184,(R Z5401 u126 126),Z1184,Z1184⟩,⟨(R u56 (R u8 Z2068 8) 56),Z6110,(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,⟨(R u113 Z2937 113),Z7420,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z455,(R Z4542 u124 124),Z455,Z455⟩,⟨Z1360,(R Z5496 u124 124),Z1360,Z1360⟩,⟨(R u45 Z2300 45),(R Z6598 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3232,(R Z7533 u94 94),Z3232,Z3232⟩⟩,⟨⟨Z958,(R (R Z5217 u15 15) u48 48),Z958,Z958⟩,⟨(R (R Z1543 u14 14) u32 32),(R Z5625 u90 90),(R (R Z1543 u14 14) u32 32),(R (R Z1543 u14 14) u32 32)⟩,⟨(R u113 Z2520 113),(R Z6820 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3563,(R Z7656 u94 94),Z3563,Z3563⟩⟩,⟨⟨Z1042,(R (R Z5296 u15 15) u126 126),Z1042,Z1042⟩,⟨Z1876,(R Z5752 u126 126),Z1876,Z1876⟩,⟨(R u113 Z2720 113),Z7112,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3799,(R (R Z7773 u94 94) u95 95),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,(R Z7793 u94 94),(R u1 Z16 1)⟩,⟨Z1097,(R Z5325 u126 126),Z1097,Z1097⟩,⟨Z1949,(R Z5793 u124 124),Z1949,Z1949⟩,⟨(R u56 Z2797 56),Z7162,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4368,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1232,Z5430,Z1232,Z1232⟩,⟨Z2179,Z6348,Z2179,Z2179⟩,⟨(R u43 Z3002 43),Z7449,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u12 Z589 12),(R Z4644 u126 126),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R Z1411 u95 95),(R Z5537 u48 48),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨Z2329,Z6735,Z2329,Z2329⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),Z7576,(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z992,(R (R Z5239 u15 15) u90 90),Z992,Z992⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5656,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z6848 u94 94) u95 95),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3609,Z7683,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,Z7823,(R u65 Z34 65)⟩,⟨Z1134,(R Z5345 u90 90),Z1134,Z1134⟩,⟨(R u70 Z1987 70),(R Z5851 u124 124),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u56 Z2844 56),(R Z7239 u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z341,(R Z4436 u90 90),Z341,Z341⟩,⟨(R Z1301 u90 90),(R Z5449 u48 48),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2225 43),Z6430,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3075,Z7473,Z3075,Z3075⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),(R Z4708 u48 48),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),(R Z5580 u48 48),(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨Z2475,Z6783,Z2475,Z2475⟩,⟨Z3395,(R Z7602 u94 94),Z3395,Z3395⟩⟩,⟨⟨Z1008,(R Z5257 u15 15),Z1008,Z1008⟩,⟨Z1782,Z5692,Z1782,Z1782⟩,⟨(R u113 Z2617 113),Z6870,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3674,Z7716,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4261 u90 90),Z7848,(R u65 Z71 65)⟩,⟨Z1162,Z5372,Z1162,Z1162⟩,⟨Z2046,Z5990,Z2046,Z2046⟩,⟨(R u56 Z2860 56),(R Z7402 u94 94),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u8 Z363 8),Z4492,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1319,(R (R Z5468 u32 32) u48 48),Z1319,Z1319⟩,⟨(R u43 Z2244 43),Z6527,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3171,Z7497,Z3171,Z3171⟩⟩,⟨⟨Z907,(R (R Z5203 u15 15) u48 48),Z907,Z907⟩,⟨(R (R Z1513 u94 94) u95 95),(R (R Z5609 u32 32) u90 90),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u113 Z2508 113),Z6802,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3501,Z7633,Z3501,Z3501⟩⟩,⟨⟨Z1030,(R (R (R Z5275 u15 15) u32 32) u126 126),Z1030,Z1030⟩,⟨Z1858,(R Z5730 u126 126),Z1858,Z1858⟩,⟨(R (R Z2679 u120 120) u124 124),Z7077,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,⟨Z3733,Z7758,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z4316,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1193,(R (R Z5409 u48 48) u124 124),Z1193,Z1193⟩,⟨Z2086,Z6154,Z2086,Z2086⟩,⟨Z2950,Z7427,Z2950,Z2950⟩⟩,⟨⟨(R Z484 u14 14),(R Z4556 u32 32),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1368,(R Z5502 u48 48),Z1368,Z1368⟩,⟨(R u45 Z2312 45),(R Z6614 u95 95),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3238,(R Z7538 u94 94),Z3238,Z3238⟩⟩,⟨⟨Z967,(R (R Z5222 u15 15) u90 90),Z967,Z967⟩,⟨Z1585,(R (R Z5630 u90 90) u126 126),Z1585,Z1585⟩,⟨(R u49 Z2524 49),Z6825,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3572,(R Z7662 u95 95),Z3572,Z3572⟩⟩,⟨⟨Z1065,(R (R Z5301 u15 15) u126 126),Z1065,Z1065⟩,⟨Z1881,(R (R Z5765 u32 32) u124 124),Z1881,Z1881⟩,⟨(R u56 Z2748 56),Z7117,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3817,(R Z7777 u94 94),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R Z7797 u95 95),(R u65 Z21 65)⟩,⟨Z1104,Z5329,Z1104,Z1104⟩,⟨(R Z1966 u6 6),(R (R Z5814 u124 124) u126 126),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2828,Z7191,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z237 65),Z4392,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5434 u90 90),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2201,Z6378,Z2201,Z2201⟩,⟨(R u43 Z3018 43),(R (R Z7453 u94 94) u95 95),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4656 u48 48),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1417,(R (R Z5546 u32 32) u48 48),Z1417,Z1417⟩,⟨(R u109 Z2356 109),Z6742,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z7588 u94 94),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z996,(R (R (R Z5244 u15 15) u90 90) u124 124),Z996,Z996⟩,⟨Z1755,Z5662,Z1755,Z1755⟩,⟨(R u49 Z2576 49),(R Z6852 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3632,(R Z7688 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4214 u15 15) u32 32),Z7833,(R u1 Z43 1)⟩,⟨Z1148,(R (R Z5350 u90 90) u126 126),Z1148,Z1148⟩,⟨Z2006,(R Z5856 u48 48),Z2006,Z2006⟩,⟨(R u56 Z2848 56),Z7255,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z345,(R Z4444 u90 90),Z345,Z345⟩,⟨Z1306,Z5455,Z1306,Z1306⟩,⟨(R u107 Z2229 107),Z6446,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3105,Z7478,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4728 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1467,(R Z5589 u90 90),Z1467,Z1467⟩,⟨(R Z2484 u80 80),Z6788,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3433,Z7612,Z3433,Z3433⟩⟩,⟨⟨Z1018,(R Z5261 u15 15),Z1018,Z1018⟩,⟨(R u107 Z1818 107),Z5697,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u56 Z2634 56),Z6874,(R u56 Z2634 56),(R u56 Z2634 56)⟩,⟨Z3683,(R (R Z7733 u94 94) u95 95),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4270,Z7852,(R u1 Z104 1)⟩,⟨Z1166,(R (R Z5380 u32 32) u126 126),Z1166,Z1166⟩,⟨(R u56 Z2052 56),(R Z5996 u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2866 56),Z7407,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R Z4504 u124 124),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1323,Z5480,Z1323,Z1323⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6558,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3179,Z7508,Z3179,Z3179⟩⟩,⟨⟨(R Z930 u90 90),(R Z5208 u15 15),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1517 u94 94),(R (R (R Z5614 u32 32) u90 90) u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2512 113),(R Z6810 u95 95),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3519,Z7646,Z3519,Z3519⟩⟩,⟨⟨Z1034,(R (R Z5283 u15 15) u126 126),Z1034,Z1034⟩,⟨Z1864,(R Z5740 u124 124),Z1864,Z1864⟩,⟨(R u49 Z2688 49),Z7095,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3739,Z7762,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z183,Z4340,Z183,Z183⟩,⟨(R Z1198 u95 95),(R Z5416 u124 124),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R (R Z2101 u72 72) u120 120),Z6298,(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨Z2962,Z7431,Z2962,Z2962⟩⟩,⟨⟨Z512,(R Z4568 u32 32),Z512,Z512⟩,⟨Z1383,(R Z5509 u90 90),Z1383,Z1383⟩,⟨(R u109 Z2316 109),Z6654,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3258,Z7553,Z3258,Z3258⟩⟩,⟨⟨Z979,(R Z5226 u15 15),Z979,Z979⟩,⟨(R Z1594 u32 32),(R Z5637 u90 90),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u49 Z2529 49),(R Z6830 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3579,Z7667,Z3579,Z3579⟩⟩,⟨⟨Z1072,(R (R Z5306 u15 15) u48 48),Z1072,Z1072⟩,⟨Z1885,(R (R Z5774 u32 32) u48 48),Z1885,Z1885⟩,⟨Z2759,(R (R Z7137 u94 94) u95 95),Z2759,Z2759⟩,⟨Z3828,(R Z7781 u94 94),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3847,(R Z7786 u94 94),(R u1 Z4 1)⟩,⟨Z1089,(R Z5314 u90 90),Z1089,Z1089⟩,⟨(R u45 Z1892 45),(R (R (R Z5781 u32 32) u48 48) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2783 u120 120),(R Z7142 u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z4350 u48 48),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u8 Z1207 8),Z5422,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6316 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7436 u95 95),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u107 Z557 107),Z4600,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1394,(R Z5520 u90 90),Z1394,Z1394⟩,⟨(R u109 Z2322 109),Z6690,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3264,(R Z7569 u94 94),Z3264,Z3264⟩⟩,⟨⟨Z984,(R (R Z5232 u15 15) u124 124),Z984,Z984⟩,⟨(R (R (R Z1674 u80 80) u94 94) u95 95),(R (R (R Z5644 u48 48) u90 90) u124 124),(R (R (R Z1674 u80 80) u94 94) u95 95),(R (R (R Z1674 u80 80) u94 94) u95 95)⟩,⟨(R u113 Z2550 113),Z6841,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3591,Z7675,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3878,(R Z7809 u95 95),(R u65 Z26 65)⟩,⟨Z1122,(R Z5338 u126 126),Z1122,Z1122⟩,⟨(R u70 Z1976 70),(R Z5825 u124 124),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R Z2835 u120 120),Z7201,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R Z4414 u126 126),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1275,(R (R Z5441 u90 90) u126 126),Z1275,Z1275⟩,⟨Z2206,Z6406,Z2206,Z2206⟩,⟨(R u107 Z3045 107),(R Z7458 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4676 u48 48),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1428,(R Z5563 u124 124),Z1428,Z1428⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6755 u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3326,Z7593,Z3326,Z3326⟩⟩,⟨⟨Z1001,(R Z5249 u15 15),Z1001,Z1001⟩,⟨Z1772,(R Z5675 u48 48),Z1772,Z1772⟩,⟨(R u113 Z2602 113),(R Z6857 u95 95),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3652,(R Z7700 u94 94),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4232 u15 15),Z7841,(R u65 Z64 65)⟩,⟨Z1153,(R Z5360 u124 124),Z1153,Z1153⟩,⟨Z2026,(R (R Z5867 u48 48) u124 124),Z2026,Z2026⟩,⟨(R u56 Z2853 56),(R Z7264 u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z4460 u90 90) u124 124),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1312,(R Z5461 u124 124),Z1312,Z1312⟩,⟨(R u107 Z2235 107),Z6474,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3145 109),Z7484,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5195 u15 15) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1477,(R (R Z5595 u90 90) u124 124),Z1477,Z1477⟩,⟨(R u49 Z2495 49),Z6793,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3489,Z7623,Z3489,Z3489⟩⟩,⟨⟨Z1023,(R Z5267 u15 15),Z1023,Z1023⟩,⟨Z1840,(R Z5706 u124 124),Z1840,Z1840⟩,⟨Z2648,Z6880,Z2648,Z2648⟩,⟨Z3710,(R Z7738 u94 94),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4292,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1178,(R Z5392 u48 48),Z1178,Z1178⟩,⟨(R u56 Z2061 56),Z6012,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u113 Z2924 113),Z7417,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4528,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1329,(R Z5492 u126 126),Z1329,Z1329⟩,⟨(R u45 Z2297 45),(R Z6590 u94 94),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3184,Z7527,Z3184,Z3184⟩⟩,⟨⟨Z936,(R Z5214 u15 15),Z936,Z936⟩,⟨Z1537,(R (R Z5622 u90 90) u124 124),Z1537,Z1537⟩,⟨(R u113 Z2517 113),Z6815,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3555,(R Z7653 u94 94),Z3555,Z3555⟩⟩,⟨⟨Z1039,(R (R Z5290 u15 15) u126 126),Z1039,Z1039⟩,⟨Z1873,(R Z5746 u48 48),Z1873,Z1873⟩,⟨(R u113 Z2714 113),Z7103,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3773,(R (R Z7770 u94 94) u95 95),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3859,(R Z7790 u94 94),(R u1 Z11 1)⟩,⟨Z1094,Z5320,Z1094,Z1094⟩,⟨(R u109 Z1931 109),(R (R Z5788 u32 32) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2787,Z7158,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z213 1),(R Z4362 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u56 (R u8 Z1220 8) 56),(R Z5426 u48 48),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z2176,Z6334,Z2176,Z2176⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7445 u95 95),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z4628,(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R Z1407 u95 95),(R Z5530 u126 126),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u109 Z2326 109),Z6702,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u56 Z3275 56),Z7573,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨Z989,(R (R Z5236 u15 15) u90 90),Z989,Z989⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5651 u90 90) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2554 113),Z6845,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3602,Z7679,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,Z7819,(R u65 Z30 65)⟩,⟨Z1128,(R (R Z5342 u32 32) u90 90),Z1128,Z1128⟩,⟨(R u70 Z1984 70),(R Z5836 u124 124),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u56 Z2841 56),Z7232,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u8 Z303 8),(R (R Z4430 u32 32) u90 90),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1292,Z5446,Z1292,Z1292⟩,⟨(R u43 Z2222 43),(R Z6418 u95 95),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3070,(R Z7464 u95 95),Z3070,Z3070⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R Z4698 u48 48) u124 124),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1444,Z5576,Z1444,Z1444⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6780,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3339,(R Z7599 u94 94),Z3339,Z3339⟩⟩,⟨⟨Z1005,(R (R Z5253 u15 15) u48 48),Z1005,Z1005⟩,⟨Z1779,(R Z5685 u126 126),Z1779,Z1779⟩,⟨(R u113 Z2612 113),Z6863,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3658,(R Z7708 u95 95),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4244 u15 15) u124 124),Z7845,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1159,(R Z5368 u48 48),Z1159,Z1159⟩,⟨Z2038,Z5978,Z2038,Z2038⟩,⟨(R u56 Z2857 56),Z7398,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4468 u90 90),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1316,(R Z5465 u32 32),Z1316,Z1316⟩,⟨(R u107 Z2240 107),Z6482,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3153 u126 126),Z7491,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z904,(R Z5200 u15 15),Z904,Z904⟩,⟨Z1491,(R Z5602 u90 90),Z1491,Z1491⟩,⟨(R u49 Z2505 49),(R Z6798 u95 95),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3496,Z7627,Z3496,Z3496⟩⟩,⟨⟨Z1027,(R (R Z5271 u15 15) u32 32),Z1027,Z1027⟩,⟨Z1850,(R Z5723 u126 126),Z1850,Z1850⟩,⟨(R (R Z2676 u120 120) u124 124),Z7072,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,⟨Z3716,Z7750,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4308 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1186,Z5402,Z1186,Z1186⟩,⟨Z2076,Z6118,Z2076,Z2076⟩,⟨Z2942,Z7422,Z2942,Z2942⟩⟩,⟨⟨Z459,(R Z4544 u124 124),Z459,Z459⟩,⟨Z1361,Z5498,Z1361,Z1361⟩,⟨(R u45 Z2301 45),(R Z6599 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3234,(R Z7534 u94 94),Z3234,Z3234⟩⟩,⟨⟨Z959,(R (R Z5219 u15 15) u124 124),Z959,Z959⟩,⟨(R Z1544 u14 14),(R Z5626 u90 90),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u113 Z2521 113),Z6822,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3564,(R Z7657 u94 94),Z3564,Z3564⟩⟩,⟨⟨Z1051,(R Z5297 u15 15),Z1051,Z1051⟩,⟨Z1877,(R (R Z5756 u32 32) u48 48),Z1877,Z1877⟩,⟨(R u113 Z2725 113),Z7113,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3800,(R (R Z7774 u94 94) u95 95),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,(R Z7794 u94 94),(R u1 Z18 1)⟩,⟨Z1099,Z5326,Z1099,Z1099⟩,⟨Z1955,(R Z5794 u126 126),Z1955,Z1955⟩,⟨Z2801,Z7163,Z2801,Z2801⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4378,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1238,(R Z5431 u90 90),Z1238,Z1238⟩,⟨Z2180,Z6350,Z2180,Z2180⟩,⟨(R u43 Z3005 43),Z7450,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z618,Z4646,Z618,Z618⟩,⟨(R Z1412 u95 95),Z5541,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u45 Z2334 45),Z6738,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7577,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z993,(R (R Z5240 u15 15) u90 90),Z993,Z993⟩,⟨Z1731,Z5657,Z1731,Z1731⟩,⟨(R u113 Z2558 113),(R Z6849 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3610,Z7684,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z35,(R Z4194 u15 15),Z7825,Z35⟩,⟨(R u70 Z1137 70),(R Z5346 u90 90),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u70 Z1988 70),(R Z5852 u126 126),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u56 Z2845 56),Z7246,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z342,(R Z4438 u90 90),Z342,Z342⟩,⟨(R Z1302 u90 90),(R Z5451 u124 124),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2226 107),Z6434,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3076,Z7474,Z3076,Z3076⟩⟩,⟨⟨(R Z776 u95 95),(R (R Z4722 u124 124) u126 126),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),(R Z5585 u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨Z2478,(R Z6784 u94 94),Z2478,Z2478⟩,⟨Z3417,(R Z7603 u94 94),Z3417,Z3417⟩⟩,⟨⟨Z1009,(R (R Z5258 u15 15) u32 32),Z1009,Z1009⟩,⟨Z1784,(R Z5693 u48 48),Z1784,Z1784⟩,⟨Z2626,Z6871,Z2626,Z2626⟩,⟨Z3675,Z7718,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z88,(R Z4262 u90 90),Z7849,Z88⟩,⟨Z1163,(R Z5376 u32 32),Z1163,Z1163⟩,⟨Z2047,Z5991,Z2047,Z2047⟩,⟨(R u56 Z2861 56),(R Z7403 u95 95),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R Z4494 u48 48),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1320,(R (R Z5470 u32 32) u124 124),Z1320,Z1320⟩,⟨(R u43 Z2245 43),(R Z6533 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3173,(R Z7503 u94 94),Z3173,Z3173⟩⟩,⟨⟨Z908,(R (R Z5205 u15 15) u124 124),Z908,Z908⟩,⟨(R (R Z1514 u94 94) u95 95),(R (R Z5610 u32 32) u90 90),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u113 Z2509 113),Z6806,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3503,(R Z7634 u94 94),Z3503,Z3503⟩⟩,⟨⟨Z1031,(R (R Z5276 u15 15) u32 32),Z1031,Z1031⟩,⟨Z1859,(R Z5735 u124 124),Z1859,Z1859⟩,⟨(R (R Z2680 u120 120) u124 124),Z7078,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,⟨Z3735,Z7759,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4334,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R Z1195 u95 95),(R (R Z5410 u48 48) u126 126),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R (R Z2098 u72 72) u120 120),Z6182,(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨Z2956,Z7428,Z2956,Z2956⟩⟩,⟨⟨(R u78 Z492 78),(R Z4558 u32 32),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1369,(R (R Z5506 u124 124) u126 126),Z1369,Z1369⟩,⟨(R u109 Z2313 109),(R Z6618 u95 95),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3239,(R Z7541 u95 95),Z3239,Z3239⟩⟩,⟨⟨Z968,(R Z5223 u15 15),Z968,Z968⟩,⟨Z1587,(R Z5631 u90 90),Z1587,Z1587⟩,⟨(R u49 Z2525 49),Z6827,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3574,(R Z7663 u95 95),Z3574,Z3574⟩⟩,⟨⟨Z1067,(R Z5302 u15 15),Z1067,Z1067⟩,⟨Z1882,(R (R Z5766 u32 32) u126 126),Z1882,Z1882⟩,⟨(R u56 Z2749 56),(R Z7119 u94 94),(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3823,(R Z7778 u94 94),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R Z7798 u95 95),(R u65 Z22 65)⟩,⟨Z1106,(R Z5330 u32 32),Z1106,Z1106⟩,⟨(R Z1967 u6 6),(R Z5816 u126 126),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2830,Z7192,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z239 65),Z4400,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5435 u90 90),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2202,Z6380,Z2202,Z2202⟩,⟨(R u107 Z3037 107),(R Z7454 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4664 u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u12 Z1421 12),(R (R Z5548 u32 32) u124 124),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2357 109),Z6745,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3318,(R Z7589 u95 95),Z3318,Z3318⟩⟩,⟨⟨Z997,(R (R (R Z5245 u15 15) u90 90) u126 126),Z997,Z997⟩,⟨Z1756,(R Z5665 u32 32),Z1756,Z1756⟩,⟨(R u49 Z2579 49),(R Z6853 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3633,(R Z7689 u95 95),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4215 u15 15) u32 32),Z7834,(R u1 Z44 1)⟩,⟨Z1149,(R Z5351 u90 90),Z1149,Z1149⟩,⟨Z2017,(R (R Z5860 u124 124) u126 126),Z2017,Z2017⟩,⟨(R u56 Z2849 56),(R (R Z7257 u94 94) u95 95),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z346,(R Z4448 u90 90),Z346,Z346⟩,⟨Z1308,Z5456,Z1308,Z1308⟩,⟨(R u107 Z2230 107),(R Z6458 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3108 45),Z7479,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4730 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1468,(R Z5590 u90 90),Z1468,Z1468⟩,⟨(R Z2485 u80 80),Z6789,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3434,Z7613,Z3434,Z3434⟩⟩,⟨⟨Z1019,(R Z5262 u15 15),Z1019,Z1019⟩,⟨(R u107 Z1819 107),(R (R Z5699 u48 48) u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u56 Z2640 56),Z6875,(R u56 Z2640 56),(R u56 Z2640 56)⟩,⟨Z3684,(R Z7734 u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4274 u32 32),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1167,Z5384,Z1167,Z1167⟩,⟨(R u8 Z2053 8),Z6005,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2893,Z7411,Z2893,Z2893⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(R Z4508 u126 126),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1324,(R Z5483 u48 48),Z1324,Z1324⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z6578 u94 94),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3180,(R Z7513 u94 94),Z3180,Z3180⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z5209 u15 15) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1518 u95 95),(R (R (R Z5615 u32 32) u90 90) u126 126),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u113 Z2513 113),Z6811,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3521,Z7647,Z3521,Z3521⟩⟩,⟨⟨Z1035,(R Z5284 u15 15),Z1035,Z1035⟩,⟨Z1866,(R Z5741 u126 126),Z1866,Z1866⟩,⟨(R u49 Z2694 49),Z7097,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3756,Z7763,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4342,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1199 u95 95),(R Z5417 u126 126),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6300,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2965,Z7432,Z2965,Z2965⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R (R Z4572 u32 32) u48 48),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1384,(R Z5512 u90 90),Z1384,Z1384⟩,⟨(R u109 Z2317 109),Z6656,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3260 u95 95),Z7556,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨Z980,(R Z5227 u15 15),Z980,Z980⟩,⟨(R (R Z1597 u15 15) u32 32),(R (R Z5638 u48 48) u90 90),(R (R Z1597 u15 15) u32 32),(R (R Z1597 u15 15) u32 32)⟩,⟨(R u49 Z2530 49),Z6833,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3581,Z7668,Z3581,Z3581⟩⟩,⟨⟨Z1076,(R (R (R Z5310 u15 15) u124 124) u126 126),Z1076,Z1076⟩,⟨Z1886,(R (R Z5776 u32 32) u124 124),Z1886,Z1886⟩,⟨Z2770,(R Z7138 u94 94),Z2770,Z2770⟩,⟨Z3829,(R Z7782 u94 94),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3848,(R Z7787 u94 94),(R u1 Z5 1)⟩,⟨Z1090,Z5315,Z1090,Z1090⟩,⟨(R u109 Z1918 109),(R (R Z5782 u32 32) u48 48),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7143 u94 94),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z194,(R Z4352 u48 48),Z194,Z194⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5423,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6326,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7442,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4604 u48 48),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1395,Z5524,Z1395,Z1395⟩,⟨(R u109 Z2323 109),Z6694,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3265,(R Z7570 u95 95),Z3265,Z3265⟩⟩,⟨⟨Z985,(R (R Z5233 u15 15) u126 126),Z985,Z985⟩,⟨(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R (R Z5645 u48 48) u90 90) u126 126),(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R (R Z1675 u80 80) u94 94) u95 95)⟩,⟨(R u113 Z2551 113),Z6842,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3593,Z7676,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3880,(R Z7810 u95 95),(R u65 Z27 65)⟩,⟨(R u70 Z1124 70),Z5339,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u70 Z1979 70),Z5827,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R Z2836 u120 120),Z7217,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R Z4416 u126 126),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1276,(R Z5442 u90 90),Z1276,Z1276⟩,⟨(R u43 Z2211 43),Z6410,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R Z3047 u124 124),(R Z7459 u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4684 u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u12 Z1429 12),Z5566,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6758,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3328,Z7594,Z3328,Z3328⟩⟩,⟨⟨Z1002,(R Z5250 u15 15),Z1002,Z1002⟩,⟨Z1773,(R Z5678 u126 126),Z1773,Z1773⟩,⟨(R u113 Z2603 113),(R Z6858 u95 95),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3653,(R Z7701 u94 94),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4233 u15 15) u48 48),Z7842,(R u65 Z65 65)⟩,⟨Z1154,(R Z5361 u126 126),Z1154,Z1154⟩,⟨Z2029,(R (R Z5868 u48 48) u126 126),Z2029,Z2029⟩,⟨(R u56 Z2854 56),(R Z7270 u95 95),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R Z351 u72 72),(R (R Z4462 u90 90) u126 126),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1313,(R Z5462 u126 126),Z1313,Z1313⟩,⟨(R u107 Z2236 107),Z6476,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3147 109),Z7485,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z883,(R Z5197 u15 15),Z883,Z883⟩,⟨Z1480,(R (R Z5596 u90 90) u126 126),Z1480,Z1480⟩,⟨(R u49 Z2496 49),Z6794,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3491,Z7624,Z3491,Z3491⟩⟩,⟨⟨Z1024,(R (R Z5268 u15 15) u32 32),Z1024,Z1024⟩,⟨Z1841,(R Z5707 u126 126),Z1841,Z1841⟩,⟨Z2652,Z6883,Z2652,Z2652⟩,⟨Z3712,(R Z7739 u94 94),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4294 u48 48),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1180,(R Z5394 u124 124),Z1180,Z1180⟩,⟨(R u8 Z2062 8),Z6014,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u113 Z2928 113),Z7418,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4534 u48 48),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1330,Z5493,Z1330,Z1330⟩,⟨(R u45 Z2298 45),(R Z6592 u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3211,Z7529,Z3211,Z3211⟩⟩,⟨⟨Z941,(R Z5215 u15 15),Z941,Z941⟩,⟨(R (R Z1540 u14 14) u32 32),(R (R Z5623 u90 90) u126 126),(R (R Z1540 u14 14) u32 32),(R (R Z1540 u14 14) u32 32)⟩,⟨(R u113 Z2518 113),Z6816,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3557,(R Z7654 u94 94),Z3557,Z3557⟩⟩,⟨⟨Z1040,(R Z5291 u15 15),Z1040,Z1040⟩,⟨Z1874,(R (R Z5750 u124 124) u126 126),Z1874,Z1874⟩,⟨(R u113 Z2718 113),Z7104,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3774,(R (R Z7771 u94 94) u95 95),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3860,(R Z7791 u94 94),(R u1 Z12 1)⟩,⟨Z1095,(R Z5322 u48 48),Z1095,Z1095⟩,⟨Z1939,Z5789,Z1939,Z1939⟩,⟨(R u56 Z2795 56),Z7159,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4364 u126 126),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1228,(R Z5428 u124 124),Z1228,Z1228⟩,⟨Z2177,Z6336,Z2177,Z2177⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7447,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4638 u124 124),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R Z1408 u95 95),Z5531,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u109 Z2327 109),Z6708,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3300,Z7574,Z3300,Z3300⟩⟩,⟨⟨Z990,(R (R (R Z5237 u15 15) u32 32) u90 90),Z990,Z990⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5652 u90 90) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2555 113),Z6846,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3606,Z7681,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,Z7821,(R u65 Z31 65)⟩,⟨(R u70 Z1131 70),(R Z5343 u90 90),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u70 Z1985 70),(R Z5837 u126 126),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u56 Z2842 56),Z7234,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z4432 u32 32) u90 90),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1293,Z5447,Z1293,Z1293⟩,⟨(R u43 Z2223 43),Z6422,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3073,(R Z7466 u95 95),Z3073,Z3073⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R (R Z4700 u48 48) u124 124),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨(R (R Z1460 u76 76) u90 90),(R (R Z5578 u48 48) u124 124),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6781,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3392,(R Z7600 u94 94),Z3392,Z3392⟩⟩,⟨⟨Z1006,(R (R Z5255 u15 15) u124 124),Z1006,Z1006⟩,⟨Z1780,Z5686,Z1780,Z1780⟩,⟨(R u113 Z2614 113),Z6865,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3671,(R Z7710 u95 95),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4248 u15 15) u126 126),Z7846,(R u65 Z69 65)⟩,⟨Z1160,(R Z5370 u124 124),Z1160,Z1160⟩,⟨Z2043,Z5984,Z2043,Z2043⟩,⟨(R u56 Z2858 56),Z7399,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4470,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1317,(R Z5466 u32 32),Z1317,Z1317⟩,⟨(R u107 Z2241 107),Z6490,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3167,(R Z7492 u94 94),Z3167,Z3167⟩⟩,⟨⟨Z905,(R Z5201 u15 15),Z905,Z905⟩,⟨Z1509,(R (R Z5603 u48 48) u90 90),Z1509,Z1509⟩,⟨(R u113 Z2506 113),Z6800,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3498,Z7628,Z3498,Z3498⟩⟩,⟨⟨Z1028,(R (R (R Z5272 u15 15) u32 32) u48 48),Z1028,Z1028⟩,⟨Z1853,Z5726,Z1853,Z1853⟩,⟨(R Z2677 u120 120),(R Z7073 u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3719,Z7754,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z139,Z4312,Z139,Z139⟩,⟨Z1187,(R Z5405 u124 124),Z1187,Z1187⟩,⟨Z2077,(R Z6134 u94 94),Z2077,Z2077⟩,⟨Z2946,Z7424,Z2946,Z2946⟩⟩,⟨⟨Z469,(R Z4546 u126 126),Z469,Z469⟩,⟨Z1362,(R (R Z5500 u48 48) u124 124),Z1362,Z1362⟩,⟨(R u45 Z2306 45),(R Z6600 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3235,(R Z7535 u94 94),Z3235,Z3235⟩⟩,⟨⟨Z960,(R (R Z5220 u15 15) u126 126),Z960,Z960⟩,⟨(R (R Z1545 u14 14) u32 32),(R (R Z5627 u48 48) u90 90),(R (R Z1545 u14 14) u32 32),(R (R Z1545 u14 14) u32 32)⟩,⟨Z2522,Z6823,Z2522,Z2522⟩,⟨Z3569,(R Z7658 u94 94),Z3569,Z3569⟩⟩,⟨⟨Z1063,(R (R Z5298 u15 15) u48 48),Z1063,Z1063⟩,⟨Z1879,(R Z5762 u32 32),Z1879,Z1879⟩,⟨(R u113 Z2726 113),Z7114,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3810,(R (R Z7775 u94 94) u95 95),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R Z7795 u94 94),(R u65 Z19 65)⟩,⟨Z1100,(R Z5327 u90 90),Z1100,Z1100⟩,⟨Z1960,(R Z5800 u126 126),Z1960,Z1960⟩,⟨Z2807,Z7166,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z232 65),(R Z4384 u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5432 u90 90),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2197,Z6356,Z2197,Z2197⟩,⟨(R u43 Z3009 43),Z7451,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4652,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1413,(R Z5543 u32 32),Z1413,Z1413⟩,⟨(R u45 Z2335 45),(R Z6739 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7579 u94 94),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z994,(R (R Z5241 u15 15) u90 90),Z994,Z994⟩,⟨Z1742,(R Z5658 u48 48),Z1742,Z1742⟩,⟨Z2574,(R Z6850 u94 94),Z2574,Z2574⟩,⟨Z3613,Z7686,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4196 u15 15),Z7829,(R u1 Z38 1)⟩,⟨(R u70 Z1140 70),(R (R Z5347 u48 48) u90 90),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u70 Z1989 70),(R (R Z5854 u48 48) u124 124),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u56 Z2846 56),(R Z7248 u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z343,(R Z4440 u90 90),Z343,Z343⟩,⟨(R Z1304 u90 90),(R Z5452 u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2227 107),Z6438,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3077,Z7475,Z3077,Z3077⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4724 u124 124) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),(R Z5586 u126 126),(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨Z2482,(R Z6785 u95 95),Z2482,Z2482⟩,⟨Z3418,(R Z7604 u94 94),Z3418,Z3418⟩⟩,⟨⟨Z1016,(R Z5259 u15 15),Z1016,Z1016⟩,⟨(R u43 Z1789 43),(R Z5695 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2628,Z6872,Z2628,Z2628⟩,⟨Z3677,Z7722,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4263 u90 90),Z7850,(R u1 Z91 1)⟩,⟨Z1164,(R (R Z5377 u32 32) u48 48),Z1164,Z1164⟩,⟨Z2048,Z5992,Z2048,Z2048⟩,⟨(R u56 Z2864 56),Z7405,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z4496 u48 48),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1321,(R (R Z5471 u32 32) u126 126),Z1321,Z1321⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6550,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3175,Z7506,Z3175,Z3175⟩⟩,⟨⟨Z921,(R (R Z5206 u15 15) u126 126),Z921,Z921⟩,⟨(R (R Z1515 u94 94) u95 95),(R (R Z5611 u32 32) u90 90),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u113 Z2510 113),Z6808,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3506,Z7639,Z3506,Z3506⟩⟩,⟨⟨Z1032,(R Z5279 u15 15),Z1032,Z1032⟩,⟨Z1862,Z5737,Z1862,Z1862⟩,⟨Z2681,Z7079,Z2681,Z2681⟩,⟨Z3737,Z7760,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4336,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1196 u95 95),(R Z5411 u48 48),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R (R Z2099 u72 72) u120 120),Z6227,(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨Z2958,Z7429,Z2958,Z2958⟩⟩,⟨⟨(R u78 Z503 78),(R Z4560 u32 32),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1371,(R Z5507 u124 124),Z1371,Z1371⟩,⟨(R u109 Z2314 109),Z6630,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3242,Z7546,Z3242,Z3242⟩⟩,⟨⟨Z970,(R Z5224 u15 15),Z970,Z970⟩,⟨Z1590,(R Z5632 u90 90),Z1590,Z1590⟩,⟨(R u49 Z2526 49),Z6828,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3575,(R Z7664 u95 95),Z3575,Z3575⟩⟩,⟨⟨Z1068,(R (R (R Z5304 u15 15) u48 48) u124 124),Z1068,Z1068⟩,⟨Z1883,(R (R Z5772 u32 32) u126 126),Z1883,Z1883⟩,⟨(R u56 Z2750 56),(R Z7128 u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3826,(R Z7779 u94 94),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R Z7803 u95 95),(R u65 Z23 65)⟩,⟨Z1108,Z5334,Z1108,Z1108⟩,⟨(R Z1969 u6 6),(R Z5818 u48 48),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2831,(R Z7193 u94 94),Z2831,Z2831⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z4404 u48 48),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1254,(R Z5436 u90 90),Z1254,Z1254⟩,⟨Z2203,Z6384,Z2203,Z2203⟩,⟨(R u107 Z3041 107),(R Z7455 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4668 u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1422,(R (R Z5549 u32 32) u126 126),Z1422,Z1422⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6747,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3320,Z7590,Z3320,Z3320⟩⟩,⟨⟨Z998,(R (R Z5246 u15 15) u90 90),Z998,Z998⟩,⟨Z1768,(R (R Z5667 u32 32) u48 48),Z1768,Z1768⟩,⟨(R u49 Z2588 49),(R Z6854 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3635,Z7695,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4216 u15 15) u32 32),Z7836,(R u1 Z45 1)⟩,⟨Z1150,Z5352,Z1150,Z1150⟩,⟨Z2020,(R Z5861 u124 124),Z2020,Z2020⟩,⟨(R u56 Z2850 56),(R Z7259 u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4450 u48 48) u90 90),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1309,Z5457,Z1309,Z1309⟩,⟨(R u107 Z2232 107),(R Z6460 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3115 45),Z7480,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4732 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1471,(R Z5591 u90 90),Z1471,Z1471⟩,⟨(R u49 Z2490 49),Z6790,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3437,Z7618,Z3437,Z3437⟩⟩,⟨⟨Z1020,(R (R Z5263 u15 15) u48 48),Z1020,Z1020⟩,⟨(R u107 Z1828 107),(R (R Z5700 u48 48) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u56 Z2645 56),Z6876,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3686,(R Z7735 u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4278,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1168,(R Z5387 u124 124),Z1168,Z1168⟩,⟨(R u56 Z2055 56),Z6006,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u49 Z2902 49),Z7413,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z406,Z4512,Z406,Z406⟩,⟨Z1325,(R Z5485 u124 124),Z1325,Z1325⟩,⟨(R u107 Z2269 107),(R Z6580 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3181,(R Z7514 u95 95),Z3181,Z3181⟩⟩,⟨⟨Z932,(R Z5211 u15 15),Z932,Z932⟩,⟨Z1524,(R Z5617 u90 90),Z1524,Z1524⟩,⟨(R u113 Z2514 113),Z6812,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3522,Z7648,Z3522,Z3522⟩⟩,⟨⟨Z1036,(R Z5286 u15 15),Z1036,Z1036⟩,⟨Z1867,Z5742,Z1867,Z1867⟩,⟨(R u113 Z2708 113),(R Z7098 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3763,Z7764,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4344,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1200 u95 95),(R Z5418 u90 90),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6302,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2968,Z7433,Z2968,Z2968⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4580 u32 32) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1388,(R Z5514 u90 90),Z1388,Z1388⟩,⟨(R u109 Z2319 109),Z6672,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3261 u95 95),Z7557,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨Z981,(R Z5228 u15 15),Z981,Z981⟩,⟨Z1669,(R (R Z5640 u90 90) u124 124),Z1669,Z1669⟩,⟨(R u49 Z2531 49),Z6837,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3582,Z7669,Z3582,Z3582⟩⟩,⟨⟨Z1077,(R (R Z5311 u15 15) u124 124),Z1077,Z1077⟩,⟨Z1887,(R (R Z5777 u32 32) u126 126),Z1887,Z1887⟩,⟨Z2779,(R Z7139 u94 94),Z2779,Z2779⟩,⟨Z3830,(R Z7783 u94 94),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R Z7788 u94 94),(R u1 Z8 1)⟩,⟨Z1091,Z5316,Z1091,Z1091⟩,⟨(R u109 Z1924 109),(R (R (R Z5786 u32 32) u124 124) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2785 u126 126),(R Z7144 u94 94),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4358 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u56 Z1214 56),Z5424,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2155,Z6328,Z2155,Z2155⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7443,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R Z4616 u126 126),(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨Z1400,Z5526,Z1400,Z1400⟩,⟨(R u109 Z2324 109),Z6698,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u56 Z3266 56),Z7571,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z986,(R Z5234 u15 15),Z986,Z986⟩,⟨(R (R Z1676 u80 80) u95 95),(R (R Z5646 u48 48) u90 90),(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨(R u113 Z2552 113),Z6843,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3598,Z7677,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R Z7811 u95 95),(R u65 Z28 65)⟩,⟨Z1125,(R Z5340 u90 90),Z1125,Z1125⟩,⟨Z1981,(R (R Z5830 u48 48) u126 126),Z1981,Z1981⟩,⟨(R Z2837 u120 120),(R Z7218 u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z4420,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1278,(R Z5444 u32 32),Z1278,Z1278⟩,⟨(R u43 Z2213 43),(R Z6414 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3063,(R Z7460 u94 94),Z3063,Z3063⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4688 u126 126),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u12 Z1433 12),(R Z5569 u124 124),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6760,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3335,(R (R Z7597 u94 94) u95 95),Z3335,Z3335⟩⟩,⟨⟨Z1003,(R Z5251 u15 15),Z1003,Z1003⟩,⟨Z1774,Z5679,Z1774,Z1774⟩,⟨(R u113 Z2604 113),(R Z6859 u95 95),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3654,(R Z7703 u94 94),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z4235 u15 15) u48 48),Z7843,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1155,Z5362,Z1155,Z1155⟩,⟨Z2032,(R (R Z5872 u124 124) u126 126),Z2032,Z2032⟩,⟨(R u56 Z2855 56),Z7289,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (R Z4464 u90 90) u126 126),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1314,Z5463,Z1314,Z1314⟩,⟨(R u107 Z2238 107),Z6478,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3150 109),Z7487,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z894,(R (R Z5198 u15 15) u32 32),Z894,Z894⟩,⟨Z1481,(R Z5597 u90 90),Z1481,Z1481⟩,⟨(R u49 Z2497 49),Z6796,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3493,Z7625,Z3493,Z3493⟩⟩,⟨⟨Z1025,(R (R Z5269 u15 15) u32 32),Z1025,Z1025⟩,⟨Z1847,(R (R Z5712 u32 32) u48 48),Z1847,Z1847⟩,⟨Z2670,(R Z7044 u94 94),Z2670,Z2670⟩,⟨Z3713,(R Z7740 u94 94),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4302 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1181,(R Z5400 u124 124),Z1181,Z1181⟩,⟨(R u56 (R u8 Z2065 8) 56),Z6023,(R u56 (R u8 Z2065 8) 56),(R u56 (R u8 Z2065 8) 56)⟩,⟨(R u113 Z2934 113),Z7419,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4536 u48 48),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1333,(R Z5494 u48 48),Z1333,Z1333⟩,⟨(R u45 Z2299 45),(R Z6597 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3220,(R (R Z7531 u94 94) u95 95),Z3220,Z3220⟩⟩,⟨⟨Z957,(R Z5216 u15 15),Z957,Z957⟩,⟨(R Z1541 u32 32),(R Z5624 u90 90),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u113 Z2519 113),Z6819,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3559,(R Z7655 u94 94),Z3559,Z3559⟩⟩,⟨⟨Z1041,(R (R Z5295 u15 15) u124 124),Z1041,Z1041⟩,⟨Z1875,(R Z5751 u124 124),Z1875,Z1875⟩,⟨(R u113 Z2719 113),(R Z7109 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3793,(R (R Z7772 u94 94) u95 95),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R Z7792 u94 94),(R u1 Z14 1)⟩,⟨Z1096,(R Z5324 u124 124),Z1096,Z1096⟩,⟨Z1943,(R Z5791 u48 48),Z1943,Z1943⟩,⟨(R u56 Z2796 56),Z7160,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4366,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1229,(R Z5429 u126 126),Z1229,Z1229⟩,⟨Z2178,Z6346,Z2178,Z2178⟩,⟨Z2999,Z7448,Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R Z4640 u124 124),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R Z1409 u95 95),Z5533,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u109 Z2328 109),Z6733,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),Z7575,(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z991,(R (R Z5238 u15 15) u90 90),Z991,Z991⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5655,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2556 113),Z6847,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3608,Z7682,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,Z7822,(R u65 Z32 65)⟩,⟨(R u70 Z1133 70),(R Z5344 u90 90),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1986,Z5842,Z1986,Z1986⟩,⟨(R u56 Z2843 56),Z7238,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z340,(R Z4434 u90 90),Z340,Z340⟩,⟨Z1296,Z5448,Z1296,Z1296⟩,⟨(R u43 Z2224 43),Z6426,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3074,Z7468,Z3074,Z3074⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R (R Z4704 u48 48) u126 126),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5579 u48 48) u126 126),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6782,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3393,(R Z7601 u94 94),Z3393,Z3393⟩⟩,⟨⟨Z1007,(R (R Z5256 u15 15) u126 126),Z1007,Z1007⟩,⟨Z1781,(R Z5691 u126 126),Z1781,Z1781⟩,⟨(R u113 Z2616 113),Z6869,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3672,Z7712,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4252 u15 15),Z7847,(R u65 Z70 65)⟩,⟨Z1161,(R Z5371 u126 126),Z1161,Z1161⟩,⟨Z2044,Z5989,Z2044,Z2044⟩,⟨(R u56 Z2859 56),Z7401,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R Z4476 u32 32),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1318,(R Z5467 u32 32),Z1318,Z1318⟩,⟨Z2242,Z6492,Z2242,Z2242⟩,⟨Z3169,Z7496,Z3169,Z3169⟩⟩,⟨⟨Z906,(R Z5202 u15 15),Z906,Z906⟩,⟨Z1510,(R (R Z5606 u90 90) u126 126),Z1510,Z1510⟩,⟨(R u113 Z2507 113),Z6801,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3500,Z7629,Z3500,Z3500⟩⟩,⟨⟨Z1029,(R (R (R Z5274 u15 15) u32 32) u124 124),Z1029,Z1029⟩,⟨Z1856,(R Z5729 u124 124),Z1856,Z1856⟩,⟨(R Z2678 u124 124),Z7076,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3722,Z7755,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z141,Z4314,Z141,Z141⟩,⟨Z1190,Z5407,Z1190,Z1190⟩,⟨Z2080,(R Z6136 u94 94),Z2080,Z2080⟩,⟨Z2949,(R Z7425 u94 94),Z2949,Z2949⟩⟩,⟨⟨(R u12 Z475 12),(R Z4554 u32 32),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1365,(R (R Z5501 u48 48) u126 126),Z1365,Z1365⟩,⟨(R u45 Z2309 45),(R Z6610 u95 95),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3236,(R Z7536 u94 94),Z3236,Z3236⟩⟩,⟨⟨Z962,(R Z5221 u15 15),Z962,Z962⟩,⟨Z1583,(R (R Z5629 u90 90) u124 124),Z1583,Z1583⟩,⟨(R u49 Z2523 49),Z6824,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3570,(R Z7659 u94 94),Z3570,Z3570⟩⟩,⟨⟨Z1064,(R (R Z5300 u15 15) u124 124),Z1064,Z1064⟩,⟨Z1880,(R (R Z5763 u32 32) u48 48),Z1880,Z1880⟩,⟨Z2734,Z7115,Z2734,Z2734⟩,⟨Z3813,(R Z7776 u94 94),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R Z7796 u94 94),(R u65 Z20 65)⟩,⟨Z1102,Z5328,Z1102,Z1102⟩,⟨Z1964,(R Z5805 u126 126),Z1964,Z1964⟩,⟨Z2827,Z7169,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z233 65),Z4388,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5433 u32 32) u90 90),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2200,(R Z6368 u94 94),Z2200,Z2200⟩,⟨(R u43 Z3011 43),Z7452,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4654 u48 48),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u12 Z1416 12),(R Z5544 u32 32),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2337 45),(R Z6740 u95 95),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3315 u120 120) u124 124),Z7584,(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨Z995,(R (R (R Z5242 u15 15) u48 48) u90 90),Z995,Z995⟩,⟨Z1754,(R Z5661 u126 126),Z1754,Z1754⟩,⟨Z2575,(R Z6851 u94 94),Z2575,Z2575⟩,⟨Z3620,Z7687,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4212 u15 15),Z7832,(R u1 Z39 1)⟩,⟨(R Z1143 u94 94),(R (R Z5349 u90 90) u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1990,(R (R Z5855 u48 48) u126 126),Z1990,Z1990⟩,⟨(R u56 Z2847 56),Z7253,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z344,(R Z4442 u90 90),Z344,Z344⟩,⟨(R Z1305 u90 90),Z5453,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2228 107),Z6442,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3078,Z7477,Z3078,Z3078⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4726 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1466,(R (R Z5588 u32 32) u90 90),Z1466,Z1466⟩,⟨(R Z2483 u80 80),Z6787,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3432,(R Z7608 u95 95),Z3432,Z3432⟩⟩,⟨⟨Z1017,(R Z5260 u15 15),Z1017,Z1017⟩,⟨(R u107 Z1815 107),(R Z5696 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 Z2633 56),Z6873,(R u56 Z2633 56),(R u56 Z2633 56)⟩,⟨Z3680,Z7732,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4264 u90 90),Z7851,(R u1 Z100 1)⟩,⟨Z1165,(R (R Z5379 u32 32) u124 124),Z1165,Z1165⟩,⟨Z2049,(R Z5994 u94 94),Z2049,Z2049⟩,⟨(R u56 Z2865 56),Z7406,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4502 u124 124),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1322,(R Z5478 u124 124),Z1322,Z1322⟩,⟨(R u43 Z2250 43),Z6554,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3176,Z7507,Z3176,Z3176⟩⟩,⟨⟨Z922,(R Z5207 u15 15),Z922,Z922⟩,⟨(R (R Z1516 u94 94) u95 95),(R (R (R Z5612 u32 32) u48 48) u90 90),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u113 Z2511 113),(R Z6809 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3517,(R Z7643 u94 94),Z3517,Z3517⟩⟩,⟨⟨Z1033,(R (R Z5282 u15 15) u124 124),Z1033,Z1033⟩,⟨Z1863,(R Z5738 u48 48),Z1863,Z1863⟩,⟨(R u49 Z2682 49),(R Z7086 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3738,Z7761,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z177,Z4338,Z177,Z177⟩,⟨Z1197,(R (R Z5415 u124 124) u126 126),Z1197,Z1197⟩,⟨(R (R Z2100 u72 72) u120 120),Z6296,(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨Z2959,Z7430,Z2959,Z2959⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4564 u32 32),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1377,(R Z5508 u126 126),Z1377,Z1377⟩,⟨(R u109 Z2315 109),Z6632,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3248,Z7552,Z3248,Z3248⟩⟩,⟨⟨Z972,(R (R Z5225 u15 15) u32 32),Z972,Z972⟩,⟨(R (R Z1593 u15 15) u32 32),(R (R Z5636 u90 90) u126 126),(R (R Z1593 u15 15) u32 32),(R (R Z1593 u15 15) u32 32)⟩,⟨(R u49 Z2528 49),Z6829,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3578,(R Z7665 u95 95),Z3578,Z3578⟩⟩,⟨⟨Z1070,(R (R (R Z5305 u15 15) u48 48) u126 126),Z1070,Z1070⟩,⟨Z1884,(R Z5773 u32 32),Z1884,Z1884⟩,⟨Z2754,Z7133,Z2754,Z2754⟩,⟨Z3827,(R Z7780 u94 94),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R Z7807 u95 95),(R u65 Z24 65)⟩,⟨Z1110,(R Z5335 u48 48),Z1110,Z1110⟩,⟨(R u70 Z1973 70),(R Z5821 u126 126),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2833,Z7198,Z2833,Z2833⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R Z4410 u124 124),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1255,(R (R Z5438 u48 48) u90 90),Z1255,Z1255⟩,⟨Z2204,Z6402,Z2204,Z2204⟩,⟨(R u107 Z3042 107),(R Z7456 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4672,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u12 Z1423 12),(R Z5550 u32 32),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2360 109),Z6751,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3321,Z7591,Z3321,Z3321⟩⟩,⟨⟨Z999,(R Z5247 u15 15),Z999,Z999⟩,⟨Z1769,(R (R Z5669 u32 32) u124 124),Z1769,Z1769⟩,⟨(R u49 Z2590 49),(R Z6855 u94 94),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3639,(R (R Z7697 u94 94) u95 95),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4220 u15 15),Z7837,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1151,Z5355,Z1151,Z1151⟩,⟨Z2021,(R Z5862 u126 126),Z2021,Z2021⟩,⟨(R u56 Z2851 56),(R Z7261 u94 94),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4452 u48 48) u90 90),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1310,Z5458,Z1310,Z1310⟩,⟨(R u107 Z2233 107),Z6470,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3121 45),Z7482,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5193 u15 15),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1474,(R Z5592 u90 90),Z1474,Z1474⟩,⟨(R u49 Z2491 49),Z6791,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3439,Z7619,Z3439,Z3439⟩⟩,⟨⟨Z1021,(R (R Z5265 u15 15) u124 124),Z1021,Z1021⟩,⟨(R u107 Z1830 107),(R Z5701 u48 48),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u56 Z2646 56),Z6877,(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3707,(R Z7736 u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4280,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1175,(R Z5388 u126 126),Z1175,Z1175⟩,⟨(R u8 Z2056 8),Z6007,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2916,(R Z7414 u94 94),Z2916,Z2916⟩⟩,⟨⟨(R u1 Z414 1),(R Z4514 u32 32),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1326,Z5487,Z1326,Z1326⟩,⟨(R u107 Z2270 107),(R Z6586 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3182,(R Z7522 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z5212 u15 15) u32 32),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1526,(R Z5618 u90 90),Z1526,Z1526⟩,⟨(R u113 Z2515 113),Z6813,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3525,Z7649,Z3525,Z3525⟩⟩,⟨⟨Z1037,(R (R Z5287 u15 15) u48 48),Z1037,Z1037⟩,⟨Z1869,(R (R Z5744 u48 48) u124 124),Z1869,Z1869⟩,⟨(R u113 Z2712 113),Z7101,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3767,Z7765,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4346,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1201,Z5419,Z1201,Z1201⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6304,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2970,Z7434,Z2970,Z2970⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4584 u32 32) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1389,(R (R Z5516 u48 48) u90 90),Z1389,Z1389⟩,⟨(R u109 Z2320 109),Z6674,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3262 u95 95),Z7563,(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩,⟨⟨Z982,(R Z5229 u15 15),Z982,Z982⟩,⟨(R (R (R Z1672 u80 80) u94 94) u95 95),(R (R Z5641 u90 90) u126 126),(R (R (R Z1672 u80 80) u94 94) u95 95),(R (R (R Z1672 u80 80) u94 94) u95 95)⟩,⟨(R u49 Z2532 49),(R Z6839 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3585,Z7673,Z3585,Z3585⟩⟩,⟨⟨Z1082,(R (R Z5312 u15 15) u126 126),Z1082,Z1082⟩,⟨Z1888,(R Z5778 u32 32),Z1888,Z1888⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7140 u94 94),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,⟨Z3831,(R Z7784 u94 94),Z3831,Z3831⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29802 ok29802)
