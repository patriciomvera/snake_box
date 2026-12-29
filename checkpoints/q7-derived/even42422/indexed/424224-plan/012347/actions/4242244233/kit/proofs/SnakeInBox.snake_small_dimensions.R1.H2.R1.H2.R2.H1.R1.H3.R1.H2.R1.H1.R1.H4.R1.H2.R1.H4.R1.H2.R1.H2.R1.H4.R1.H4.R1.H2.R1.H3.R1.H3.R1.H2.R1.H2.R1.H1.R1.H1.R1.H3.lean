import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s27356 : Store4 := (node (node (node (node (node (node (lf 5637) (lf 219445) (lf 5637) (lf 5637)) (node (lf 8104935922943110) (lf 17478134029328) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 34275683999) (lf 6556823253969964) (lf 34275683999) (lf 34275683999)) (node (lf 65919723) (lf 9023435875342348) (lf 65919723) (lf 65919723))) (node (node (lf 27017941637) (lf 211325) (lf 27017941637) (lf 27017941637)) (node (lf 16241464264844) (lf 8736602387921944) (lf 16241464264844) (lf 16241464264844)) (node (lf 8177644761352328) (lf 7261198969503796) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 65923827) (lf 27960320036) (lf 65923827) (lf 65923827))) (node (node (lf 21242381) (lf 26894700572) (lf 21242381) (lf 21242381)) (node (lf 25146780339) (lf 12528165338140) (lf 25146780339) (lf 25146780339)) (node (lf 102039) (lf 33878505556) (lf 102039) (lf 102039)) (node (lf 17625670871272) (lf 16241715605554) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 8141339) (lf 17344202864712) (lf 8141339) (lf 8141339)) (node (lf 10981929802819608) (lf 6345027946043422) (lf 10981929802819608) (lf 10981929802819608)) (node (lf 117443) (lf 6905775927597064) (lf 117443) (lf 117443)) (lf 33881665))) (node (node (node (lf 83603) (lf 215361) (lf 83603) (lf 83603)) (node (lf 87595) (lf 17479207775248) (lf 87595) (lf 87595)) (node (lf 34410429616) (lf 8953896059334700) (lf 34410429616) (lf 34410429616)) (node (lf 33885115620) (lf 8314801699702804) (lf 33885115620) (lf 33885115620))) (node (node (lf 44906123) (lf 23128201232) (lf 44906123) (lf 44906123)) (node (lf 14914706983) (lf 7259958260816920) (lf 14914706983) (lf 14914706983)) (node (lf 32132931271) (lf 7050093003833398) (lf 32132931271) (lf 32132931271)) (node (lf 33484564181) (lf 34403319846) (lf 33484564181) (lf 33484564181))) (node (node (lf 11416121877) (lf 17068644167710) (lf 11416121877) (lf 11416121877)) (node (lf 15717393957) (lf 12530312829980) (lf 15717393957) (lf 15717393957)) (node (lf 111257) (lf 55384076) (lf 111257) (lf 111257)) (node (lf 66975467) (lf 67174456) (lf 66975467) (lf 66975467))) (node (node (lf 21381065870) (lf 12389920550928) (lf 21381065870) (lf 21381065870)) (node (lf 33737762475) (lf 6415946446563358) (lf 33737762475) (lf 33737762475)) (node (lf 28625445) (lf 26342361096) (lf 28625445) (lf 28625445)) (lf 197891))) (node (node (node (lf 43324037) (lf 212309) (lf 43324037) (lf 43324037)) (node (lf 6556273527833738) (lf 54041616) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 8036632260609156) (lf 7260785847333934) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 34288291503) (lf 17612083851284) (lf 34288291503) (lf 34288291503))) (node (node (lf 73231) (lf 99856) (lf 73231) (lf 73231)) (node (lf 25681548943) (lf 7260508016634904) (lf 25681548943) (lf 25681548943)) (node (lf 54893768) (lf 25818595386) (lf 54893768) (lf 54893768)) (node (lf 8742593090398388) (lf 32793749546) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 14592727393412) (lf 51207214) (lf 14592727393412) (lf 14592727393412)) (node (lf 32796664996) (lf 17478939338780) (lf 32796664996) (lf 32796664996)) (node (lf 128723) (lf 14523475451942) (lf 128723) (lf 128723)) (node (lf 34021432029) (lf 31729965136) (lf 34021432029) (lf 34021432029))) (node (node (lf 20003) (lf 27669313552) (lf 20003) (lf 20003)) (node (lf 17062723119) (lf 6768202486936606) (lf 17062723119) (lf 17062723119)) (node (lf 27577895) (lf 5992632050796556) (lf 27577895) (lf 27577895)) (lf 202005))) (node (node (node (lf 52236935) (lf 205711) (lf 52236935) (lf 52236935)) (node (lf 10562739784406028) (lf 12802238986264) (lf 10562739784406028) (lf 10562739784406028)) (node (lf 14112033289) (lf 34136980526) (lf 14112033289) (lf 14112033289)) (node (lf 33872489) (lf 5992772710976548) (lf 33872489) (lf 33872489))) (node (node (lf 14179607584394) (lf 51195928) (lf 14179607584394) (lf 14179607584394)) (node (lf 17064493) (lf 7472301445513240) (lf 17064493) (lf 17064493)) (node (lf 8599858840176788) (lf 27699223616) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 64868023) (lf 32795322416) (lf 64868023) (lf 64868023))) (node (node (lf 48049799) (lf 13426116558906) (lf 48049799) (lf 48049799)) (node (lf 13081309170838) (lf 17343110479900) (lf 13081309170838) (lf 13081309170838)) (node (lf 58045137) (lf 60925544) (lf 58045137) (lf 58045137)) (node (lf 34560929519) (lf 8389851421921360) (lf 34560929519) (lf 34560929519))) (node (node (lf 60123813) (lf 12392604915728) (lf 60123813) (lf 60123813)) (node (lf 25954186911) (lf 28495620126) (lf 25954186911) (lf 25954186911)) (node (lf 31773257) (lf 36728844) (lf 31773257) (lf 31773257)) (lf 202023)))) (node (node (node (node (lf 69253) (lf 214327) (lf 69253) (lf 69253)) (node (lf 46485129) (lf 13768073439248) (lf 46485129) (lf 46485129)) (node (lf 8950050334530718) (lf 25009615916) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 62772939) (lf 22854259726) (lf 62772939) (lf 62772939))) (node (node (lf 71179) (lf 217469) (lf 71179) (lf 71179)) (node (lf 6589011471) (lf 6345027140737048) (lf 6589011471) (lf 6589011471)) (node (lf 11618137542525962) (lf 8950048842350644) (lf 11618137542525962) (lf 11618137542525962)) (node (lf 8813030826419378) (lf 32792176676) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 21258769) (lf 99868) (lf 21258769) (lf 21258769)) (node (lf 25146779283) (lf 41434140) (lf 25146779283) (lf 25146779283)) (node (lf 23374409) (lf 34157427836) (lf 23374409) (lf 23374409)) (node (lf 17625670340824) (lf 32795846706) (lf 17625670340824) (lf 17625670340824))) (node (node (lf 41760395) (lf 55674452) (lf 41760395) (lf 41760395)) (node (lf 8471209515) (lf 7470927861274654) (lf 8471209515) (lf 8471209515)) (node (lf 118467) (lf 19094576136) (lf 118467) (lf 118467)) (lf 33878593))) (node (node (node (lf 3412485) (lf 200005) (lf 3412485) (lf 3412485)) (node (lf 14376787499) (lf 14181197181968) (lf 14376787499) (lf 14376787499)) (node (lf 38467) (lf 7471479764576302) (lf 38467) (lf 38467)) (node (lf 17349179197612) (lf 11702189970452) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 3896777227) (lf 24201947152) (lf 3896777227) (lf 3896777227)) (node (lf 5444222897855679502) (lf 8948808133663768) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 32132402831) (lf 8879680366084150) (lf 32132402831) (lf 32132402831)) (node (lf 32947153589) (lf 12254898578474) (lf 32947153589) (lf 32947153589))) (node (node (lf 4974933053049678340) (lf 13425307579436) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 15718443541) (lf 14179586563100) (lf 15718443541) (lf 15718443541)) (node (lf 63069) (lf 55385102) (lf 63069) (lf 63069)) (node (lf 8954181570909370) (lf 16798721298488) (lf 8954181570909370) (lf 8954181570909370))) (node (node (lf 13078081645710) (lf 39858192) (lf 13078081645710) (lf 13078081645710)) (node (lf 17205419660442) (lf 7471477617092638) (lf 17205419660442) (lf 17205419660442)) (node (lf 62247653) (lf 31979527176) (lf 62247653) (lf 62247653)) (lf 209815))) (node (node (node (lf 51714693) (lf 214359) (lf 51714693) (lf 51714693)) (node (lf 8245948290253962) (lf 66649104) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 27038279) (lf 7050091930091566) (lf 27038279) (lf 27038279)) (node (lf 17486886587566) (lf 31177363476) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 10615537167) (lf 33874049040) (lf 10615537167) (lf 10615537167)) (node (lf 32123997839) (lf 8949357889481752) (lf 32123997839) (lf 32123997839)) (node (lf 108227) (lf 8879680902955066) (lf 108227) (lf 108227)) (node (lf 33354359) (lf 23936918576) (lf 33354359) (lf 33354359))) (node (node (lf 14430743) (lf 13425309676596) (lf 14430743) (lf 14430743)) (node (lf 7664854567) (lf 17066889341980) (lf 7664854567) (lf 7664854567)) (node (lf 128667) (lf 55399466) (lf 128667) (lf 128667)) (node (lf 17626208786652) (lf 32004693096) (lf 17626208786652) (lf 17626208786652))) (node (node (lf 85667) (lf 11840967949328) (lf 85667) (lf 85667)) (node (lf 17062196791) (lf 7471889933956126) (lf 17062196791) (lf 17062196791)) (node (lf 61198023) (lf 8314800625960972) (lf 61198023) (lf 61198023)) (lf 218397))) (node (node (node (lf 43855495) (lf 218023) (lf 43855495) (lf 43855495)) (node (lf 31856089771) (lf 17062862796824) (lf 31856089771) (lf 31856089771)) (node (lf 5912387943877871624) (lf 8953896327770158) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 33872433) (lf 8315216164049956) (lf 33872433) (lf 33872433))) (node (node (lf 6581132813) (lf 17343520503832) (lf 6581132813) (lf 6581132813)) (node (lf 46489261) (lf 7472851201331224) (lf 46489261) (lf 46489261)) (node (lf 45591) (lf 34141699136) (lf 45591) (lf 45591)) (node (lf 17345866345) (lf 8177091625394224) (lf 17345866345) (lf 17345866345))) (node (node (lf 14955029) (lf 17479754382394) (lf 14955029) (lf 14955029)) (node (lf 16930540702870) (lf 17344184225820) (lf 16930540702870) (lf 16930540702870)) (node (lf 57782480) (lf 67217024) (lf 57782480) (lf 57782480)) (node (lf 34290392767) (lf 8601373194116200) (lf 34290392767) (lf 34290392767))) (node (node (lf 85543) (lf 14179318126608) (lf 85543) (lf 85543)) (node (lf 34276212407) (lf 8739901728136222) (lf 34276212407) (lf 34276212407)) (node (lf 61198025) (lf 25538100236) (lf 61198025) (lf 61198025)) (lf 197931)))) (node (node (node (node (lf 99973) (lf 212283) (lf 99973) (lf 99973)) (node (lf 61170341) (lf 17478939338768) (lf 61170341) (lf 61170341)) (node (lf 17331158585) (lf 25814925356) (lf 17331158585) (lf 17331158585)) (node (lf 8812479994762410) (lf 27954552846) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 19682827) (lf 211867) (lf 19682827) (lf 19682827)) (node (lf 14911036967) (lf 7470927055968280) (lf 14911036967) (lf 14911036967)) (node (lf 16108059722890) (lf 34138553396) (lf 16108059722890) (lf 16108059722890)) (node (lf 16807945781) (lf 22860551206) (lf 16807945781) (lf 16807945781))) (node (node (lf 40708755) (lf 33874049052) (lf 40708755) (lf 40708755)) (node (lf 8527149196461202) (lf 12392604915740) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 23368217) (lf 14523736024072) (lf 23368217) (lf 23368217)) (node (lf 33355323) (lf 9023440975616050) (lf 33355323) (lf 33355323))) (node (node (lf 12803069781130) (lf 17345813477460) (lf 12803069781130) (lf 12803069781130)) (node (lf 11056284949046298) (lf 6415534129699870) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 120483) (lf 6907425195051016) (lf 120483) (lf 120483)) (lf 67501817))) (node (node (node (lf 5511685) (lf 214345) (lf 5511685) (lf 5511685)) (node (lf 5372024291182003210) (lf 50364432) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 100933) (lf 6556823522405422) (lf 100933) (lf 100933)) (node (lf 33349199) (lf 8597101312237588) (lf 33349199) (lf 33349199))) (node (node (lf 9432437527680004) (lf 25007256592) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 32124526251) (lf 24199063576) (lf 32124526251) (lf 32124526251)) (node (lf 16383207115918) (lf 28501911606) (lf 16383207115918) (lf 16383207115918)) (node (lf 33484556981) (lf 16790399774762) (lf 33484556981) (lf 33484556981))) (node (node (lf 24333593221) (lf 17065558470700) (lf 24333593221) (lf 24333593221)) (node (lf 10844765592773652) (lf 12531118139420) (lf 10844765592773652) (lf 10844765592773652)) (node (lf 63051) (lf 14523739169812) (lf 63051) (lf 63051)) (node (lf 13378874296035436) (lf 31188373566) (lf 13378874296035436) (lf 13378874296035436))) (node (node (lf 8139281) (lf 21214279696) (lf 8139281) (lf 8139281)) (node (lf 8740697655) (lf 6556821374921758) (lf 8740697655) (lf 8740697655)) (node (lf 64346853) (lf 19095624716) (lf 64346853) (lf 64346853)) (lf 201993))) (node (node (node (lf 6907426824589445) (lf 207763) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 14642600491) (lf 17350626701328) (lf 14642600491) (lf 14642600491)) (node (lf 60661447) (lf 8879679292342318) (lf 60661447) (lf 60661447)) (node (lf 29153897) (lf 8598063384919060) (lf 29153897) (lf 29153897))) (node (node (lf 27824823947) (lf 11979106311192) (lf 27824823947) (lf 27824823947)) (node (lf 8385998717799566) (lf 7260782894543896) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 15725791765) (lf 33334816826) (lf 15725791765) (lf 15725791765)) (node (lf 65400563) (lf 16378886647856) (lf 65400563) (lf 65400563))) (node (node (lf 40185491) (lf 13425310200886) (lf 40185491) (lf 40185491)) (node (lf 5586648824694721558) (lf 48788508) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 24422941) (lf 16246162642992) (lf 24422941) (lf 24422941)) (node (lf 6886012574028586078) (lf 32811051116) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 10277415978025988) (lf 12803044293648) (lf 10277415978025988) (lf 10277415978025988)) (node (lf 8470158879) (lf 7050089782607902) (lf 8470158879) (lf 8470158879)) (node (lf 62770855) (lf 22853735436) (lf 62770855) (lf 62770855)) (lf 198949))) (node (node (node (lf 9804456457) (lf 203659) (lf 9804456457) (lf 9804456457)) (node (lf 23801973389) (lf 6132958833949720) (lf 23801973389) (lf 23801973389)) (node (lf 31327621829) (lf 24474840116) (lf 31327621829) (lf 31327621829)) (node (lf 27566641) (lf 23933772836) (lf 27566641) (lf 27566641))) (node (node (lf 10876100105) (lf 23128201244) (lf 10876100105) (lf 10876100105)) (node (lf 25816292524) (lf 34131213336) (lf 25816292524) (lf 25816292524)) (node (lf 111315) (lf 8881056097806400) (lf 111315) (lf 111315)) (node (lf 6777925770117435480) (lf 8389847126954032) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 29165431433) (lf 14182024780864) (lf 29165431433) (lf 29165431433)) (node (lf 16255315509) (lf 65073180) (lf 16255315509) (lf 16255315509)) (node (lf 52837) (lf 16248990390376) (lf 52837) (lf 52837)) (node (lf 17626476174526) (lf 9023998516062316) (lf 17626476174526) (lf 17626476174526))) (node (node (lf 10351220965000198) (lf 12392873352208) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 25684700847) (lf 8953894180286494) (lf 25684700847) (lf 25684700847)) (node (lf 17073763371208) (lf 31712139276) (lf 17073763371208) (lf 17073763371208)) (lf 208171)))) (node (node (node (node (lf 99975) (lf 205119) (lf 99975) (lf 99975)) (node (lf 31184735396) (lf 47737872) (lf 31184735396) (lf 31184735396)) (node (lf 34544647857) (lf 33331146796) (lf 34544647857) (lf 34544647857)) (node (lf 32823853) (lf 8601361114520590) (lf 32823853) (lf 32823853))) (node (node (lf 53287563) (lf 219519) (lf 53287563) (lf 53287563)) (node (lf 6319525391) (lf 6415533324393496) (lf 6319525391) (lf 6319525391)) (node (lf 6020685853485732878) (lf 6768205708162102) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 16271059509) (lf 27960844326) (lf 16271059509) (lf 16271059509))) (node (node (lf 47003283) (lf 13215363530782) (lf 47003283) (lf 47003283)) (node (lf 7664330277) (lf 17065547159580) (lf 7664330277) (lf 7664330277)) (node (lf 65385173) (lf 14522126453772) (lf 65385173) (lf 65385173)) (node (lf 66451187) (lf 60870712) (lf 66451187) (lf 66451187))) (node (node (lf 5155429569463331854) (lf 20408446992) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 25684698795) (lf 23395327006) (lf 25684698795) (lf 25684698795)) (node (lf 117349) (lf 23926432776) (lf 117349) (lf 117349)) (lf 34560406209))) (node (node (node (lf 18098693) (lf 215375) (lf 18098693) (lf 18098693)) (node (lf 31590275755) (lf 17480549957648) (lf 31590275755) (lf 31590275755)) (node (lf 30791799493) (lf 8878992097569838) (lf 30791799493) (lf 30791799493)) (node (lf 17074789935) (lf 8597238751192084) (lf 17074789935) (lf 17074789935))) (node (node (lf 23122482308) (lf 26886311952) (lf 23122482308) (lf 23122482308)) (node (lf 32124526223) (lf 6556820569615384) (lf 32124526223) (lf 32124526223)) (node (lf 10892382737) (lf 8883528656810038) (lf 10892382737) (lf 10892382737)) (node (lf 32943483573) (lf 27961892906) (lf 32943483573) (lf 32943483573))) (node (node (lf 12389946041476) (lf 12392902453294) (lf 12389946041476) (lf 12389946041476)) (node (lf 32930883237) (lf 47212572) (lf 32930883237) (lf 32930883237)) (node (lf 113355) (lf 55396388) (lf 113355) (lf 113355)) (node (lf 13378874294458460) (lf 34409611326) (lf 13378874294458460) (lf 13378874294458460))) (node (node (lf 17054233) (lf 24441796624) (lf 17054233) (lf 17054233)) (node (lf 8740695599) (lf 7260508821941278) (lf 8740695599) (lf 8740695599)) (node (lf 64342693) (lf 5780426305054732) (lf 64342693) (lf 64342693)) (lf 206093))) (node (node (node (lf 18632199) (lf 207203) (lf 18632199) (lf 18632199)) (node (lf 6588484109) (lf 11840162641944) (lf 6588484109) (lf 6588484109)) (node (lf 102985) (lf 27694505006) (lf 102985) (lf 102985)) (node (lf 33873513) (lf 8601224480872468) (lf 33873513) (lf 33873513))) (node (node (lf 27829018247) (lf 13425302336536) (lf 27829018247) (lf 27829018247)) (node (lf 12869165) (lf 8949632767390744) (lf 12869165) (lf 12869165)) (node (lf 32939281045) (lf 8954172816291898) (lf 32939281045) (lf 32939281045)) (node (lf 66973427) (lf 27963465776) (lf 66973427) (lf 66973427))) (node (node (lf 41758355) (lf 14594749278262) (lf 41758355) (lf 41758355)) (node (lf 5588619561984085014) (lf 50364444) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 66435797) (lf 31730751544) (lf 66435797) (lf 66435797)) (node (lf 6885977045520137278) (lf 34423767156) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 47536805) (lf 14177439071248) (lf 47536805) (lf 47536805)) (node (lf 5730834862954798110) (lf 8738939655454750) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 119401) (lf 8174887770284044) (lf 119401) (lf 119401)) (lf 207141))) (node (node (node (lf 40178311) (lf 215971) (lf 40178311) (lf 40178311)) (node (lf 16241464267940) (lf 6766277536267288) (lf 16241464267940) (lf 16241464267940)) (node (lf 31327621769) (lf 7049680418534452) (lf 31327621769) (lf 31327621769)) (node (lf 124531) (lf 16239836557348) (lf 124531) (lf 124531))) (node (node (lf 4463113) (lf 26220194844) (lf 4463113) (lf 4463113)) (node (lf 15449483827) (lf 8953893374980120) (lf 15449483827) (lf 15449483827)) (node (lf 108231) (lf 8954173621598272) (lf 108231) (lf 108231)) (node (lf 6777925769845846072) (lf 8601228238968880) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 14863981684872) (lf 17343120734272) (lf 14863981684872) (lf 14863981684872)) (node (lf 8739121689) (lf 17070915889180) (lf 8739121689) (lf 8739121689)) (node (lf 6381115388755739682) (lf 17624990548084) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 33881725)) (node (node (lf 60645031) (lf 13767268129808) (lf 60645031) (lf 60645031)) (node (lf 34275686063) (lf 24204306476) (lf 34275686063) (lf 34275686063)) (node (lf 29152811) (lf 8316587332369420) (lf 29152811) (lf 29152811)) (lf 197939))))) (node (node (node (node (node (lf 5639) (lf 220469) (lf 5639) (lf 5639)) (node (lf 46485157) (lf 12531118139408) (lf 46485157) (lf 46485157)) (node (lf 34275679903) (lf 24472742956) (lf 34275679903) (lf 34275679903)) (node (lf 62248651) (lf 19901458446) (lf 62248651) (lf 62248651))) (node (node (lf 52761221) (lf 212349) (lf 52761221) (lf 52761221)) (node (lf 89647) (lf 8877339877325848) (lf 89647) (lf 89647)) (node (lf 8177645701663880) (lf 7472305203609652) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 64349875) (lf 31181557796) (lf 64349875) (lf 64349875))) (node (node (lf 12853769) (lf 17948) (lf 12853769) (lf 12853769)) (node (lf 24609384083) (lf 12803044293660) (lf 24609384083) (lf 24609384083)) (node (lf 126615) (lf 34146942036) (lf 126615) (lf 126615)) (node (lf 17625670871256) (lf 25548061746) (lf 17625670871256) (lf 17625670871256))) (node (node (lf 15481371) (lf 17481641819208) (lf 15481371) (lf 15481371)) (node (lf 10985778093516824) (lf 6556134180149278) (lf 10985778093516824) (lf 10985778093516824)) (node (lf 117411) (lf 8313150821636104) (lf 117411) (lf 117411)) (lf 33880697))) (node (node (node (lf 99987) (lf 217409) (lf 99987) (lf 99987)) (node (lf 7931189803) (lf 13219120837648) (lf 7931189803) (lf 7931189803)) (node (lf 34410429616) (lf 6415948594047022) (lf 34410429616) (lf 34410429616)) (node (lf 17349179197612) (lf 9018489146722324) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 53302923) (lf 26217568272) (lf 53302923) (lf 53302923)) (node (lf 14910508559) (lf 7471064494922776) (lf 14910508559) (lf 14910508559)) (node (lf 28105870991) (lf 25817546806) (lf 28105870991) (lf 28105870991)) (node (lf 33484564149) (lf 9023576803957798) (lf 33484564149) (lf 33484564149))) (node (node (lf 11422413333) (lf 17343522076702) (lf 11422413333) (lf 11422413333)) (node (lf 15717393941) (lf 12805191785500) (lf 15717393941) (lf 15717393941)) (node (lf 65385161) (lf 15971275296780) (lf 65385161) (lf 65385161)) (node (lf 66975419) (lf 16243326221368) (lf 66975419) (lf 66975419))) (node (node (lf 25543128214) (lf 12527360028688) (lf 25543128214) (lf 25543128214)) (node (lf 13081846043802) (lf 6556683935967262) (lf 13081846043802) (lf 13081846043802)) (node (lf 30722629) (lf 27952979976) (lf 30722629) (lf 30722629)) (lf 199939))) (node (node (node (lf 51712645) (lf 214357) (lf 51712645) (lf 51712645)) (node (lf 8245948290520738) (lf 55617552) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 15696546595972) (lf 8738529486074926) (lf 15696546595972) (lf 15696546595972)) (node (lf 32138698415) (lf 25540197396) (lf 32138698415) (lf 32138698415))) (node (node (lf 6316368399) (lf 33855391248) (lf 6316368399) (lf 6316368399)) (node (lf 32128196267) (lf 7471614250740760) (lf 32128196267) (lf 32128196267)) (node (lf 43603) (lf 7261199774810170) (lf 43603) (lf 43603)) (node (lf 8883330578753716) (lf 34404368426) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 14592728181380) (lf 17343526271022) (lf 14592728181380) (lf 14592728181380)) (node (lf 32796664980) (lf 12806265531420) (lf 32796664980) (lf 32796664980)) (node (lf 108187) (lf 28363485222) (lf 108187) (lf 108187)) (node (lf 9024618900871388) (lf 31998401616) (lf 9024618900871388) (lf 9024618900871388))) (node (node (lf 22051) (lf 33317468176) (lf 22051) (lf 22051)) (node (lf 17062723103) (lf 7049677465744414) (lf 17062723103) (lf 17062723103)) (node (lf 29150759) (lf 6203738284902412) (lf 29150759) (lf 29150759)) (lf 205077))) (node (node (node (lf 39657095) (lf 211313) (lf 39657095) (lf 39657095)) (node (lf 10562739784402956) (lf 13214557419544) (lf 10562739784402956) (lf 10562739784402956)) (node (lf 5912387943877872708) (lf 8739903875619886) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 28627537) (lf 22323153956) (lf 28627537) (lf 28627537))) (node (node (lf 14179607584390) (lf 14590446446616) (lf 14179607584390) (lf 14179607584390)) (node (lf 12868113) (lf 8738938850148376) (lf 12868113) (lf 12868113)) (node (lf 45651) (lf 28504533056) (lf 45651) (lf 45651)) (node (lf 8953906156129462) (lf 34405941296) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 6414433838244998) (lf 51213370) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 16930540709030) (lf 17480549957660) (lf 16930540709030) (lf 16930540709030)) (node (lf 67484369) (lf 61974124) (lf 67484369) (lf 67484369)) (node (lf 34560925375) (lf 8390126299830352) (lf 34560925375) (lf 34560925375))) (node (node (lf 60115589) (lf 12530044393488) (lf 60115589) (lf 60115589)) (node (lf 34276212411) (lf 33327476766) (lf 34276212411) (lf 34276212411)) (node (lf 12674634408839240) (lf 15961736376332) (lf 12674634408839240) (lf 12674634408839240)) (lf 204071)))) (node (node (node (node (lf 71301) (lf 220471) (lf 71301) (lf 71301)) (node (lf 61170343) (lf 47212560) (lf 61170343) (lf 61170343)) (node (lf 8949980942916766) (lf 7260785578898476) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 62772907) (lf 23659569166) (lf 62772907) (lf 62772907))) (node (node (lf 3938827) (lf 219517) (lf 3938827) (lf 3938827)) (node (lf 14911036971) (lf 6415395885439000) (lf 14911036971) (lf 14911036971)) (node (lf 61710027) (lf 8880229853466676) (lf 61710027) (lf 61710027)) (node (lf 125557) (lf 34402795556) (lf 125557) (lf 125557))) (node (node (lf 75283) (lf 28496930844) (lf 75283) (lf 75283)) (node (lf 32664022707) (lf 14589757504540) (lf 32664022707) (lf 32664022707)) (node (lf 31765077) (lf 8954181137791096) (lf 31765077) (lf 31765077)) (node (lf 128635) (lf 34406465586) (lf 128635) (lf 128635))) (node (node (lf 49102491) (lf 65111672) (lf 49102491) (lf 49102491)) (node (lf 16525325867) (lf 8737565265909790) (lf 16525325867) (lf 16525325867)) (node (lf 118435) (lf 19899885576) (lf 118435) (lf 118435)) (lf 34560932601))) (node (node (node (lf 5509637) (lf 202053) (lf 5509637) (lf 5509637)) (node (lf 5370334616419582986) (lf 17067426214928) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 101059) (lf 8738117169211438) (lf 101059) (lf 101059)) (node (lf 33885112492) (lf 22855832596) (lf 33885112492) (lf 33885112492))) (node (node (lf 6044260875) (lf 26219669520) (lf 6044260875) (lf 6044260875)) (node (lf 23802500775) (lf 6415945641256984) (lf 23802500775) (lf 23802500775)) (node (lf 16383207118022) (lf 8950049110786102) (lf 16383207118022) (lf 16383207118022)) (node (lf 34022484709) (lf 23935345706) (lf 34022484709) (lf 34022484709))) (node (node (lf 24333593235) (lf 45111331) (lf 24333593235) (lf 24333593235)) (node (lf 15717386773) (lf 17065815596060) (lf 15717386773) (lf 15717386773)) (node (lf 47643) (lf 16246153730062) (lf 47643) (lf 47643)) (node (lf 129661) (lf 17623358165048) (lf 129661) (lf 129661))) (node (node (lf 8141337) (lf 17062862794768) (lf 8141337) (lf 8141337)) (node (lf 17205014647962) (lf 8738115021727774) (lf 17205014647962) (lf 17205014647962)) (node (lf 64344805) (lf 32784836616) (lf 64344805) (lf 64344805)) (lf 220075))) (node (node (node (lf 43330181) (lf 218455) (lf 43330181) (lf 43330181)) (node (lf 88621) (lf 17070110579728) (lf 88621) (lf 88621)) (node (lf 54366919) (lf 25815449646) (lf 54366919) (lf 54366919)) (node (lf 16455422287022) (lf 31714236436) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 4865508142411944966) (lf 34134096912) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 32128196239) (lf 6768201681630232) (lf 32128196239) (lf 32128196239)) (node (lf 124627) (lf 8950049647657018) (lf 124627) (lf 124627)) (node (lf 31780407) (lf 46166064) (lf 31780407) (lf 31780407))) (node (node (lf 14429715) (lf 13218341486644) (lf 14429715) (lf 14429715)) (node (lf 7664854551) (lf 17341768297500) (lf 7664854551) (lf 7664854551)) (node (lf 17209452237978) (lf 14523746509872) (lf 17209452237978) (lf 17209452237978)) (node (lf 17419646130396) (lf 32810002536) (lf 17419646130396) (lf 17419646130396))) (node (node (lf 87715) (lf 11978407427088) (lf 87715) (lf 87715)) (node (lf 8471207455) (lf 8738527338591262) (lf 8471207455) (lf 8471207455)) (node (lf 61197991) (lf 22316862476) (lf 61197991) (lf 61197991)) (lf 220445))) (node (node (node (lf 52252295) (lf 219505) (lf 52252295) (lf 52252295)) (node (lf 23264578189) (lf 17337741752344) (lf 23264578189) (lf 23264578189)) (node (lf 31327621831) (lf 8954171205679150) (lf 31327621831) (lf 31327621831)) (node (lf 28615217) (lf 23665336356) (lf 28615217) (lf 28615217))) (node (node (lf 10876100109) (lf 17476664491032) (lf 10876100109) (lf 10876100109)) (node (lf 25950510765) (lf 8950594840072216) (lf 25950510765) (lf 25950510765)) (node (lf 60999) (lf 8739906291539008) (lf 60999) (lf 60999)) (node (lf 17345866297) (lf 8317829114798128) (lf 17345866297) (lf 17345866297))) (node (node (lf 7656974857) (lf 17480968371258) (lf 7656974857) (lf 7656974857)) (node (lf 8668436843023510) (lf 17481623703580) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 67221720) (lf 15971288404030) (lf 67221720) (lf 67221720)) (node (lf 17626477227246) (lf 9023585662327912) (lf 17626477227246) (lf 17626477227246))) (node (node (lf 13838868007) (lf 17065547159568) (lf 13838868007) (lf 13838868007)) (node (lf 25954180767) (lf 8740314044999710) (lf 25954180767) (lf 25954180767)) (node (lf 65393381) (lf 26343409676) (lf 65393381) (lf 65393381)) (lf 199979)))) (node (node (node (node (lf 71303) (lf 215355) (lf 71303) (lf 71303)) (node (lf 61164169) (lf 12806265531408) (lf 61164169) (lf 61164169)) (node (lf 17071665) (lf 26888671276) (lf 17071665) (lf 17071665)) (node (lf 121453) (lf 31712663566) (lf 121453) (lf 121453))) (node (node (lf 37558923) (lf 213375) (lf 37558923) (lf 37558923)) (node (lf 14914708015) (lf 8737564460603416) (lf 14914708015) (lf 14914708015)) (node (lf 106063) (lf 8883528388374580) (lf 106063) (lf 106063)) (node (lf 16808995413) (lf 23665860646) (lf 16808995413) (lf 16808995413))) (node (node (lf 47000211) (lf 34142485532) (lf 47000211) (lf 47000211)) (node (lf 8527424074368146) (lf 12530044393500) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 31765017) (lf 28355620872) (lf 31765017) (lf 31765017)) (node (lf 32302651) (lf 49839160) (lf 32302651) (lf 32302651))) (node (node (lf 7612941) (lf 17483252431956) (lf 7612941) (lf 7612941)) (node (lf 11056284949042202) (lf 6556271619103774) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 124611) (lf 22315813896) (lf 124611) (lf 124611)) (lf 34560930497))) (node (node (node (lf 9705989) (lf 203083) (lf 9705989) (lf 9705989)) (node (lf 25144679083) (lf 14182002491408) (lf 25144679083) (lf 25144679083)) (node (lf 13578310213) (lf 6767929756511278) (lf 13578310213) (lf 13578310213)) (node (lf 33349167) (lf 12251945788436) (lf 33349167) (lf 33349167))) (node (node (lf 9432439138292740) (lf 26221245456) (lf 9432439138292740) (lf 9432439138292740)) (node (lf 23802498703) (lf 8738114216421400) (lf 23802498703) (lf 23802498703)) (node (lf 16383071587470) (lf 33333768246) (lf 16383071587470) (lf 16383071587470)) (node (lf 33484548789) (lf 17615036641322) (lf 33484548789) (lf 33484548789))) (node (node (lf 28628560517) (lf 17068647837740) (lf 28628560517) (lf 28628560517)) (node (lf 10844765189326868) (lf 12805997094940) (lf 10844765189326868) (lf 10844765189326868)) (node (lf 63003) (lf 55388180) (lf 63003) (lf 63003)) (node (lf 13378874296035420) (lf 31725246526) (lf 13378874296035420) (lf 13378874296035420))) (node (node (lf 17055257) (lf 23096997904) (lf 17055257) (lf 17055257)) (node (lf 8740697647) (lf 6767927609027614) (lf 8740697647) (lf 8740697647)) (node (lf 62245573) (lf 8172551308057612) (lf 62245573) (lf 62245573)) (lf 206089))) (node (node (node (lf 3936775) (lf 220075) (lf 3936775) (lf 3936775)) (node (lf 6051088909) (lf 17488066179088) (lf 6051088909) (lf 6051088909)) (node (lf 54365831) (lf 8950048037044270) (lf 54365831) (lf 54365831)) (node (lf 33873517) (lf 8599300335509524) (lf 33873517) (lf 33873517))) (node (node (lf 27829018251) (lf 12391423174680) (lf 27829018251) (lf 27829018251)) (node (lf 8386960926002318) (lf 7471889128649752) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 6128983214411523140) (lf 33871689786) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66974455) (lf 16791205081136) (lf 66974455) (lf 66974455))) (node (node (lf 41759383) (lf 13218609922102) (lf 41759383) (lf 41759383)) (node (lf 5588619561984091174) (lf 17067426214940) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 32815645) (lf 55403570) (lf 32815645) (lf 32815645)) (node (lf 6886012574028577854) (lf 34421669996) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 10280715588487714) (lf 13215362726928) (lf 10280715588487714) (lf 10280715588487714)) (node (lf 17062194735) (lf 25811255326) (lf 17062194735) (lf 17062194735)) (node (lf 64868007) (lf 8315212942824460) (lf 64868007) (lf 64868007)) (lf 199973))) (node (node (node (lf 9290325648739332) (lf 211321) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 31856089765) (lf 6344065068055576) (lf 31856089765) (lf 31856089765)) (node (lf 28104297097) (lf 8738255413472308) (lf 28104297097) (lf 28104297097)) (node (lf 12956659814015024) (lf 8315765919867940) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 12853775) (lf 26217568284) (lf 12853775) (lf 12853775)) (node (lf 91699) (lf 8740313239693336) (lf 91699) (lf 91699)) (node (lf 111303) (lf 8951424842508352) (lf 111303) (lf 111303)) (node (lf 6777925770117435448) (lf 8600953361059888) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 20574709896) (lf 14594751899712) (lf 20574709896) (lf 20574709896)) (node (lf 8739122713) (lf 66123804) (lf 8739122713) (lf 8739122713)) (node (lf 54885) (lf 16386429344872) (lf 54885) (lf 54885)) (node (lf 17557085609150) (lf 9023998784497774) (lf 17557085609150) (lf 17557085609150))) (node (node (lf 10351222038742022) (lf 12530312829968) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 25684700831) (lf 8954169058195486) (lf 25684700831) (lf 25684700831)) (node (lf 120427) (lf 31980575756) (lf 120427) (lf 120427)) (lf 216365)))) (node (node (node (node (lf 75403) (lf 209815) (lf 75403) (lf 75403)) (node (lf 31182112904) (lf 14180660309008) (lf 31182112904) (lf 31182112904)) (node (lf 50691248) (lf 33868019756) (lf 50691248) (lf 50691248)) (node (lf 12815647313020972) (lf 9023985899595790) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 40705675) (lf 221567) (lf 40705675) (lf 40705675)) (node (lf 14910510631) (lf 6556270813797400) (lf 14910510631) (lf 14910510631)) (node (lf 6020685853485730830) (lf 25012237366) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 16807938645) (lf 31182082086) (lf 16807938645) (lf 16807938645))) (node (node (lf 7400970914441363) (lf 13426109218846) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 7664330261) (lf 17340426115100) (lf 7664330261) (lf 7664330261)) (node (lf 56994457) (lf 14523468636172) (lf 56994457) (lf 56994457)) (node (lf 66451179) (lf 61921336) (lf 66451179) (lf 66451179))) (node (node (lf 21381328527) (lf 10878086295568) (lf 21381328527) (lf 21381328527)) (node (lf 25684694683) (lf 8737702704864286) (lf 25684694683) (lf 25684694683)) (node (lf 27576901) (lf 35680264) (lf 27576901) (lf 27576901)) (lf 67500737))) (node (node (node (lf 18106885) (lf 216399) (lf 18106885) (lf 18106885)) (node (lf 25144678027) (lf 52465680) (lf 25144678027) (lf 25144678027)) (node (lf 28641168005) (lf 8949360842271790) (lf 28641168005) (lf 28641168005)) (node (lf 34288293583) (lf 38826004) (lf 34288293583) (lf 34288293583))) (node (node (lf 45161098) (lf 26894700560) (lf 45161098) (lf 45161098)) (node (lf 25681548967) (lf 6767926803721240) (lf 25681548967) (lf 25681548967)) (node (lf 21274129) (lf 8953897401511990) (lf 21274129) (lf 21274129)) (node (lf 8883537143515348) (lf 31183130666) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 14588969297028) (lf 12530341407790) (lf 14588969297028) (lf 14588969297028)) (node (lf 32930883221) (lf 14592710305820) (lf 32930883221) (lf 32930883221)) (node (lf 128733) (lf 15971281588260) (lf 128733) (lf 128733)) (node (lf 34560407277) (lf 31726819396) (lf 34560407277) (lf 34560407277))) (node (node (lf 17054225) (lf 24979716112) (lf 17054225) (lf 17054225)) (node (lf 8740695583) (lf 8738252460682270) (lf 8740695583) (lf 8740695583)) (node (lf 60132005) (lf 19900934156) (lf 60132005) (lf 60132005)) (lf 200975))) (node (node (node (lf 37556871) (lf 209251) (lf 37556871) (lf 37556871)) (node (lf 14642600485) (lf 11977602119704) (lf 14642600485) (lf 14642600485)) (node (lf 14112034373) (lf 28499814446) (lf 14112034373) (lf 14112034373)) (node (lf 29151825) (lf 9023436949084180) (lf 29151825) (lf 29151825))) (node (node (lf 27829026447) (lf 13216056901656) (lf 27829026447) (lf 27829026447)) (node (lf 8737021457) (lf 7050088977301528) (lf 8737021457) (lf 8737021457)) (node (lf 8600134121530564) (lf 26893914176) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 64874167) (lf 31184703536) (lf 64874167) (lf 64874167))) (node (node (lf 48049811) (lf 17343528368182) (lf 48049811) (lf 48049811)) (node (lf 25683650215) (lf 14182002491420) (lf 25683650215) (lf 25683650215)) (node (lf 48719) (lf 31999188024) (lf 48719) (lf 48719)) (node (lf 34560931575) (lf 9023580025183294) (lf 34560931575) (lf 34560931575))) (node (node (lf 45435525) (lf 17063668104208) (lf 45435525) (lf 45435525)) (node (lf 5733016363414871070) (lf 8879677144858654) (lf 5733016363414871070) (lf 5733016363414871070)) (node (lf 31773287) (lf 8315625259687948) (lf 31773287) (lf 31773287)) (lf 208165))) (node (node (node (lf 27017941639) (lf 217465) (lf 27017941639) (lf 27017941639)) (node (lf 8315629705185420) (lf 7047752515075096) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 8177645701663940) (lf 8879267780785204) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 30729779) (lf 16789594468388) (lf 30729779) (lf 30729779))) (node (node (lf 6581131785) (lf 26221245468) (lf 6581131785) (lf 6581131785)) (node (lf 15450533427) (lf 8954168252889112) (lf 15450533427) (lf 15450533427)) (node (lf 126675) (lf 27701320776) (lf 126675) (lf 126675)) (node (lf 33485089513) (lf 8601365677923376) (lf 33485089513) (lf 33485089513))) (node (node (lf 29031214216) (lf 17343530989632) (lf 29031214216) (lf 29031214216)) (node (lf 16257413685) (lf 17350626701340) (lf 16257413685) (lf 16257413685)) (node (lf 118501) (lf 5005819820644360) (lf 118501) (lf 118501)) (lf 17347443265)) (node (node (lf 48057991) (lf 45636624) (lf 48057991) (lf 48057991)) (node (lf 34275686047) (lf 7471479496140844) (lf 34275686047) (lf 34275686047)) (node (lf 32298539) (lf 8319473550413836) (lf 32298539) (lf 32298539)) (lf 199987))))) (node (node (node (node (node (lf 9735) (lf 210231) (lf 9735) (lf 9735)) (node (lf 43862665) (lf 12805997094928) (lf 43862665) (lf 43862665)) (node (lf 6768549873409182) (lf 8738254339730476) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 62248619) (lf 22048950286) (lf 62248619) (lf 62248619))) (node (node (lf 52769417) (lf 213919) (lf 52769417) (lf 52769417)) (node (lf 6589011495) (lf 8947708622027800) (lf 6589011495) (lf 6589011495)) (node (lf 8177645701662856) (lf 8738942608244788) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 64874163) (lf 31718430756) (lf 64874163) (lf 64874163))) (node (node (lf 21242377) (lf 83484) (lf 21242377) (lf 21242377)) (node (lf 25146254995) (lf 13215362726940) (lf 25146254995) (lf 25146254995)) (node (lf 16934037458070) (lf 33887942776) (lf 16934037458070) (lf 16934037458070)) (node (lf 17144231350488) (lf 31722100786) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 15482395) (lf 54101582) (lf 15482395) (lf 15482395)) (node (lf 10985779033827352) (lf 7048715393062942) (lf 10985779033827352) (lf 10985779033827352)) (node (lf 120551) (lf 8594625800443912) (lf 120551) (lf 120551)) (lf 17346916929))) (node (node (node (lf 6836920372497540) (lf 220481) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 14376786475) (lf 13768878748688) (lf 14376786475) (lf 14376786475)) (node (lf 67207856) (lf 6556686083450926) (lf 67207856) (lf 67207856)) (node (lf 31871060140) (lf 22318959636) (lf 31871060140) (lf 31871060140))) (node (node (lf 7118946179815563) (lf 23396637712) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14914706959) (lf 8737701899557912) (lf 14914706959) (lf 14914706959)) (node (lf 32132931215) (lf 7261199237939254) (lf 32132931215) (lf 32132931215)) (node (lf 34021435093) (lf 23666909226) (lf 34021435093) (lf 34021435093))) (node (node (lf 11422415381) (lf 17475986540062) (lf 11422415381) (lf 11422415381)) (node (lf 7664323093) (lf 13217510218780) (lf 7664323093) (lf 7664323093)) (node (lf 56988313) (lf 16246153205772) (lf 56988313) (lf 56988313)) (node (lf 65922747) (lf 17618526308408) (lf 65922747) (lf 65922747))) (node (node (lf 25543128206) (lf 12802238984208) (lf 25543128206) (lf 25543128206)) (node (lf 17205419664554) (lf 6767790170073118) (lf 17205419664554) (lf 17205419664554)) (node (lf 30722597) (lf 31174217736) (lf 30722597) (lf 30722597)) (lf 203659))) (node (node (node (lf 39131781) (lf 218453) (lf 39131781) (lf 39131781)) (node (lf 8245123388097674) (lf 65073168) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 101959) (lf 8879266975478830) (lf 101959) (lf 101959)) (node (lf 34288279215) (lf 26345506836) (lf 34288279215) (lf 34288279215))) (node (node (lf 10611335695) (lf 33865660432) (lf 10611335695) (lf 10611335695)) (node (lf 32123999887) (lf 8738251655375896) (lf 32123999887) (lf 32123999887)) (node (lf 58963) (lf 7472306008916026) (lf 58963) (lf 58963)) (node (lf 8883537139837108) (lf 9023577340828714) (lf 8883537139837108) (lf 8883537139837108))) (node (node (lf 77335) (lf 17478143769646) (lf 77335) (lf 77335)) (node (lf 32796657812) (lf 13218583964700) (lf 32796657812) (lf 32796657812)) (node (lf 128715) (lf 55397414) (lf 128715) (lf 128715)) (node (lf 17626208790764) (lf 32803711056) (lf 17626208790764) (lf 17626208790764))) (node (node (lf 26147) (lf 33855387664) (lf 26147) (lf 26147)) (node (lf 8471211567) (lf 25005945886) (lf 8471211567) (lf 8471211567)) (node (lf 62771943) (lf 22048425996) (lf 62771943) (lf 62771943)) (lf 211229))) (node (node (node (lf 43851399) (lf 215409) (lf 43851399) (lf 43851399)) (node (lf 23801976485) (lf 13764315330584) (lf 23801976485) (lf 23801976485)) (node (lf 5912387393181747208) (lf 8880641365023790) (lf 5912387393181747208) (lf 5912387393181747208)) (node (lf 28627505) (lf 6204153822991396) (lf 28627505) (lf 28627505))) (node (node (lf 2285640201) (lf 14594741413912) (lf 2285640201) (lf 2285640201)) (node (lf 17064465) (lf 8879676339552280) (lf 17064465) (lf 17064465)) (node (lf 48729) (lf 33336389696) (lf 48729) (lf 48729)) (node (lf 127609) (lf 8316592164207664) (lf 127609) (lf 127609))) (node (node (lf 78361) (lf 14594750326842) (lf 78361) (lf 78361)) (node (lf 16930540709014) (lf 52465692) (lf 16930540709014) (lf 16930540709014)) (node (lf 67482321) (lf 62498414) (lf 67482321) (lf 67482321)) (node (lf 34291445439) (lf 8390129521055848) (lf 34291445439) (lf 34291445439))) (node (node (lf 24338844293) (lf 12804923349008) (lf 24338844293) (lf 24338844293)) (node (lf 25954184879) (lf 33864349726) (lf 25954184879) (lf 25954184879)) (node (lf 33481412297) (lf 16236615331852) (lf 33481412297) (lf 33481412297)) (lf 207143)))) (node (node (node (node (lf 75397) (lf 205113) (lf 75397) (lf 75397)) (node (lf 61165193) (lf 17066620905488) (lf 61165193) (lf 61165193)) (node (lf 98881) (lf 8738529217639468) (lf 98881) (lf 98881)) (node (lf 65918635) (lf 23928005646) (lf 65918635) (lf 65918635))) (node (node (lf 11278859) (lf 221565) (lf 11278859) (lf 11278859)) (node (lf 8468586023) (lf 6556133374842904) (lf 8468586023) (lf 8468586023)) (node (lf 54367883) (lf 33333243956) (lf 54367883) (lf 54367883)) (node (lf 16271074901) (lf 8600951750447140) (lf 16271074901) (lf 16271074901))) (node (node (lf 13380115) (lf 28505319452) (lf 13380115) (lf 13380115)) (node (lf 6556824359486610) (lf 17063668104220) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 23374361) (lf 14519709476872) (lf 23374361) (lf 23374361)) (node (lf 33356411) (lf 8599304362041394) (lf 33356411) (lf 33356411))) (node (node (lf 49100435) (lf 66160252) (lf 49100435) (lf 49100435)) (node (lf 11052161375425562) (lf 8948671500015646) (lf 11052161375425562) (lf 11052161375425562)) (node (lf 124651) (lf 8313700577454088) (lf 124651) (lf 124651)) (lf 67501821))) (node (node (node (lf 9703941) (lf 206149) (lf 9703941) (lf 9703941)) (node (lf 5372023466279846922) (lf 17342305170448) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 102083) (lf 8878854658615342) (lf 102083) (lf 102083)) (node (lf 122479) (lf 8596688995374100) (lf 122479) (lf 122479))) (node (node (lf 6047408653) (lf 24470383632) (lf 6047408653) (lf 6047408653)) (node (lf 25682075307) (lf 6556683130660888) (lf 25682075307) (lf 25682075307)) (node (lf 14321487285390) (lf 26891292726) (lf 14321487285390) (lf 14321487285390)) (node (lf 34022484693) (lf 8597241703982122) (lf 34022484693) (lf 34022484693))) (node (node (lf 28628560531) (lf 45172268) (lf 28628560531) (lf 28628560531)) (node (lf 10840642020722708) (lf 17340694551580) (lf 10840642020722708) (lf 10840642020722708)) (node (lf 42571) (lf 14521860114452) (lf 42571) (lf 42571)) (node (lf 17346914925) (lf 17623895038008) (lf 17346914925) (lf 17346914925))) (node (node (lf 8141329) (lf 17337741750288) (lf 8141329) (lf 8141329)) (node (lf 8809174868251802) (lf 8878852511131678) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 61196997) (lf 34395455496) (lf 61196997) (lf 61196997)) (lf 198921))) (node (node (node (lf 51718789) (lf 212315) (lf 51718789) (lf 51718789)) (node (lf 6588487205) (lf 17344989535248) (lf 6588487205) (lf 6588487205)) (node (lf 60658375) (lf 7261198164197422) (lf 60658375) (lf 60658375)) (node (lf 17486886575278) (lf 32787982356) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 4866635141830415366) (lf 34142485520) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 6697148857535630) (lf 7049676660438040) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 108179) (lf 8739493169369146) (lf 108179) (lf 108179)) (node (lf 33353331) (lf 15966568214576) (lf 33353331) (lf 33353331))) (node (node (lf 14433815) (lf 17341510121524) (lf 14433815) (lf 14433815)) (node (lf 8470687271) (lf 17479207775260) (lf 8470687271) (lf 8470687271)) (node (lf 113245) (lf 28366106672) (lf 113245) (lf 113245)) (node (lf 17626207213788) (lf 34420621416) (lf 17626207213788) (lf 17626207213788))) (node (node (lf 91811) (lf 12390725860368) (lf 91811) (lf 91811)) (node (lf 17062196783) (lf 8879264827995166) (lf 17062196783) (lf 17062196783)) (node (lf 64872167) (lf 8314938064915468) (lf 64872167) (lf 64872167)) (lf 217375))) (node (node (node (lf 6977933276680327) (lf 210291) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 31855040165) (lf 17475181230104) (lf 31855040165) (lf 31855040165)) (node (lf 28104298121) (lf 6556824327711796) (lf 28104298121) (lf 28104298121)) (node (lf 33870417) (lf 8174890991509540) (lf 33870417) (lf 33870417))) (node (node (lf 4464137) (lf 17480959458328) (lf 4464137) (lf 4464137)) (node (lf 50684591) (lf 28494047256) (lf 50684591) (lf 50684591)) (node (lf 60951) (lf 8951012525644864) (lf 60951) (lf 60951)) (node (lf 16271069753) (lf 8388197859500080) (lf 16271069753) (lf 16271069753))) (node (node (lf 14955017) (lf 50415168) (lf 14955017) (lf 14955017)) (node (lf 8739122741) (lf 54041628) (lf 8739122741) (lf 8739122741)) (node (lf 67221712) (lf 16383605267518) (lf 67221712) (lf 67221712)) (node (lf 17626477227198) (lf 9023997979191400) (lf 17626477227198) (lf 17626477227198))) (node (node (lf 10347922430116870) (lf 17340426115088) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 34276212399) (lf 8881051534403614) (lf 34276212399) (lf 34276212399)) (node (lf 61197001) (lf 27954028556) (lf 61197001) (lf 61197001)) (lf 203051)))) (node (node (node (node (lf 75399) (lf 219451) (lf 75399) (lf 75399)) (node (lf 61170313) (lf 13218583964688) (lf 61170313) (lf 61170313)) (node (lf 17068593) (lf 27693980716) (lf 17068593) (lf 17068593)) (node (lf 32823915) (lf 31981100046) (lf 32823915) (lf 32823915))) (node (node (lf 40704651) (lf 215423) (lf 40704651) (lf 40704651)) (node (lf 14911036943) (lf 8948670694709272) (lf 14911036943) (lf 14911036943)) (node (lf 14919441935) (lf 8953897133076532) (lf 14919441935) (lf 14919441935)) (node (lf 16808995381) (lf 23934297126) (lf 16808995381) (lf 16808995381))) (node (node (lf 40709779) (lf 12391424747550) (lf 40709779) (lf 40709779)) (node (lf 8527424342803602) (lf 45111324) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 111317) (lf 55382024) (lf 111317) (lf 111317)) (node (lf 32298555) (lf 51415096) (lf 32298555) (lf 32298555))) (node (node (lf 9998687764228108) (lf 17488612752508) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 11056284544029722) (lf 6767377853209630) (lf 11056284544029722) (lf 11056284544029722)) (node (lf 124579) (lf 22852686856) (lf 124579) (lf 124579)) (lf 67501761))) (node (node (node (lf 18094597) (lf 206155) (lf 18094597) (lf 18094597)) (node (lf 23533541003) (lf 17068231524368) (lf 23533541003) (lf 23533541003)) (node (lf 11406618186253316) (lf 24473267246) (lf 11406618186253316) (lf 11406618186253316)) (node (lf 29138479) (lf 23929578516) (lf 29138479) (lf 29138479))) (node (node (lf 23122482308) (lf 25812566032) (lf 23122482308) (lf 23122482308)) (node (lf 25682075279) (lf 8878851705825304) (lf 25682075279) (lf 25682075279)) (node (lf 107089) (lf 33870641206) (lf 107089) (lf 107089)) (node (lf 34021427925) (lf 25545964586) (lf 34021427925) (lf 34021427925))) (node (node (lf 28635902613) (lf 17477875334188) (lf 28635902613) (lf 28635902613)) (node (lf 10844765592766484) (lf 13218315528220) (lf 10844765592766484) (lf 10844765592766484)) (node (lf 6237280849675981850) (lf 17620544847892) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 13378874296031324) (lf 31993683006) (lf 13378874296031324) (lf 13378874296031324))) (node (node (lf 17055249) (lf 23365957648) (lf 17055249) (lf 17055249)) (node (lf 8740697631) (lf 7049402587835422) (lf 8740697631) (lf 8740697631)) (node (lf 62245541) (lf 8313288797461516) (lf 62245541) (lf 62245541)) (lf 198925))) (node (node (node (lf 10228231) (lf 200035) (lf 10228231) (lf 10228231)) (node (lf 14641550885) (lf 17488603052048) (lf 14641550885) (lf 14641550885)) (node (lf 60657287) (lf 26889195566) (lf 60657287) (lf 60657287)) (node (lf 29153873) (lf 8600949602963476) (lf 29153873) (lf 29153873))) (node (node (lf 23529856647) (lf 12528862129176) (lf 23529856647) (lf 23529856647)) (node (lf 8386960790473870) (lf 8738526533284888) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 6128138514200037396) (lf 34140126266) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 65400551) (lf 25547537456) (lf 65400551) (lf 65400551))) (node (node (lf 40185479) (lf 13426115510326) (lf 40185479) (lf 40185479)) (node (lf 5588619561984091158) (lf 17342305170460) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 113365) (lf 16383602121778) (lf 113365) (lf 113365)) (node (lf 6886012574026480702) (lf 32811575406) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 10280714512909316) (lf 13765120637968) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 17062194719) (lf 7261196016713758) (lf 17062194719) (lf 17062194719)) (node (lf 60657319) (lf 9018900389843980) (lf 60657319) (lf 60657319)) (lf 202021))) (node (node (node (lf 9293624183622660) (lf 213369) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 31855037069) (lf 6414433812757528) (lf 31855037069) (lf 31855037069)) (node (lf 31325522569) (lf 8878992902876212) (lf 31325522569) (lf 31325522569)) (node (lf 12956659812966448) (lf 43020324) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 21242383) (lf 24201947164) (lf 21242383) (lf 21242383)) (node (lf 7933291059) (lf 8881050729097240) (lf 7933291059) (lf 7933291059)) (node (lf 126681) (lf 8883529998987328) (lf 126681) (lf 126681)) (node (lf 6777925770117427256) (lf 9023165829271600) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 14863981684872) (lf 17068242825280) (lf 14863981684872) (lf 14863981684872)) (node (lf 16257413687) (lf 66649116) (lf 16257413687) (lf 16257413687)) (node (lf 54887) (lf 16386966215788) (lf 54887) (lf 54887)) (lf 131713)) (node (node (lf 48062119) (lf 12805191785488) (lf 48062119) (lf 48062119)) (node (lf 34275686071) (lf 23398997036) (lf 34275686071) (lf 34275686071)) (node (lf 28628555) (lf 32785885196) (lf 28628555) (lf 28628555)) (lf 216367)))) (node (node (node (node (lf 83595) (lf 211265) (lf 83595) (lf 83595)) (node (lf 31184735368) (lf 17066889341968) (lf 31184735368) (lf 31184735368)) (node (lf 34410429616) (lf 34136456236) (lf 34410429616) (lf 34410429616)) (node (lf 34019333805) (lf 22050523156) (lf 34019333805) (lf 34019333805))) (node (node (lf 44899979) (lf 26212315152) (lf 44899979) (lf 44899979)) (node (lf 14910510607) (lf 6767377047903256) (lf 14910510607) (lf 14910510607)) (node (lf 28105873095) (lf 8879268049220662) (lf 28105873095) (lf 28105873095)) (node (lf 16807930421) (lf 31718955046) (lf 16807930421) (lf 16807930421))) (node (node (lf 76309) (lf 51199006) (lf 76309) (lf 76309)) (node (lf 15718443571) (lf 17477865592860) (lf 15718443571) (lf 15718443571)) (node (lf 111305) (lf 14523737072652) (lf 111305) (lf 111305)) (node (lf 66451131) (lf 62446648) (lf 66451131) (lf 66451131))) (node (node (lf 25677346447) (lf 11840162639888) (lf 25677346447) (lf 25677346447)) (node (lf 33738815147) (lf 8878440194268190) (lf 33738815147) (lf 33738815147)) (node (lf 27576869) (lf 16236078460936) (lf 27576869) (lf 27576869)) (lf 67498689))) (node (node (node (lf 37032581) (lf 218447) (lf 37032581) (lf 37032581)) (node (lf 31590276779) (lf 17344184225808) (lf 31590276779) (lf 31590276779)) (node (lf 15696547384002) (lf 6768204634420270) (lf 15696547384002) (lf 15696547384002)) (node (lf 34288293551) (lf 16237689073684) (lf 34288293551) (lf 34288293551))) (node (node (lf 23122482308) (lf 83472) (lf 23122482308) (lf 23122482308)) (node (lf 23533014671) (lf 7049401782529048) (lf 23533014671) (lf 23533014671)) (node (lf 21271057) (lf 8954172279420982) (lf 21271057) (lf 21271057)) (node (lf 8883537143515316) (lf 31720003626) (lf 8883537143515316) (lf 8883537143515316))) (node (node (lf 14592728181394) (lf 12805219316782) (lf 14592728181394) (lf 14592728181394)) (node (lf 32930876053) (lf 17066620905500) (lf 32930876053) (lf 32930876053)) (node (lf 113307) (lf 16246159497252) (lf 113307) (lf 113307)) (node (lf 34023009005) (lf 34411184196) (lf 34023009005) (lf 34023009005))) (node (node (lf 17052177) (lf 25786595344) (lf 17052177) (lf 17052177)) (node (lf 17062723127) (lf 8878989950086174) (lf 17062723127) (lf 17062723127)) (node (lf 118375) (lf 6906326220285964) (lf 118375) (lf 118375)) (lf 206095))) (node (node (node (lf 39654023) (lf 209257) (lf 39654023) (lf 39654023)) (node (lf 14642600461) (lf 12389920552984) (lf 14642600461) (lf 14642600461)) (node (lf 14114132549) (lf 33331671086) (lf 14114132549) (lf 14114132549)) (node (lf 29151793) (lf 9023574388038676) (lf 29151793) (lf 29151793))) (node (node (lf 11978432910470) (lf 13426107645976) (lf 11978432910470) (lf 11978432910470)) (node (lf 17064495) (lf 25809682456) (lf 17064495) (lf 17064495)) (node (lf 7755433910044820) (lf 7261750335934528) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 66973415) (lf 31721576496) (lf 66973415) (lf 66973415))) (node (node (lf 41758343) (lf 17480967322678) (lf 41758343) (lf 41758343)) (node (lf 25683650199) (lf 14594320924700) (lf 25683650199) (lf 25683650199)) (node (lf 65119) (lf 55409726) (lf 65119) (lf 65119)) (node (lf 34560931567) (lf 9023992342046782) (lf 34560931567) (lf 34560931567))) (node (node (lf 60119717) (lf 17338547059728) (lf 60119717) (lf 60119717)) (node (lf 25954186935) (lf 8950045889560606) (lf 25954186935) (lf 25954186935)) (node (lf 27577929) (lf 8385994004389900) (lf 27577929) (lf 27577929)) (lf 197927))) (node (node (node (lf 52761223) (lf 199555) (lf 52761223) (lf 52761223)) (node (lf 16241464267916) (lf 21246262296) (lf 16241464267916) (lf 16241464267916)) (node (lf 7614145052117128) (lf 7050092735397940) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 6669628066400871474) (lf 25544391716) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 10876099081) (lf 25812566044) (lf 10876099081) (lf 10876099081)) (node (lf 5514450355327091730) (lf 11840967949340) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 108183) (lf 33875359816) (lf 108183) (lf 108183)) (node (lf 34559355625) (lf 9023578146135088) (lf 34559355625) (lf 34559355625))) (node (node (lf 29031213192) (lf 17480559688768) (lf 29031213192) (lf 29031213192)) (node (lf 16255314457) (lf 17488066179100) (lf 16255314457) (lf 16255314457)) (node (lf 120549) (lf 6202088480577544) (lf 120549) (lf 120549)) (lf 33881721)) (node (node (lf 60649127) (lf 17065815596048) (lf 60649127) (lf 60649127)) (node (lf 25683648159) (lf 8738116900775980) (lf 25683648159) (lf 25683648159)) (node (lf 28087851) (lf 8600948529221644) (lf 28087851) (lf 28087851)) (lf 212277))))) (node (node (node (node (node (lf 4650039322884967428) (lf 213303) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 61165221) (lf 13218315528208) (lf 61165221) (lf 61165221)) (node (lf 8950050334534830) (lf 8949360573836332) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 65920747) (lf 22317386766) (lf 65920747) (lf 65920747))) (node (node (lf 13764332424324) (lf 215421) (lf 13764332424324) (lf 13764332424324)) (node (lf 8468586027) (lf 6133920906631192) (lf 8468586027) (lf 8468586027)) (node (lf 104011) (lf 8879680097648692) (lf 104011) (lf 104011)) (node (lf 65922739) (lf 31986867236) (lf 65922739) (lf 65922739))) (node (node (lf 10884489737) (lf 34332) (lf 10884489737) (lf 10884489737)) (node (lf 32664021683) (lf 13765120637980) (lf 32664021683) (lf 32664021683)) (node (lf 111193) (lf 34156379256) (lf 111193) (lf 111193)) (node (lf 17625670865112) (lf 31990537266) (lf 17625670865112) (lf 17625670865112))) (node (node (lf 41760403) (lf 55658068) (lf 41760403) (lf 41760403)) (node (lf 95803) (lf 23126890526) (lf 95803) (lf 95803)) (node (lf 124647) (lf 6202225919532040) (lf 124647) (lf 124647)) (lf 33880641))) (node (node (node (lf 68101) (lf 222127) (lf 68101) (lf 68101)) (node (lf 7931188747) (lf 48788496) (lf 7931188747) (lf 7931188747)) (node (lf 35395) (lf 6767792317556782) (lf 35395) (lf 35395)) (node (lf 33885115564) (lf 6274520420209684) (lf 33885115564) (lf 33885115564))) (node (node (lf 72205) (lf 26218093584) (lf 72205) (lf 72205)) (node (lf 5444222897855681550) (lf 8878439388961816) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 32132404879) (lf 8738942876680246) (lf 32132404879) (lf 32132404879)) (node (lf 34021435061) (lf 8315629286219818) (lf 34021435061) (lf 34021435061))) (node (node (lf 4973805503337735172) (lf 17475986556446) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 15718443557) (lf 45636636) (lf 15718443557) (lf 15718443557)) (node (lf 65385113) (lf 16795909023756) (lf 65385113) (lf 65385113)) (node (lf 65918651) (lf 16795500060728) (lf 65918651) (lf 65918651))) (node (node (lf 25543126158) (lf 13214557417488) (lf 25543126158) (lf 25543126158)) (node (lf 17205419664538) (lf 24200636446) (lf 17205419664538) (lf 17205419664538)) (node (lf 26511909) (lf 31711090696) (lf 26511909) (lf 26511909)) (lf 206083))) (node (node (node (lf 43326085) (lf 221525) (lf 43326085) (lf 43326085)) (node (lf 8245948021818506) (lf 66123792) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 20746823) (lf 8949635720180782) (lf 20746823) (lf 20746823)) (node (lf 17486886587598) (lf 27956125716) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 10615529999) (lf 33855407632) (lf 10615529999) (lf 10615529999)) (node (lf 25681546895) (lf 8878989144779800) (lf 25681546895) (lf 25681546895)) (node (lf 109267) (lf 8738943413551162) (lf 109267) (lf 109267)) (node (lf 126583) (lf 12255703884848) (lf 126583) (lf 126583))) (node (node (lf 8139287) (lf 12806024623156) (lf 8139287) (lf 8139287)) (node (lf 93751) (lf 47737884) (lf 93751) (lf 93751)) (node (lf 104091) (lf 16383598976038) (lf 104091) (lf 104091)) (node (lf 17626208790748) (lf 31736256616) (lf 17626208790748) (lf 17626208790748))) (node (node (lf 84643) (lf 34124347408) (lf 84643) (lf 84643)) (node (lf 8471211551) (lf 7260783699850270) (lf 8471211551) (lf 8471211551)) (node (lf 64869095) (lf 6907425731921932) (lf 64869095) (lf 64869095)) (lf 212253))) (node (node (node (lf 52240007) (lf 216433) (lf 52240007) (lf 52240007)) (node (lf 23801976461) (lf 39860248) (lf 23801976461) (lf 23801976461)) (node (lf 5912387943877872648) (lf 8883527583068206) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 33872465) (lf 22860026916) (lf 33872465) (lf 33872465))) (node (node (lf 4464141) (lf 17068642594840) (lf 4464141) (lf 4464141)) (node (lf 10700453750265872) (lf 8950045084254232) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 61017) (lf 33873262656) (lf 61017) (lf 61017)) (node (lf 16271594041) (lf 8386960908909616) (lf 16271594041) (lf 16271594041))) (node (node (lf 6564361) (lf 17343529416762) (lf 6564361) (lf 6564361)) (node (lf 16929599868054) (lf 17069305270300) (lf 16929599868054) (lf 16929599868054)) (node (lf 34417520848) (lf 64071284) (lf 34417520848) (lf 34417520848)) (node (lf 34291441343) (lf 8601235755161704) (lf 34291441343) (lf 34291441343))) (node (node (lf 8034429470852228) (lf 45111312) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 25954184863) (lf 34132786206) (lf 25954184863) (lf 25954184863)) (node (lf 65393383) (lf 16786373242892) (lf 65393383) (lf 65393383)) (lf 208167)))) (node (node (node (node (lf 83589) (lf 210235) (lf 83589) (lf 83589)) (node (lf 46484105) (lf 17341499861008) (lf 46484105) (lf 46484105)) (node (lf 17071673) (lf 8949635451745324) (lf 17071673) (lf 17071673)) (node (lf 61707947) (lf 37253134) (lf 61707947) (lf 61707947))) (node (node (lf 11279883) (lf 210303) (lf 11279883) (lf 11279883)) (node (lf 6589009423) (lf 23125317656) (lf 6589009423) (lf 6589009423)) (node (lf 61707915) (lf 33870116916) (lf 61707915) (lf 61707915)) (node (lf 16271074869) (lf 9023439096567844) (lf 16271074869) (lf 16271074869))) (node (node (lf 39660179) (lf 33337176092) (lf 39660179) (lf 39660179)) (node (lf 8527424343074466) (lf 17338547059740) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 31765065) (lf 14522125405192) (lf 31765065) (lf 31765065)) (node (lf 32831035) (lf 8600953629495346) (lf 32831035) (lf 32831035))) (node (node (lf 49100427) (lf 66684542) (lf 49100427) (lf 49100427)) (node (lf 11056284949046314) (lf 6345165384997918) (lf 11056284949046314) (lf 11056284949046314)) (node (lf 120515) (lf 22047377416) (lf 120515) (lf 120515)) (lf 34560932545))) (node (node (node (lf 18092549) (lf 209221) (lf 18092549) (lf 18092549)) (node (lf 5372024290913567754) (lf 17479744648208) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 104131) (lf 8949223403317294) (lf 104131) (lf 104131)) (node (lf 33349223) (lf 23661142036) (lf 33349223) (lf 33349223))) (node (node (lf 4829408839209325572) (lf 26220194832) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 23802500751) (lf 6767789364766744) (lf 23802500751) (lf 23802500751)) (node (lf 16383207117966) (lf 8880230121902134) (lf 16383207117966) (lf 16383207117966)) (node (lf 34022484661) (lf 44593194) (lf 34022484661) (lf 34022484661))) (node (node (lf 28635900563) (lf 51206188) (lf 28635900563) (lf 28635900563)) (node (lf 10844765592773668) (lf 17478134029340) (lf 10844765592773668) (lf 10844765592773668)) (node (lf 63059) (lf 14522128550932) (lf 63059) (lf 63059)) (node (lf 6849983639570143324) (lf 17624968783928) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 17055261) (lf 17475181228048) (lf 17055261) (lf 17055261)) (node (lf 97855) (lf 8949221255833630) (lf 97855) (lf 97855)) (node (lf 61196965) (lf 6202226456402956) (lf 61196965) (lf 61196965)) (lf 200969))) (node (node (node (lf 51726981) (lf 218459) (lf 51726981) (lf 51726981)) (node (lf 6588487181) (lf 17070915889168) (lf 6588487181) (lf 6588487181)) (node (lf 52792967) (lf 8738941802938414) (lf 52792967) (lf 52792967)) (node (lf 17486885526702) (lf 34398601236) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 23529856651) (lf 26212317208) (lf 23529856651) (lf 23529856651)) (node (lf 8386960926004390) (lf 25004373016) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 109141) (lf 28502960186) (lf 109141) (lf 109141)) (node (lf 33353271) (lf 16241447170096) (lf 33353271) (lf 33353271))) (node (node (lf 14429703) (lf 17478949076020) (lf 14429703) (lf 14429703)) (node (lf 8470160935) (lf 13219120837660) (lf 8470160935) (lf 8470160935)) (node (lf 32815701) (lf 55402544) (lf 32815701) (lf 32815701)) (node (lf 130687) (lf 32005741676) (lf 130687) (lf 130687))) (node (node (lf 84517) (lf 12528165338128) (lf 84517) (lf 84517)) (node (lf 17062196767) (lf 8949633572697118) (lf 17062196767) (lf 17062196767)) (node (lf 62770887) (lf 6204150601765900) (lf 62770887) (lf 62770887)) (lf 218399))) (node (node (node (lf 70153) (lf 212339) (lf 70153) (lf 70153)) (node (lf 31855040141) (lf 6062590089247768) (lf 31855040141) (lf 31855040141)) (node (lf 31325523593) (lf 6767930561817652) (lf 31325523593) (lf 31325523593)) (node (lf 33870385) (lf 8315628480913444) (lf 33870385) (lf 33870385))) (node (node (lf 6581132809) (lf 26213891100) (lf 6581132809) (lf 6581132809)) (node (lf 50684589) (lf 33862776856) (lf 50684589) (lf 50684589)) (node (lf 6165082517612825622) (lf 8740318608402496) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 17345860153) (lf 8319478382252080) (lf 17345860153) (lf 17345860153))) (node (node (lf 20574972553) (lf 51216448) (lf 20574972553) (lf 20574972553)) (node (lf 7664855577) (lf 55617564) (lf 7664855577) (lf 7664855577)) (node (lf 67219664) (lf 17620557430852) (lf 67219664) (lf 67219664)) (node (lf 17626477223102) (lf 8601373730987116) (lf 17626477223102) (lf 17626477223102))) (node (node (lf 10351222040579618) (lf 17477865592848) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 34276212383) (lf 8883525435584542) (lf 34276212383) (lf 34276212383)) (node (lf 65393353) (lf 31175266316) (lf 65393353) (lf 65393353)) (lf 207147)))) (node (node (node (node (lf 83591) (lf 220475) (lf 83591) (lf 83591)) (node (lf 23665920136) (lf 13768341875728) (lf 23665920136) (lf 23665920136)) (node (lf 11267803901882416) (lf 28499290156) (lf 11267803901882416) (lf 11267803901882416)) (node (lf 32823909) (lf 32786409486) (lf 32823909) (lf 32823909))) (node (node (lf 44898955) (lf 217471) (lf 44898955) (lf 44898955)) (node (lf 8468059687) (lf 6345164579691544) (lf 8468059687) (lf 8468059687)) (node (lf 6020685853485732934) (lf 8954172010985524) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 16271067733) (lf 43544614) (lf 16271067733) (lf 16271067733))) (node (node (lf 47001235) (lf 13216058474526) (lf 47001235) (lf 47001235)) (node (lf 92725) (lf 14591636559900) (lf 92725) (lf 92725)) (node (lf 56994505) (lf 16246152157192) (lf 56994505) (lf 56994505)) (node (lf 66976507) (lf 54566968) (lf 66976507) (lf 66976507))) (node (node (lf 16530959) (lf 17488621141116) (lf 16530959) (lf 16530959)) (node (lf 5660817893911712794) (lf 7048852832017438) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 8530729332999330) (lf 23657996296) (lf 8530729332999330) (lf 8530729332999330)) (lf 67500793))) (node (node (node (lf 9710085) (lf 210255) (lf 9710085) (lf 9710085)) (node (lf 25144153739) (lf 17343110479888) (lf 25144153739) (lf 25144153739)) (node (lf 11406619796866052) (lf 8738254608165934) (lf 11406619796866052) (lf 11406619796866052)) (node (lf 17074802255) (lf 8315763772384276) (lf 17074802255) (lf 17074802255))) (node (node (lf 37033092) (lf 26222821392) (lf 37033092) (lf 37033092)) (node (lf 32128197295) (lf 8949220450527256) (lf 32128197295) (lf 32128197295)) (node (lf 21274185) (lf 34139077686) (lf 21274185) (lf 21274185)) (node (lf 34021419701) (lf 26351274026) (lf 34021419701) (lf 34021419701))) (node (node (lf 28635900549) (lf 17480964701228) (lf 28635900549) (lf 28635900549)) (node (lf 24340417173) (lf 13768073439260) (lf 24340417173) (lf 24340417173)) (node (lf 113363) (lf 14523743364132) (lf 113363) (lf 113363)) (node (lf 13378667733375068) (lf 32798992446) (lf 13378667733375068) (lf 13378667733375068))) (node (node (lf 7614993) (lf 24172836880) (lf 7614993) (lf 7614993)) (node (lf 17062723131) (lf 24469072926) (lf 17062723131) (lf 17062723131)) (node (lf 64342725) (lf 9016976244481036) (lf 64342725) (lf 64342725)) (lf 203021))) (node (node (node (lf 10231303) (lf 202083) (lf 10231303) (lf 10231303)) (node (lf 14641550861) (lf 10878086297624) (lf 14641550861) (lf 14641550861)) (node (lf 8106588688450694) (lf 8739491558756398) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 29153841) (lf 9023162071175188) (lf 29153841) (lf 29153841))) (node (node (lf 27824823943) (lf 13424765463576) (lf 27824823943) (lf 27824823943)) (node (lf 90673) (lf 8879264022688792) (lf 90673) (lf 90673)) (node (lf 6128983214411523092) (lf 8883529193680954) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 65400503) (lf 26352846896) (lf 65400503) (lf 65400503))) (node (node (lf 48050839) (lf 14592999467062) (lf 48050839) (lf 48050839)) (node (lf 5588619149531696150) (lf 17479744648220) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 129757) (lf 108088) (lf 129757) (lf 129757)) (node (lf 6886012573489609790) (lf 34422194286) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 10280715586651140) (lf 41434128) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 17062190623) (lf 7472302250819614) (lf 17062190623) (lf 17062190623)) (node (lf 8671741968485542) (lf 23659044876) (lf 8671741968485542) (lf 8671741968485542)) (lf 204069))) (node (node (node (lf 9293625257364484) (lf 214393) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 12117892221068) (lf 6555171302161432) (lf 12117892221068) (lf 12117892221068)) (node (lf 31329723081) (lf 6768205439726644) (lf 31329723081) (lf 31329723081)) (node (lf 12956659544530992) (lf 15964957601828) (lf 12956659544530992) (lf 12956659544530992))) (node (node (lf 10884489743) (lf 24470383644) (lf 10884489743) (lf 10884489743)) (node (lf 7395894803) (lf 8883524630278168) (lf 7395894803) (lf 7395894803)) (node (lf 111255) (lf 8953898743689280) (lf 111255) (lf 111255)) (node (lf 6777925770114281528) (lf 8390122004863024) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 29031214228) (lf 17068653080640) (lf 29031214228) (lf 29031214228)) (node (lf 16255315481) (lf 17482429013020) (lf 16255315481) (lf 16255315481)) (node (lf 58987) (lf 16799283079276) (lf 58987) (lf 58987)) (lf 17347443321)) (node (node (lf 45960839) (lf 13217510218768) (lf 45960839) (lf 45960839)) (node (lf 25684696735) (lf 6556685815015468) (lf 25684696735) (lf 25684696735)) (node (lf 28628523) (lf 34396504076) (lf 28628523) (lf 28628523)) (lf 201009)))) (node (node (node (node (lf 99979) (lf 213313) (lf 99979) (lf 99979)) (node (lf 31184734344) (lf 17341768297488) (lf 31184734344) (lf 31184734344)) (node (lf 67207870) (lf 8740315924047916) (lf 67207870) (lf 67207870)) (node (lf 34019330733) (lf 6907426805663764) (lf 34019330733) (lf 34019330733))) (node (node (lf 53288587) (lf 51132432) (lf 53288587) (lf 53288587)) (node (lf 8468057615) (lf 23393754136) (lf 8468057615) (lf 8468057615)) (node (lf 28105873039) (lf 8949636793922614) (lf 28105873039) (lf 28105873039)) (node (lf 34022484723) (lf 31987391526) (lf 34022484723) (lf 34022484723))) (node (node (lf 7121154581) (lf 14594742986782) (lf 7121154581) (lf 7121154581)) (node (lf 7126927893) (lf 12392873352220) (lf 7126927893) (lf 7126927893)) (node (lf 127705) (lf 28356669452) (lf 127705) (lf 127705)) (node (lf 66975475) (lf 64022584) (lf 66975475) (lf 66975475))) (node (node (lf 25677344399) (lf 11977602117648) (lf 25677344399) (lf 25677344399)) (node (lf 25145726619) (lf 8948808938970142) (lf 25145726619) (lf 25145726619)) (node (lf 28625477) (lf 25537051656) (lf 28625477) (lf 28625477)) (lf 17695063011520))) (node (node (node (lf 39129733) (lf 211285) (lf 39129733) (lf 39129733)) (node (lf 31590274699) (lf 17481623703568) (lf 31590274699) (lf 31590274699)) (node (lf 15694935983236) (lf 25010140206) (lf 15694935983236) (lf 15694935983236)) (node (lf 34288291535) (lf 16787446984724) (lf 34288291535) (lf 34288291535))) (node (node (lf 45161092) (lf 34320) (lf 45161092) (lf 45161092)) (node (lf 32123999911) (lf 24467500056) (lf 32123999911) (lf 32123999911)) (node (lf 54894281) (lf 7050093540704314) (lf 54894281) (lf 54894281)) (node (lf 8883537143507124) (lf 31988440106) (lf 8883537143507124) (lf 8883537143507124))) (node (node (lf 7471476828873860) (lf 13426113413166) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 24340154516) (lf 17341499861020) (lf 24340154516) (lf 24340154516)) (node (lf 108235) (lf 16383598451748) (lf 108235) (lf 108235)) (node (lf 34560404205) (lf 31193092176) (lf 34560404205) (lf 34560404205))) (node (node (lf 18979) (lf 14352) (lf 18979) (lf 18979)) (node (lf 8740691487) (lf 8949358694788126) (lf 8740691487) (lf 8740691487)) (node (lf 29151847) (lf 9017388561344524) (lf 29151847) (lf 29151847)) (lf 199957))) (node (node (node (lf 43848327) (lf 203117) (lf 43848327) (lf 43848327)) (node (lf 14641547789) (lf 12527360030744) (lf 14641547789) (lf 14641547789)) (node (lf 10890807817) (lf 33868544046) (lf 10890807817) (lf 10890807817)) (node (lf 29139505) (lf 9023986704902164) (lf 29139505) (lf 29139505))) (node (node (lf 14179603649670) (lf 13770107686936) (lf 14179603649670) (lf 14179603649670)) (node (lf 12869137) (lf 7261195211407384) (lf 12869137) (lf 12869137)) (node (lf 8600134121530516) (lf 8950600208781376) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 66973367) (lf 31990012976) (lf 66973367) (lf 66973367))) (node (node (lf 48053911) (lf 13219146793018) (lf 48053911) (lf 48053911)) (node (lf 33201942195) (lf 17068231524380) (lf 33201942195) (lf 33201942195)) (node (lf 48671) (lf 55412804) (lf 48671) (lf 48671)) (node (lf 34560931519) (lf 8319482677219408) (lf 34560931519) (lf 34560931519))) (node (node (lf 47532677) (lf 17475986537488) (lf 47532677) (lf 47532677)) (node (lf 25954186927) (lf 8880226900676638) (lf 25954186927) (lf 25954186927)) (node (lf 31773285) (lf 23927481356) (lf 31773285) (lf 31773285)) (lf 200999))) (node (node (node (lf 40178309) (lf 201607) (lf 40178309) (lf 40178309)) (node (lf 16241060825228) (lf 7469964983286808) (lf 16241060825228) (lf 16241060825228)) (node (lf 8177095005538440) (lf 25817022516) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 64875251) (lf 26349701156) (lf 64875251) (lf 64875251))) (node (node (lf 12853773) (lf 26222821404) (lf 12853773) (lf 12853773)) (node (lf 5516420680164066322) (lf 12390725860380) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 126663) (lf 33876932686) (lf 126663) (lf 126663)) (node (lf 9024343486091480) (lf 46690354) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 79387) (lf 17480969944128) (lf 79387) (lf 79387)) (node (lf 16257413657) (lf 17488603052060) (lf 16257413657) (lf 16257413657)) (node (lf 124645) (lf 18826139656) (lf 124645) (lf 124645)) (lf 17347441217)) (node (node (lf 24607805063) (lf 17340694551568) (lf 24607805063) (lf 24607805063)) (node (lf 34275684015) (lf 8949223134881836) (lf 34275684015) (lf 34275684015)) (node (lf 62773995) (lf 8601223407130636) (lf 62773995) (lf 62773995)) (lf 214325))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37a61a72618242869426f09b825e01261d30af83160d461cf2ac8e95420ca9e42046c744290e91b0c6c228186c5872cf924299115420ce1a36489862858d2642061c7387a1c334a8e6586fcdbe86c61bb0aba1b728d82ed86ccf1e85c61af29d8a7a1d361ab261a1a734989ad811c7ea81161a325281c1867ca7a834508326b9082422910a42990ea44991163788ea23288e5d866df4643a6197364a08d864ca4a0bb618f1aaa18b1c8900f403a1874429021860c07a05c500b448900931ecc7a85e617f83090e585ecdb236e8b2d412d04e412617744b9077434907585cce2e3b65f0b36586e27c2616f2a9a16b3498e65859ca060d161633cda151857c5ea0be615b1fd9f11855cf1a854caae2b549bf09a89bd853ca1e2f08ded852def2012614736b8e05850c7ce84f80b60d3613f1f3a0d6814a13b0c3804984dca0684cc7c27c4612f2ac89bd7e6c98e7e6612b012a1270c48341404d0f2404612336a8da22cb611f38e8e8d81ae06a447611b1f78eda2a48345845ce4238f8b2d844c99638f8d11843c53a76f610b39187f63b9610726389bd840c98e26d60ff2ffa03583ec22618660f72ab8e8d83ccc7a3208b2d83bcd463588b2d83ac6021d160e73878e65838c5ea78160df29382ed836c6de1aa60d71f3a0d30af8345833ca4e35550174139015832e08642060c73028489830d12244760bf36b82be82ec6021b260b72ae8d9e1de8ea582ccf3a20f60af2ae8d9e1ea8ea5827ca322aaa09d82acd9e1dea08d829c89624160a34429105825d10e82589ad421d08639990f2443609f3ce8ad5826ca4e81d609743c9085824c7e60af9f11823caba3868ef68188ea6822d106821d10a44960833918da63c987c63b6606f28fa06d81fca3e3b6a07b29d8ad581dc2a60bb60732e28ed5355c2ae0bb4d3f34f8d562cb4f9f4298f9d3e3d10a3e3606f2ab8f2e2b5606b4489039819c2ae36f86c9818cef6817ce1a399605b0a99f11247c31e2478a95815ca3238160530c483450eac0760ea4fbb3ee90fa3d6604f2ea8ba6282604b3058c91811ce46810cdbe3b6603f022817980ec12e05a60372d48c4980cc4d27e9602f302812e137848d80acb5231045431a68b8615060272d88c517fcc1422a55f9304b9f9105fc39a7fc417705d801605f5fa32e88c167e88401808c22609c60170e6a0153f5cb6e35e4b9f2e789592b9cbf214e811e1164ae302b85320df8ae60f88ae22ba83a6801a0112b9c37e3ee8fbe43e90fe3e88fd60e98ae6804601f0318a09806c35a531601708986767e56013047853211645430df85420f7600f0048271800c13a800486f213886d802def205e60073f48fa1416d0a2416600315784897ffcfc23e85ffb02282717fdc39a2c28b1a100802a18a5ff300980361008b0e18a5fef28b8a097fac226384c09a26c8281380ce0227a8e117f9c31e0c680497f8c1fe1735fdf2c68c913d0cf420035fdb15e80ca1228b0a1005fd70c6874d7f2cb8a7f24f473d1800d7f4cb6a311433f0cf81b97f3cc1a2a54ff32138b46268886d3a6d0fa3fc4e8b3a28a763a6415f07f815d035c0d62825fcb3b18c91221c8562215f7f0e39f7d7b9c38e7b94fc343e8fb93d2cf4a3f050b73f88f532bc8f5242d5fc721680ce2548b9e22b5fc33109fbf3008c062a55fbb3ef9fb743f8fd53dacfd23da5fb3215809e2dd887d7ebc8560278b762205fab215809e2dd88853f4d0fa3f45fa73028c493fdd0fe3fd5fa300984897e7c9ee1b44f734288f717e6caaa26f50573db90e24155f9734186257e4c55a1205f8f1389f8b02381693ead0e23ea5f875c3835e58a5f8330781461235f7f2dc8d06189801a0f350af3d290ae2bc5ee7186861e0068afe0f34c572aa8a2a2b44c4f3138afa3155edb0e180ae14c83e1071cb8a2f841c307080260715ed3341867236059f767d897a7df59f77df897667d5ecf7b39ed1527d41a5278d3a5285ecf7b99ece3299ed97b4dee67b45f7f520896e51d5f7b02a8b820f85ee77de8cc23289ee57dedede32c9ee17ddc43a10b8b5e2f85f733418b5635d5f6f43b90f24105f6b2638a2a2825cc30e0837e0e19cc17d9cc163255f631cc862a2c684917d7cc1a1225f5b1d59f573938e4a2cb5f537c98352242c31201248ff24289e623f4c133048c0e2a55f4f29282f17d2ca4a0bd5f47442908141ec312052491b24689653d5cf5641e5f4309a82f17cfce3a7cec4661d45f3725f88962585f333918edd7cbcaaa2ab97d97cace3a3a54c9f3058491326cc9e2c28c991d2ca4e0bd42fb0c187210b9c2fa27b82e51d1c74a2a487457c9c2b20c383517c8c3ba2f684317c7c5921005f1b2d58be17c5cc3a30f8b2d7c4c3160d15f0f1b687627c2c5ea1aa5f0704289017c0c5ea1985eff28986ee37a5efb32d8caa7a35ef77be9ef665386de6425efb571958a1b695657bdc6f21b998e57bcc12a04c8a957bbc2261885b230df83a96c0db22019805a6c05b236e380526c85eeb022816d) (ReplayFast.packedGroup 6 0x8edc04a8ecc31206883418ebcc62386a0c28ce8eaa060875e0d363ab44282e58e9c8ae28263a30929c9d8e7c10a0bd639b29082ed8e5e19a378636f88b89de233828a8db639335fa38f34e824a726638b2d59f1a8e1cb0e35e63832db887940bc72240b91198dfcf223d3637b3408d798ddce463b9637327f89058dbc0de0bd636b2e49f198d9c89625563630ab82f5804d09e88ba0118d7c58a7d9635b0d4a35706781aa012504f032904d8d4cda63b5634f24d81de33a4d131858d118d2cd9e8a763472f58b2d7dcc67e7dc86898d0ca060bd633f0a982f58cee0c241b8e1a3188ea227589358cdcbfe312633302f84318cbc862345a101810cf1a810632b2008345875e1d626b63272ae8292367906a44c8ea18c8c92e85d8ea18c7d10a10f631b04981718c5ca3a2b463132a7824634e89ad8c3c086043630b36f88023b963073c18e1a8b9cd928b963031fda2f58bfc10e8bec02a09c62f73918ed93e6d0763e66207345a2058bccc663aa62ef3868ea18bac9da37a62e73188ea18b8c9fe38362df1fea13d8b6ca623a862d711d87518b4d126828a1418b2ca268b262cf393a0018b2c6fa88e62c73868d923a862c382ba17e7bf62bf01f810d8aec03609c62b72d59f1a304cb0e35d494f304894e24862171bba21543ec2c243e62b328f8f2e2b35b3b0b39b398abd00a7c262ab24da1763aa50d728aa1553d5cf5643562a70ac80498a8cd928a7ce1a3a9629b2a389658a5c3420c5880d8a4cb6e21f4d8b223893535fcd8a2bf8d7d8a3cb3a6c8628b0ac82358a1ce2e3b762830038af189fce223a9601b3c6a01989ecf1a81161f72d6887d850caa6839613f0fa86d1804e01237860630278b760f3601b36fa171804c9d62315fdb38b8ed57e8c66e10386cd7e4c6021b05f63026887d7d0cc661e98ead7c7c3ea1b0512336b8e09442c07e02189b943fc0c228250fb0ad804921cc98e21c50f33bea1f543bc2be84f50e30afa141420cefa42050df0d8a019436c39a7d850d31b69f010eacb4e0ea50c32a9a06142ec3967f650b31339f9142ac38280450a70e59fa1428ca367d043db0e083d9413c3927c745ff0e285fd17ec38a17e43e30e083e10f7c3820f7445b0e18459115c386115445f0e1845d118c386118486b21388690e9c37e0e949af26189ad269c9862694ea72ae8ea50cccabe0cc4eab2ae8ea93a8caba3a84eb32ae8eb124dcab624d492f2ad892d24ccab624c43af0df83ad0e8c37e0e8502f413902d401d04e4014a6b4298a6941ad0a641a4f934298f913e0d0e23e04f634388f61425d0fe4254f4743f8f45414d0fe4144f7f43f8f7d3e9d0fe3e94fe74348fe5277d0f2277509f43c90ed3ffd0f23ff509b4429099424d10a4244ffb4428ff933ed12233e501f448901d40dd03642e505f40d905d244d0a22444f7b4288f793d9d0a23d950334309031406d0c24064f874308f853d0d0fa3d04cfb4368cf9426d0de33e4af342c8af1425d0aa2bc4a6b4278a69424d09a29a49df42489dd41ad096277491341a8911419d06624462772e083e70e083e589cc7321218b1a1208036189626f0a983453abcaba3ab5eff3659efd889ca4e88960fb0e6a0f93fcc0723fc4ae70e18ae5800c3968005ed32dc9ed17e5c39a7e55f7f19c9f7d7d7c3967d74c9f0e58c9d0f3c38e0f3487b2158879220c8562204d132658d1108dc99a08d44030e48401120c39612049bb26389b9270c98e2704923217892121fc85621f48af21688ad124c39612444870e58485123c396123448b0e58489189c39a189462b0e68629188c39a188461b0e68619187c39a1875eef0e69eed89ac2ae1d261d31f9a1d186fc7d286f611336ca11180bc39680b5f830e59f81899c2a20ba626328e8ad5897ca3e2b5427f00a827d896c3161fb8349895e17e37a6073200a19d36ecdba81c604338ba041894ca060bb624f2258a09892cd16382620f194865673a609734ea095418e20e41860972618aa682562474229115890c2ae0bc6097399824a82561a72898aa6869623f3cf8ad588ecd923bb8e1a2a98d2a4418e6588dd0ea37861bb09aa1b97dbdf6e20b606b81a882d88cce3638c8b2d88bd0f24184f974138f9588ac3760dc9339447cdee43991222ae911e3a960873888aba1e48d9e3a950238219021889cdae38362233888792857621f3578e01886cf1a26d62173658ded26fca3626f6043200a04126ac98626a49b72aba20121cc9b621c8c49884c88e233620f43c90c984bca3284b620b0e386813d3cda6381400f00390a23d361eb1faa1e926fcd6e26f6207261823a26b508b4299089880ca422b561ff03381bd41bd12241b61fb38e8d5e3a361f72ae8d9287d60c70e5a0c587dcc6633a8eae87ce0c2431612f263a12d87bc986285824a34c8aa226b50cf43490cd87ac60281961e73698ed9878c7f6816612f356a12d26fc98e2ac89bd3fad0d23fa61df26389bd441cdea1b1c6c644161db2898aa6261824234989ae875e19a)) (q (ReplayFast.packedGroup 6 0x3d98fb19a2cb0a312668711a80499a0c356491667f1f28835993e64e5ee667b1e7993199dcbee11666731eb999599bd89a06293ed99ac5de20d4bf707280a60394a6b2fd8bfa29a8e6d999cdfa35d66637ffa641997c7861de876e5d8665b1ea87925e066570cb8195994c0aa98e664f1e39995992c69a0f743e702a83e5991cbf2116664302b854698e663f0b680e598ecb860f866374d393a60d59379911c13a32745cf91185cd98cc0660e8662f2938e0d7c2c64a74449db1e687ae5c146a70929f091a8c6a627686a1929c2de929662b04e857a1225b230169b21989cc0a134a001988c0666c8661f2399fb1911e446116661b1628489985c11a1428459403c6de40366133648efa3a8660f3418621780c07a9595cf32d58b8a3059f1a3508b2d739dcf219286367395cf373c863e780660b2ff8c4128cca322ac8d5a84062a33bba2a1981cc5a25948eb23a8b5a0218881980cb522d88dfd97fc22204d80498face228fa60132878bc280465fb6eb9cd612f9db997dc486124812e14065f30218b5a23a887d97bcc0a2da84da31265eb1359f8994acd9294a65e71588489978c5d621065df2ac8885976cb662db8e89975cc1690265d37419bde12c9db5973c03618865cb7389d561299bbd971dd021299bd9970c68a0898629966e5c29669ba212a9b89966c4ae96665c36f89d0a1299d7996fc4ae7a065bb005803609d65b7004802a09d65b300f802205e65af7999d6a12b9bd16dec06e01d80666de65ab6f08dde6fb65a76fb84a6761500734c9005968dd026f684b276c659f0569431966c4be73365971c49bd1964c01e05a508f15fa589401e1ee092908e4018669963c562962cc16121658703fa58303c8049940d756940977586ce1b227aa16195fc0360a0657b0228281413cba241365772aa8a2a2b565732e38dc523bce9e91888ed95bd5aa34a95ad8b3c3161d387468b3834989fcd9289f41a306b81a2012656b024a567049816d958c12e05b655f025809e26e655b2c1801e2ca827235ea105647d91e30c97f1298c39a0e587464a3492f298892d955c34e2a38a022596553427a14d94fca2a2aaa53a3419eee94f654f341a54b2d88d79951ca2a2aaa537840a53684165437c58e9194fcd7a2db89b994ee106840822694dc09a09c653329d8a7a1d443f30fc8bad94bceee386a52b37aa17e3a86527004816d948e04e100651f2c28be1242c08a02489b90aee5060d3834a0ae8909946e17a3b8647b023a479945c12606f4c7b3b68c7a3b765130c58349943cb1a36064538219016914650b3659105941c30e0ac8345940c5ea5e564ff41788698a2c30e8a264fb0c28e1e40064f71f0834993cc2b284c64ef37a86c639c64eb87b824a7c064e7888902282164e301e816d937c4661d164db3c19eb9935c31a18864d309194d18a9cd0e188618b0aea2a5400c5ea1e3a18a40055d32858a1e574611b3caa119933cd963649699846e1662b589ea27ba119932cefa933616729e8a761f7a16693264cf3c194a9932c7de3b661db3c1a1d9931c1b60d250030a69001930cb1a31264bf17a878e7814f9b3e683317c2cd3a72850031e39f0929aca6a445466326b90021985f034009f0192ecd96364997992dc9ee2b5510734a910592ae4aa92ea4b675264bb12684b26e864b71299bad92adcd692a9ccd92cc49a12d9d7992bc4aa76e64ab1279b89929c21e0b164a32c38d8109fc01209f649f025a49b2dc83cd925e4961eb879a5d864975c8879e618649392287921ea9725923cbc243c648b1e8878a1e9979d919cd96919648738c8e91920c09a22148ef3679589235c8ee2358a0991fcb922e38a09919cd92919977d907cb56907647b2da84ea0f364773648d96510645b559a45a5d56473891a05d91bc362523646b34c941d919cd9691883625106257386a2563a964633648d96564645f1d39f5e1d1645b0d89419137c4de8315f3b1ef9f39915c5de14050174059135400d08a40064531e49f0957acd3234a95e9913e17e82158e76398d2663a644b830a085441d106871500f0a485ea1e48d9e888900e1aa64477ed8fed910c10a0ab9f49901e40623d61af386879e850a08a3a942871ee860286b427b0a1801a09e643f3498de990ecb961006437005810d851ca3e85164338288e6590bcc663ab642b16f8c6633a642704e8049908c0fa012506742b906542ec13a42e641f2d48e89874c7ce0c5a1d218086c21d1874e15e813a7d7641b386a095905cc1615f84897f4cc0a7f44f9b3e68935904ca722b3640f388879a3a9640b04b8489901c08622164032178a958ffcb7235d62c33868d268b063fb34ea0e58fdc7da3228ee18fccb8a84563ef2e28b562cb63eb1e6a2f18f9e1163b563e327b89ea1eea0b98f7c08e0f363db3648de98f5cbd22f68b2d8f4cb628f3cbfe2cb4f4f3c98f4d416c5da20e4af32bc905a21a63cb180a3c7391874d8f0cbde383447b11e8751417d05e3ed63bf31f8c762cb63bb2d9887d) (ReplayFast.packedGroup 6 0xa28cc1e24862eb427a2e9a27c5be54e689b31595c1a25cbc233e5f9b28a9f99a1bca3a225897e23e58df1be86ee63767730faa771901e232a1b632f25f889628ea4069084df32d98b5223d48c7427a22e37ca32e231689336f87fe3b9688f2f08ceda22cdbe3b568870919085a20cf3e95d687f3868e1e6654deb36586ea37a687b2d48be1a1dc68a2d8a719a1cc9f61b3400f0038fc9a1bce923a38d4a7c5686b2c18b2a35e63872bda385a19dcea77f863e71d502f40ba0e5a18cb022c98d799fbcaf69fb685f2c48b26371a7697b0cb262c7885e7b0685b2c08b122f8685791f8be19b7cb122168b1e217a6dda14cb062c583920e38be210c61d7285a1d5a13c126a11684b15d8431a11c0b606e68431b486c236d8625a0fcc0a124683b2d8a0311cbc3860e2872da0dc0969f165c39708681a0cc12606e682f0898625a0acb062c88c49a09e33203e843d43ccbc243c68239bb8cfe35e8af6371681f87d9fb28cc629328a9f9a8a48a6521fc8e6442887da06c146124489f2279fed930cafe9306817302848d6cec38e0e584ed6c6db1a6ce68130ec84eda03cf1e9ed680b27a89ee1b3680710f842e2e59f199e5cf2a9e550f316f90f185fe17e85364570eca45587dc8e287d6803176883586aca1686a67ff08986c924fc93e2a567fb17788499fdcc0a31067f32d48be29fbcb0a31067eb175a67d9f9c89e03e89019f8cafa2c68d799f7e7d2952637b3408e522bea3799a9e6a61e787aa5094e5f3868e5d9efcafa2c68d756c6c2d20b69b19739c6b618a5c7b1398c4d0adc6c21b482b618943ff0ff86d171be7d29ef5c437399c7a710863271b67db36f8ee1397ce5e8a867d7341a7899f4cafe2c68c416cedb3a71e67cf1b891059f2cc0a12167ab11ba7a99f1cb6a0f367c330984f99efcb6235d67bb22989659edce2e3a467b32259fed9ebc46616767ab0fd80499e9c1b201267a31f19f318cce33210f679f27a9f9d9e6e6be0eca3338cc810d9e5c7c620f67931e7a27d8bdc7c68bd678f2d9a4819e2cb7235e650f2bea50d9e1c1060ef842d28bc4461c9487328b88719e0c3c21a2677f44282e99dec6c6379504716e876631a882e33a90ce411550f16e85c2543665f1dd876a64f665b997a65a5e76777004801606e642328e897e829490737088a27da408728e897e22588f6241808690867731f89f91806c7fe80661733c6a1716b8cd963649955641dae234a8d266415ae36438d326785aa36a89ae232e9ae99dbde6675e8712782676b2168992282626728d825a899676718282359d8c9e227e82e908dc2a208d625327aa2519d7c2aa036675b0e683921b3675776b9dc22689c5d792de4a207882a76a5e4b78988267655c837979c822689e49996c76a9965217449a1861c851f3485921a01251ef47c91ee0124de737989ce37c67531ff8dbe0aba13d9d3c68a19f8d0618a578f318978d9d1e15227aa7459d2c7ee7c464b70d2834e29ea4b59d1ce2e2018ed99d0c5c220b673f28e897e2b4673b1db87625a667370af87fa0d3672f9cb945e1de94259cccb160e483962c88c8e167672f1d8876e510665b1d8876e5df652f364a52d400c30a400633b3bca339985c77a99664af127a6157d0cd9e7d042b30ac8341925cb3a0e95f0b1949f09924c49a92b63cb9258e9e92462171faa3c933eca26885498b2628cf9426c98a42649132148911437c36a43767273bfa725220cb6e220471f386871d929c0ba92965e7305a5e597ac12e97a55d328995d1851cf3a851637f28fa37d8cac2be8ca6313286a3110eac37e0ea50b30e590b1429c57e42950832ae90819cac2a684c4a6728a8a65927ca42858467b19ea49d8accaae8ac6727388876e3a967230aba3999c7cc6224b8ea93a9cd923a966b318083c20efa6b17fbc98e7fb494f2a5813e253671b1a2867e3418d759c5c3160d067133cda5759c3cf329c2cd5e3a2670778d9ea21939d099c0de3618e9ea19bfd25e4c6508734e908626b4e5f449a0a239766fb449a6f7828a05d9bcc7ca16966ef28a8aaa840525f30c925d9bad2120d691819b9ccc27a766e32158b262c08a3626ea10209a8d797b0ce522a542df0b78a097afdebe7748cae7b066df3248965473ca923a451bf4738bc246f65c79719d719b6c39e96666d71cd8a959b4e5f613c66cf38e8e919b0c9922168dbe9b066cb38e8a959b1ca4e264885a36ba6c30ab8a099afc3b2177843d291ca468f066bb1088e019adde0e78e863274366b31b083f60fe9fe67d5874d82dc3b21a0506325ba2124188ced300e60a3108c023b54a672aa89b9220c9b2220471f3bda0b51c6c71e29987198d1cbce8d14c0f2e28c0e2cb4e73171a6b1398ce622948e719accc32339661b04e8c16986644f289a44e88544df04b84de1efa02d9abc0120098171221c0922d988859aac8120fa86cd9a9d45e1e394419a8c7965c6669f0e683961d55f7b0e09f799a6c3961238b1e012669704b8481801e00698c669303aa68f))) (q (q (ReplayFast.packedGroup 6 0x8839c75aacc41e0b96aaf78f864671d4643190863a1939ce1190dcea1909dfdaaadf0a883e20e78f66231f1a1b17f1ca4e36982a63c8a20229b8a7629e8a0a8d49fc60d04b432d084be98867170a9a715aa9cdae1b26aa30ab86c9416c7be41667a72a9a7a5a59e6faa596a9f1a0840620d6a9b1ee86021d19f921558835887cf328876a97833a26a01f8281aa4c6ee8536a8f0ab8dae8518f3a9c8a62e89aa016aa2c41a1b34f4f3c98ee23d38eda3838c822d5a115aa1ca76880521717a92168214a2f0c18a2daa0ce1e0be62f3386a2f17cfc3167cf6a7f2a4a3297cfc7ee7cf494f2538ee5a83c5ba92361ff290a073a83a9c9251ca420af8dbe200a32a81ca9ca8148a862b48a0a251a1fd82ecdae82e6a7b11084f540bce1e40b6a7738785ea40b6a731b6882d03dc2aa03d9f49a9bdea674584aa7616a6b04b9f89a99ce1a3bc8ea12bcc84e2bc6a6312287be1236a5f3698ee1a96ca422b76a571258c49a94cbee117666399883ada93ea4e70e9d121919ce1a93ea4e71a86427266a4f195863e784406f2d2865601b83ad9a3c05e9a380e9a92cb3a0eb4fcf3f38fe2001c3e20018459a5fcef6a5f64c71f5a4c5a91c7de86c49d7830906e31889d60cba71da90c23a9c86a3f02da515a8ecb0e189487f0b9887e3156a37086824da8cdd16a8bdc9e18f9e15a8adb5a2309e79a89c6767bb4df72d58df635e6a232458965a87c02a00d81bda0fe83e1406a1b0888321a76c7bea76668f9a383a9a85c13a1246a1310f843202f8401a83ea060d16a0b293aa070bd82ee02d807e97f6a0304e8481a7fc99a2638281a7ecb2600886260a0a2521b2677f28d82669df6987341861d9acc30a0a6878e0cc65fb029805207280e92cdcb367de886a4148fbd877c01606f4d5397ea9850fdca36877426f1eea6b218087461b0867e1a083fa0fd826e35c8d5211f8b2d9acc7ba9ac69f7306848da7cde12744863278f49d741ba0c227569ef1f3883da7acf2a95d5c3f255895e22981b96e3ca4e3815b7b02b851e0f85b736de9c3e6dc80726e35c3f018806a70f65fba7aa5fa12c9be1a7ac4be12d9bada61dd0aa61a5f98e9e04e8e969e738b8aae3c68e8da78c81aa2b9ef51accd9e1ac69df3068485a76c5d620d69d70888271a74c98e2658d85a73c78290b62970a9a296a7262db042a421275c93624c89d68b669cb0a9834da71ce463b569c31cc8c9d413c6b641369bf0929b75a6ee26a10aa225a6dc37a60869b328f8f222b5608f273a08d307cc1e12263ff8ff8685a6bc2f61048835a6ac2ae7d2810243869a73ca883da06c2ae36ba7599d1c02e00e81b9997cf1a9d1665b997a6590acc30e0ac5ff7307a81905fc6b615d873205f9ff6124636f287a36d8d3c9768d366b30e3a6b129acbee29a655b010a5598ebcef28eb5cf30e59cf17e7df9e38369a30fa82b5a67cbca37f699b19ca9973418d858b8c9e68b858c7062818663169931df93e5321cc8625946f31bc86de654698f1fca375a62cb72361698712e9b8936acdaa383698302583cda5fce1a39a697b2668996188671f3ab89d69c758df637955e1b89575a5dca021b469732da83b2312696f2e68dc5a5ac79664c69671eba2a1900c99290063ff8ff867da58c9963605f072929f05a57ce1e9e9cc3239a43ef0fba75d526c19252641a7069a7a5a56c5c633b69573498de1a54c7f231e619b36f87d23b84de734ca1ee8668de5a53cd167ca693fa4f9125a24ce2ea2463978e589ad852c9fa0aaa1498b5dfe68b58049a52cc625ad694709089ada50c01e0108271a4fe1861c94e8708980960a04dbb36ea87a7c68e85220c09a22058631dd98618d0c9ea8d05fa310e9fa210b693b08ea251447cd924476767095a765028ca4a09980a1a4dc39a0e486d5997c786997693335b9f99a4be15627aa171a4acd167e64d133528d11a49c39a0e58745873cd6e87363ab2aa8a2a09aa3aa8a469230538329899e266012691f2d98b628404f5731a8f55a46c08a09d4f9b25b888e0648f99905e4161d169171e598a5a44cb0a311690f44a909e37860cb8a8a0ca86a50872a79085a42cb223114f9b1e58c6a3e6454f31a854da21ca9ea21601f033a01d90ce432449690702d8049a40c35ea3fc36a4df623f2aaa23d90fca1690f68fb21f82e5a3dcbc253268f301683ad9d9c31a9d968ef16e85ca4ff64979259ffe89d68eb03f82620b958cb632818a4ff68e7349a0e59aae6aa1b258631df9861a38ca020bd68df30c8e61a36c0ca06e510b242816d028c876442890a95780a1a35e0f2a2468d30fa8dbe1ff86d1a33c5ca16e933d86aca9e86a68cb3cfa201a31ca422b44f5733a8f5624d68c32508a093f5c9ba3f5a105a2fd0ce44462eb274a2e9a2edfc628248c72f08a1e42788c6275a14da2dc23a86468b3119a531a2bc6ea1bd86fe555667b1da877663664ef1eaa6791facdbe1faa37537ccd9693b4b6f225897e28ea32e23d8b6e37c8e95a2aca3a25f8acda29c752) (ReplayFast.packedGroup 6 0x8ac492f223896e318892e9845d8bad69d8aa7b9eb5ad6e2b2ad693660de9822a7bcf36a7b6b5b8acab6a57e6ac308f8aa2ab062b3762933a76294b2aea9d8a3cd933a8aca9ee53762b3aef9d8b9279822762836a8ac91e64789dfa57e62b3762a49eaea5d8b762a17f45191424e49dfb1feaae5762e49e608835e4d9563360d963277e9d897ade22a6085dfb85f94b24ceabc66089dfa0d694dd77ecf365fa8c663a78aae4f687ce8249dfa2b6951aaba879a7ad617f5faa49e6088a422ab88f22b4896aa835d8b60d9632762a49e608a06ead65d8b81b9525751c97aa83563360d9632aec970d58cd7ea4f68c667519dfa608878223c837281b9d8a58c5dfb3cd87ce92d5d475fa9d4625aa2b23198aae4f688f22b6897a3cd98221e093d6762cd921bfa17e3ab5d475fa8c663a78aae4f688f2824a06ea80ab9e6088f361f38adaaba9eb6762879a143852e6069dfa7518bc21059ed5ae7c8f20de93d6a83c782a8360db00583cd405d0160a485ea8366b7709a89c1905ea96184aaa5885c7c61faa2161809f920c7a4159c7e0c241b8c6225da71d8e0e38221e8b5a38069ab3ce8845a4ec10a1d2582715c85e123ceb7623c9826af4582b4f3837658a58279caab9d496d3ce3acc35a58a48f3609ab76af4962aae893ce604835a92793da23c8aaa315a09e9b8a73e25a925a60d983a5c3982a0a9a9aa318a3ae60191021e48eb285097f285bcd160fd48f30d6a93a0d6a49e29093da60d983a5c3982e60a8e1e0a989768eb910285ba14260c8d16ac28f3a0bd88f2380693b9278a424f6897e9cfaa5a29b8f3a60d970e60b98320a9a1aaa4ea24daf4d62a608abcf0dd93cdaf2c1b68964df32858d2637c6bc788a94b1addd62aadd951daf0c5722116bb758aa2225476b6f09090814f6d3daaedab6d4f6d3da60c62df0af8dae8b753db4f68ef281b9835aefc35a52c6bbb200a7d9aedebb63a793da60c6bb73c198363baa15227a9fda2ab8e2ea798e922d8a335aecc356ada6baf957a499ae9c3564ce570b5c58bc25c256370e4838e10c53dbae993da81b98223c396358e9c0d68e953dbae9abae6088f0e81b93d9aebeba6aeac3766086ba760eaba3846ab9f58a970e0d693cd888c3565c35023157aa013accd9e388a2224088eb1a97ca9ea976a27341aa25ae6c2aa0bd6b971f28845ae4c4221a062ff01fa2fd93ac1267ba631334c86e293a42c700c80460b1a7697c0cd3a091a3121b79f01a97ca1226b63f3369aa5e8fc8ed9ae3ca76a6c6b8b1ffa07dae1dd2670585327526b830d79719adfc03e01183229006b7b0db9485addc36e4f36b734f5836e5496b6f3be9839adac3624d96b670d69339ad8c36e58e6b5f4f7837658e6b5b4f5837658c6b571d8a0e1ad4c3764f56b4f5c5835e58c41970658f7a3f25c3f70f81c1015c2d601580ed2cdca36840405f230805e2cd6b4b1a38629ad1c56e7f66b43533815a4d46b3f2c68d85aced48a05696e1acdcb1a3146b338d59f51acbe8ea0126b2ba9e96e9347c2a6a3aaace0bd82ee26080f2095a3b5262cd9634785f22626a7b0dd9491904c5d213b630b159a8d98aaca3a25fa4128d9505f41783a9895cc26a9e49738ca8a928c24937223897224d5a9b31ca2a96a5cd26364a2556a0da9a6a586926a05aa36a89a9e32b8cca6b96b27290a075ac8c7ee8166b1f09089a93ddcf463dd819528bc79a28b494f85687f63918a062538349ac6c3162a569472a8a94587ecaae87e6b17369a301ac4c02605b6b0f3cd8ad9ac2ca3e3ce8add897cf3a8976b072ac8a95872e1ca0ca6b0303f82f1abfc79a449a18628b6afb0a282edabdc4ba6d36af32bd8b8a3618dfdabbc8327616aeb2528c99908e4223266ae70a9a1fdab8c66e83e607f369a07dab7c39a0e486c1ab6c31639187f61d440072e18bf214d800542acfc23f49eda2ba90a93abcefe3648ead6c0c05e6c06ad728f8add750deae76185367504ee720181b63b98a8a2a489662808351ab4cd3287561972a78d268654e0736b8a4e8898e062d5a995ab3c10a7d26acb0a882568376ac792a84ee6086ac334c86fa8756a9f18087baaa79f91aafdf823029ff21235eab04a816d7a5dea27aa8ca27a5475b0e683961d66abb10a82e5a44c2a60d04f570638f55a3cd46a16f989d8bac5be62862afa40939d863ce1e34a86f617a8d968638a56870910644089d28ab618f3658722863a2ea409586334eaa755f6d7565f5d7da5f78d3a5f557db34a8d325f657232c68629415d86241597621d99721415c7621dc9725059d0560595afb07681ce6be64b30aa90fd618c76a6185ccb12b9cc9924caf6a4460bf9efa025527d49e82f948591ad90667a99de34e990922bc8da03088ad6d7cb4aa3c5b0f6c381f26d7624761e972a1e39865852c2a285260bf349a46924fc33a24f47e71f9a0bd7bedefa79f8ca27a05cd7735a4b29249d49735dcd674284a273361ab349a142891a1a9aadeab63778dd67a56ab77ac8dda7a6620f)) (q (ReplayFast.packedGroup 6 0x846a8869a0523f4c2a81e34d9cee4c191de72ba11aa7a835648f5caf38791de21593129bb8d168509102830a2e60db91994c1e49e61b9311477c856472919e9bba76a34591d28508e1e440a0c28b9a9ea4764d3747791c234da34e4844d37484931a008899e01191de09da81e73b870e4c28b1e2c48f36a218c8e34d91bfa16930609091da46f9ed54c1dcae72e8bc23189305a21caae88d51dfa07a49e4779319491e6ea49151dfa07930aa4ba886489908208ea6ea8e682a6477692f3498e1e8509102830a2e64c7a8878469d9988dea4688d68231f7a26d90eca7a859a0d690e643fa3986c71b1a43da07d212676d9da4b758cf3c098cd7b5cc627b567cf0afa8d19dac8560088046299a6ee35b8271978c372476643b0a9a85d62fd8be46764037619dc61289ea585be16e45b634f090a1a988dce2eadf6213299867a9bb4f9b0c28f9985bd1ba0db91fd779ce66828a235164c59206f5c671b785ea7195da71f6a5e1746c7da20e5cef6f192de73b8f3a8808a7a7469d9b9ba9239746c03e00ca26e0a987d673dc1be0d05cef47092120db91816fecd3a82a5bcf3888e1e4cb5bc748499db0dd9181633c76e62e58bf0de913d62ece223188ea9486c37248658b721580220118a669bb8d6609c585f36b985d62cce3a61f58af286a88561acd6661a58ab28d89b961fc316900586f2aaa6e161aca36add585f28fa769473ca7a47358576768c6a6295843242a319595c15a52455535548dd23759d9a73b84b26f1555355496563779cf612c9bcd595dd1a12c9bf9554dde63779da52b3caae2b3553f1939b5d419cb72a664f332fba4ad2facf322124893223889241948d31f588d228ea16262f88d228ea1622fa8dca1f387d61f7875e595a57620c985e54f9552610940154fe5763ba8c5654f985661a585f3158a3a0a9a33e86d88da239a8227fb58578a8912a404909e0a486ee7bf8cfa1ac8d162ec83d29bb88e610e56571f587de6308bea61f87d61d798b68b4964d234c8d21f598a92fac7d62348beaa4b98ae6338d3728ea1612fac7de1f588d26308ef262a98ba3ceaad625f8c9a62c89133189ead234c7d61f798c223487d63bc98bea7b88d31f387d661a987e821912a4278d9e59587d61d788d2aa48bea4fd89125934beb1f58bea81b98b92fac2caad393fd234d87e821912e433912a4278d9e5958a1223487d61f7875e2fa8d363728bc23788d1661582a6927a39a08eab59615cbc2553933e3cd8e8a25ea7fa309a95a5fa4d3734d954a81b954d34de49e62f4beb61fa08644a909e449a0a236796561f58a9ea5797ea2ee8bea4fe8c6f3cea7f92fac75e61f9656244a4392eeca122f0a955244c97a449a0a22a7a95e44b90ce41d912a88ba1863888aba28489860c1aa82850872e4248e6a1c98cf634d88522fa81221168fda3f790ae244889231b8bba8d3a211595c8d21f598b5234d87e1f587de28aa576827a1623ba88d250098d26358a1e5959552610c36e59756571f387d61f7987636582a68e6826a597985e2a9a7cd234e5763ba8a2a858a09e2aa987e1f387d61d78e2223498726338d9e8218a1e2f0912a447909e1b886ee378985a85b954d234d87e95d88323baa09e1d788d21f387d61d7986ea07954a0a9a39a09a96566109855a07c7d64fe836e59548d395d8eea315896a28a88b28a88a1e3648bc244a909e88b8de2345a6ee7e6886202688d2037a33ea07587f1f087d661f6b736cbab6b0799b11949c126949a515877c282004a1ddad6d8c262e98b683298bdad4ceee1bb9a95ad3d65a0db954d8b4ceee8a88d268b461b709aa1b5ac7c26a82669ef1f5a06e3be98b9a4be06e62f645f3bb9a9590ec7d6593622b0e08b863d442cf0b39c760b69b150b3c2d20b39b35888e45e1228b1a18861ff29082f57ade09e3615e5710ba43a10f5d8b1009f75610c30658cce2248550171e48d9e405a08549acbc27955263762963249a983658a92626109deb85889ee84c5843498926623ca06e2ab98228889eb6290ab222b497ea25a8376a8393dd499c7f6a4b526381b984288a98221b686ea77a97fa49992628868a420a9a1fe0bd82eea3a880e9cbc0f2095a2b3012a356849622b23c8aae8468f369278ada25aab721bb951a54a879221285ae176a48e5fa584323ca06e88aa11a3cda49e858984295d8a0eadca72e0db93da546952a1e4a2b19cbd3da4f293de4ce94861e48aba388a0860a489862a8911e449913241a9f4622dab1d88ac8f281b93da608a222287a22a0dda21a4f293de9cba2b33888bc24476223ad4982177ac6e61ba9525610cd9e3659841762d26a601563360dabb69279f86608526f4f196260db951549ad83658c926a49b983a86f8f1a6088dca5fa8aae4f685ba23c88b22f08dba1789de936ece2e36e526f762926e86f982281bab4d762e04249be06e610526b806963a49a926e762a2221feaae688a6223806963aae09d8b8069822927952a0db93dd58cd83658c9d8aad6a222) (ReplayFast.packedGroup 6 0x3f89a92127842601a811a1039a2a07d85ce6ac9a863cc8f6a05845cf6a484260ec9a2a127898e27e89e2173823a26882d60bc9521173da922d7840e68a8b4601a884e0e389962648cf62e28b2e2f99a8a07d849e04680aa142a4ae1738fda3d28f620f686e60394fe36a4849e1098b46213811a0e3898e27e89e2876840e0ec9a2633d823a26882f20b4952133dc40e6a4849e0469aca2fca2c63f89ab66869a1e19ba22a33d9a216adc49e0469cba6a25a276899ab672e9a858b1c516991629b2639fa9891c9fa27882f588dcb826de4657195a661883c52299461db2e2a1d987ecd3a34a983d5fdd7fa34997f5876c9962648b528f361c329b89e22b5618f0b68bf585dc08aa7f616f01e89922668126a41615b69982d668a5cd324aa6423f28f7a0665ba776e9bae12b9d496e0db8212c84ba1279cd16e0db826e4849a6e95b8312884b66e05a7b12c84ba69e6137aca99d181fcaf62be8c917f4c03200f81b97eecb6213f5f0b04e81b97b5e20e7c29c3a1939c997b0d6f634e96f1190c642a7c5e4f0ab86cd791c35e5d35e1b59e941a0d69755766dd9a6498f0e6425dcb00a803606e5d9b3c48f0664350bf3d290bd73bcaae9825cbb2fc85369949fba1165ca71cea6d5632c22609d549b0c5a3c549fd8ca0619499453d14e49f85be45b514f16e85ca4534593049894a0328591720ce46a545bfb415a2456c0cf0a8634bf70148bf547cc59647c5a972a9a97d34dcefa34d559f3bea2e54cbe62288d43ef03c83ed4c8cf02a7352932d39291486c4a2486530b1369fd14c1cf2e87e53030379b014b9cf2281f4a1b286a9454b5ceee8b14df733f8df5392c586a704d133928d114b3e6de19d52cb051a8a1307c14630752c7177a7992dbcaae2db52bb285a3954adc012a094e5f3bb8e5d4accf0a87052ab2a7a3f9344cdb634452a31e1a4ed4a4c07621b52873a8a17624d40d310080d2035522301ea319486c512047a67547ccec6aba51ef0e5a506472a69a120803206a82b9477ca9627e8345474cafaacf51cb0e5801600f813a0ae51bfa8084820c4834946cde1a72986367934a4b55f94ce567a4e6578410329281020ba51af162a4453b9c2bea10415f0c9815d2adcf0e1e0a2f1291cc8a3b949df32282a620181b63b9835227fa29926eca4e8cf42872c78b2600f8b021ee8286180a6e21d18d76180a77282d8489244c3b27dc482727a9fd919de6ea2918dca244930a0088b1e0118b1248e92c620991f627792d619d8aae9da92ca09d89ba89891bd26ed2c6244882646c91f619d8f3626e46772098912291923a4b189de4b591f646c92ce19dab6e4b2467724488264c28a4648e92c627792d647d91b28b2929228988569bb8d162ad88562448826299a6ee19d92c646c923a291803e00c86fe1bb92c272e92a12adcc6294b49df47d91b284689bb0dc92c1209d23a824930a291923a4b189de27b83164778dca00f8032209a11a1f0a4f606f89ba2ad91d2464836e4884ab74708022011803e00c8ab64ae91eeadb92b12adca26008804600f80321bb8ab648991f23188d2694b4ab71bb8d96876931126ec8569bb89ba270482720992c685b482729192c62ad923a0c591de20991ae2068dca3cf88560088b260118b0295d82764728d7672051cb48691c9209d23a2778a060c591de2c78b122c087f68dd834a3258c424c185729bf8826207882a7724827767882679151af3c28efe4cb49df48ea15a2774ab71bf86ea46b49df48e831647792c62918dcaa178a0e28a89de84c9f1246e92f64aa92e64bf875ead449df2918dca48ea85e28a8a3a283831647792c64c2a74a7c4875e2778f0a2ad92b246b92ba1bf9a952adc75e2069bfa1ba8f0a008804600f80326a591ca0dc91f1277cab647493224ad928692e93024cb89860a48c7222389de44a8ead4b1d23a2918dca0a992c67668a4273b5d9b48ea1e24b1c9124b1507341c912a24b49bb2159ec226e867676687457b0e532766c55e20d49c321580220118272a1889c173be092a175caf2ac98b16fed2fe97892256f3e10a62fca0685646c73498f0a36486c643051bf3238efa46f4a472919d99477c85e2648aae9b2513b2a79bf9291ca4644e8912477837647d51df44e91de0dd98bd44ec91245991de44e837244f4a474c59bce24492c6ac289823cea1362915bcf47f916e24492c2477836e46e53273188d9e3a853071fc8e462178992a2c8a95491ce7e354523f0c5a4f5477c03e00ca716ac881bd244dcee244931534dce228b94913a079cee2448d361c38f063be91de488a88648951df3be870e477a8864c751df3be8f06474932e846a68134dceea290a49e880a43a3c19245244d2124c2a81e34d8b1e2c4923e72b8c8e47793224c98f3624451df72b923e4c2a81e34d9cee4c191de289870e2158992011803e00c8a669bb8aaa9daa0163459ec24cb9bce0c88c6294a86ee4ad9cbb1f382be0d386c220d856606f5caf48f930aa078d3673b9306477870e)))) (q (q (q (ReplayFast.packedGroup 6 0x8ca8e2e3918e3e29d876a1dda82e83389b235f97d62079e3d26cca363f54777013869f1d7a0650e2caa60c1a1ca850404f1d78e4638f8e422a4861e1dd804ead5ab8e0d2a26e58083764e7434b1d7a9e27929dfe1c49d5e0e2834a157aa150e2d6020dc94e9013ca76a6c8f822838f761b687763918e3e18789da38b8a8229d8fd6013a102215838a956a5361a786420878b76813a1150e2ca7684088561b6875e391869e78f839234aaae65e5404f29d8e2e38f8f822838fd63dd8776391861e2a4a38635ea78a2d5804e58183764e8404f1d7a26e1b6875e1a7a50609c804e004807e100856610f404f1b69dfe0e2823a26c804e2139e291a7ddfe1a79d2d3e0ca0e1dd89da3918f8258197923918e1629d8ad6a6c8eea5e58a168254f833dd86da3918e3e187875e38b8a9229d83460a9827aa6c8d7eaab9dfd283c75e2a489ee0d18e46276877628a8a0e38596065e4824a3c390853ddc7761d78e465a197623dc837255c4f732a4a26d1ddce461dd876a0d796853d8ce4638f8a4e0aba066a0b82ed276c9da3d8835e38b97c917bcece3ae9e71013c6da7899c1e77f9c761dc85ee09c804e022807e6f09b3604581ca0298f753d8c9da3918e2e2a48f623dc83460a9837256b4f7338b8e4629d8ebe0dca20256b4f632768e4638f8a928ca861e38b8a763d885ea3e08ebe0d182a63dc4f838808f730dc958d3d8ca928ca8e2e29d83723d8958e3dbc2a68808f6b3af83453d8ce4238b8e463858a761b687628579e064098ebe3b388064049e0e1a88cae880954d32bc54614d9c1aa859d55276ce4638b8e3e5aa89da1878cf65a549db38b8a76276a9b25bd49db1bd8f127908e2e2a48ebe834961e0da9389165ca4e1658da63c888f2a6c8ade22c8a763b58c8a2604597ad7859634592622768aa682a835e0dd8cad276d3663d896268b789d93d8c5ca1658d1649893da1dea34a44d904a82a882e2a786da58b8d665884caf85f93c5165c59658a49db0da95f9165c5962764aef32b9a95276c35e5c345978df82a68b7874a837807e03cabce0a9a0deac889da0d0834616581b62bb862e83e96261b68cf66059e3a318981d33dc6da2f9c5ea77f4aef0a989da0d091e206d86768d5825658849db088831247991e201249931fba35917fc27a8e8457f276a6a260745273959261115c582a80415f15eaa01018c57e115815e6a48396265899227c89f617f8c0a2f9806219f817e2eb8f61018cbe611580626b68cba6b5406311580621499ac9018c62e15f80622bb8cf60e88fa63fb85ae7929fe13d8cb2e2d886892f9c5fe870857e2f98b521a28f33265898e99945ff11585fd33dc57e69c4befa1d8be739f86892bbc57e0579a921259a7a302a03615f845612c9a7e32e9a75003c0ae0034aeb12e9ac515fc45615f85fd23ac52268645ff6b18cae6b2457f057a5ee6a4451b0e589962648c0a2da8b2d115c4566ab445f4068fc5115c4560579a923058396265899211783c22cb445f2e284560579a92305a97217f44570579a920e585ae0538456125868a1408aee2de8ba2117867e0579a9218b8732146a63269c451b3e88fc26a29aba143c51a992445f16b815e6a483961a2845605385022bb8ba22de849618b91ae69ca6323e88fc26949b7a6a241f727d89fa07d44570579a92305839616b867e1a2845618090a610c8996264a3ed115c99626689f627ea58a18a81f715f85861b4415f699814e05781f6127844216b862e117868a13b9a724f6a6323e88fd26b484566b18bfe2d88e7e3114457127811a3cca676486850e115445f0ec815e19c9aae127844226389f62789ace8a69abe2688cf63829ac2376983d115daba6a2904e6944063019806269641633ec8f72058415f0579aa507dc15e127811a07d9aaa2ba9a6107dc4561178672127811a110898e6a29aca6b38f6a72e9ac268a81f623a9abd115c49e04684566969a7e2bac0623f84457117862e0578456127811a6aa8bee69b445712780661158fa20e84457127811a265899a3f08fd28b19a8e142a4ae1158aea1c3ab4a0f7445f699815e6a9862e1178be6127811a6b29a722fbe0068b14be719c9acd117c4422638f6a1179ac207d9faa6af445f0578f6a018849e046862e3f88392127811a265899269f9ae698c8b963e88fd21178be62fb8b2e2d49ae9117c45e116870e1438f613daccba6b24f63265899a6aa9ce66b6415f699815e019849e046862e98c8f623ec4aef26589928f4415f69c8f6a05785e60e3899626486866b28b722e88b2e1038bfe17fdac23329ac5057daae127811a18b85fe1429a5e018815e0b483263db8f82a8d45ff6ab85e627d89fa1b38f6a6a285fe1a4849e11085ae0539a6613e832658945ff1a4838e18b89962648b6a6b28bfe2cb8b7a5488fbe3fd9fb692b8aee17f821a6995a1b1a48b860f755231a483dd3dac11a127a2c63f78f723da4fe38b18f623f74f6b69980620574f633dc815d33dc1f61089a9d173c9a269941f7) (ReplayFast.packedGroup 6 0x134fef7b5a82e1904e5b6d59b5a3969b4d3f8cf06a6c975533dce2e29da9b233d4fcf28aa5353e0e11a0134f770e483961674f738c680129454f6ba7a804d3d8cd7e5f58f6254094fe8c494e93d8c23e71c9c7e1bea50139bc35648a4b77004a2f92d0c3560d693412a4c36e4e647df0db93b51e3e77a850466729d8eba01341630c18aa617a878e0d68722409902a4078ffe3e48f9e44086660caa6b239b806612f81160588b411a7cf0686a404fae3804e63f87de1a782b60138e3e38b8e4629da82e2dd47df1a78be601387de2a44ecb95d82791f7c5ea1f79dfe1b895c52a4c69e0ad804e2a48ec92ddc7762dd8f53092823e5704ecf005a2b93b2ceb68ca95760db94293ade6360db835a53c469f38b8e460ad80d22f983062a9804e38f8a923858a763b28ece26c823aa0ba5763ba8eb63afa26e3d48d2a871838a440814e3d8901e1c9872a17a8f6a0d6869e5d94f6baa894293d8c4423d8871279b8d7a9e28b6273e84fe9b698213d8de1235ea78a9729fba6084f535ec835a51a4ecf3b28e2e0ad80d22f9804e91a8aa62a48a768808eea3afa0e689b911642299ca87b97ae0d694853b2c2b60138a9229da2023afa26e5d2835a5034caf3c1a1c52f9eb8e03482b62a9804e3918e162f9998e63b8d2a3c18e66445910e422909e87b998a32b9782391998e28a8e462a48a762b5a32a3af993289b9efe5654caf0d694452f9cbe639182b629da11a3ae97460d595592f9c0d20ad8a763ae8aa63918e162f98d2a3c18e66445908a87b8cae846a9ea5e44caf3918356a7a95a52f9ce4656aa11a0d597950adcbe60ad8a763caa20232ba9b25344caf0348f0632b4cf7a7a8d7d32bcbe63ca8a7688082b652e80d239194c284694ae93e94be86687d234a8dca38ba9ea35f9eba1e5832e52dabc270d4be70ad80d20138e462a4969e59a94c632b96be33d8ebe3b2968a93e8be53b2c04e33d8eca3af82b681994c53b2ccf63af8eb6013966a32b8e460ad94c638b8e3e29d861ea0b89b22dd8d7e0ab8a42890aaaa10286d132bccae33dc04e0adaa865314caf01382b6531966a391969e2a48ebe32b8e4638f8f621874caf819968a92f8be789b96091f7c6de2f945ef3c98e3e38ba1462839eb50adeb8e034804e38f8e2e39185ee599966a59e8f2a84695fe1f78dbe1f482b60fa963e1e5a57635f9676349a4d91f7c5ee013966a3ca967a0348e2e59886eea7a96763498d7e3c19e5d1dacf523f345ef38b876a35f82ca09e80d217b86fa34a9c7e09196dd17bce2e1da8d7e0b296f27b085ed1dae9ea0138e3e38b8e4629d96be5a786fa1da8776a0b87dea9f960a0d893791f7cbe65a2476b0b2827a2dd86f309196b90d2c6fa0918d3271f40d30348e2e0d2804ea6996c10d2ce2e034834a535804e5b087de58783624e2434b29da20238b80d20138f2a5b040d32a486f21daa8221bc876a0a98a923da834a0138e2e39199921bc876a0a98cf638f8e423858a82aee861e65485ea7838ece1d78eca20182fa6288cae4099d2a40480d21a88a4e1b899e93b3c76a3dc86f11dac6f238b804e3b3876a3dbc35a51b4ecf38b8a765ed8ebb3caa2012d6cb5a2d5a1011bccece33d8f2a86686f23ae834a38b8a76a6ca9ea09e8d7e3db86fa1b799713dbc23e0d597d671f4ecf1bc8eba0138e2e0d597b51bcceba0d2804e8468e2e391999238f8a928ca861e65486f22f94ebb33d834a0138e2e5728eba84695053aece2e39195ae3858a763caa19a5639002a6c95ed33dca7638b8eba33da2025774cf73aea5763ae8a760b2827a0d2823e3b3804e38ba9b220f8b7735fa46a726434b0138e2e643834a84697590d2ce2e59f834a38b804e643876b3caaa850d2c35655a404f013834a29d8b76a6c8e2e2a4a32a63a99261ba8e4663d87622069d9a1da434b2a4834a2dd8cf63afa26d33dea860d2ccf6391804e3db8f0aa2b876a0d287625998372556434b391804e33d8f6e3c2a8ae372876a99e8e3e1878e422a4834a6364f6f0138a763dba9b259e4f6f29da9b201383725594cf72a4a32a2ddc04e2dda90257f4b770139e45034e04e0344a0f3698a3e8df8b5638349db18d9c9d17bc99e09e9c9a092a4d1013c04e27685ee3c286f61dac76a78945ef39189da013ab8e17b8a0e38f8a928ca861e5a98cf65a44a0f3918e3e2a4a32a1878a762838f6e2069ef677f837256a85ea5624a0f2a98e163c286f64ac911a412882e16b9e4a1dacebe79045ef01385ee0d7876a1bd83720dd933629da2023af9e251daeb8e17b835e5f145efae389da17b8ebe3858a76880a576a40961a52b96163c298ad17beb8e01389da38b8e3e29da9025868f0a34a85ee79b9e6a35f8d7a28aa91e2d59e663289e61013ca92013a32a1daa902584476b0d78a92013a32a1da83720dd93351ddca2a3f5476ba40875e0138f621da8a928ca89da39196062a98a928ca82ae36f8e3e38b8e463858a765e592b2445908a87b979226ca82e1b2476b2a4804e)) (q (ReplayFast.packedGroup 6 0x2115b831f581b692d5b7b369a3f5300cda69808c016d6c08a6325b332a28a8e1d35aeb29c8a8a3a34d873808da23615a072a98d2a77956031ee9601680c7ce20d4e739e9a8be39c59c7234a9c9438c7ceab790e14a1cc624a1599fabfa3e93d5c5be3d55963110a7c143cc97a43c49db3ce8849194de4272789da1949f967ac582f941a3560d357c30a9a052acb56df833a7feaa555db1f895d958cc96619d55db0aba0ba905531306d86754c3c466ab6430b1e7830a58c4a5f6e08a5e3ca9b31297d6de297ab7a5764a5f6de9a022a99b826ba99c66818e1a3ba8a5e5f093124c38a426d682a69ca9962667830682187924498f8e861a0a21c9a7a639aaae60bb844260b8c2620c823aa4884f96e0db866e095d96e1ca5e5f09b7a680a2020a9aa5a29e83420d19b3284690021f59a06aba8c663bc9ead6e0db825214a5f521835a5b74a5b2978a596ded4866de95da6e0c36e5b75b7b9279b316d6d30e4c490e26ccdaea67150e3290a362438807e9c85aeb52183765b75ae72abab0d6b6de8e74184be6f75ad714084eea47a7f56b4d2ca7295abb1ee8835296ca5a8c85ab7957a31d6accaaa28aa38a2d68cf56aace1a82b91268288e696a6e322296a3256a3d2ca2a55a8728aa7dea478cf569fc7c220d42eb29082e9417d05e4a457f70e5839a1ef8745343c622186a97a343ab193d4e1fa5fd46f33d486f25315a7b6fb9ea612b9d8534fcd3e3a25a777949e1e18d9ca969bc17a95e5a6333f8dc5276c9da785452b75f852a7045a5f7f98755052ca7229e8149696cdde7575a27761849e6fb5a237659bc212e9e35182c60a7f55a1f04ba02ea7d8e91686c12e1234d4b2ac8e323528e8d662dbee74584b277158eb00ea591636dd96717863676458af6e998ae636849e6f858db75e98af12e84a26e8417b00d8179614c51e7485847263ab0560fc01e01082810b8c2a20a042df0b8a9fe0b758178d582b95f6c3ea3b957d70ab9f1e0faa8421b482268945793614963e090952d3fddb823fd56f30c196f15d4c482a8081420d056f338884461e6a93e90356bb1e487aa5d156a702084269268e01191d6a67149d621919d515a9d6a6716863675656a7194863a713567712184822bea0d93fdcff659d84be73256776e184aa6e75667599984a1e49845599c79a1e998d905ec01a05e562f18c9e21589c01695f4c132bd8c11209c82685456230bb82a29d356172388881580e3e20aba9ae7e455e73d98bf5569c26a0b95587326a07e8cb554795d8281548cb0e7f754ff4318ce5526cd2a3868c669848aa69be542b2a98d2aa595343386a6fa3a952b31d1a2a61d452af1e2a0e1193de2673e92ae193864a79ba01672152af7899cfa18c9e05490c30640b521b89b8a7a88051e7176a785471c18e6a651af1b8a23946ae186aa04d0b187a9863429b8d468ea1e877504f290a33d3c5ce2e3c58e9140ae5860b942eb0a982e9400c8d289b4ff76e09cde75384a66ed4fe32f0897a33a4f8309e98ca1a04f6b1228c1e121831e2a54f634159bfa3d8878a1e897813d8e96a5d94e6f1f0883d385e3463804cf79bb9f627e64cdf1fd9499303c58a02d894a2f9c13a06f479725289811a9c0e63eea651199caf69a2433f2aba73d0adca0a058c0c60cf40d36cf9b2a1c49b31013ca76a6c804e19980d2a7a8279034c796013a11a3ca8f8205887da19982b60348be638f8e2e3918a761dd86a63038d2a5f683565794c0f29d877635f8c0e08f9c99303d5e653fa4faa68835656147973e086660ad80d238b899e34e824a09eab8e35f9c991a9c9ea81e45ef38f8e4283ca519058c04e05885ee1f4aadd17bc666058804e0ad85ee469a11a39b45ef1998162a50838e2c1839a01382b60348be638f8e2e17b899e1a7cd86a9345ef17b8eea1a7a9ea471469f0e6823e719a5764ab45ef0c18aa617b823e0e3839a3caaa2e71145ef46891aa471878aa4aaa75058c6663da827a3e0804e2f982b60348a7630385ee0d58162561a4faa6c95e5058ca760928162897869e56241630928d3a385816117bc3561f48e2e3ca85ee35f86a60929546579879634aa4d91a9c6a655195e61e58d2a72846a734e86a672f87963c19549303c6663da8f8201382b62f980d23d88c0e84685ee53f9502092869d303c04e3d886663da827a3e08cf60ad80d238f8e2e08f8f2a84685ee86697d635f9cbe7188f063348cde4909cb272a8b523034f631998f6a09e8f8201382b62f98e4638f861e38ba11aae38f613e0c04e846866601382b60348a763fd8fe23c18f813fdc6660138be60ad80d23ca8a765588356a6ca5765d5a34e5d44fe30d58fe13e0e25e5594ebf2a494e533dcf82199804e0ad80d22f98e3e3908e2e3918ff63af87d218785de1218cf676190022d09702111971d400de1640a85ea7a98c3249b4cf73918e4201385de38f861e19982b60348e2e4f6900240a8cf630ca702782502b8098c462da8641400ca762d08fe13fdcff63ca804d3fdc83e) (ReplayFast.packedGroup 6 0x7198762a3b93fe20b903a40f9042402901e3e38ffa2318296a2d947977fc6a2359894e0dd9432264944e1d89b025055d9b1d89b01758c6ea1bf957d756e9024cd5c3772483266f7494f0dd894e70d5c733458d2a0fd9399253e5762aa898e2648dca206894e3cf5a972aa8a2a14084f204b9109631cd0626c583f7bc91095f4cece71ca00e06f56332a9a05e850979d517d45e0d787724e5545fa64939d514c6ea1bd94052d6cb5aa154f8b517944a5148f8a41c50c3818a2113e2caaa28a896e2314d670a9a1b5264c3762644c7b56a956693995f131cd8c65cd818e5f4475b8628759253c3162534aef2d68be1264c0be522485f0ab87fa60b429f31c829d216c90a95784f51c7c85a217963117bc5ee31e459760fa73502fc35e0dd83724d480be4eb859695d8eea2aaa9b23598c560dd881a1c78992294880e8a590c2aba9e6a31993e64faa4e64f849938248376165871e35994164fd8f8a50c471f2aaa9b252445970dd9d2650ca06e2aaa9b2ac88aee359a5763ba9d267568e1a0a9a77e315871e2649126345a0a27e6a6ee6a5a7a609688563098596a4e9d6205b9d878ec8981758c74a17480f26cea68613e5d5b2a99422510945e1b683061d885eaa9d8d167e6a0fa77f40bf02f8a5d73bc76278958cf3c8ab89490caa6490586b3c88da628fa60273b4d672938d6609a986a0b9a2526335d4f1d1a4d61d45d2b713a98d294c2a62aaa77e315ab1e2638a3e36b985ea06a0ce89a9f6a0968a52236a3a622baa3a1b35d270a9985ea069df971cea1e7c949932a9a0a91d6c3161fb875a26458cf97c8e0960fc25a099a355576c98ea479fc108dc04a096823550ddfbe311465b0dc865902fc37602f948945ee0c28a7515f5768681455c3764ee513b09883ca19f50c31e0877a4f94a530a9a3b20f58a52012507b284a41902fe06e02f4f972679c713e2c7823c085ba7d086da81a4ef7037a33d2adc07e79548d715d842d163c23a35540bf2ad88d62a889861638ef6a3b871a3e28f960dd8e221db8f022ae830628f881a46291924ff8c668fa912644b835e3e3a1864248fea4ee87261c8890e0a98442179a0deab9a33e08e880e01f832a36b814e1b383d202f8552060834241ea1393e5c37652a4f8b0dd94593bdc58e2ad88d61c683762bbd4aa516918a4648aee50f9dfa7144aef3c091924628a3e939941e0d793ba82682a61d29caa9cb458f0dd9d4e3c38ab628f88d61639d2a513835e2bb8ef6449a3ea4fd4ef789a82ae36b876e861a0a2aa090c21798d161b3841a3824aef74a8a3e206880e4eba29689b82a6460917aa81458f74a858ea06a6c677e9c35163dd2a7538ab60d7858e4eb4a53294a4b1163c2a644e876e3bd8f0e2a8899e1d2a09a03f8aee3e2983e50191560a0a086ab9830e44991360d0a186412856a163aa8220b86927494f8b08e82a61d280f203f83060958f964498f8ea48876e0c18e1a3c3a18682887266a5a95e1108c2616585d213e4aef44e876e3bda09a08e82a61d280f203f83063c38aa226785ae1708aee165832a0538f8a5018282792a0860c391260d0a0a2160a7c26a54f8b0a983b20958f8a4498f971c798ce456915e8ed94353e2c76e0c18e1a861a0a21c9a2566a54aef3868f0e3e28f962bb513b5099162459913a502835e4e882a6a3a874aab280f28ac5d530dc93492adcab60dd948d53fc976318a71e53f5c530d793b9576e20619f4d8b174a8112adc6a275383762ad8d8a5769d521e08ef671455db756899e5765d5b0d7939e44e9399362e05a1d78ef65054ab73868f0e36282ae824860282e87e27548ab6449835e82890c29e98d1682d9391754c35e4e54d8b70da76628fab22816a7160a9a09a8cf826275491268288d89754c71e2ad93e5362ce1a3c390c26a5a7a63458c2636283b282d873278084fd362c1824f197ea450914623c871e31983d644b93d241d896e3625d4f235aa79752c3b2119a41174bc36e52a5d2b0dc9351446c3760dc935d2bbe0c24468aee3aa4ef73bd8aa234ea08e9065ce72b18a95737e09253e5ccb91c89ad235c8d60dd9489618c3066185cbf290a6c20ab8dbe9d68802ab95a0b30c9a0972ed1123f984c172ac262ac05ca316e85ca4fe5c7f2d988fd71cc24a5e45c672018a4694186766054a472018a4606d8a060d35a276899dc5718dfda30ea179716dc168439d49714c35e4e648d723586a1283cf222835c4f322867683c48d72359c470dd9c370d793ad235cf222938da60a99fc6a96a20229b8a0a235a2e1707e1168d4459f110859d434e3be0704e27201982d294ca860d0493729e8341196c376196471b0dc83764d646a30dc83764d4465b0d79335113cd5e8df43d78ec81ae012429f06389350a5c3061dc85ea7c3a15e19690d21a8871a0a5829e2948e2638a8b4a0f5844e0ca80668a04f572238f552fbcbee13c5c1b0eca4566fee56213c51ab46a91256ede08a8fa5ba729ea73d6e7ca8a2a39f396e3c012ac45b873ca87c6))) (q (q (ReplayFast.packedGroup 6 0x26b89aa2fe894d048c6a229082a602f8aae2b4896a04f8a5e196837619889221418aa22648a162618efe2ae944e0c18e229c9876e447912644a91362ef8bb68619092427904a1cb87262148bfa048a3da9d08d1a42d8459248caa22648a162618efe2ae89420c18e229c9876e449912e3e3a1867d1909243387262fe89221cb82ee08e89ae0ca89aa253cd1a34b8dda01a882a2bc8c5e33a49233648efe248aace4fc4943ab39449198c376196813e02f86a22978aa226489862ab8a422b4896a0a98d923bf8aba198aa0e2f0894225386ea0bb823a4ae8d1a34b89de0c18e229c9876e449912a86190928db872e1c98bfa0488891277d1664589dfa509494f264865a0dd8d923bfa14e439a0c29c9944d250ca424a0914a34793e122beace63c46c71feaade24b465b0c580be38e813e1988aae1a882a69c5ab220dd899229088ae196a69e1b1465b504a73e19648af2ab8ad225aaa0e4fd46c702f8aae62c8a423478ad1196d1a2864459725b8bc222b437302f85961b1a21a0dd865a250837202fa65e4cd465b02fa04219649432508376264813e29780be0dc8a164cfa8ce4d187663c48dc6345a9e5250c376754492fa729312ab9471b1d7a9c91b1c0be4468a422ab86620dd86c5165c0be2ab86620dd8596290a21a1b1cad250893be466919634745970dc837602f865a499935d02fc35e02f458f867a8c9040ca163499cc902fc596163915604080be3a7881a3cf8a42198aa5a0dd941e464918a34745971c6858f264810204f8a5e1b1881e86541030d78376040858e165866250794aa464918a4ee82a6a3a8e25165c9920dd8102165858e52a945a4ee93fea3b87660a989463c4943e36586ea20b9042427a14eab39479165c35e16381020dd94aa87897c9163c71a040c35e04043f725ba88d040c9923c285960dd8662253ab2a2508a4204083f63ab858d0fdcdbe1ff82aea4d8a429b09df9040c99219893ae1418f0a3498a16201a1e2277a9ca941867606a81020fd910e4278dea45697c25014103290a26e29e8ad20a9940a24b82620408981250eb2a25385960dc89920dd89429f39335250cf0a4cd9346250930e1ba8df230c9339253c9923c28596aca8de62538f562908946163c58e5e24f571658376aca8de62538dbe0dc89923c28d264cd933e4d282be200876649085e61b2494f2648f0a3498a162538f56415976e3718d961ba8ffa16e97253d5ca422648aa23e289923c299363d5a1a93e2ca423c28d2636586ea8758f5708ea075253c9920dc894e16e8f55253c94e54c4f570dc899255f8f0a3498a1636586ea3718ffa1dc9535250d3462509349379eb2a16583720dd86623799cde8788eaf87a974d379c9920dc8de68788f0a3498a164e5939e5178ead379cf0a3498a163794eaf16e8dc5379d3464cf8772a338dc5163c58e86a4dc71ba9f6e37a4b0b25d8bc23d5494f54d894336586ea3fe46630d789921bd813e0dd89423c48a5e2858aa20928d32401866237982960e785e62f08d9625383722c2a21a91da44251f4b0b2ab862e09e8b0a54294f63c6a2612c2cb0a810935d2c2d4423c6aa31253c99202f813e297862e35f8d321bd9e3d250c9921bd813e3bf8d920a58a5d24dc936880459704f8a5d0a5caa2092aad104fc37604f82961a889be505413f0d789922508efe1a88376165813e0c18d72910943104fc37604f944d165c37626489423648efe1bd86a228a8aaa2488c5625a894e0c18d729c9912a23193aa2aa82a69dfa29250b917645c85964fc494f0dd813e5e289922508d923bf86f6248813e1a88aaa0a9a77e8a4825a315896a3bf8e9e28a8aaa459944a4588f8a24b88c68ec83d61d7912a01283423ab88a62a3a60524bd166458982e4fa492316e93221e0a06922bcc6233a90c641ba0c224b413f711829638e86a228a8aaa26380be72b82a60c5a092816a716878a77e2a58c56033c93e04f89222638b0a2c88b1a3718a0a03388ae89949430a58a2a855ab290a5c0be95d881a3cf9dfe2aa82960aba77e61b89420dd918a71482ae251880260b494395d82960dd899202f881aa4089421bd9dfe86e8f3e72f9399250e5763ba829625383762aa9dfe2508992a409c724e8878e2f0a4424ea5dff19689430a582be95d8c5628a898e02f881a3cfa32a2008dbe25c83120d38a0a25080cea3481bd756c09205b4ffb2a78ff9728dca2a3c4d733888d71294e09229446c71b189910fdca9e0fd5b7b285a45d6c0cf266de48273c68825514c05a8a34f332d58f31485c6729f5518f024a1f502fcdca02f518715ca1a140fc046a7e4893214889140ee9268b54f4f3698f4d3fecf0a90f4df32a78df135cc7924854bbb3c18bb90fdcf0aa3942970a5894e0dd8c562aa8a2a264a2ae0d793ba4e887626c083724e69d5a0fd826a35ca8fa29942971a882a60dd89920a5a1b6514429725383762aa86a20a9a77e2648dca95d8eea315896a28a881a3cf8d6677f943e4629186463945a5078d96) (ReplayFast.packedGroup 6 0x1f5a4c606da555323cc7a93991ae287a306566a73e568459f1f5a50657d959256c956e57c8aa60c18e1e17aa4620a586e204f910629791022748a1e2aa8fce402901e1ab95d68e1a7e21ca83d29cf8c8e1674def2648dee1cb4df702f98fd37cc0be4af92a6939929537bc0be379cdea37998fd37ac0be6514de702fa4e66604dc7939994d343caa6817494f02f894d264c992a76ab221814a5388f97ad264c4662649b9e1efa5321d18a5253a950a367a25e53994ea540a53e0a58a5d294e4f2343499302f9576572955e57394f22a98e1a1fba25a941818206d95be29295c234e89928174a4b2a98aaa3158fce25a8d16817a33a44049938229325116e882570430f1168a4a0c389922948d2eaa397465d6971e5d797561e68921294c0be63b974a6439912613879a294990a198a88291a49932648d2eaa397ce37197de5ce979a1e693ba43ca4425ef4dc7aa397c62a9a72208e8a428d882ae34a89ae04096321d78a5e440910e315825a830896aa1092d6104841a102810a31997264e5972e0e281fe2f0a0124179cd934bc2ae1f390e2617986e40f49930ab8a4202f89925e0972a5ed97ba204879a26b97b2aa98dae17986d21939242103a249264c0be2648a5234b999267a98a2388879a3a991267d1a1eea2099e134bca522648d2e3714a530ab80be36b8a5289aa0ceaa5807e58982261b38412102816ea0faac5371c0be627998e1e689cea2099dd273e41a4aa89ce45e910134bcdca26b875e163499302f99f2665a87e26499ee29499e68258a1291099bd264c0be67c8dca04f9116422a1eea2099e50c3ca4a02f8d2e55794e654b955a55b956a835879a29e830e89795662648de61984d2f29286a234b950654294e253b949a540a1463459bb658c4d2f83582be1f38a7a0c4830e0d3a25e34b8dc656b954e57b8e221e68ea64499f4687b8a5e315935aaba8c6616f85de7734dc78978aa637195aa552a3ea449a0a281792aa379cd163f38a5d371caa68978d2a8179102445a0c242292d687b8a5e28a89c23f3a55a9f88492319953634d85de55083d69cf9a862164d2f8358a7a89782be1f3834e0c395f647691d656c95f204f9116422a1ee2978a2a3f39f961778ee61b280ca37d9ab643b4a4b21489431eea669214e092181c0be5e9445b11686062928852205894234b8dc682c9775371c8522508d2e8f2974e9398dc65e64d2f8f289225de975a93989ae5e649435f9977e5cf975e5e78aa69228306a9d8d2a34e89425f8485334b8852379996a6388aa638699668268f3a827823a4868a5e421875e2348d3a273a6fa90b4de72148d2e3798c6e6464de79398de66698dc79398aa6371a34a297912634ea6f5379c2a61d787a689ba9ca621928249eaa09371e09e668485334b82a62908dcaa17885263888af36482a622b993a61ca40e1e691267d18dc687b8a5d371cc5625a943e16fa48eab3995d22bcaa634a8662817875e440a0c24b58c6649daae5214c2a6214966622b985a50790f2ab3991522bc2a62a98e1a198a34a3458d264498a5e3e3a1868289f9a39a823a30988ae0c187260ca844205385de13e48af502984a43c88ad214cd920a9a4e60a586e22978aaa95d8c569df896a35c945a62285be1e985de2149da935ce4e60a98aa634a8662817875e1e99102a72a50649ea3ae0f5988134bd96e2fed9222fe9a120a98aa63178a5e34e99aa0c185ea40b875e1e2a26ea729282634928aa824c5f8279a0d2fecd960a586e2297a5762ed94aa66c98d616f878a2149e252edcaa634a99aa0c1aa761e298c1292c45a2924af353a950a539a4e653b4a4b292956126ac9aa55c9532555958e277c79a26bcd2a19849ab5588dca939a56e56b95361e98661264d55a8b49569250e09e297460702f8606250894f5d997825eea4e65d24943290880e02fa9ca89b8a7a0bf8a8e0c38ad2343aaea250894e3199e6a1e687a664c494f619987a35c984d250c80e629991265592ae665460702f9596557957693995cd116c606116a72a31b97c65f397ca24897321e9976d248c66234a974d214c832765445b181885211695025398f3a82785ff17f8a5d214c7c299a460702f97a618186a202f872e673a05a1d780be2a98852449a0a28178d16672892263f8d3a29749230a9a7162aaa77e7e68b360968856248a73e0f58b0633d4923315a93a2604853386a34a3aa8c66619472f02f99d11a8c0be56e46073728606816875ea2080be6b899061968662678990e0a59951198caa64d0465b02f9ae2644995667982971b88295116d50653a950a539845a538460702f95ca557953a55d95ce116caa634a87a69bea349114cd961ba8ded0ddc256181a2890dcd5e63ec435f38a84521c9413f2a9a1c502fc35e02f41232a88a5d02fc37202f83764eb40bf196813e02f86a22978aa22648a162618aae2908ad225a82a63bf8aba0dd866224881221ba82ee277823a0c18e229c9876e449912e3e3a1867d19092433832a1cb8726)) (q (ReplayFast.packedGroup 6 0x3648aa202f824a87b8d320a5907e4ae99328308bc234d86c906ac0be4be92fe77e8659033e49e02f80ce4bb998e4ba99ee642859e37140cf0a98aae9dfa49e02fa13603386ae1c681aa1b2a4e6640833e63e46cb652833e65046af0a9a77e02f8de624986761feaade21740cf0a9a77e2908ad225a80ce02f98fe02f86ae06ac7fa9cda50606d81aa19d92e2acc46af364a85e37c982e1d786ae0c18e2289f912644aa186427845a1c846af02f9981033cd9231886ae2238a5902ce49e395926202f80b25ca974a5ee97b236480ce5e0894e0c18e221e6a40e449912a861909e1c8845a1b240cf92780be5ee97b236480ce5eb8aa20928d320a592ba5d98bc21b2c2aeab397a1033c0be92797ba5ec8d9248b92365ca8a422ab8ad225a80ce5ea833e5e893a62878bc243ca42a1e990ca5d9909e0ab8d122418de27c5a94d033d72a5ee8c6603393a51abcd922ae8bc241c888e8db40cf249818e0708c9a70a40b392780be03386ae1b28a5e6728aa29278a4202f8d9202c984e0928d324ae8bc28cf810a62440b3364a49e2ab8e5602f80b2214879a8fa91267d1a1ee640833e1da48532a880be63b871a0928d32211cbc24ae40b302f80b28fa91267d1a1ee63f476b50390f263e40b336480be63b829602c99311b2e49e02f86ca67246d302f99c91b2c0ce1aba49e02f86ca6258aae9278e5602f86d202c876a0cf99b51dae44266e471b661833e65f40b32908ad225a868e02f99820c18e221e6a3ea449912e8618fea433835e5188c6616f818e471a42a53f855202c8bbe30d90be89d46d30a9a77e2908ad225a88b21b4876a8eca292096871a1e6a48e43c914e45aa5828cf471b0a992c24af94460f5871a43c476b661879a43c94651b4cbc22879072223a22e3bd88cd1b2c2a6290880ea178df2ab946af927a135033ca422ab8ad225a89b692780be38ea05a0c5a716824818247c86ae0338a5e1b2989e6538c667d09aca44b8a9624f9076243893267546cb060875e25a80be36486ca319a42e6b2912644b8a9624f9f4641d890e87b893264046cb02f984e0a59865033e05a2908aae2b4a716824831638e987e0a980cd1abe0929c5831638e8aae61fa05a2908ad20a9a49e02f99ee19680cf263a77e0339845197c6a215fcf369fe445b287a14e2f0863a378430f0c3983602f982211685061978f3a15fa5768808a7a23c90021b4465f60d86ae23c88b219797165c086ca5c6465f02f9822ac88d2e176865d1abc0be608952654a94de54487d623ca50628791ae545a0921ab445b0c3983602f98225fa845a3ce857e95d88f21b48a5e9ca88463138a127a9a41a64746d35c0971a41e971115fc0be608952a544a09e23c907a297445b60d845a1b4876a5c597025c6857e26b476b02f982223c983634b876a2978a12211a41a5fe96668b497ed211c0be6088d2e2fe980d1dac0be6088d2e23c876a5fe97fe4f0966643c476b02f982234b8a420a9a85e60d876a211a4e622b9809211cc5625a8aaa0a9a77e6068d72600476b02f98226038bb631746d3549951a54a89de544445b02f9822116a72a23c97165c0971a22c86cb2878d92386970a681445b549952a537951226ba0921e995150c3c45a0c346af1f597d9167c7fa0a9a19e9df885d116c59e1ab845a1b285d63ceab951b2cdae02f86ca53c97825d297b65ee82ae1b497ae273875e5b746d30ab80be5e08dae28f9f6a222a26a8338c5603788da25a97a25f5a6aa1d785e6805aa829bb8e0a40988622eca22e23246cb36b80be0af87fa7499596572955e573934e1b295c209e86f234e838a07f81ce1b49c5e1599c051b2c0be74987fa9cda50606081b629295bd116e7ea116458f9cd81b619d87ca941a19e34b82be1758a2a9568fce60b9f961b2a84236d857a9528859116c0be11694f25e0974a5ed97b2290813e445908a87b8a51116c0be11692f64bc9dfa572445b1fe858e02f959655795c604f9116422a1ee11646af16787e21ab8852175a9a91abc59ea7687e202fa0925d297b65ee97b23868d9234a8d0e440a0c23a88c5a17483ea9eb459f141899237b85d6167865e3cea09e2118122297875e23486ae5d3876a5de89ce5d8476b939979a3868d3a90ca3491abd79e5f9977e618975d197c65e24b86ae5d097565d696ba24846af1ab977a5dd97623868d9204f9102445a0c2422a1ee2978aaa8c197729cf976a1caca1e2f09a051abcd9e939979a5e58aa63868d2a0a591ae3998a5e28791022aa9786830a73e5e38ea1197c50624b979e5f9977e492924e5d797e20c18e1e17a813e2a986e23658d2a440910e441878e402901e2628ffe27289d2271872a19786ae29a8b3a2e0876924bc50667187d606da73224b4af334e8d32685459f2bc87d6a6a8c7a1678c8e2a98e1a23b8a5e285a16a9069102555a44a5564c7b31e9589323d5ae563a4e655a48ef1f5a5062aa8fce34588ee3868d0e440a0c23a88c5a3898e2a8218c8e5564e2b562a3065604e27) (ReplayFast.packedGroup 5 0x17fcaa69278bfa65d993e510987630c8cae171815a1119cb9131c72e28a8aaa0be849657c95b24d7a16205695f634a813e0e2911208e8fe630c85c67e68fd6131a7e2341863e8099e090bec72e578a72a5f340b302c83560be45d728d98c684142fb02c82fa1b2a49e2d08f36927889d147c98e60f42fb02c86ca22b85d60bea09e2978c6e60d88f2284a41a5fc445b1da8d920a5943d0bec0b217f9836147835a528941e3648942516a792388879e449912a861909e91082fa1169479147c3020d694a2507943e1fe829a1ea86e2a7693fe7d0912a44c85de4048f9e1ac83321479d9517fc0b238685fe23c835a4f593c21c9cd921ca45ff38685fe9c8823a0d689429fa948a232940a4f8a3ea1e791261778725232cd9226b8d2a86b87ae4fa45ff0d685fea76a6a650589ae50e830a51545ff17f87aa52289ae50545ff50e940650a93e5175c6ca175a09e3ce85fe55845d72d086caad9835a1758a5e35f827a092a38e57b95ea72645d72aa8a2a4d5935a26b875e1e787ae1ea934a4cf934617584661d1861694e921695284f1231c2ae36ba362381aa8a88948af524835a02c46cb0d686ad031c0be3db40b302c80c61b28f369c487df0b287dd227e71217f488f02f830d222cc663189899218c36e518485b02f836e4e948530b286fa7bd40c702c80c61b247270c18aa63e3a186828832a1c98e6a0539961031c85203147df297827a1f748530b2a09e09e8f3a8278a5e1f7c24272740c70318a9203187de0db93b91f7c0c61f7a2ca0db93bd1c8c79a43c46df0db949d031c0c6163c36e50540c70b2872260d86de0319d2e1638a5e217836e528458f1f3a19e9cf82be814834e824858e06f97d22278db61dd40c71b782ca74b836e2168aaa9cf943e939945a1f0831648fa13293c92b203184662f946df0db86de52a885229794a2217cd92ab046df0b294aa1b7885b297827a35f834a52846df2aa8a2a315943e528947a25aa4e61b7945a23187c20c5a4f244a92b27d084664ff48531f3a506867a0920b2858e3f394a251693fe3458a261be8e22319a5291fed43e93994591dad97293999ad1c8c36e524a2ca522471b297827a8e446cb1b280b1197ca22367865d1b2c36e1abc0be518465f318888e6a6430f0db946902cc0b20c341ab1f5982d02ce06e395926219780b206a80be92797a506ae49e395926202f9f3e0338a5e06a998e67b990a93986c665341ab39592627cfa49e06a86c692780be63f859f))))) (q (q (ReplayFast.packedGroup 3 0x33c0be5e9849605d8a42a2090c22aa80ce1788d5292aa91e7e940cfac880cd06adfbe312413f04f835a524413f64880b2125872e0be813e3cea09e297824a578aa8e3429e427279e1618e86327ac867a745413f0be872e04f8a5e578a49e35f81aa5f99a1666c8d2e8c4997906ae49e2bc849630c8c4e7a8413f0be872e2aa84c6927986e04f97e64ca82a6438a77e65e81aa2fe413f125a49e2aa8a2a17f97e25e793be34a813e0568c32171838a444823a3f989b27e684c22bf8b1aaeb8442311817696645ff9278aaa61b82a6438a77e17f87d6941982e186838ea1a8641) (ReplayFast.packedGroup 2 0x742863278240cf02c80ce81b84c312580be05d838a3139be2110cc3267340cf02f97a602c813e1a880ce1108a5e02f99ca12581760e28aae88080be63fa9be34c84c26fa85e219e92450e2c0be0e244c3ac886c6167444303380be91a8d7e3cf9eb10e2c15a51842fb7439be61299d7d)) (q (ReplayFast.packedGroup 1 0x12590c217fa59a6eb87ce82482be408834d17fe53e17f8c8e23b89aa31e45ff28a8aaa1f0a2ce48f98426eb40cf1b280cd167cc068d944c7) (ReplayFast.packedGroup 0 0x63f34e95ea57b45ff82785fe171935117fc496313ab4205d94fa))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,10505161318356519),(3,2722085075703178204164),(19,66975412),(21,9293629689696774),(23,7224818159113),(24,14524141822477),(27,39222266389),(33,4186637457917813898),(40,15146926027397),(44,17478939858973),(47,33309),(49,17343110463005),(51,8950048842856984),(52,6697285616432648),(53,8670227170405511),(61,52769415),(64,2310320030668073492),(72,55622173),(79,8949217229290008),(82,15209858668683),(87,12804953034383),(88,13148813598346),(89,11437948347356164),(93,88205),(94,45164173),(95,25682597543),(101,5315868105148994566),(104,3735817413582200452),(105,3735818307338051204),(106,8354393808787610),(112,27694546063),(113,17074569464008),(125,16452322942635),(141,1007656607299790594182276),(155,3843905938710686370),(158,28501422229),(159,14592728181383),(161,2328764198358318148249),(165,2310108438557649437),(167,11760318273576465),(172,41756302),(173,2272848033494599278218),(174,6838846670838916),(177,8670225161075864),(179,38866969),(183,4438520929086411396),(184,7471476963617412),(185,40183944),(186,21380802696),(190,8385584916651053),(194,4512334934207007),(195,8738934540483097),(204,10066995192540174),(207,66428617),(210,8595173534886425),(215,11055254156893722),(220,20138031847945),(221,12599999410835),(226,25781615117),(232,20073078082052),(233,20079522633765),(234,39209687077),(235,20079522630148),(243,15692245060228),(245,1912738515754624294532),(246,20210785996294),(247,20217230548007),(248,20217228447238),(249,20217230544393),(251,13629984676999),(252,8671741968485551),(253,6633810580689687088),(255,8668436842228871),(256,15829952974470),(272,17343106547757),(275,34291970741),(276,6777925768231027255),(277,13150429730447),(278,312561397147574529763919018512),(279,160551),(280,10492234943714826),(286,8812267649719962),(288,12805221734026),(289,16105367754923),(290,16103756617354),(291,16105367230090),(292,16105367754378),(304,33873222173),(305,8315765919871541),(311,16312470165133),(323,10351223251427879),(326,16317441463973),(327,17209453816461),(329,66410540),(330,8385581939973674),(336,10351841726713381),(339,5443132182320927758),(351,66421421),(355,24172837401),(356,16452050296461),(357,4512343262007856),(359,8390198668926665),(371,14519704529477),(373,2328765079341069316756),(379,4620673727438872226),(382,10770410850248210),(383,161304103034363886512766186961432),(385,25811237917),(386,17205419666067),(390,12806297577106),(391,16655125670067),(392,16654588274322),(393,16655125145234),(394,16655125669522),(399,2328764793665724115480),(400,32795871285),(401,8597241712372266),(403,13081708100661),(404,4618242701044285493),(405,1081137647668801314308),(406,1201439906701159356232221),(407,1182883747329690856985),(408,2310320030674353181),(409,62246572),(413,105667),(414,32928516757),(423,1192272524470409933957173),(425,1024624332264245038084),(427,50346512),(432,25549431974),(433,24607800985),(434,50347549),(436,33336389661),(439,4548368741386435097),(444,7472301440264725),(454,2328764795594577570333),(455,62490254),(456,4476740125351441),(457,1182883855774662289949),(458,1182847721355404929565),(465,25550480554),(466,33460399240),(470,1182384329753501452801156),(474,610471478803856503454329373),(477,4548370808364689556),(483,1182847685825552740381),(485,32132927631),(503,9021791976569369),(505,17136296487583),(506,34288006839),(521,66976494),(529,1182775522676794757652),(532,4474338760911514137),(534,13215353813529),(535,2310319750948076057),(536,25786595865),(538,22278551144964),(539,22278554290692),(540,4403868042440053420),(542,30657319109),(543,4115038294068507284),(544,32935873173),(545,31865277069),(546,7261198177066560),(547,17068231506457),(548,1053377462044435694602),(561,2365731645639771383961),(564,25954172462),(565,6732333229885576),(570,10351840919839271),(572,45125676),(575,15970888681608),(577,15902841859734),(578,15147331820165),(580,4548370188807264916),(582,16383070510219),(583,8812271682287243),(589,17613566848142),(592,25953136301),(593,17548074106521),(604,34288004767),(617,11970670340647492),(621,67238553),(622,33461973640),(623,34013014681),(624,4548369020714051736),(629,14539958832373279),(630,65372848),(643,66974437),(646,23380213643801),(651,5660997938939976221),(652,34022468292),(657,34279874207),(663,108628),(664,13080902530100),(665,55937172),(685,3284824957453143173),(691,34426171600),(696,1832616787200527),(697,20493313791503),(698,16246129318413),(699,4475784624112511688),(706,4511925306416657),(717,16797136160921),(720,12389920554525),(726,2291601375426603749526),(731,8918857201852105),(733,24199113351),(743,8424967100011662),(750,13237930111314505),(761,14179610992262),(762,34022458032),(763,1215939407795612054800532),(765,18145167022601),(768,9024756609571544),(771,16452051345033),(772,17350658477780),(775,27291900075),(787,66181804),(789,109264),(796,4474830789428650511),(801,8141842048179854),(806,34154060974),(807,16448965138058),(823,34274632863),(829,32809003720),(830,13238136266059289),(839,3898476967729118873),(843,4546431814634389145),(847,2365749661415635518626),(850,34426185429),(852,16241461893165),(853,29039080084),(857,28635905689),(863,17350658468020),(865,2365731647772771330228),(866,12461758829708),(874,17625667194584),(878,4620675452684843208),(890,25817541661),(893,25817016349),(896,34425137384),(900,16862759955090),(901,4620463727171962018),(914,16449637537418),(918,9023998518163976),(919,2292234987869616190),(920,26130613856364),(923,34410428063),(924,1182847720594383059473),(929,14592735267477),(930,34426185964),(934,199475),(936,13449243308649582),(940,23096999441),(941,13215385813021),(942,34283291289),(943,6344065068055581),(946,34407002261),(947,24199113355),(965,17557489047772),(972,17694792733395),(976,7009925527627107332),(977,7081983121665035268),(978,203559),(979,2356453067808732438178),(980,4475042309858454060),(984,6768205737049151),(985,207625),(986,4511847916955588779),(988,14179611254413),(989,16380783058595),(990,207631),(991,201493),(992,8599577370372740),(993,204565),(996,219933),(997,3248724269231258133),(998,2784589848002070),(999,219935),(1001,201509),(1002,203557),(1006,151305),(1008,199463),(1011,8600133710196882),(1012,199467),(1013,2328765853883132373140),(1016,6633810580956536849),(1018,217903),(1019,8601641914812469),(1020,43517250069),(1021,8315629300946989),(1022,2256065243031828024),(1023,215861),(1026,211767),(1027,4472477100292633),(1029,4512334934207001),(1030,204601),(1031,211771),(1032,12805624387215),(1034,6836921314649226),(1036,204607),(1037,208745),(1038,2309344500429298928772),(1041,1182467938349742845999),(1042,222017),(1043,41759368),(1044,201541),(1046,34410428079),(1048,1182540840989068910600),(1049,17350247147173),(1050,7732335187937758230),(1053,217935),(1056,8744182524436),(1058,219989),(1059,16448964613799),(1060,7516303143849202714),(1061,7083676930625537058),(1062,14680282805364274),(1063,215929),(1064,14661582138504),(1065,16448427742887),(1066,26737793322511),(1067,7155734524663464994),(1068,13150431041165),(1070,12530075127439),(1072,28635650213),(1075,217969),(1076,1206439822641313962605711),(1077,66976469),(1078,3447165995216348298),(1079,25809665553),(1080,13357530562201),(1084,4476740126137873),(1086,6838365632402564),(1087,8670227165942407),(1090,15147331820170),(1095,1182883750150548782136),(1096,17143959761079),(1102,12462161474181),(1111,6131276118674681941),(1121,16452052925583),(1123,31327619725),(1130,13484212781605917),(1132,4402843837669613621),(1135,6697835918612127),(1138,25546276491),(1139,34426181787),(1140,17350253193396),(1143,8811238468959898),(1145,7085345988234373),(1147,6697835649908356),(1157,17350658451109),(1158,34409627289),(1160,23123008137),(1167,25953123982),(1168,2310249035521090589),(1174,45111327),(1175,26217609837),(1176,45152300),(1177,34291938975),(1178,9023159384969784),(1179,12530070088748),(1183,8880641364999695),(1185,1182883749941030953486),(1188,43508599333),(1192,6768205724679711),(1196,3429327725530789010),(1197,15966583992455),(1198,1182775522678407211540),(1201,4186390615815434372),(1202,54105771),(1203,34142510222),(1209,66974398),(1216,13491065852421),(1217,34022454965),(1218,33885083301),(1227,17557481424577),(1270,45154860),(1293,4547982818198247578),(1300,20080191621641),(1319,8883532698020368),(1347,6133920911614488),(1352,34155126446),(1359,20081805642249),(1361,17616384369796),(1364,2254688321185071297069),(1377,8953285659693742),(1383,26267917808207),(1385,28635902600),(1396,14595412521561),(1398,8882777867004570),(1408,13288005790361),(1413,16867599420053),(1416,3897666902537876116),(1417,28501420683),(1419,2365440911111895673381),(1421,60907683),(1429,17471670336013),(1437,6556686113396389),(1449,9024334608812681),(1468,2310319541298420253),(1474,4474619545753245726),(1480,16174089332370),(1492,6556273527832214),(1508,3825397648589872149),(1533,25953132195),(1541,3501490389229839492),(1545,16449771231375),(1546,45122092),(1553,17419637986458),(1556,5992757277250575),(1557,4582918419585228352),(1562,17556949555933),(1563,17350650070681),(1578,15146924716692),(1579,16241463466029),(1580,17415606728351),(1581,33476150936),(1582,13449243297348667),(1583,34290366111),(1586,14592593963652),(1587,34290888367),(1590,12255728003632),(1591,3465180459479367737),(1593,2328763740058706799668),(1594,45172365),(1601,4547100729602796096),(1607,17341512473140),(1634,9019315931119661),(1639,2310319816176327197),(1654,51216413),(1661,54104145),(1664,25952084127),(1665,605618033333971493874205),(1666,17350625647149),(1670,16105367230093),(1671,4620602807860418189),(1672,16241455558701),(1673,9019316736426029),(1686,11699656905258),(1687,2309344394257040477316),(1688,8953906156915894),(1691,14592733424269),(1693,4403688262599757877),(1694,9023439905030189),(1695,25953132703),(1696,7436158243466800),(1697,4548370464767316148),(1699,8811239546902170),(1701,16246431111844),(1704,16386971772592),(1706,2310320028923227679),(1708,8883535525286068),(1710,25953136304),(1716,7755020648674987),(1717,2328260535444777027724),(1718,8319476780027949),(1721,66429121),(1722,34426185931),(1726,6202088480580111),(1728,17556941144751),(1731,3175539957498389006),(1734,16237696440345),(1736,20079520533001),(1740,27296102066),(1742,23667754636),(1750,14592593963661),(1751,20081804331529),(1756,13491068016645),(1758,4477021452532792),(1760,17620019797663),(1761,34276210352),(1763,72327),(1769,54366875),(1777,99905),(1779,34288006815),(1790,8315629703600772),(1798,8316799011609220),(1799,2365785690349556040866),(1805,15962819579933),(1807,4294759099380866698),(1808,8315765930383413),(1811,8988677133917858),(1814,8385998039310383),(1816,1211282345517047767194274),(1817,17546997218948),(1819,17350658480852),(1822,33885086373),(1823,8354669894144648),(1824,4620673727438085794),(1832,17068245708849),(1833,7755020111804075),(1834,14867740568709),(1839,34273574553),(1840,22860613667),(1844,1025255083533475255302),(1845,16241463478317),(1849,9059591736628378),(1851,13065440227383),(1852,4421952740031300779),(1853,3717099120802468998),(1862,17626462249135),(1866,4602343636215881378),(1872,9023577350799407),(1873,4476740126924305),(1874,12874881522316),(1875,4512127327263090858),(1878,51714698),(1880,12527377613369),(1889,14389255941259),(1890,2291546626202195792006),(1894,4406370307436085),(1897,17626462248621),(1906,23395378831),(1913,605618033333973108701272),(1914,34007774879),(1920,37558921),(1926,17066630901812),(1938,49897537),(1939,16929599868057),(1941,6415673745019014),(1957,16799558127732),(1962,40704644),(1967,4295746327951757392),(1971,9023998812868724),(1972,17075369240229),(1973,32792193077),(1974,20217227660815),(1977,6556824359491749),(1978,39131786),(1979,16654588274325),(1981,4474338760936452153),(1982,31736307823),(1984,4403895599917593),(1985,15969948371097),(1986,11980181675654),(1988,25550470806),(1989,4566173758381447842),(1990,17075374771400),(1992,15763784161958),(1994,17418838718651),(1995,15208243308574),(1996,17626474052795),(1997,31998186126),(2000,26268053302831),(2001,213845),(2002,27017948296),(2003,13833189533832),(2004,1792762621681473227908),(2005,8847113526539938),(2006,2125489689979423114394),(2007,17271987721866),(2009,16454879108267),(2010,33073499286),(2012,4548370188807260308),(2013,8741556647447688),(2014,20217631100425),(2015,16861283309733),(2016,27295045803),(2017,23126901292),(2018,23128775306),(2019,23799863946),(2020,13081847360166),(2021,16861283575442),(2022,64072340),(2023,4620463863257198246),(2024,2272252536481805576840),(2026,55675557),(2027,28506688165),(2028,52529829),(2029,201515),(2031,16318114931866),(2033,17556939292313),(2034,9058839049895598),(2035,8283473964521114),(2036,26218151055),(2038,17626478013678),(2041,6838640511356036),(2042,16862759970453),(2043,16933632445590),(2044,8811239545853579),(2045,27295046827),(2046,12389946041485),(2047,151333),(2048,16104159270543),(2050,8811239537973892),(2053,32932193941),(2054,34291936943),(2055,16934037429895),(2056,12393570708100),(2057,17350253728940),(2058,33885115625),(2060,31869461163),(2061,31871062700),(2062,23130348164),(2063,23124581002),(2064,34291936927),(2065,34426681015),(2066,17486885510315),(2069,17625670871253),(2070,25550470809),(2072,26488166565),(2075,129785),(2076,3897948924718953110),(2079,34154072750),(2080,34290893499),(2081,26268053304887),(2084,49114783),(2086,33461973652),(2087,65383105),(2088,213885),(2089,8177645703238280),(2093,32796665005),(2095,8883537142196396),(2096,211839),(2097,16309915047562),(2098,4477021452532756),(2101,25952075418),(2103,33460399252),(2106,13081847360170),(2107,4494221511301360290),(2109,34426189044),(2110,12806297577109),(2111,32140284588),(2112,16797136956100),(2114,17556546614943),(2116,34289608370),(2118,66945695),(2119,17626207205563),(2120,8777913827689634),(2121,21380013195),(2122,1792258112351079304324),(2123,34022468244),(2124,25953123990),(2125,66683006),(2127,16930540707478),(2128,13378874294433309),(2130,2309813013807095421572),(2131,13238136269738552),(2132,67238616),(2133,66976472),(2134,14519709495833),(2136,66433217),(2137,17626469597855),(2138,6849983639571445845),(2139,14521590422153),(2140,34291969214),(2141,28367202957),(2142,8989020060222626),(2144,23122482313),(2145,213819),(2146,6836922120737924),(2147,18149596207625),(2153,11971292707437081),(2154,2310249382205471252),(2156,34291942078),(2157,28635902614),(2158,28636441241),(2159,34291942071),(2163,17419644021429),(2164,6803458964674719),(2165,1182775522676794748948),(2166,16455825729186),(2168,34274623129),(2169,17626477228734),(2172,196465),(2173,31327619716),(2175,40184968),(2176,67221657),(2178,32796664995),(2179,20218437193225),(2180,28639844517),(2181,8985302888442540),(2182,66976409),(2183,17419508744885),(2184,460276575888292072804394122),(2188,8918925657080994),(2189,20217631886863),(2193,55390856),(2195,8670227180917398),(2198,25144671886),(2199,65386689),(2200,67221705),(2204,6732608645453995),(2206,34291938999),(2207,13449243308358715),(2209,17626478009534),(2210,23932512403),(2211,20080191621636),(2212,28640880772),(2213,4582425151189889678),(2214,55413413),(2215,13449243309435966),(2216,26267918594622),(2218,34422234825),(2221,8883537141147848),(2223,13764335571590),(2224,1182883855701106245145),(2230,31192879769),(2231,33468276383),(2234,4546395797679268369),(2235,13449243309436014),(2237,17626476151483),(2239,13768094460553),(2240,17626476148383),(2242,12185803234954),(2243,13770376155782),(2244,4263158111562269),(2245,57778377),(2246,23123008132),(2251,15973575925449),(2252,8176541885345924),(2253,32140282028),(2256,64828040),(2257,8777570231616674),(2259,2310249382205471257),(2260,17626477228782),(2261,3500961729889246852),(2263,16454879106703),(2264,29039080072),(2266,17075374756039),(2268,8706511870202504),(2270,4584540965113787572),(2271,66974452),(2272,17625661935813),(2273,17350658477748),(2274,8883537141141684),(2275,8595174071757341),(2278,40184980),(2279,29043798678),(2282,28640897689),(2284,27824827531),(2286,31862131332),(2287,4602202692574348450),(2288,17625670856905),(2290,6556823548657215),(2293,8530729728574626),(2295,15692245060237),(2297,2365785584796439774370),(2298,26268053304879),(2300,2365785690005681306786),(2303,4548370807282558100),(2304,9023440718200877),(2305,1211263484088794374298274),(2306,16103756617357),(2311,34426180325),(2312,8953285656796296),(2313,3500820990655270020),(2314,6633810992469925393),(2317,13764332950150),(2320,52784793),(2323,2310319753499799065),(2324,2310319747458951702),(2325,16243748067980),(2326,8738115030151220),(2329,8949358701638263),(2330,4548368743013608000),(2331,33855389209),(2333,17479206497808),(2334,31856872077),(2335,16042699105430),(2336,30657317525),(2337,17626206951644),(2340,33885114028),(2341,1893415378917018118),(2342,16860476164740),(2343,66421401),(2344,8742591614003380),(2345,12528190827145),(2346,12117487982637),(2352,63822508),(2354,17488603836944),(2355,17479206497820),(2359,13081846046381),(2360,37033097),(2362,39132813),(2366,4406369501080095),(2367,20148247366148),(2369,49888915),(2370,605618014297158561328693),(2371,17075375286452),(2372,25550470798),(2373,14179603651206),(2375,17074032593096),(2376,3898511326529268870),(2377,27694538381),(2382,4403268670215775896),(2383,4548368810390939288),(2384,1211263844870033907473058),(2385,16796187963538),(2387,8883537142180019),(2388,14821433013735992),(2390,2328765079551657199256),(2391,15147331832453),(2393,37558916),(2394,51715725),(2396,8953906156130998),(2397,131285),(2400,3500503712829870724),(2402,16448965138603),(2403,16448965925035),(2405,6694659355858444),(2406,16240656586797),(2407,12514204334605),(2408,7330466070831149),(2409,9018900389845541),(2410,17611008299532),(2411,8316591367289901),(2412,51206285),(2413,28494080647),(2414,28494080651),(2415,8317816213362189),(2416,8601641915345572),(2417,7330053753970733),(2418,6274522591290413),(2419,16654588274315),(2420,8174891000975405),(2421,16447354001037),(2422,34426178245),(2423,17416687291012),(2425,16447756654218),(2426,44911245),(2427,62215845),(2429,4259643996797228708),(2430,18151609473545),(2431,3500503850672786564),(2432,9024343484254936),(2435,16860746704530),(2437,6768202503454263),(2438,32123213455),(2439,28103232137),(2441,31856088719),(2442,16103487917711),(2443,17625670865049),(2444,20073078082061),(2446,20218436406790),(2447,9292593391471620),(2448,39489129999),(2451,2346201817042747686455),(2452,20218436406793),(2453,4866107376249082886),(2454,8949636802314815),(2456,2003120250418372100),(2458,50691245),(2459,3717733458185305615),(2460,2346201810574659575327),(2463,25952084143),(2467,1299467442984063494),(2468,10313970974198788),(2469,12805221734029),(2470,3356741605425482884),(2475,45161095),(2477,16379169266741),(2478,17625670312613),(2479,15968870161032),(2483,17626205108411),(2484,4259643996797229732),(2488,8883533780453017),(2489,16386944719977),(2490,99871),(2491,64072388),(2492,4294230028402379918),(2495,33874073709),(2497,16799270754357),(2498,17626208524469),(2499,17419509793461),(2500,66431681),(2501,25140474510),(2502,4548369845209876628),(2504,48050836),(2506,25953123993),(2508,8951012270366371),(2509,24607800974),(2510,8949346196026908),(2511,57777865),(2513,23396695183),(2514,25144671894),(2516,34273582745),(2517,8598479468276272),(2519,6977933679333511),(2520,28360124552),(2521,25146241683),(2523,8316592448919611),(2525,23395376773),(2526,13414058129674296),(2527,15146913442949),(2528,32809249428),(2530,8883537143490725),(2531,31865277077),(2533,66945723),(2535,29175148198),(2536,17626474054331),(2537,13378874295999005),(2538,917867170981200108528772),(2540,16933634019990),(2541,17626478008540),(2542,16383071558791),(2543,17350658479828),(2545,16310720350852),(2546,16311526185131),(2547,34273582751),(2548,66184941),(2550,17626474052791),(2551,17350658480820),(2552,17350658479796),(2553,15971962423431),(2554,25952083629),(2555,66181863),(2556,17350656381640),(2557,33885112491),(2560,50691247),(2561,8742587439597704),(2562,29173310630),(2563,17557485631681),(2565,16311525660298),(2566,33468270233),(2567,100032),(2570,62216355),(2571,16655125145237),(2572,11978432912006),(2573,16310720350869),(2574,32945562283),(2577,11978432910473),(2578,8175923412948644),(2579,11978432912009),(2580,33338515619),(2581,4475784486135107734),(2583,8953901983034518),(2585,12254117392437),(2586,17350658451619),(2587,27835861128),(2588,14524418182294),(2589,4548370463685167252),(2590,17074301029576),(2594,17626477223095),(2596,17557486137007),(2597,13238136257932825),(2598,7331563957157912),(2599,3464897048527253521),(2601,4510861583625041034),(2602,34417516233),(2606,4439965969907002511),(2608,4439965969909390998),(2609,57778329),(2613,2356471999337510821538),(2614,11979644804746),(2615,26130613856301),(2616,29043274376),(2618,47526533),(2619,17340694561329),(2621,7047336046114840),(2623,17055260),(2626,17349177596067),(2627,6904026559683809368),(2628,21381067406),(2629,2346201392622937601567),(2630,14588969297037),(2631,16317309628629),(2633,49903267),(2636,34013014676),(2638,33472983702),(2642,7261191864614940),(2648,8742591207155380),(2651,8953906156134070),(2652,31871036069),(2653,16931750506150),(2656,15692245060245),(2658,8883330574543013),(2659,17556546614959),(2661,8883328695494835),(2663,4620463864878575817),(2665,66945726),(2668,66974428),(2669,13217236529681),(2670,17625654321817),(2671,5216919218305548),(2673,17626476174523),(2676,17350251357876),(2677,12390349482628),(2678,25953132205),(2679,17273598859435),(2680,8738255421866553),(2681,66976500),(2682,66955969),(2685,17273598334602),(2687,28367202948),(2688,12805221734031),(2692,8178604278111396),(2694,12803069782666),(2696,16386830994574),(2697,32931145365),(2698,9020686559400521),(2703,14179603651209),(2704,48050709),(2705,34291942047),(2706,20080193718788),(2708,10492441101620746),(2709,31871060013),(2710,67215513),(2711,11971292036370964),(2712,8246431608559242),(2713,26267918593134),(2714,23130360461),(2715,9023439911321645),(2716,5769115597763537456),(2720,11056491107476509),(2726,13288005790383),(2727,16793505459893),(2732,23799870100),(2733,17624996049465),(2734,31319208596),(2735,4511953470075001003),(2738,33467740819),(2739,52769430),(2741,67236560),(2742,34274628767),(2743,49901219),(2744,12806297307797),(2745,13357122403993),(2746,17486880005263),(2747,6803733034369066),(2748,620162357056083571276622004),(2749,8312864250272264),(2750,29031213079),(2757,17626476934815),(2760,25144671897),(2761,41759380),(2765,17349985290412),(2766,33317476877),(2768,20412903437),(2769,4620675452405375663),(2776,8948667183542801),(2778,9776432161288),(2779,4477021452515865),(2780,12113722483208),(2785,6204154116071471),(2788,16798872593585),(2790,29031207047),(2793,6062163273464336),(2795,4421283068725254309),(2802,27832180383)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27356,get4 s27356 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27356 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9c02690d4eab04ba1813a9da726a784b26904e6b38e8f6913ac4ea8c64e672739a9d394db766f589a26fa4e2b7419bde1299d75389dcfa75a84a66f44c3f30f9c6112fc4be6fb4e0733fa789145c51671641ef42987ba42341e307b81e26cb4e0396a9bdd14ac52aadc41e30789db114ac52a0769c1537ddd7296f9bd937ce34298b4def3d9a18d379c20a7a04dc74fb80be4da4db715c894a3dc4d7302e90fd083c20eae149df02a89dd317cc5e6d881da6bf4b9f3078c9a812a61a2e74d430829afd1bcc6f25574d37156883d34bcb5e3804d136ca9b4e12b9afd343cda62ef4b8b262a7a242c8b89342e84610d4caf8569aad323de8e3299e912e2e7a22e24c7b32ca6e5187e5c21874c6f0328be5318c0ca94546373189ce218d9c39318c6321929c69317c1ce07c9b1130ddc266d884be7024bfb12f9bd12efced6a71a9dd2edc9fea884b8ba7d8edd2cdde8274084be6f64aa33058b8a2d78aa23254af35b896ea3bb96e5078c1e27054aa332286760e585868fc4a9b2e2a0492a4cd42815485f4b29ad22174a6b95d8d81296cb8a2e68e0d294c8e68c34a4b2c3aaf1121c496121451351c8ef251b450b135a5d50d4e18a0d4420f0839c121429c0d083c51261441ef0839b4607b9b11163c58e10f44b7340873a12d4a2343e86cd277c05203a49d71ffa7d9274c9e627a8bae8f949cf0189a41272ca3e38345cf6b385ce6af40073f4800514ac206ada451714a85161449c29271c2127a049bb148a63926ccb7e2e19d35057c15e98a89b20c59fcd26cc57aa36420f08381de70849af2ff84d2158a7ca3da8e3a391a07e31149ab0169b223ec8f6602a8993082a63d262c5623058989066c0a60788199262c4ce90241672389fb101ac06a0598869253cc3267e493f4e985be5ca4937252a35d05cc49605c4933a5296c51dec9329ce96ae1de968524cd69e5b187925a2492f24b87661e096ad24bd6461db965d248ea2a7a6490f243964a1729369243c5be16e9379227c89e3188c6659448ef0a98935233c8ce99b81860649465233d3a65ea818e5ca418b06293820649369062c1860629651232e8f653448c75868bc258348af4ea8bc24ed489f5978c6a5bb488f9699d1521fc4a66fb485f7fc8491216cd262974853a3f96b11fec36253447df349a7791dac76a58293620de94ad1dad0de4de83664cc472f4e38c664da472b5b98c3258a46cb4e2961e0d894d5196dff67f3463f056948d12dcc1a394445b02f8aa6673430f09aa1aa297424b821879246a40cf2998a2a2aa887d02cc0b2033a5761f741ab0c99bed02cc4c202c8f3637d40b303384c206a80b108fdbc273a84a675741ab08f82ca02f8f363cb81aa09e8a5e092830e71784b67258e7e7268d3211644b712584b612e84a270ea9bea9a9c550c3cf3612585e20b28f2e06a8a5e09e823e02f863e39f9c9a34c830d18fc5060b2827a08f849618fa06210884061079c8a7249c4a0179b1518fc2ca09e823e7258a5e70e84aa715855e223a736217865906acf3608f82ca12590c205d863e06a824a1b28d5106aca2a2638aae39fa91e3f3822206a46cb3cd849643081763cb86ca21487276f086df73a84be78d46cb3cd849617890c2966855e9cd463f7e68e7e1b244c302c84c218f84961b781766fb46df056941518fc4c203382ca08f8eca72744c302c84c2033458f01ea331130c58e0b2823e18f827a1308f3a35f86de726463f0b284962aa8a2a43084c218f82ca08f84964308c4e05d86ca3b38d529668f3a9f885da12246cb70e9c9612f9b7517fe91e50d445b1719469092c6ca216413f20ca9b9048cafeacd410328da062aeb8b35033c13e02c80ce040a49e17f9561040c45a1ca8a420408f3a82788c68978a9a3ce835a1258c4e523849605d8c326aaa59e7004103040835a50541031c98a5e092812235f849631381020d6948d040c49605d8c3234e8102ace9bfd1c9caaa315896a0d6948e386a7a644087269cf89d65204727386948a1c994751cac49605d8c4e1a886b24d4463f94e8641116c45a81b845a3cda49e2ab863e55994e63649dea6b9a26255696f254b9b82260463f11685ff3cda49e9c48a5e09e824a125ab4205d9b7d116c5fe18f845a1cb872a5d3472f2978d7e5d38496313991e9ca8d2e7a898e6367872e63d87925bc88d2799472f34999191cac496313872d116c63e1258c4e1ca845a5f2872f8978a7a3ce84960a9a72a82689ba486834269b96a6115a599116c72a2978d7e5f284969ca8d2e116876a0568d3205d9be91cac4963138a5e0928a4234e8c321ca8f3a2319cb67b89e5a19eaa2658b9d1d1cacd7e7a8463f1258aaa95d90c205d8c4e18f872a4e6991e1ac472b2aaa57612590c205d8c4e18f8c5682797ca3868c329e9910283086b24ed8d921ca959e4ea897e4ec46b30569be118fc4960a9a72a9df8d52966883247b45ff12585fe18f8f3a31386a27a9463f297827a35f95621258c4e092863e72c86a330c95dd) (ReplayFast.packedGroup 6 0x2128bd27d58b7a35f8f324858aaa48287552decbb2177884a3ba88361d78d22295ca5e5b8905e28592a917cde5617ca2be8e290ad17cc41a0419f222f491aa11ca02a302a7d205b812a2c8a5ce7d640f71779b86290a72aa76884a47c8eea0b7823613080f511bde1a832992108dc3b29d9a8ea795810aa14804a11b84f29fca7eea8440f729082de1779b869caa9da47c80a203d96368e18d7ea8483ba0ed921608d42df03cab9908ddfe67d6846e08d40f717780a26e1a72aa7688361d7884a0b783ba0ed80f604485f20a88a560b98cf60a04a571779b869caa9da47c80a258d88361d782de0ee83b621280f604485f20aa82a2012846e7f9840a295846e9f4a7ee1889f59295c4faa13820e59345f3177884a3ba88361d79b868e6823a4ac818f30ba0ca3679691044d69a5a096fa5b586e234a8bc279440f758d8eea47c875e1c384968b6810a03daace5b8961210e828a0a8a4ce06284020128b7a04496ea8a7912644b91323fa8f9e0cc8a564df96725b6964e5a3920e48185f206352b333d8a5d30bcc2e8a7a0ca449967a5b39f4634eaa5d30bca9e5a696825be86e234ea1d50b7c432a84843e2e98baa04282de42b40a31779b869caa9da47c884a20d8c2ea1aa38635fa7e28e28f322d59f562aa8b2e9cf80f60288d066b49a5d30bc5de6e1a72aa768a4230b83b610982e60bd82a20a08d2331581669bb4c2f2908c2e17788361d78d220aa9e56042a4a642bded6426d36e5a0967a58f90f259b4d2329085de8e6aace0bd807e0b78b92a1e91a930bca0627da572ab38afea1547af4ac93961e987ad30ad4424ef87a25004ab71a282261a0495b25693712a3c0122ad43530d48a022299f510d4c91a2598a8e0d445f33678e1a6aa8c2a30baa523f690ae17c8d22426516309a91614bbcf2a76952eb319a42a87caa654b8c7d2a6952bf93292be52952d70d68f0652352cf20d884a3ca88154b0ce467f987514afcef252852b31ea87ad4abc9e6a3852ab3648d26a43a2a130ecc3a7c5a122a674ebf3c9a1652d0cb423af43cb0f2801628a8aaa44252a70d697590c2d4da52b94ba52f92a60c252974a594c14a8d3764a893314a9cef253652a34dc9f024db52970d896054a2c792590879a5a650175bf969659f9016535495b4e293624e1937693e936d1e4c7921e287a65ab4793591879259748a3256895e228a04949dd38e493cefa4e1524b3be94d9226c89a2288981491c22655152376e3847148bd67e59e9b7a5a0520b9cf9a8d1ebd3e61eb939d441d1063c18efa5f9510b4429ad547cdfd24b351ef7aa95d9476eaf66cb447313b850211c8c412facd5e887868a1088be9471cd962ee50a342897dd198cd2619841b306c91c5457c39a0e3915d428d75a0a5977928dca364289caa96050570989055475c49605d51c722983ed46bc39a88251ab6fe8501468c7d6409519b3289dd9465cafa9b451930e68b060e38b2a35d8681462cb0e304a5c145ec9ea36c8fd545deb426fb517388892b145ae5b67954e231fd8e21429eab679050570ef8689388dbce415aad9063c5be063461b267861928bce2228b4da3a7890a52e2c4ce2e2492f02f892d165cefa1654c6f15e8c6d318c5663184a933688a91194c62e19451672aa9a85458cd5658842df01f82dd3d3c7da3d347772aa8775393c1b619da355153c3ca1a2808a13b447b3938479063c18e153515b0a9aaca84a49d70a9a0711e7c76e1e747ff1ff89d619d430f08e830d2e2c12e2e24a1b2868a5d0a5cd960a55157503836e557434b0b2899e0d249d732289d5446caf692851133bc948d031c0c64464f0f3bc99cd3adc0be3ad45133c385111bcd1125b9424326780be09086f1453cefa84d434b09e8d7e0d24adb2608ad9452cdae793511b5ed80be5874eef3bb95ee3bc95f1441d1065f74f0f3c08f0e52a47ff1ff85ed41be65a41b51133c38ef25b151073bc97e13bbcf063be95f5198ceee19840bb02e810d030c56a17840bb02e80c27da50ff02f836a58450b742da1a93f9cfe667250fb66090ef02f96a1437d2da02f9209181c60658450c751180be4dd50bf4e980be4d8505f5a0905e53650b708eab2542cc35a5f950a76379ef5423d8fe1b899451fed3861fe9619421d67e5bd86e25a5507b5bd94a23dbc35a5f747df1f78f6d07fc1fe6be9b0d07fc20607981fe6bd479f1e7879a5ca50732bea51d222c88a615506f401a64e65545ff26385fd401d2a2401505f09e8349415e61a944503f0db959540bc86256e50279419815404ce2266750079859765400c0be5a34fe702f96e13f4c0be0de94cd3f3ca428d8485321496113e5cf960da837a53a4f974d183664e74f8f02f937d3e2c0be5b94f73535837a4e24f573d596bd3dbca9e85a4f570db95c5264cf662644eff70484a67024ef73bd9afd350cefe0808d41186d7923e5824652d422f08b86193bfdbda07c9b453bddb2a1299b1d3b9db966f79afe0179bd53abdd761299d0539acc0a39aa7c9)) (q (ReplayFast.packedGroup 6 0x5bd86fa5aa96960d285ea297a53e76385be59692ee2bc901503dc5de276883621296f61d78eea3ca96fe89f912a42780f6910a7ea5b490f259640f75bd8d9259f9696421a452853828aab396d1028c5de27685de6ae80a21779a7e6e180cea768836212875e3ba80f64a9818e0d69739063cf6e42c884a3ba88361d7835a5de90a243c8c6616f86e27cb97be768a73e32640f752894aa4ee943e4ff941e91d9f420c086e20a6829644a9132297909e3e78aaa853833251ea73e49f40a317789da1779a7e6ae80ce5a585de6e196fe58787aa1b280ce42196f61779b865bf938a028a9da59690f231985be5b49da2042a421033c0ce0ec818d033c21295d85de0339a029fa8f3a0848aaa28a898e17780f60c2a66a0ed8ecea869eea57684fa10cc65a12443b731588de0ed885e25fa2910c2c0f63ce82120338fce9c882ae910818e0ee840a33da01638186cd063c18e084c5de21280ce9fa8f3a0c282120ec80f603385de20d822f08b868a1a08f821af86ba1ad807e7e8430b0848f3a0ec80f603385dea3aa4420b8c2e241784310b8c8363ce86b61a0822f9ef9c6e9b44213177884a3ce8d7e3ca8eea29780ce17788361d787ce08484c230b87fa4209b7a0b494cd084cf3a35f8f2a3ba8a5e2a78fce9c882ae91080fe08e828211b822634e84c2190840a1b38d8e084a29e83291265b39f46a9742135be88465b540f725080cf03383b203d818f17788dd043ca2a45840f7177884a03383b203d85de3ce918a06388361f5aa122448a8e043418f03380f6059c1120ec8f3a46285de4b38836059a5b696e818e8af9f76a0185761538f81063c5de3ce8836059810e7ba91e615d8d89059c3b22fb8912a1241133cea8ea043c3b21779c1a9f49c6e97040cf177884a03d85de3ba8f2a3ce810e14180ce0448aaa28a898e14185de20d8c56234818e23783b60598ecea75816e57684fa16081fe8bf88e648284b69bb41672378aaa28a87767e68a669f4a37a987816614784fa15d8439044cd7e2978836234818e04484c230b87fa57f94ba8b09661044ca5e1c687fa4a5834a0c240cf04385063ce8f2a3ba80f61778a4220d82de234811261b8aaa237838e0ee83b6033825a012846a084822e4598cf613ea37a147422f063810a14a42132aa812697f95da13e418f1308959044cf2a3ba81121309671044cf3a35f85de20d875e290810e3ca8eea03d818e0ee83b60b881120b88d7e063838e2978d3a1418836234a39a0b9a38e0a8822e109895a6369a7608481e623191b29ba89820699c2d0b8c10aab382e20b9411308e8282a7f81120a8a855063c64283e9ed5043cf3a3ca8eea03d85de06392ce20d88d21638c5623783b6270897e6ac810d270caaa28aa55a270885e3b38b76a75a18a73d485f2aa8a2a26387767e68b1a340a7d2217851e13e48df2aa8a2a2378016442458f20d875e297858e02c922e52e96621bb9679163cd7e297871a34e858e770418f3ce8f2a3ba80f61778a424b388360b7ab2641382a61d7823a83e810a03fa85e282a8522958426044825a3159d8601241132978d7e02c818e0444a5711ca3861904a0b1309099163c5be4a84473a848be2a1e919503dc5de27680f50f2cbce36a418b3618e0d03dc0f606280bb0ec85de11c858e28a8aaa0f292c62bb8b8e2e580ba10b458f0ec85de282a6be4ad858e8afa8769154a0b0ec89128ada5b62ada2bea469d4a79544730ec85de28e84720f288df2aa9a9647b9ad511cc3b217788de41684729afaa120418a0911cc3b22448bda96e9eea11c48df0ec85de237a6be0418a0aa8487be119a4de6328bed282caf63048f829c648df0ec85de6e1891296d88ca79587be9379b5a75248cb2f48a3a23781063e082763cc9a620878a0917cdaf26b789a269a42473498e5d062c0f61779b86a768836212875e1f08eea17c8a560ed818a0438ad2091461b077949d043c61a8e1810e2dda291043c10e762461b28a898e9519f9a00a821e8bfa52210e42474268a5e35f8d2230b818e09188c9062c0f617c8a560ed83ba17796366e188361f0a9da47c875e062861a0c687367aaa5469f784f9062cad2062461b28e898e3158aaa94f95da25f9ad27d684fa8e1816e00da545062ca5e35f95868cb8c2e5b89612070a0ca349818a1868c6670c4a5717788361f0875ea769b8610caa1210fa3862e98baa42b827a7b59206041a7ee46a45f3177884a3ba88361f0875e03d9b862ec85f200a8b92295a38a9518a5e3488ad31c68b41295c5de2128eea6e19b8e1308a3a2ec85de2128eea20d875e6e18b7a29e87362b484fa238a7de9bb8a552e4c0f617c8b7617788361f0875ea769b862e4a38a7b592072d09099417e7f246a4b932f6923517cc5de2128eea6e184c22ec85de2128eea6e188361f0a9da47c875e03d85f20e383b61099fe62de9d8a8e28b8e2e4905e42be5467e6821e7da505f2978d2330b87fa57492a930bd05e5be4b7b0ee838e1779b8620d87c2a7691f2) (ReplayFast.packedGroup 6 0xa0780a22c78b02314a5b200f8856884829900fdbc6008931a00f92de2c080222c78c422c9824a35d80a24979ea100fc24a216931500ccdda77c402348491820d6923a06d80a2054835e0c186760088b1e011803e2c48b0200c8f3677a9b8205aa69a4a08c926898c4aa9b840675041b719d8aae62c835e0cf99da19d830a092922648791fe47d92020de876e43c919e4a08a420a981b69cda85d0d7d2126768aae4cb430f2aba8a90c1c30e3be83062ab932e4c7430f09293150c1c24a4c58f124b742c776e882a78d424b0b1824a0c191ba02f919d0c1c2c60c1830b44f80be45b43070db82c60de91fd0b1c24a62d80a209280220118b0209d83060f38bea2c080a20088306092804609d82c62c7803e122816a311826e107a6fe6c691c10c1cb1e028803e008816a2c0a06e31182990b1c0a2008803e19d804600c82c606d87d60c1a5129a643072c78b02028830681b8c450c1c0a2008803e05a85da09b42c70b180a2008803e05a830a0c3830609b430f0288b1e2c08c490c2c0a200f8b1ea98a8010b1cda6092830aa91a1be28f82c50c2c03e028a08219d9b021208f26369802205a8b1e2c08c4609b829a10889c90c1c5da47c424b092a81e0288b1e2c08f3a276a06e314829a107842237c429b0548b1e00f81aa354829a122426f62b84fa054424b008803e05b41ab13fa59a054417705d9726623878661e417705d877e99c41775e787825e0415306a962a02f982282781aa58a80be6088176496a25e29e8a5e23c8a1222c89864988aa63ce93da495970e4f38ebe835983a6018aba3868d9e39b883e8e098121d788d279e8306821824a219912644c9bee79085f61a5a186424906a054835e22441ab58a93da06a8526130852606a962a02f9822a7a80be6088f2a60d93da35f8f527ac41ab58a98320c2826e0c38492498980614a88f22a9854e58a93da05d81a9153cd9634993da211452b02f98223ca983a365830a23c92623498aa64f6852a2f092ba08eab265c3452b1ea8661124c0be6088492545980214a8d8e364980e3caa2f514ad2620c2a1a67d190ea2ee88f1124c30a23c9262471830a49890ea7d1a1a6547430f0c288f24988d262a993da8d3a1aa850823a445910e427830e47195150c3d2623878a42ac9aafa60192620c28d26285908a26988f222c89864f68d9677988b641a8abe5c2426f58a826e0c3983202f88f260892e24988e560c2899e46484921f3852a6079252ab9ab6e546452b498830a34993da8d3a1aa850823a443a722427952a3648bb9124c30a49893da5c1a34e86aaa42537430f09b962a0d6835660c926258a93da4f2933a0c3a72109bd62a02f982212487ba7e4a926180a21683aa1d24988e565808836aa7840619f851e47c826d147e7be96e8489124d62a02faa9a60844731f6a9a50f5c4761d6430b29784920c283d660880be4d943d70c2926239593da84683d613093650f5c30a84693de364926238688f22f091464508c5625a8a1e4f684724d9933a2a9851e4f2a44e77993c634587ce0af9a029bb9f9a941834e16b809a0f585964f4451f498a11a4f78e1a2f08a1e4f6a1d248f93c61bb865e44793d21e981b65fa4493297830a49893da23c9f862879822a7a93924d993de2f08e1a3649a064f0aba611cc8f222ca3a90c2ceb211c95fa11c830a3ac8aaa49893da02f98223ae971a23c8e1a3648bc222c8a1e681a3aa5c044730c28a2a2aa8dca26382a69df88f222c84723ae982202f91e27198bc217285e22d69db511cc30a315896a2aa82a69df92623958dca9b893da60a9822438847286d84c111cc8f249893da478963a93391a22f092ea5fa430b23c830aa7a982202fa9b652c430b54792623958dca95d8f3ead8897a2f092624f68d924ba97ea0c2912a8a8875ea00430b4f692622f0897a36492ea5fa8eb2427a8960db926e0c295f90d2c5ae0d283b511bcdda757446b02f96d90fec3fa7749dde32a9de10fec3fa3318cb677b43fb4669dd50eddebe32f8cd67b2434b32e8ce27b143330fea8090c2c7cea004303354a69673542e3354a03a73541c72d781c50a6c562157871d0a2d28a1e496850a1c01a011822628842377658dde76d422f2ab9ae6084e262260418f49294d1059cab290141131eb8c29043e23295040f73458d6e28640a315f80a102ee7467f490d1028c5de27685de02883b223780ba028a7ea177883604380f60ec822d043c5de6ae80b903dc5de02e80a20eca7220ab80f609a8262ab3884a9fa82e102ec0a20ec85de04380ba059a11a21288361f588de0444167177884a02e80a20ec85de2378165044c3b24628472a848912232916902ec10e02e80a1043c0a20ec85de20d810e9ca8d660a987d6462aace11c410f17780a221283b2063810e044418f17780a22128f2a29082dea7691f208d40f79d987ba180a0ea0a1aade7e4913a9ea40a302885de21280cf3ba8f2a13040a317789da033938a02896aa03d85de0639a021b2418f59f94d6))) (q (q (ReplayFast.packedGroup 6 0x5054c43310a87935ec03e59a4d6700f98fd356d67e3bc9681354d6566f84d4b3cd887134fcc0a1f84d3b2fa8afe7bb4d230288a1a0c04d1f0118e91343c0a29b38ba61404c4f36c9eee3134d03302aa55338cf228d440230e580210a1c0360a14cd718b8fed313cda645e43ff97d81850b0c2c20ff4abb457802d0e4c39231344eb02384e907bc1ee02844f73fd84f51f8caba02844ef92a84ed1d3d1ae00b447b1f8a926193874e11e861617d4b9b0e68d0617d415f04e815d292cb9a2924c731988e91140cd52140419331c94964ed81924fe44a36a49a9e1289ac5130c62e1304cab0368049288c66e2884c93464802d314c37a52d476b3ad8769136cb221364c4f04980ca0124c4b1a5875530ac0be59344ff2708c2905dc4fe05d46d7a27934d0fecdbe1b5425b09680490edcb5e1088abe09b434b0fe834a33283b516acbae17d45a776a9bd21279d69134c5a616a8b2e13447af3cb87ad125c49668640471258045153c49638844bf12584bd147c4961534167125851d054c16605442e312582e1028c0a20544c471259171030c4960304c43125a49130fc49686045ff12585fd2e7c4962e74c3b125a6ad30bc49639a4bbf1258bbd30ac4963434c1f1258ea9304c49636d41ef12581ed057c4960574bef125a0fd048c4960484beb125a981040c496040472b12587292f8c496430477f1df81512f3c4968314bbb125a0092eac49663a4ba71259a1d199c4961994b931259f892e3c49659d4b7b1258f692ddc4965d44b5b125922105ec49605e4b4312591bd2cbc496aaf4b2b125a6952c9c496408445712584552c8c496a054b1f125a0352c5c4968cd4b13125a0612c0c4966094ad3125a0bd2afc4968f74abb125aa612adc496a7d4ab3125a9dd2a7c496a804a8f1258c1d29ac4969264a63125a025295c4965434a37937815128cc4969f14a23125a835286c4969f24a17125a4c1282c496a0a49db125a039275e0b605449d3125a58d270c49696249a7125a5e5268c4969864987125a319256c496647467b1258679250c49689c491312590b923cc49680048df125a03d232c4967e048c71259f7d22dc4967b948931259f5d139c4e605443cf12583cd135c4d605444e31388151136c4da05444cb1328151134c4d205444cf13381510ecc3b205444831258481178c49617848731258c4d123c496123448b1258489140c50205444f713d81510eec3ba05444ef13b8151174c5d2054446711981511ebcaaa28aa12e3568a32352887e83d8e8a0268e368ee87ae21c410f043815121fe5da35aa6ed217c07a0229b190ffc7e20ff485b23982e9095c2a672a82ee0b7825639388578498049126da926a7849a69c48476ff9bf63749c0120ac7fa29740073f080051fee75639484ba7259e762689ea10f5e6920eb402300883d5059c022059410f008810d1f3c0223d347af0088c39069c02206943530088351068c02206847ab0088a351e7c022456479300889d51e1c022409478300889d11dfc02230f475b0088d3d1c7c022385471b008902917bc02217b46fb0088d1d1bbc022ab946e3008a1891b2c02272046bf00890391aec022a35408700880851adc0228d1469f0089cf11a5c0227f942bb00882b91a2c0228f54677008a3bd198c02288c465f008a0ed196c02285e464f0089f55180c0227d645f70088b2d012c02201245df6d3858f0b69e35091ca9e091457f7a78cba7a340337778032767454f2c1a90914bc0224b043030288302054452b1cc8835033c62e033452700889fa2a5a14a05181a913fc79ea4597b913ecb62a6544f32d3807622ea4fea92433794491de0cd9f1112fc0229248c462c88bfe707449320c80a2124815112ac0a21568c4e06a4493abb836321f9d150d7dd1612f9ea50cfcc325f2430b96793710c1cc3265a429b3698dae203424b05b81a900bc02e43741b70e5838e6cea4aa054418713c9cd6054402f2ca838e010801e2c1839a00b818606da576551869d06dc18600b8b2a0e38b060e68f3a35e8641061c18600b838e0e681b620c86422ca8b0681b8a6906dc0a205483960e3a82a735418706183960e6874686c92d22c88b160928c9249e81b63199d7d092c39686c8392176a7321668f762529ae506dc3960e687464b48b220e48b16324927a3199e6a14b9d3d061c0a205483960e3839a06181b673884aaa0aa76d06dc18600b83960e687460e38712193418700b83960e3839a7559cce18c9d5d00bd15206d922a0a6802e49c81861f6929e02881522c883960e38b064a68c463bc9cd620caa6d061c02e49c97f64a3915202881520e5838e0e6818506dc02e49c97f64a3915202881520e5838e0e688d2061d1ea63a81b6056a596972402f00b824a4a387c2298402f141915200e802e48a81ba061830602881522c88b064a68c4630c9c250c1d15248a829b0d8a49e469424b028815211181b745480a2054839647a98ea0569ba105ac0220e5a425011ce3aa77403f02f9671008c022) (ReplayFast.packedGroup 6 0xd8a262a1e884a1c2833606f8e2aace8dd232c88ae0be433702888720d886a2212870a199a06e2aba262a1ea2022828b6a1078b16198a0f619e818e0b39175063c2ce063ab420cd9c3508cc23208886850cdccb26f943073b4a96d0a2cdc2a5d8bad09cc26a62a41670d88186033c6a20288d4a033415f23e842a23d411303f8435033c112028816609c81aa1c985da20c8f363ca8f3a2b18306033828a68281c2149815d0a2c0a230d80ce0a29f3606443072a38b4247288920cd415f09c8ac63ce811206a80a217688326b18d8e0c188f23069072057430702885da04482722b181aa6b18d8e05988323cd8f3a1c9a5120a2c0a21a7ab3a6829bf26da9e9e0cb854a5cd416704481aa0e580a21c985da20c8f363ca8f3a32685261a78166ace9be109cc11206a80a209c85da3ca8b9d09cc0a20448b3617681aa2a388320c1895e09c8c32315427302885da04481aa2a388320c1895e2cd828a6b6841610a87263ba881a7a78f363ca889e1309b4e7999d3a709854a09c43072a383962a7813a70f86e27c4801228089562f9428b3318cb67a7427302a82da1a6870211783d9044c1123cd9c79044c41e0c180a204485de09c9d5e12b91d66f042730b69b2a12b91d66bf411310781120b9838e0a280a2ad091d60c29be1044c406107883202581121b0a79e19b82268d88271044c30620c80a2044874619b8d390cfcafe2fa41133ca838e044828b20c80a23cd86ee36a411320c830602885daab88c468f281123cd828a0d6833e9db979d311c8320c180a2475a5ad1e8c66ea0b4307028841e97aa5ee10188320c186c29e7a36232a87a26c6ab426f847a3025866e808430b0288f36228430702885da107a5ea97b840620c8c460c287a26f09b966f4869a3cd83051e8c0a230c85da20c80a2335815a07c964e5a396121e89b3d335cf36523430b6d39be274e9e6678d81f21a6830932ac0a220c838e3cd8165311c38e2d0a506472831631186e37c491ca1b84c470ef8c45315cf36523897667f4bd330c948d289c9fa27c899a32a491b6f88ca26f944933bf9b610d8cd4a02841bf02881be0d88f3621c91d61c943631a881be02887261248dca02888721998aae1c28362898a8791c2c0a221c8d3686c436302881be1c283621248e2a32c9e3a22bcb16176a07d0d8c362759470b02888722ab8492989a83a84789d22c8a16208b89e6246449302884921a8d1d602841bf02891d606f80a2124c1b614084ee21c86662858c0a3cd85f66628b522d8955106fc5da033c4923ca80a23cd88321a780ce21c91d606a9ada0e58dce37681661498c9a7a781be22745272a3897e2258b9e25541bf3ba81bea379be24409656056a0c28bb8c664fd41bf18f9be1059c72a30c948e0d6836e0cf86ee1a840cf1a780a21248f3621c8dca10a8bd22f691d606a839622b864e0598d86033872a6b1a7069f88d7e2aa8b79059c69e02884923ca8bda2f48f3621c8eea20c91d606a839637288ae1938a8e105842a2ec8a3a16b9f920598aaa31595a60cd896a23888a29198cee84090ca345909e3788a2636a41670288dca1248f361a78832475887206a88ae2f68bd20e5864e182862e105842a7dca482a1b8526059a5ba96d81be48f88a21c2ab420b69b4d149ca3a0b79f4a4aba8ea23e86960128ac614948af121848237c8b1a9ef8cd63629f72970a44296e48a30cf8c3291b86a11a7c49222b8dca41c80a23ca842a3cd887247581aa2a388f2122801625388a22b2a1f61a7a6ee2a6891a28089f24aba8563e0a7827b58d891a7e2b68da869e259494f2608e5922bc0a21248f3621c88323728dd647581aa6b68bc2376894e6b188ae26888f2306815e2aa8ac69ef8b3632d9edd057c13a2a383360578d0922bcdca48f9e666f89c260cb81ce22b4dd702884923cd887237589d23804dd702884923cd88723728dd61218b2a6b68dda37ca7be7a54e5b67d8b3537cc98e2aa8d8d375c0a21248f3621c8e0134dcd3620946df21c8c06375449302886de47588722ab8666372883e898a16208b8d36a1e89e61248966a888dd76ba8b62a954493028a6261248dde38a4d3721c8b1615b8b62a79a07d1b7c6de02891d634d81a91b7cdca0288e1647586de0d7842a3758d1e3968df2413a2028d08a7639aa7962748ed539ad2be2bc835a4414df30288d1e47586de0d78e6a0288d1e372a9ea37c9ea139acdca397ceee4af836e2bc4d1f2ab8d1d396c0a238591d60d78dd61b78dca95d883e397a1521ca8e6a1a88df20b68e5a18f9b0939ac0a21ca904e4b5833d397d1d60d789e23888ac23338b35388ca8e7298d8d385c0a2380d1d606a42376898236380849e6969d75381d1d66908caead04df335f81667dc46df0d79ada96a8dde1b74dd30d89ba936dd0a6aad9e323749e3d36ac872475ab421a89be1363ca8e2ac9ff21204d8b21c842a361470b2069b066e49bca6e69bfe0b69b5e3eb901a1c0870a1a68dd66fc88320d74d872569b4e6f881f2)) (q (ReplayFast.packedGroup 6 0xf808e028a0821f3a06e13f854a28384be380408f3c8aad63698f2228f824a00f816e33881e228386762a4a37e31d8c7e1978b9a152808e2528d6608396267ba8c5e0adc6ae4df420f18da865078cf223698a3e2b7a3c2260416f3698e3e39086b6383408f10a8e0d00fe37e0928f223698a3e149a9b229da1e6338803e3518d6219d808e3838aa209b91d60ec408f140818604b8e4a7ba867d00fca3e3698f220ff81e2a6c8aaa14984ea29d8ce2292a1e629b851200f826e1619f6605b808e07f86ad078c426383408f14984eaa6c8a763388aaa3c8803e09ba1e616183fe144a37e243808eac5885105bc586254813a0ad408f35e826e4198c9e58998d900fca3e3c88da6383a9b20ff808e05b81268df8a762dc8ce2144824a3c884261038bde00f8c8a1ff898267d81e25ac8d7a5a386da78b41e302f81e2518403fa6c8aaa0ff808e05b9626049a37e14984ea4198a7629ea5ea1d58f2287985121139fc608398da00f915635e420f24380be1b5836e083444f202914a1da43ff14984eaa6c8a763388aaa28f8f22292a1e61408186113812e9389b8e16183fe811840210b45cf2268bad149e9b229d986a33845133c88da628f80a281b851298084bd144cf22028a0820928a3e1f384fe475826d13acaae3c5444f3058bfe061420f0838dc5092c02e1138a3e3c883960e3801e00e8c0209244a346d836e47e43670d984ea63384ea12783661448a3e1c384a24ef876e0fa9e261b09e4a0b482da7219b3e805842a44844eb1278366144870e149a65a13a8f95149d2e60d945134b9a2de02f881a1c393721de84eb1b99e250d9c0be206849e4e293860d98f0a42f85129f384ea4e3451728a8aaa94e8d068058775144c49e02f93861bf9cee4dc44eb1db8f3e79c44a30d9849f12780a236a849e128935e139cf1e38b8aae08b8e91128d33202f934e3cd84a24d2933202f934e2ab822e9b344a34cc80be4d38282128a06e4d58d925bc933e1768849135c83e0338835128c0a2127d34e02f93310eec0b6012438702f93850a0c0f63a7828281b85110a0c0f63c08efa51a40f7444822e0a080a23ba83869c38e8a473924e2aba6ce3be935651580f60d5907e4ed901e8588a2e27b88d20d143873ba802e3a783862ab8e9238d927628f83ca1d643870a08eea3bea06e50693560e18aae50ea6ce40394550e1ceea47382823be93560d5a0d64ed42839279111086c0f2012406b0ee8a6e086806a139898e0039fae2788ad621c8e7e173421b025841e036c98e266a24609d406b263899a01a80da01a898e0039fae0868672173421b263800e7eb8a6e1738a8201a90663a48b722658f2e36040db025866e0a0406b6b1840610780da08684ca263800e7eb9a9201a9a2a6af88c21089ac1086c41e08689f627e86ce263800e7eb9a8a6a99aae19e86926af9ace68a863a65698e2230ab926b0421b107a76227d89fa1b39a8a6a99aae1a48cae55f40db08684e2023838e2a18a8226689f227e8756101812e012841e26180d9086c4e2108898e0039fae27d89e20e19a92086867a3829abe6b09ace12784461079a2a01784066a2449f6ab84226b08dda263800e7eb9abe66688c21079a290e1c4e2023838e101812e2c9841e289421b108898e0039fae27d89fa6ab9abe6a99ac210784069d89a2a32b86ce6a288c21a49579043e8ee8ba946d003e29a00340733e299cd01ac0a227d89fa1b39abe6ab9aa66909a8a2cf811a1a48dea01a40632ba9a9d003c00e025898e26689faab38275003c06227e800e7d38e05018c3b2043400f003841e6a7400f04385f219c80621279a92128838e85b8386109840a6999abe6b09aa66949a8a01c884e086811e003a235128c9ce043449f04385ae127406304385ae018849f97a8e65018c10e27e9f4e27889f2240806216b838e6908cae0ec84a208ba1da13a840e14585a229595390eec98e297410f0438426265898e27d89e21278b72a748d823cb8e0d043c3ba27889f22408b5e0e389962638a6e043849f14985f10eec9e227c89022d7852613583ba265898e1278bde6a48d8297b8829043e9d23608dfa2f2810d17cc98e1738a5d135c9f227884d50eec9f2278a1760ee84d7108841e24043bb1a8a47a023838e2a08a7e26589f227883ba2408b5e1a28bde2af84d6308a56626389963609a9e2a08a6e3a5a7621a185f22639aee695861a68b45f32638cd217c8a5d1a1c9963cf8ec671382ba792890e24f83561b543bb91e8a82265898e29b842647583ba1a1a9d23608f2e3a446872a0898e27d8a6e2788e966b09a9e382868691a85ca52746873329aed18fc49e6a445df27d89fa1b39a4e68f9a3668e9a32691869237685c650e449f690849e6a7454b1088e0d149c096a7f445f75d849e76d443771584a670e43db0f69bb232c9bb90f6dbde32e9be50d8c63e5b94337158a04908bc0a221c83360d8884a98980a21b79ae68548ac208b89e227989ae25943371a880a221c866681b8aae) (ReplayFast.packedGroup 6 0x2dc8b5e0288b122f88a5e475828108ac0a24758a5e3a2830234c82290c0c0a24758a5e25681c63498362211428336d822bace8e5107bc0ce2dc8d2d033c22e03341c764a99263bc80b259e40cf00a80cd036c28250840cf03680ce2be80a2475850206a88f22f5a41e050c03a4af8af239a836e23b8eed036c0a2475835d033caf602886a20d79ada018c1aa140803a0cd8c7900cca2a2aa846628da53e185861294e87769539ffa144402b028845e0c2802a04b8b9100ac0ce20d845e01885861f580da0c280a2109822e68881ee76d802a036842608b80ce10b80da109822e0338f3a3cd803241e402b03380a2036830a109822e20d845e01885861ef88ca1f687d60208a6a19e8e663ce8f3612d834a2b18a9605083221f8802a08a83028e68a51018c0da0c2808202884260338836117806229a867a07187c6100850a3998b9e0338836117873a1cd80a22a39ce507bc4da12e8cca6f741c7028845e08b80ce2ca89c213680a207184ba2469bdd071c0ce76d8ca276f416777084ba6fa4063028845e036830a102808210980ce20d822e97a806212089c22a78b8e05081c6a44834a028803a37c8ac6205816638882aea1c41c711780a21218b1a2be8ab212080ce20d822e10381ee3ce803a37c881605981c507bce96977a1ce07b442f13780a1103c45e02884820508ab227080ce08b8a8e2dd89fa7398349018c0ce20d87c6117873208b80da0c2a5ea10280a210984022e780ce0288f3a2b18e2201885dd100c0ce20d845e028822e036830a109834a2b19aa238841ef96e81ed00ccdda00c8ca277d430b033845e08b8502036812e30f80a1036c22e03380da140830a028843e20d842e1ef87ba2e58c3a100430b08b80ce036850211780a22ca88d620d43033cd8a669ef41ff6cc88c907bc82a02840db0338836117830a07b81fe97a80d907fcc167f240db03380da07f80a208b840e12792ae0b9830a2d78bea569a2463cd845e07b8a8e20d89667ea8a423888ac623e99f65238c320c0440f10e9a21036c0a211781ee2a3830a2d780ce20d813a26884561f0a77670f83ce0368ac638841ef3cd80ce20d80a214a845e16081fe08b9a221ef87ca16181ee103849e10ec2da4769afd103c1fe68882ca0b9aae22f49dba7a79be26d39c2674e9e0a23a8fba2fd430b07b80ce10e41ef10381ed036c0da39941ef033852a117883615f857607b822e028834a2b18e2227e8a860189a4a89183420c2457f02884561ee891114ae5ea11744df30c84db15f9db9117c0ce08b86a209b433f1179bdd032c0caa0c417b19b8e85059c16603380a220d87ba05e866e0cf87a105eca5e0599faa3ce9ed208b80ce02886a21fe403718a8036136416703380a214a816613b85023028e7e2984167033817a20d84de059417b0338836033818604b80a214a8d061cc817e1158e4a2caa6f205e862914ac22e033818614a80ce06185020288d221258b1a99f861d18ec2da12746370208a3116ac9f226585a9186cec2a2e403b3ca8039099c98ea58425b0998259182e75283e43fb20083f9166c5d2166405301480e50fec2be0fe45f36fb84ba7a940230c587ee18280221d4452711380b10b0c02e012a60e36b82c113dc13a04984f5144c1aa09b867a17444ff2d88e7e17b865aad144eb3f28f7a99544e729383c9113c4be02f844d12fe06e11144730be8cb238a444f3c399d1111d14e1b4914e1118f025be444745396bd110dd821299be90ffe50e360aa5692143c70e38396061438ba298a950c1c44202f87290c0c8727a042777cc8eda092cbfe19641a7069a7ba012420f9d982dea3a86bd078cf1a9ed41bf0e296b1064ce3a2ad416f36b89c9052c8aa9d740bb7998bfa73e408f7239d327089e8a74086567a1403b08b847202891d600f80a200e8db202ea796052a9ea023414b2aba80d02ee79611c80ba00e89fe84680a200f830238588ca2a78b8a274896630d81be06440bb11ca9e600e89ea36f8db227fa11a00fa57621284d62b58ade7ea830629c842210789028d08982259a7767728276052408f9ef8d761218b7206a403ba6980a200e8afa023822e380884a1f487da00e8afa023a2f684680a200f86a202e8b5e2dc8db60f0841e22da45a3b282ce191954a11195a9052c16e02840bb01a87da2c18afa2bda11a2908ebaa968a763b58c96461a8c205283c20f182a25518719023e2f602880ba746848500ec08e00e801e0e38396028822e05c81a9023c4e60238849071e5ba8ff408f023822e02e8e15023c0ba1a8808d02ee2f602889d23b887da2ef408f083808e10884061e0408f00f820e28e81c60928a2a8bd8a5e08ba11a02884d64b881e21f6808e02e424b028841e19e816d083e2f684680a22b58ade29d8ed646191d6078e57602889d208b81aa10784d61f68a5e4b8a11a00f842205b867a36d808eace86760649b666db8cc26da416f0b982ce36a408f95d81aa7ea803e36da112aceaae2394403f28f8da63c8824a)))) (q (q (q (ReplayFast.packedGroup 6 0x2d38b4a79d9ea203683a218b84c61929fea72540db02a9d0a01689923ec40af0709dba7a080a63169efa02b813a1578a8e70f80da6f881fa78d80de4138639036de820709dba7be80ae029855e1059d3a02a9d0a016a56a79d8b4e22f9e360b680ee3d68f5e3f08fa615083ae799862e25084c502bdd0a1059d3a0169d7a16385369948fca3d980aa03b897a03940a70459dba0709c260459dba02b9b4e0779d0a01680a603a818604b80f20b280e63d78fa604780da06fde7678d8b4e0eb864a2379c9503cdc260459dba02b9b4e07780f1047d4520ea9e8e4639e7502bc0ea01e8116061812e76e9c26742811e74e80ae26e8fbe3e981be0ea9d5a79d41bf04582e1047c11631681bd045c0ea70981166d3811e1339d7a2b98fda3d2a6421049d39066c42a7a3411f47580e9045c0ea7099d0a47584ce75e811e14e8ae63f68fde3ea8f7a5149e8e0ea9e764639e8224a819903cc63a78d40eb7099be214081aa07580ea03c9b4e03d81ca045841674e8546371411702981ca04585061568556799824674e40f3140842a03ac0ea79d9e8e7428b3a6f8806606a850203c9b4e07280a6230a5fa0f5a68e3d6862e3f080129909d3a15585e103cc50210480ea79d884e7429e8e2ce9be2019811606a85020df8c5a74e80ae990a6623ef862e3e98f468a382160049e369c1864a1319c969839f9601f873e1fa87421cc828a08a85e211e84761af82c203c827e35a8f3d08ade8e31e9ea503add0a7a38b3a6f88066045850278d822a6d381ca029917e0b39c960b580ea22c82822209ea10b5dd0a6f880660df8f5a3d78f423e98216a92862e384a7050b3c06619282d60dcaa490a0de3654f8dee3ec422b78d9d0a239841274ea662192a7062209c95075dc267a09be2075811632d9e8e7a09c2608a8265065c0a614f832e0659f79099c41674e424713aa65108ac0ae1519cd1070ccbe7a041bf10684d905ecb562e6416702a85221a941633369e8d048c42223f41037ec9faa0589fed03dc02a0289ea600e810203d938e4758d51040c0a247580a21719dba6f8810207c810f1079b4d040dbe204081f26d3410306a80a26f8815a1719dba040855e0739c25040c1aa00e9ea60288d1e10a8af27a38a3e0f28061031c0be39181c200f91d6040812205980c61408ea63028b7a2aa81be2b49bea0439bad031c166070854e4758102048930a05e82ce6f88c32031417b02f9bae76e815a30c946d043c03e297810e3499ca1059c102475803e07080be091850205e8be291a8d7e0599ea105ec2821fc8a42391820d048c87209b41030a08a420408122178a76639187f2158855ea638a0627f9caa0fb86bd048c1c202f99ce09181020e5803e0a085e211d8562157a98e27f8db20fb812291a8d7e30c9ea1048ca420968aaa3f54103475828229081c2391817a2aa810206aa91e178851e04885fe1fca75274a831a0c79d4e28187a9040caaa040826aaac417b4758282290803e07080be09181aa01a822a05ea46a7609ea212b9be905ed1d609181aa070803e0a08a4201a822a0e38e46415aab205e82de312422b0e38e469ef8d7e2dc921619e83be196822a312424721c81c30a08e468788aae3c6a0f60788b620bc91d63c6a0f62ab81e217882662d881c23998245070c5e23c68aae078a0f62d8803e02f81c230b830e6898dba06f8b160f642f31fca9261b241c302f85e223381c26d89c160b3c15a16c8dc50a0c54e1da426719e826613b8c0a3a981b62d88e7e39e8e8230b998a2cb86ca11d84be1f88841099c67a2d8808a21c8e7a3a086662ee8996126839630285f5091e06e099422b0aa8d720bc41ef1cc972212141c701e81260ee41bb36b9f9d063c03e02c418b11386f1058c9ea8dc40db02489d9025d46202f872d004c0a200e809600aa5760048a3e81b822e4758162140835e06a80da06384d6062855a2a68942329a6b5063c03a004a06e05880da02891d608b81aa140802a95d809602884d69c1818e15691d25898489063ded6a659c41036c0a2475822e25680d9058c01208ba06e28f802a95d80960288bea07b83b606240db00a80a20d780da1ac8d59004c01208b802a08a8e89004c02a95d8a5e004803a0718162063992e3be80b1063cf0602c4163028967e5a08c32091875e135401300a809600e80a200b821e0a083022fa83ce108841e004801600685da1c684d60b3849e3508c5e06e8162abaa13206386510c0c02a95d8096028830235f8aae0ff430b11c888d0c0c22e0a0821e02881aa176864225084d50a0c22e08a80a20258abe00a86427b5808a491422b00aa576025802e35f8d822c380cd087c02a21241ef08781ee02580a20f38016a6291d235f8cfe1f88a3e1528839087c03a02580a20f380162af8b12297821e10885da2698bce7b3a6ba08a421f028883a34f87f907bcaae02580a200b822e3a280ce0ff8a3e0f240cf2ab8c71025c02a02880ce2f881ee0259546212821e107a1fe09e41ef07b80ce) (ReplayFast.packedGroup 6 0x31850603594c6243897a2f08cea432a0924278cfa5a240d7004807a62fa3023ba80c6141a10a3169462878aada1fd80d61b5897a2f08b0a33a95be4328c7e427a092944957624d91c6a2640d70048861031c012518a1e2ab680d603184660db9539035c012287a1e2ab694c659280e229184662f08c3217190625ad40cf00490f9032c01266040b702f803e5b8407b01e801266d40af1fc8f1a002a9e62d880ad028ca86186407b02f96c901ac07a0208501018c5021258185011c0121da403b0ab82a2188402b0aa80d5004c02a08b806a02880122ab8e9200e80461768d0d00ec22e01a8e15004c22e01a8e1608b806a02891d6140806213584aa00487c20a98b75004c06a02891d608b850201884d612a8a420d7839600e801239aa8ea0b7aaca139813e07b804a205868211f865d018c06a08b80a2475835e140803a02d84d63978a3e0f280620cd9ada2f7894e03288a203d40cb02887c22dd84862a78a02a8840b701a80a2475850212a84d5025d11a052825901ac6a2087802a108822e01a80ca03d9e9a3289ead01ac22e087803a108809600a80a201a8b9e02d406b0878422135803a00aa57602595860339faa107806a028aaea03780da274a04a1f08a5a39a8c5e2489475036c4d6087802a0e3809601a8012033803aaba80de2b58a7a08b83c210880a269e81429ae854a296816e19c8a0618080d9037c22e00a80a228f8ac2388814269e40cf00483c21358406108803a025802a0e380a22aba1626b9a26227a89ee08b80ce3a291ce9b385ce23187960cc80db0d08815032cc7a32340b769e8df6333816102bce4609d40a712e8001025c5da087408b24b817501dd942653994a1659955019c3161fba25aaf2a74a06789fa0e2405ba8f80b62f981a9014e766086400b2ab81e1000c00203d82b5001c02a3cf40030019dba01480020029e02709400b00181e676e4003002800676e80027a79be209b81d23039c25014c2066d3400b00189c676e400703d80060029b4d001c00607c9be1002c00a70980060009e9e0148c0e10781a9014c0066f882027a0400b00181ce6f840070009e9e2629d7a0019d3a0e085ae002805270981ea07685326d3842a01e841e1789e8e78d9d0a15b8b822ce9e667b6832e207869a3ef8fc640c87b21ed870e112a76e1c58e9e0e6878648c90064258d9a0168eea339a1f23a8405b7a981ba111405300280027a78c127a0820a2d69b4d002c00674e800a6d380527a081ea709842a7a384e27429e3603684f279d9e8207aa56a709405313880027a7898a75e80527099d0a42a8ae278d8fa29c1864a0ea9c9679d88e6220405302d8572252a515002c0027a7820a0769e827098572252a525001c0027a784126d38006101800a0769c25002cba2164893606a40071048de66d340030019b4e0009dba081800a0b19461002c0020874007001800231684261364003001810e03d8006002840674e80aa1089e367a382da0148506157855a9949c267998fca07681963d98002039405317884c9002dd7a0029b4e00184221019e3626c9d3a0b680aa14d83e23f28f6601481da07c9c266f881267e3405303d80523719be247585d1002c41e001c006140818676e83c6029805a0029d3a032806607183926d3808a21782060ba849d019c0ca941817e93aa289002c00a01d80666d34077001850276e80ae742a20e7ff811d019c006029850213da4e1016c00a001850206180ae0299d0a316857a1609d3a799805a3ef8fa60ea9e7646384d9016ddba2e1850e78d400b0298006140818676e9d0a0199e7601d805a15e8009016dd0a02985020199e7601d818676e8a9e30ea8328248912002c9863079d3a2179b4e0818165001c05a00280ea001400b2e18b7e03740070019be202b9d0a0259e8e1059d3a78d800a3ef8fa698c83aa9c1864a79d9616725400b78d80a600181aa04e9be2016800a6d39d0a0f985421a386927999e0a436822607c82da0b9849d025c0ee0029b4e02880066f8805a07c8096518803e0e140ef0029b4e74294523ec8f66029800606a813a02b80ee74ea30a31b8bc203c40ef6f881f22f089dd001c05a0029b4e02b80a674280ea04784ce3e89d7a0019d3a1058c620329e8e03b80f378d80a26d3897e41382da56d80be53240ef230a56a79d40eb03d85e1016dd0a0029b4e01680ae0298506159855e74e81aa99481263ef8fa604781be019c092261400b06680a631680f631e9ea600285e21578b5a06a400b7428b3a0299e3603680f602d80ae0e98fa23eb8fc23a68f8603a841274e80061509d7a799813a1339f0a0ce9be203b80660029c9503bc13a02d9ac601f816a0858226782869217e870e2b18431002c23a0b483260938d7a085800a19fa4961a390d903ac5661579d3a0019d79037c2667a340af0379e8e02b9b4e7a08cbe10a9db9037ccb67a040db02d9d0a18b84c6192802e725807e089816a07181a902bde82742805a0709dba02b9efa1059d3a78d89aa)) (q (ReplayFast.packedGroup 6 0x75b8b4e024930221c8aae08f82da2fd8f5e3e9953e0eb844218b8b6239fa57681b83fd015c172024809e01b80d24c081da98981d21418566096856a0be8e2605d8056129813275ba6522d38fbe3e9905208f953e0eb9292110862e1928632267843697284faa89a89207240570568156730930273f9cce731884e2fc80aa2e1805e9948eae3ef8fc63f28f7e7ed90523d1901a3d9823e11882161a6870e1c49ce201588b203881f2425886e33c862618b87021c188223728d1a2238c4239f9d1107ccb462199d127e5a01618b825210d405721a80562d19c3a8059d11074c1be076417307681726d881d215981bd074c1da01b81f207481bd07cc09e0349b8a6e580aa02481da05c9b629899ba201b9bd62d393022fb9be62e185360f88fbe3e983ae6f0953e19286326fa9b766efa016a8987ea21c81cb39f824e2234093034809206a40d307681ca034806e06f8422074c5063b941cb07c809d046c1ca05d40d310181d9027dafe0249b2a0468ef6344806e6d081da10884066d29b266cd8b8206f850605c9b1207480c26d49b3e2fc869a0f78fbe7ed9052118870e02780d105cc1760608c5d027ca222319b163fc9b55026c1da989817101bd1d6076817601b809a06a838e2c4809e06f8c5e7ea95a603081a71e18045026d1d6024c1da05d81be1578c5d01bc872076806e38b82b607480c23c68edd01bc1760248c5e2ab81da06f82b201b809206989be35ba932026825e1d38e4e01141a707481be2638b662c4824ea95888e3019fbe39f81362c482fa093802e1eb8cf67e680b202d8876088821e06982021bd823d0adc1760248c5d0accb6680c81d901bcb6601b887904cdd221299b9501bc0922d981da04c88e280ca78e7ea8ef601b9b8a07cc1f205d406f076a0322c582b26dd81da80c8e2a3bd88722c581be14181721599b967de8fbe0c28fa639f806e11042b30be8e2a2df887222c843612982b27608e7e0c242b31298b3a01b8fb640d846e2f14173317817504cc87204acaae8c540930248b662218baa05c812a04c8872199866261142071718175076d1d6081411f076811e16942af2d9aa550aac5f2771420705d82ae08182aa05d42af1719b2d0aac1f26eb42a32d48d010a6cc2a04942930a982b2215428b0d681750a0c4ee3a98c2d09fc5029fd84ed05dcf8e05d427781b80b509bcbc201e42672c5859e2c7425b162857213b424b002a9e62d88f1a85c824a8a1407753380be03940130048075022c012022424f00484bd062c01206242470048305090c012149422f004844d01cc01201c422b0048445087c01235e421b0048605082c0120a640c300480c1080c01224c41fb004824107bc01241b41eb004908d079c01222241e300490dd077c01211641db0048f61075c01284d41d30048b01071c0128a541c3004990506fc01217841bb00499d1067c012670419b00498fd065c0125e94187004994505fc0124b64177004946105bc012640416700495bd058c012679414b00495cd050c0124be413f004881104bc01220341270049895047c01220241170049911043c9ee2b740f71838c4903cc23602d40ef00f8f0602d40eb0048d65037ca722a28e91035c10a01e40c7a79800a3c68b6217b40b70048fe5028c01202d96b200480d602d99ce00480c602d803e02880de03a86d20048a5e8d395b903acf06004803e1b440df00f80b603780a229780c642d801200f80b667240a303180b600f8aaa03a82a6028a2029df8eea0048aa601ea29209a8d6667299464238a1e94240eb00480b640b40e700495b9037c0123c199c902dc0b63c480de03980a240040e702f94ce03780be5a3801202d86fe20080c6035807a03980ee2f0837a25b904637140e702d88020af80c6039803e03580ea03bc37a0d940eb00486fe38780be01e8bc20de87de371938252187662418a2a2aa8aee79840e703780be03596963dc80a320082be290921a0288971037c0b636586ea01e80de9549041037c0c602d86ea1d8882e03780be16e964d037c5ae2019e49028c34e0288345035c0120358f1a26d90d651880e60378f1a2ab8ad9039c01212840dfa79800a2d88f1a26da0420378a1619d8825037c01200f8a5ea79800a2d88f1a1df8676353827a36880da0909c75036c0125ac40d73c6803e02d8aae36e89b68108f1201e9d6249a40c7031926603640c703680d602f80c68788f71036c01203580be03196aa43180be2ab8f1a88080d9035c01251880c603587f681680de004926657240df0db801249996c1035c012664969e2ab8f1a880903d031c0c603580c9036c37a53040d743b80c7004807aab68cde179a1e203180be02d8f0a8249d6203593721278d960a4a89643990f640290ce1aa87723718a4611993821708c320fd40d7824aada035854e11940d703180be8788c526f380c616d807a02d8a1e3c280be8788c5a2f08fe2432909e0de845252f40c7004a1e200f94623d5801262fa10a316a3023ba9462878807a) (ReplayFast.packedGroup 6 0x1bea8c5001c01202f8e5600180b600f822e06e84c2066828a08687e603290121e698ba449a186828aa8285085e634589d5001ce5631a89261418dca3c1802232680067ab402305d80920048506251801f0db8075004c012006c09205d40130048eea08b80a200f8a3a02d8f068548071004c1760068072004836e435807626f80b1004c1760db801205d801a01c801e28e80760a9a39d007c07a00787a643c8275007c0a20db8aae02f8142058814a290a8c681b80b60a586fa045401b05d836e01d801a007803e29780b6028801202fa1e2008819a34a80ca1e285ea49040232aaa8c609a885a09c401f0068e5602f84c201dab26297826a066401b007807a00680b601d82a6a4e401f00680b601d8a12395803e1308a3e2a9801214180be0a981c60079f4231991260089f462ae807e0664023060817625e85be14180be3679f42386912e39c9286433816e0bd8ce60ec8c26016401b05d8012365801a01e80a225e8bc24ba81d5006cdca395850602f8022001801a0798c9a7ab401b28e897ea2aa2aa29b810e006402301d80be87890b6032401f02f81b9006d522a5ba24d005c36e05d401302f8185003c056005800e475801205d9a22006810a3cb80b601d86fe0db80d9006c01600391d60068501004c056005800e01a8aae3a4a7b63a28e3638e806229aa70a0048ba602140130038056005806a3a28aae3a48e3638e806229aa70a10980a668880b637782a9003c0220078c0a123813a28688ca02391d601580162ab802639d8f1a3cb8b2e27d89f22658ea61468c86102800e0fc858607d9e4a00d82066a08011009caae015801e0088c0a1238ad628e8a420094023475801613b80560208636023833e18f81b62ab802200e8e7e01482320118049014dfbea5c4047019805500ec03a475801613b805618d808e2ab8e8e08d8d5e02d403b475801602381b600e4023475801602381b6008803b38d8e3239d8e7a1c780f1008d1d600584ee2da8056102863618f801e2ab8b16a5c9fbe04d8312168808a0478f1aa22401f023801647580562ab8e3a0078b6a008803a18f891ea95403b0c78b6a10281b630281462a589f601785a9008c05600786360208e3a00591d606d8052008805600786362da8082023801647581b62ab863e0cf930602d823601b807a03e866600e40232f38022011406703e8129007ce3a0238016475817613ba5d23028066968aa562d98b62007a6ee22e807a2db8099019ce3a2ab91d600584ee302aa562d88e8e0ab808e9748282015806e019807a01188da7c1408f475801601584260a884ed021c22a900403b1a59fbe027401f6f59cfe12c9dad006e06e01e80b62f080a61098055005d1d6005801a02a4017046801e39f8a0a00680160378f2e02d91d6971898200e842a015403b06f8e2a00e84920308056041810a069403b05d81ce08f8dda6fa401f00680160378aae4758212971401b0068016260839606f855a157801e015401b00ea0320e581be156a06e02d808600e8c0a157855600680160378aae2d992ca79f8bc201e80e228ea7e603d81062b38e7604840870a8803b04691d606f855e156839681b80b6015842a6b6826e007c10604282ba011401b15881bd005c1be00e801a0078016037a06e02d808e021855602580ba97b8b22af2811201140bb475811a6b64097037803a81b8016007801a02d808e02185621579f3606485562ab842a41c8b1e1238e967c6abca011a8ea025aab9021d1d6006801e00580ba021897e2f6826637d40bb47580ba10890722c781a902ed1d60468e29023cbb2021826d00ec03a47580aa00e808e475807a199811a81b80baa1e806e38a40bb00e91d6046a06e282888e08a8c8a031a9e67f680c22ed84fd02ac11a06a408f00e80de475808e25fa5c5023c97e02a403b0e58562156855e0d480ba29f8a8a03488ca24581fe0239f360378aae2ee8e9604f8b36341855a04c8aca05ea47e011820e00e413f19c8a6904cc12a6b6408f1578562023896202e80d2285855a07f88ca2a283960d480462b2820e06c803a1af82260bb412b01e806f3cb806d023e0322d98b3202ea83a97b8aae2a28a7e2ee855a07f88ca157856215580de229893a1af82266dc808d02ec55e156855615883962ab896627989fe27c88a6225807a02ea83a80c8b520488e2e39d8dfe02d822a2f09e99048c1222a540bb0e5855e158855a0d4811a47580ba259889627f8a022ab824a04a9f2a84f81ed04ac07a81b80b68da8bc26b641231a584d1037c0de01e897a05d411b1078055040c46a06740f727889f205740e3a958b1e71f40ab22580aa107842204089ee82940df25a8129026c97602680be06740d31b780dd029ddb60299bdd02ac41e048407f0a9aaca1d2a0de01f81a1022cc2e022813e169409f17d864e03d409b25d96d9024c0be0d6819501bcbc202d405303f8051017cb6a2c54057475809e0348172015805e0469c09017c092026817202780560348492129806e))) (ReplayFast.packedGroup 5 0x817643f80060788fd229085ca008805a005805200780560a681d61d780127d0912e44d9076412aa7203a801a413a8ea06880d60a78101001cfd200a81d60da821a1db8f020788a4217280060a68c668fa912e41d8fea1e4904eac982de00280d603f829e751829204080b606081a200985520f48035001cfd20da821a0788a4200385d209586c603a8006004402b3f490fe00f80b629082a6855807200a9cbe004402b36586ea7668ffa03aa1b629740271c38209008eb22033401f9c580cd006e766033401781680cd002c70e04b400717286da765400303680be01180020018241000c002008800600b8f1a009800a3208019000c0be001819a01c804601280b634a81de0088aaa28a800e00b801e090804e0058002398a7d2a4795da445910e1dd86ba0bf8f923ff823a07a832a19a814e0e785d209f401700180be06682420078072011804a008800e309802a03385d200c803a9d483ea03983fa005403b02f8006066804a02d8d2a06181ea17a878e3329d9100ccaaa001851618285d500ac0be0118006066804a0088aaa28a898e00384661fc805e00c8a3600e804200aa01e166405f957890a06a402300180be066805e395801e00180be008818e02d8d7e297a38e0a5827a011a752061405f001802e02f8072090803e02d8a5e017804602ba01a033a312061405f02f800606640573baa152007c01e01c400702f80060a28195007c0ee06240170d58195001c00605d400f0038015001c01e02f80060158125016e1e2033405702f817e2908255014e092033404b00f862e090404703680060a640273c6887e00940170058001010cdbe313400f003824500ee92614b40370108285009c00e054402339584c1006c00e1df40170038871004d0020614007006800602f819e05d8012005802200782be2908376355a1ba8eca3620d0826293881ae068816a0e3a81a324874e06a8e7e26d402305d80160048a860c59ba601e80a20088a42355a362098802636ba81a01f8d721e7402702f80b6032872206e40230078175005c01200880160af80be090803e36fa04202880b69ec8a5e070827a35f81fa726401702f80060088016059402300485062518241001c01202f800601c8aae008a27a3c6a042032821a8868076898828e3e68079008c01a00180722ab81e2090801601d8a42)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z250:=zu 5 0 [4,7,21] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1332:=zl 25 0 [24,29,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1363:=zu 26 0 [27,24,10] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1481:=zu 28 0 [30,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1572:=m.sepC 30 (by decide)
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
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1860:=zl 35 0 [34,33,39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2472:=zu 47 1 [45,43,39] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2634:=zu 51 0 [50,55,35] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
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
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2953:=zu 57 0 [56,61,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  intro h16 h30 h38 h56 h72 h78 h84 h92 h94 h102 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s27356 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 25 4 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z988,(R (zp true [7,22,62] [] 0 0 (by decide)) u72 72),Z988,Z988⟩,⟨Z1617,(zp true [21,26,28] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.2.2.1.1.2.2,(zp false [5,53,63] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z182,(zb 61 0 (by decide)),Z182,Z182⟩,⟨(R Z1147 u94 94),(zp true [11,14,59] [] 0 0 (by decide)),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1887,(zp true [25,31,38] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk113.2.2.2.2.1.1,(R (R (zp false [17,29,39] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z368 16),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1281,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1281,Z1281⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u38 38) u102 102),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R Z3100 u92 92),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [35,61] [32] 0 1 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R Z1434 u20 20),(zp true [14,21,25] [] 0 0 (by decide)),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,5,33] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(R u56 (zu 63 0 [62,55,31] (by decide)) 56)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 31 2 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1042,(R (zp true [7,26,62] [] 0 0 (by decide)) u72 72),Z1042,Z1042⟩,⟨(R (R Z1675 u80 80) u94 94),(zp true [21,59,62] [] 0 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R (R Z2781 u102 102) u120 120),(zp false [9,17,53] [] 0 0 (by decide)),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [7,21] [16] 1 0 (by decide)) u72 72),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1166,(zp true [11,22,38] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z2028,(zp true [26,31,35] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨Z2975,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u30 30) u94 94),Z2975,Z2975⟩⟩,⟨⟨Z472,(zp true [14,59] [32] 0 1 (by decide)),Z472,Z472⟩,⟨Z1316,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1316,Z1316⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(R (R (zp false [5,29] [40] 1 0 (by decide)) u30 30) u94 94),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,⟨bk109.2.2.2.2.2.1,(R (R (R (zp false [27,29,63] [] 0 0 (by decide)) u30 30) u92 92) u94 94),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (zp true [7,11,25] [] 0 0 (by decide)) u72 72),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1510,(zp true [14,25,26] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp false [3,29,33] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 41 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1089,(R (R (R (zp true [7,37,38] [] 0 0 (by decide)) u38 38) u72 72) u102 102),Z1089,Z1089⟩,⟨Z1781,(zp true [22,28,38] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨Z2831,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),Z2831,Z2831⟩⟩,⟨⟨Z300,(R (R (R (zp true [7,37] [32] 0 1 (by decide)) u38 38) u72 72) u102 102),Z300,Z300⟩,⟨Z1188,(zp true [11,26,38] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨(R (R (R Z2098 u72 72) u102 102) u120 120),(R (R (zp true [28,31,37] [] 0 0 (by decide)) u38 38) u102 102),(R (R (R Z2098 u72 72) u102 102) u120 120),(R (R (R Z2098 u72 72) u102 102) u120 120)⟩,⟨Z2996,(R (R (zp false [20,29,57] [] 0 0 (by decide)) u30 30) u94 94),Z2996,Z2996⟩⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [22,37] [32] 0 1 (by decide)) u38 38) u102 102),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨bk109.1.2.2.1.1,(zp false [18,23] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3201,(R (R (zp false [29,39,53] [] 0 0 (by decide)) u30 30) u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [7,13,38] [] 0 0 (by decide)) u72 72) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1581,(zp true [14,28,31] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,17,20] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 9 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 3 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R Z1119 u30 30),(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1853,(R (R (zp true [22,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1853,Z1853⟩,⟨(R u56 Z2851 56),(zp false [17,18,20] [] 0 0 (by decide)),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R Z350 u72 72),(R (R (zp true [11,37] [32] 0 1 (by decide)) u38 38) u102 102),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u56 Z1216 56),(zp true [11,31,41] [] 0 0 (by decide)),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2205,(R (R (zp true [31,37,38] [] 0 0 (by decide)) u38 38) u102 102),Z2205,Z2205⟩,⟨bk107.2.2.1.2.2.1,(R (R (zp false [23,29,57] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [28,31] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1407 u92 92),(R (zp true [13,31,61] [] 0 0 (by decide)) u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u112 Z2472 112),(R (R (zp false [29,51] [40] 1 0 (by decide)) u30 30) u94 94),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3242,(zp false [39,51,54] [] 0 0 (by decide)),Z3242,Z3242⟩⟩,⟨⟨(R u84 Z924 84),(R (zp true [7,21,25] [] 0 0 (by decide)) u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1601,(R (R (zp true [14,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z1601,Z1601⟩,⟨(R u56 Z2645 56),(R (R (R (zp false [5,27,29] [] 0 0 (by decide)) u30 30) u92 92) u94 94),(R u56 Z2645 56),(R u56 Z2645 56)⟩,(zb 18 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 26 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u84 Z1021 84),(R (zp true [7,25,35] [] 0 0 (by decide)) u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1622,(R (R (zp true [21,28,37] [] 0 0 (by decide)) u38 38) u102 102),Z1622,Z1622⟩,⟨bk113.2.2.1.2.2.2,(R (R (zp false [6,20,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z194,(zb 61 3 (by decide)),Z194,Z194⟩,⟨Z1151,(zp true [11,21,25] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨(R Z1913 u38 38),(zp true [25,31,62] [] 0 0 (by decide)),(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨Z2942,(R (R (zp false [17,29,57] [] 0 0 (by decide)) u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z373 16),(R (R (R (zp true [13,37] [32] 0 1 (by decide)) u38 38) u78 78) u102 102),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1292,(R (R (R (zp true [13,14,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1292,Z1292⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u38 38) u102 102),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R Z3104 u92 92),(R (R (zp false [24,29,57] [] 0 0 (by decide)) u30 30) u94 94),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [37,41] [32] 0 1 (by decide)) u38 38) u102 102),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1477,(zp true [14,21,41] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [3,6,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(R u56 (zu 63 0 [59,55,31] (by decide)) 56)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 33 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1057,(R (zp true [7,28,38] [] 0 0 (by decide)) u72 72),Z1057,Z1057⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [22,25,41] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨(R Z2785 u102 102),(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z249,(R (zp true [7,25] [16] 1 0 (by decide)) u72 72),Z249,Z249⟩,⟨Z1173,(zp true [11,22,62] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨Z2041,(zp true [26,31,61] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨Z2982,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z2982,Z2982⟩⟩,⟨⟨Z485,(zp true [21,28] [32] 0 1 (by decide)),Z485,Z485⟩,⟨Z1323,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1323,Z1323⟩,⟨bk45.2.1.1.1.1,(R (R (zp false [6,29] [40] 1 0 (by decide)) u30 30) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3153,(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),Z3153,Z3153⟩⟩,⟨⟨(R Z776 u111 111),(R (R (R (zp true [7,11,37] [] 0 0 (by decide)) u38 38) u72 72) u102 102),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1516 u94 94),(zp true [14,25,41] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk113.1.2.2.1.1,(R (R (zp false [3,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 42 2 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1094,(R (R (R (zp true [7,37,62] [] 0 0 (by decide)) u38 38) u72 72) u102 102),Z1094,Z1094⟩,⟨bk43.1.1.2.2.1.2,(zp true [22,31,35] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨(R Z2835 u120 120),(R (R (zp false [9,29,51] [] 0 0 (by decide)) u30 30) u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z320,(R (zp true [7,61] [32] 0 1 (by decide)) u72 72),Z320,Z320⟩,⟨Z1193,(zp true [11,26,62] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [28,31,61] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk43.2.2.2.2.1.2,(R (R (zp false [23,24,29] [] 0 0 (by decide)) u30 30) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [25,28] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1362,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1362,Z1362⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [20,29] [40] 1 0 (by decide)) u30 30) u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R Z3208 u94 94),(R (R (zp false [29,51,54] [] 0 0 (by decide)) u30 30) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,14,21] [] 0 0 (by decide)) u72 72),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1585,(zp true [14,28,41] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,17,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 13 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(m.conC 9 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1125,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z1125,Z1125⟩,⟨Z1863,(zp true [22,59,62] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨(R u56 Z2855 56),(zp false [17,20,53] [] 0 0 (by decide)),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨Z356,(zp true [11,61] [32] 0 1 (by decide)),Z356,Z356⟩,⟨(R u84 Z1228 84),(zp true [11,35,41] [] 0 0 (by decide)),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u38 38) u102 102),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3063,(zp false [23,39,51] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨(R u16 Z577 16),(zp true [28,62] [16] 1 0 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1411 u92 92),(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),(R (R (zp false [29,63] [40] 1 0 (by decide)) u30 30) u94 94),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩,⟨Z3255,(zp false [51,54,57] [] 0 0 (by decide)),Z3255,Z3255⟩⟩,⟨⟨Z936,(R (zp true [7,21,38] [] 0 0 (by decide)) u72 72),Z936,Z936⟩,⟨Z1605,(zp true [14,38,59] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨(R u84 Z2664 84),(R (R (zp false [5,29,30] [] 0 0 (by decide)) u30 30) u94 94),(R u84 Z2664 84),(R u84 Z2664 84)⟩,(zb 20 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 28 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u84 Z1028 84),(R (zp true [7,25,62] [] 0 0 (by decide)) u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1632,(R (R (zp true [21,31,37] [] 0 0 (by decide)) u38 38) u102 102),Z1632,Z1632⟩,⟨Z2731,(R (R (zp false [6,29,39] [] 0 0 (by decide)) u30 30) u94 94),Z2731,Z2731⟩⟩,⟨⟨bk1.2.2.1.1.1,(m.conC 6 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1155,(zp true [11,21,41] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨(R Z1939 u102 102),(R (R (zp true [25,37,62] [] 0 0 (by decide)) u38 38) u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2953,(R (R (zp false [18,20,29] [] 0 0 (by decide)) u30 30) u94 94),Z2953,Z2953⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1304,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z1304,Z1304⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,24] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [24,53,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R Z665 u78 78),(zp true [41,61] [32] 0 1 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1489 u30 30),(zp true [14,22,26] [] 0 0 (by decide)),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,17,33] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(R u112 (zu 63 1 [62,59,47] (by decide)) 112)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 35 2 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1068,(R (R (R (zp true [7,31,37] [] 0 0 (by decide)) u38 38) u72 72) u102 102),Z1068,Z1068⟩,⟨Z1731,(zp true [22,26,28] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R u56 Z2795 56),(zp false [9,23,57] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z270 u38 38),(R (zp true [7,28] [16] 1 0 (by decide)) u72 72),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1178,(R (R (zp true [11,25,37] [] 0 0 (by decide)) u38 38) u102 102),Z1178,Z1178⟩,⟨(R Z2047 u111 111),(R (R (zp true [26,37,41] [] 0 0 (by decide)) u38 38) u102 102),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2987,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z2987,Z2987⟩⟩,⟨⟨Z499,(zp true [21,59] [16] 1 0 (by decide)),Z499,Z499⟩,⟨(R Z1330 u30 30),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨bk45.1.2.1.2.2.1,(zp false [9,24] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R Z3180 u30 30),(R (R (zp false [29,30,51] [] 0 0 (by decide)) u30 30) u94 94),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R u16 Z782 16),(R (R (zp true [7,13,14] [] 0 0 (by decide)) u72 72) u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1573,(zp true [14,26,28] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [5,6,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨Z87,(m.conC 4 (by decide)),Z87,Z87⟩,⟨Z1099,(R (zp true [7,59,61] [] 0 0 (by decide)) u72 72),Z1099,Z1099⟩,⟨bk107.1.1.2.2.2.2,(zp true [22,31,61] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u56 Z2841 56),(zp false [9,30,57] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z341,(zp true [11,22] [16] 1 0 (by decide)),Z341,Z341⟩,⟨Z1197,(zp true [11,28,38] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z2175,(R (R (zp true [28,37,59] [] 0 0 (by decide)) u38 38) u102 102),Z2175,Z2175⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [26,28] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1381,(R (R (R (zp true [13,28,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1381,Z1381⟩,⟨bk45.2.1.2.1.2.2,(zp false [23,53] [40] 1 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3232,(R (R (zp false [29,53,57] [] 0 0 (by decide)) u30 30) u94 94),Z3232,Z3232⟩⟩,⟨⟨(R Z904 u20 20),(R (zp true [7,14,28] [] 0 0 (by decide)) u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1589,(zp true [14,31,35] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk113.2.1.1.1.2.2,(R (R (zp false [5,20,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨Z159,(m.conC 2 (by decide)),Z159,Z159⟩,⟨Z1133,(zp true [11,14,22] [] 0 0 (by decide)),Z1133,Z1133⟩,⟨Z1875,(R (R (zp true [25,26,37] [] 0 0 (by decide)) u38 38) u102 102),Z1875,Z1875⟩,⟨(R u56 Z2859 56),(R (R (zp false [17,24,29] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z360,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),Z360,Z360⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R (zp true [11,37,62] [] 0 0 (by decide)) u38 38) u102 102),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨bk107.1.2.2.2.2.1,(zp true [31,41,61] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3073,(zp false [23,51,54] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨Z606,(zp true [31,38] [16] 1 0 (by decide)),Z606,Z606⟩,⟨Z1417,(R (R (R (zp true [13,37,59] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1417,Z1417⟩,⟨bk49.1.1.1.1.2.2,(zp false [51,53] [40] 1 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨(R Z3262 u111 111),(zp false [53,57,63] [] 0 0 (by decide)),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R Z959 u20 20),(R (zp true [7,22,25] [] 0 0 (by decide)) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1609,(zp true [14,59,62] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨(R Z2675 u120 120),(R (R (zp false [5,29,53] [] 0 0 (by decide)) u30 30) u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩,(zb 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 30 3 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R (R u84 Z1037 84) u92 92),(R (R (R (zp true [7,26,37] [] 0 0 (by decide)) u38 38) u72 72) u102 102),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1660,(R (R (zp true [21,37,59] [] 0 0 (by decide)) u38 38) u102 102),Z1660,Z1660⟩,⟨(R u56 Z2749 56),(zp false [6,54,57] [] 0 0 (by decide)),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 62 4 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1160,(zp true [11,22,26] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z2020,(zp true [26,28,31] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2962,(R (R (zp false [18,29,39] [] 0 0 (by decide)) u30 30) u94 94),Z2962,Z2962⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [14,31] [32] 0 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1309,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z1309,Z1309⟩,⟨bk107.2.1.2.2.1.1,(zp false [5,18] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨bk109.2.2.2.1.2.1,(R (R (R (zp false [27,29,51] [] 0 0 (by decide)) u30 30) u92 92) u94 94),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨Z750,(R (R (zp true [7,11,13] [] 0 0 (by decide)) u72 72) u78 78),Z750,Z750⟩,⟨Z1503,(R (R (zp true [14,22,37] [] 0 0 (by decide)) u38 38) u102 102),Z1503,Z1503⟩,⟨Z2522,(R (R (zp false [3,24,29] [] 0 0 (by decide)) u30 30) u94 94),Z2522,Z2522⟩,(zu 63 1 [61,59,31] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 38 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1077,(R (zp true [7,31,62] [] 0 0 (by decide)) u72 72),Z1077,Z1077⟩,⟨Z1771,(zp true [22,26,61] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨Z2807,(zp false [9,24,57] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (zp true [7,35] [16] 1 0 (by decide)) u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1184,(zp true [11,26,28] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z2056,(zp true [26,59,61] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨Z2992,(R (R (zp false [20,29,39] [] 0 0 (by decide)) u30 30) u94 94),Z2992,Z2992⟩⟩,⟨⟨(R Z506 u78 78),(zp true [22,25] [16] 1 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1342,(R (R (R (zp true [13,25,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1342,Z1342⟩,⟨bk109.1.2.2.2.1,(R (R (zp false [17,29] [40] 1 0 (by decide)) u30 30) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R Z3184 u30 30),(R (R (zp false [29,30,63] [] 0 0 (by decide)) u30 30) u94 94),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨(R u16 Z789 16),(R (R (zp true [7,13,26] [] 0 0 (by decide)) u72 72) u78 78),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1577,(zp true [14,26,38] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk113.1.2.2.2.2.2,(zp false [5,9,17] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 48 4 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1107,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z1107,Z1107⟩,⟨Z1837,(R (R (zp true [22,37,38] [] 0 0 (by decide)) u38 38) u102 102),Z1837,Z1837⟩,⟨(R u56 Z2845 56),(zp false [9,53,57] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z345,(zp true [11,28] [32] 0 1 (by decide)),Z345,Z345⟩,⟨(R u56 Z1205 56),(zp true [11,28,62] [] 0 0 (by decide)),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2201,(zp true [28,61,62] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨bk107.2.2.2.1.1,(R (R (zp false [23,29,39] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [26,41] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1385,(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1385,Z1385⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3237,(R (R (zp false [29,57,63] [] 0 0 (by decide)) u30 30) u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u84 Z920 84),(R (zp true [7,14,38] [] 0 0 (by decide)) u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1593,(zp true [14,31,59] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨Z2628,(zp false [5,23,51] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨(R u84 Z175 84),(m.conC 8 (by decide)),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1143 u94 94),(zp true [11,14,31] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1882,(zp true [25,28,35] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2893,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z2893,Z2893⟩⟩,⟨⟨(R u16 Z364 16),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1258,(zp true [11,59,62] [] 0 0 (by decide)),Z1258,Z1258⟩,⟨bk107.1.2.2.1.2.1,(zp true [31,61,62] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3078,(zp false [23,53,57] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨(R Z615 u92 92),(zp true [31,61] [16] 1 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1425,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1425,Z1425⟩,⟨(R u49 Z2505 49),(zp false [57,63] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u56 (zu 63 0 [62,61,55] (by decide)) 56)⟩,⟨⟨(R u84 Z969 84),(R (zp true [7,22,35] [] 0 0 (by decide)) u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1613,(R (R (zp true [21,25,37] [] 0 0 (by decide)) u38 38) u102 102),Z1613,Z1613⟩,⟨bk49.2.2.1.2.1,(zp false [5,30,53] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 25 5 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u84 Z1016 84),(R (zp true [7,25,26] [] 0 0 (by decide)) u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1618,(R (R (zp true [21,26,37] [] 0 0 (by decide)) u38 38) u102 102),Z1618,Z1618⟩,⟨bk113.2.2.1.1.2.1,(R (R (zp false [6,9,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u84 Z183 84),(zb 61 1 (by decide)),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1148,(zp true [11,14,61] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1888,(zp true [25,31,41] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨bk113.2.2.2.1.2.1,(R (R (zp false [17,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z370 16),(R (R (R (zp true [13,37] [16] 0 0 (by decide)) u38 38) u78 78) u102 102),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1283,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z1283,Z1283⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp true [37,41,62] [] 0 0 (by decide)) u38 38) u102 102),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R Z3101 u92 92),(R (R (zp false [24,29,30] [] 0 0 (by decide)) u30 30) u94 94),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [35,62] [32] 0 1 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R Z1437 u20 20),(zp true [14,21,28] [] 0 0 (by decide)),(R Z1437 u20 20),(R Z1437 u20 20)⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,5,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(R u56 (zu 63 0 [61,59,55] (by decide)) 56)⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 31 3 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1044,(R (zp true [7,28,31] [] 0 0 (by decide)) u72 72),Z1044,Z1044⟩,⟨(R (R Z1676 u80 80) u92 92),(zp true [22,25,26] [] 0 0 (by decide)),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R Z2782 u120 120),(zp false [9,17,63] [] 0 0 (by decide)),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [7,21] [32] 0 1 (by decide)) u72 72),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1167,(zp true [11,22,41] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z2029,(R (R (zp true [26,31,37] [] 0 0 (by decide)) u38 38) u102 102),Z2029,Z2029⟩,⟨Z2976,(zp false [18,54,63] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨Z475,(zp true [14,61] [32] 0 1 (by decide)),Z475,Z475⟩,⟨Z1317,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1317,Z1317⟩,⟨bk107.2.1.1.2.2.2,(zp false [5,51] [40] 1 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨bk109.2.2.2.2.1,(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (zp true [7,11,26] [] 0 0 (by decide)) u72 72),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1513 u94 94),(zp true [14,25,28] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [3,29,39] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 41 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1090,(R (R (R (zp true [7,37,41] [] 0 0 (by decide)) u38 38) u72 72) u102 102),Z1090,Z1090⟩,⟨(R Z1782 u102 102),(zp true [22,28,59] [] 0 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2832,(R (R (zp false [9,29,30] [] 0 0 (by decide)) u30 30) u94 94),Z2832,Z2832⟩⟩,⟨⟨Z308,(R (zp true [7,61] [16] 0 0 (by decide)) u72 72),Z308,Z308⟩,⟨Z1189,(zp true [11,26,41] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [28,31,38] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2997,(R (R (zp false [20,29,63] [] 0 0 (by decide)) u30 30) u94 94),Z2997,Z2997⟩⟩,⟨⟨(R Z511 u78 78),(zp true [22,61] [32] 0 1 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3205,(R (R (zp false [29,39,54] [] 0 0 (by decide)) u30 30) u94 94),Z3205,Z3205⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [7,13,59] [] 0 0 (by decide)) u72 72) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1582,(zp true [14,28,35] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,17,23] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 55 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R Z1121 u30 30),(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1858,(zp true [22,38,59] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R u56 Z2852 56),(R (R (zp false [17,18,29] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z351 u72 72),(zp true [11,41] [16] 1 0 (by decide)),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R u56 Z1217 56),(zp true [11,31,59] [] 0 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨bk43.1.2.2.2.2.1,(R (R (zp true [31,37,41] [] 0 0 (by decide)) u38 38) u102 102),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z3047,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u30 30) u94 94),Z3047,Z3047⟩⟩,⟨⟨Z559,(R (R (zp true [28,37] [32] 0 1 (by decide)) u38 38) u102 102),Z559,Z559⟩,⟨(R Z1408 u92 92),(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u112 Z2475 112),(R (R (zp false [29,53] [40] 1 0 (by decide)) u30 30) u94 94),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3246,(zp false [39,53,54] [] 0 0 (by decide)),Z3246,Z3246⟩⟩,⟨⟨(R u84 Z925 84),(R (zp true [7,21,26] [] 0 0 (by decide)) u72 72),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1602,(R (R (zp true [14,37,59] [] 0 0 (by decide)) u38 38) u102 102),Z1602,Z1602⟩,⟨(R Z2652 u20 20),(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),(R Z2652 u20 20),(R Z2652 u20 20)⟩,(zb 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 26 5 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u84 Z1022 84),(R (R (R (zp true [7,25,37] [] 0 0 (by decide)) u38 38) u72 72) u102 102),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1624,(zp true [21,28,38] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨bk113.2.2.1.2.2.1,(R (R (zp false [6,23,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 61 4 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1152,(zp true [11,21,26] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨bk109.1.1.2.2.2.2,(zp true [25,35,61] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2946,(R (R (zp false [17,29,63] [] 0 0 (by decide)) u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z406,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z406,Z406⟩,⟨Z1293,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1293,Z1293⟩,⟨bk43.2.1.2.2.1.1,(zp true [59,61,62] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3105,(R (R (zp false [24,29,63] [] 0 0 (by decide)) u30 30) u94 94),Z3105,Z3105⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [37,59] [32] 0 1 (by decide)) u38 38) u102 102),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1481,(zp true [14,21,59] [] 0 0 (by decide)),Z1481,Z1481⟩,⟨bk113.1.1.2.1.1,(R (R (zp false [3,9,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zu 63 1 [62,61,59] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 33 2 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1063,(R (zp true [7,28,59] [] 0 0 (by decide)) u72 72),Z1063,Z1063⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [22,25,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R (R Z2786 u102 102) u120 120),(R (R (zp false [9,20,29] [] 0 0 (by decide)) u30 30) u94 94),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨Z250,(R (zp true [7,25] [32] 0 1 (by decide)) u72 72),Z250,Z250⟩,⟨Z1175,(zp true [11,25,26] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨(R Z2043 u111 111),(zp true [26,31,62] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2983,(R (R (zp false [20,24,29] [] 0 0 (by decide)) u30 30) u94 94),Z2983,Z2983⟩⟩,⟨⟨Z488,(R (R (zp true [21,37] [16] 0 0 (by decide)) u38 38) u102 102),Z488,Z488⟩,⟨Z1327,(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),Z1327,Z1327⟩,⟨bk45.1.2.2.1.2.2,(zp false [6,53] [40] 1 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3158,(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z778 16),(R (zp true [7,11,59] [] 0 0 (by decide)) u72 72),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1517 u94 94),(zp true [14,25,59] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk113.1.2.2.1.2.1,(R (R (zp false [3,29,57] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 42 4 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1095,(R (zp true [7,38,59] [] 0 0 (by decide)) u72 72),Z1095,Z1095⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u38 38) u102 102),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R Z2836 u120 120),(R (R (zp false [9,29,53] [] 0 0 (by decide)) u30 30) u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z321,(R (zp true [7,62] [16] 1 0 (by decide)) u72 72),Z321,Z321⟩,⟨Z1194,(zp true [11,28,31] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [28,31,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk43.2.2.2.1.2.1,(R (R (R (zp false [23,27,29] [] 0 0 (by decide)) u30 30) u92 92) u94 94),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(zp true [25,31] [16] 1 0 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1363,(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),Z1363,Z1363⟩,⟨(R (R u109 Z2328 109) u111 111),(zp false [23,24] [40] 1 0 (by decide)),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R Z3209 u94 94),(R (R (zp false [29,51,57] [] 0 0 (by decide)) u30 30) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,14,22] [] 0 0 (by decide)) u72 72),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1586,(zp true [14,28,59] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.2.1.2.1.1,(R (R (zp false [5,18,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 55 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1127,(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),Z1127,Z1127⟩,⟨Z1869,(zp true [22,61,62] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R u56 Z2856 56),(R (R (zp false [17,23,29] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z357,(zp true [11,62] [16] 1 0 (by decide)),Z357,Z357⟩,⟨Z1229,(zp true [11,35,62] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨bk43.1.2.1.2.2.2,(zp true [31,38,59] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3065,(zp false [23,39,53] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨Z579,(zp true [28,62] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1412,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1412,Z1412⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),(zp false [30,51] [40] 1 0 (by decide)),(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩,⟨(R Z3258 u111 111),(zp false [51,54,63] [] 0 0 (by decide)),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z954,(R (zp true [7,21,59] [] 0 0 (by decide)) u72 72),Z954,Z954⟩,⟨Z1606,(zp true [14,41,59] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨(R u84 Z2669 84),(R (R (zp false [5,29,33] [] 0 0 (by decide)) u30 30) u94 94),(R u84 Z2669 84),(R u84 Z2669 84)⟩,(zb 20 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 28 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u84 Z1031 84),(R (zp true [7,26,28] [] 0 0 (by decide)) u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u16 Z1633 16),(R (R (zp true [21,35,37] [] 0 0 (by decide)) u38 38) u102 102),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2734,(R (R (zp false [6,29,53] [] 0 0 (by decide)) u30 30) u94 94),Z2734,Z2734⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 62 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1157,(zp true [11,21,59] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z1996,(zp true [25,59,61] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2958,(R (R (zp false [18,23,29] [] 0 0 (by decide)) u30 30) u94 94),Z2958,Z2958⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1305,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1305,Z1305⟩,⟨bk43.2.2.1.1.1,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨bk45.2.2.1.2.2.2,(R (R (R (zp false [27,29,30] [] 0 0 (by decide)) u30 30) u92 92) u94 94),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩,⟨⟨(R u16 Z682 16),(zp true [41,62] [32] 0 1 (by decide)),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1490 u30 30),(zp true [14,22,28] [] 0 0 (by decide)),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [3,18,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zu 63 1 [62,59,31] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 36 2 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1070,(R (zp true [7,31,38] [] 0 0 (by decide)) u72 72),Z1070,Z1070⟩,⟨Z1745,(zp true [22,26,31] [] 0 0 (by decide)),Z1745,Z1745⟩,⟨(R u56 Z2796 56),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z272 u38 38),(R (zp true [7,28] [32] 0 1 (by decide)) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1180,(zp true [11,25,59] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨(R Z2048 u111 111),(R (R (zp true [26,37,59] [] 0 0 (by decide)) u38 38) u102 102),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2988,(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),Z2988,Z2988⟩⟩,⟨⟨Z500,(zp true [21,59] [32] 0 1 (by decide)),Z500,Z500⟩,⟨(R Z1332 u30 30),(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨bk45.2.1.1.2.2.2,(R (R (zp false [9,29] [40] 1 0 (by decide)) u30 30) u94 94),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R Z3181 u30 30),(R (R (zp false [29,30,53] [] 0 0 (by decide)) u30 30) u94 94),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R u16 Z783 16),(R (R (zp true [7,13,21] [] 0 0 (by decide)) u72 72) u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1574,(zp true [14,26,31] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk113.1.2.2.2.1,(zp false [5,6,51] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(m.conC 10 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1101,(R (zp true [7,59,62] [] 0 0 (by decide)) u72 72),Z1101,Z1101⟩,⟨bk107.1.1.2.2.2.1,(zp true [22,31,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u56 Z2842 56),(zp false [9,39,57] [] 0 0 (by decide)),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z342,(zp true [11,25] [16] 1 0 (by decide)),Z342,Z342⟩,⟨Z1199,(zp true [11,28,41] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨Z2176,(R (R (zp true [28,37,61] [] 0 0 (by decide)) u38 38) u102 102),Z2176,Z2176⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [26,31] [16] 1 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1382,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z1382,Z1382⟩,⟨bk45.2.2.1.2.1,(R (R (zp false [24,29] [40] 1 0 (by decide)) u30 30) u94 94),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨Z3234,(R (R (zp false [29,53,63] [] 0 0 (by decide)) u30 30) u94 94),Z3234,Z3234⟩⟩,⟨⟨(R Z905 u20 20),(R (zp true [7,14,31] [] 0 0 (by decide)) u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1590,(R (R (zp true [14,31,37] [] 0 0 (by decide)) u38 38) u102 102),Z1590,Z1590⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,20,53] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨(R Z162 u20 20),(zb 59 0 (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1134,(zp true [11,14,25] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨Z1876,(zp true [25,26,59] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R u56 Z2864 56),(zp false [17,24,53] [] 0 0 (by decide)),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u16 Z361 16),(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1254,(zp true [11,41,59] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨bk107.1.2.2.2.1.2,(zp true [31,41,62] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3074,(zp false [23,51,57] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(zp true [31,41] [32] 0 1 (by decide)),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1419,(R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1419,Z1419⟩,⟨bk49.1.1.1.2.1,(zp false [51,54] [40] 1 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨(R Z3263 u111 111),(zp false [54,57,63] [] 0 0 (by decide)),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z960 u20 20),(R (zp true [7,22,26] [] 0 0 (by decide)) u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1610,(zp true [14,61,62] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨Z2681,(R (R (zp false [5,29,54] [] 0 0 (by decide)) u30 30) u94 94),Z2681,Z2681⟩,(zb 21 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 5 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R (R u84 Z1039 84) u92 92),(R (zp true [7,26,38] [] 0 0 (by decide)) u72 72),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (zp true [21,37,61] [] 0 0 (by decide)) u38 38) u102 102),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R Z2759 u38 38),(zp false [6,57,63] [] 0 0 (by decide)),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 62 5 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1161,(zp true [11,22,28] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z2021,(R (R (zp true [26,28,37] [] 0 0 (by decide)) u38 38) u102 102),Z2021,Z2021⟩,⟨Z2963,(R (R (zp false [18,29,51] [] 0 0 (by decide)) u30 30) u94 94),Z2963,Z2963⟩⟩,⟨⟨Z455,(zp true [14,31] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1310,(R (zp true [13,21,61] [] 0 0 (by decide)) u78 78),Z1310,Z1310⟩,⟨bk107.2.1.2.1.1,(zp false [5,23] [40] 1 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨bk109.2.2.2.1.1,(R (R (R (zp false [27,29,53] [] 0 0 (by decide)) u30 30) u92 92) u94 94),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨Z761,(R (zp true [7,11,14] [] 0 0 (by decide)) u72 72),Z761,Z761⟩,⟨Z1506,(zp true [14,22,59] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk49.1.2.1.2.2.1,(R (R (R (zp false [3,27,29] [] 0 0 (by decide)) u30 30) u92 92) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(R u112 (zu 63 1 [61,47,31] (by decide)) 112)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 38 3 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1082,(R (R (R (zp true [7,35,37] [] 0 0 (by decide)) u38 38) u72 72) u102 102),Z1082,Z1082⟩,⟨Z1772,(zp true [22,26,62] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨Z2827,(R (R (R (zp false [9,27,29] [] 0 0 (by decide)) u30 30) u92 92) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R (zp true [7,35] [32] 0 1 (by decide)) u72 72),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1185,(zp true [11,26,31] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨(R u56 Z2059 56),(zp true [26,59,62] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2993,(R (R (zp false [20,29,51] [] 0 0 (by decide)) u30 30) u94 94),Z2993,Z2993⟩⟩,⟨⟨(R Z507 u78 78),(zp true [22,26] [16] 1 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1343,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z1343,Z1343⟩,⟨bk109.2.1.1.1.1,(zp false [17,51] [40] 1 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3186,(R (R (zp false [29,33,53] [] 0 0 (by decide)) u30 30) u94 94),Z3186,Z3186⟩⟩,⟨⟨(R u16 Z791 16),(R (R (zp true [7,13,28] [] 0 0 (by decide)) u72 72) u78 78),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1578,(zp true [14,26,59] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [5,9,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 6 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 48 5 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1108,(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),Z1108,Z1108⟩,⟨Z1840,(R (R (zp true [22,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z1840,Z1840⟩,⟨(R u56 Z2846 56),(zp false [9,53,63] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z346,(zp true [11,31] [16] 1 0 (by decide)),Z346,Z346⟩,⟨Z1209,(zp true [11,31,35] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨Z2202,(R (R (zp true [31,35,37] [] 0 0 (by decide)) u38 38) u102 102),Z2202,Z2202⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [26,61] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1397,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1397,Z1397⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3238,(zp false [30,54,63] [] 0 0 (by decide)),Z3238,Z3238⟩⟩,⟨⟨(R u84 Z921 84),(R (zp true [7,14,59] [] 0 0 (by decide)) u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1597,(zp true [14,31,61] [] 0 0 (by decide)),Z1597,Z1597⟩,⟨(R u56 Z2633 56),(zp false [5,23,53] [] 0 0 (by decide)),(R u56 Z2633 56),(R u56 Z2633 56)⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 59 3 (by decide)),Z176,Z176⟩,⟨Z1144,(zp true [11,14,35] [] 0 0 (by decide)),Z1144,Z1144⟩,⟨Z1884,(zp true [25,28,61] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk49.2.2.2.1.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z365,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z365,Z365⟩,⟨Z1267,(zp true [11,61,62] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp true [35,37,38] [] 0 0 (by decide)) u38 38) u102 102),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3080,(zp false [23,54,57] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(zp true [31,61] [32] 0 1 (by decide)),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1426,(R (zp true [13,59,61] [] 0 0 (by decide)) u78 78),Z1426,Z1426⟩,⟨bk113.1.1.1.2.1,(zp false [3,5,6] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zu 63 0 [62,61,31] (by decide))⟩,⟨⟨(R u84 Z970 84),(R (R (R (zp true [7,22,37] [] 0 0 (by decide)) u38 38) u72 72) u102 102),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1614,(zp true [21,25,41] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk49.2.1.2.2.2.1,(zp false [5,51,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.1,bk49.2.1.2.2.2.1⟩,(zb 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 26 0 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u84 Z1018 84),(R (zp true [7,25,28] [] 0 0 (by decide)) u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1619,(zp true [21,26,59] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨bk113.2.2.1.1.1,(R (R (zp false [6,17,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u84 Z187 84),(m.conC 7 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1149,(zp true [11,14,62] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1889,(zp true [25,31,59] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨bk113.2.2.2.2.1.2,(R (R (zp false [17,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z371 16),(R (R (R (zp true [13,37] [16] 1 0 (by decide)) u38 38) u78 78) u102 102),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1286,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1286,Z1286⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R (zp true [37,59,61] [] 0 0 (by decide)) u38 38) u102 102),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R Z3102 u92 92),(R (R (zp false [24,29,53] [] 0 0 (by decide)) u30 30) u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [37,38] [32] 0 1 (by decide)) u38 38) u102 102),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1439 u20 20),(zp true [14,21,35] [] 0 0 (by decide)),(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,5,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zu 63 0 [61,59,31] (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 31 5 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1051,(R (zp true [7,28,35] [] 0 0 (by decide)) u72 72),Z1051,Z1051⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(zp true [22,25,28] [] 0 0 (by decide)),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R (zp false [9,18,29] [] 0 0 (by decide)) u30 30) u94 94),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z244,(R (zp true [7,22] [16] 1 0 (by decide)) u72 72),Z244,Z244⟩,⟨Z1168,(zp true [11,22,59] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z2032,(zp true [26,31,38] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2978,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u30 30) u94 94),Z2978,Z2978⟩⟩,⟨⟨Z478,(zp true [14,62] [16] 0 0 (by decide)),Z478,Z478⟩,⟨Z1321,(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),Z1321,Z1321⟩,⟨bk107.2.1.1.2.2.1,(zp false [5,53] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [27,33,63] [] 0 0 (by decide)) u92 92),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (zp true [7,11,28] [] 0 0 (by decide)) u72 72),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1514 u94 94),(zp true [14,25,31] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk49.1.2.2.2.2.1,(R (R (zp false [3,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 41 4 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1091,(R (R (R (zp true [7,37,59] [] 0 0 (by decide)) u38 38) u72 72) u102 102),Z1091,Z1091⟩,⟨Z1784,(zp true [22,28,61] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2833,(R (R (zp false [9,29,33] [] 0 0 (by decide)) u30 30) u94 94),Z2833,Z2833⟩⟩,⟨⟨Z309,(R (zp true [7,61] [16] 1 0 (by decide)) u72 72),Z309,Z309⟩,⟨Z1190,(zp true [11,26,59] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp true [28,31,41] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z2998,(zp false [20,54,63] [] 0 0 (by decide)),Z2998,Z2998⟩⟩,⟨⟨Z512,(zp true [22,62] [16] 1 0 (by decide)),Z512,Z512⟩,⟨(R (R Z1359 u92 92) u94 94),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨bk109.1.2.1.2.1,(R (R (zp false [18,29] [40] 1 0 (by decide)) u30 30) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R Z3206 u94 94),(R (R (zp false [29,39,57] [] 0 0 (by decide)) u30 30) u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [7,13,61] [] 0 0 (by decide)) u72 72) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1583,(R (R (zp true [14,28,37] [] 0 0 (by decide)) u38 38) u102 102),Z1583,Z1583⟩,⟨bk113.2.1.2.1.2.2,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 13 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 55 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1122,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z1122,Z1122⟩,⟨Z1860,(zp true [22,38,61] [] 0 0 (by decide)),Z1860,Z1860⟩,⟨(R u56 Z2853 56),(zp false [17,20,23] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z354,(zp true [11,41] [32] 0 1 (by decide)),Z354,Z354⟩,⟨(R u56 Z1221 56),(zp true [11,31,61] [] 0 0 (by decide)),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨bk43.1.2.2.2.2.2,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u38 38) u102 102),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3052,(zp false [23,30,53] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨Z565,(zp true [28,41] [32] 0 1 (by decide)),Z565,Z565⟩,⟨(R Z1409 u92 92),(R (R (R (zp true [13,35,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u112 Z2478 112),(R (R (zp false [29,54] [40] 1 0 (by decide)) u30 30) u94 94),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3250,(zp false [51,53,54] [] 0 0 (by decide)),Z3250,Z3250⟩⟩,⟨⟨Z926,(R (zp true [7,21,28] [] 0 0 (by decide)) u72 72),Z926,Z926⟩,⟨Z1603,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u38 38) u102 102),Z1603,Z1603⟩,⟨Z2662,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z2662,Z2662⟩,(zb 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 27 3 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u84 Z1025 84),(R (zp true [7,25,59] [] 0 0 (by decide)) u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1625,(zp true [21,28,59] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.2.1.2.2.2.2,(R (R (zp false [6,24,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 61 5 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1153,(zp true [11,21,28] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [25,37,59] [] 0 0 (by decide)) u38 38) u102 102),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2949,(zp false [17,51,57] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1301,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1301,Z1301⟩,⟨bk43.2.1.2.1.1,(zp false [3,9] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [24,39,57] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [37,61] [32] 0 1 (by decide)) u38 38) u102 102),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1487 u30 30),(zp true [14,21,62] [] 0 0 (by decide)),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨bk113.1.2.1.1.1,(zp false [3,9,53] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(R u112 (zu 63 1 [62,61,47] (by decide)) 112)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 33 4 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1065,(R (zp true [7,28,61] [] 0 0 (by decide)) u72 72),Z1065,Z1065⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [22,25,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2787,(zp false [9,20,57] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z261,(R (zp true [7,26] [16] 1 0 (by decide)) u72 72),Z261,Z261⟩,⟨Z1176,(zp true [11,25,28] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨(R Z2044 u111 111),(R (R (zp true [26,35,37] [] 0 0 (by decide)) u38 38) u102 102),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2984,(zp false [20,24,57] [] 0 0 (by decide)),Z2984,Z2984⟩⟩,⟨⟨Z489,(R (R (zp true [21,37] [16] 1 0 (by decide)) u38 38) u102 102),Z489,Z489⟩,⟨(R Z1328 u30 30),(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨bk45.1.2.2.1.1,(zp false [9,17] [40] 1 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3169,(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),Z3169,Z3169⟩⟩,⟨⟨(R u16 Z779 16),(R (zp true [7,11,61] [] 0 0 (by decide)) u72 72),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1518,(zp true [14,25,61] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 44 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1096,(R (zp true [7,38,61] [] 0 0 (by decide)) u72 72),Z1096,Z1096⟩,⟨bk107.1.1.2.2.1.2,(zp true [22,31,38] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R Z2837 u120 120),(R (R (zp false [9,29,57] [] 0 0 (by decide)) u30 30) u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z323,(R (zp true [7,62] [32] 0 1 (by decide)) u72 72),Z323,Z323⟩,⟨Z1195,(zp true [11,28,35] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [28,35,59] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk43.2.2.2.1.1,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [25,61] [16] 1 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1365,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1365,Z1365⟩,⟨Z2329,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),Z2329,Z2329⟩,⟨(R Z3210 u94 94),(R (R (zp false [29,51,63] [] 0 0 (by decide)) u30 30) u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,14,25] [] 0 0 (by decide)) u72 72),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1587,(zp true [14,28,61] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk113.2.1.1.2.2.1,(zp false [5,18,53] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 56 0 (by decide)),Z139,Z139⟩,⟨Z1128,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z1128,Z1128⟩,⟨Z1870,(zp true [25,26,28] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨(R u56 Z2857 56),(zp false [17,23,51] [] 0 0 (by decide)),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u16 Z358 16),(zp true [11,62] [32] 0 1 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u84 Z1232 84),(R (R (zp true [11,37,41] [] 0 0 (by decide)) u38 38) u102 102),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨bk43.2.1.1.2.1.2,(zp true [31,38,62] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3067,(zp false [23,39,54] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨(R u16 Z582 16),(R (R (zp true [31,37] [16] 1 0 (by decide)) u38 38) u102 102),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1414,(R (R (R (zp true [13,37,38] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1414,Z1414⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),(zp false [30,54] [40] 1 0 (by decide)),(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩,⟨(R Z3260 u111 111),(zp false [51,57,63] [] 0 0 (by decide)),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z957 u20 20),(R (zp true [7,21,61] [] 0 0 (by decide)) u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1607,(zp true [14,41,61] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨(R u84 Z2670 84),(R (R (zp false [5,29,39] [] 0 0 (by decide)) u30 30) u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩,(zb 20 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 28 4 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u84 Z1034 84),(R (zp true [7,26,31] [] 0 0 (by decide)) u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u16 Z1642 16),(R (R (zp true [21,37,38] [] 0 0 (by decide)) u38 38) u102 102),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u56 Z2736 56),(R (R (zp false [6,29,54] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 62 2 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1158,(zp true [11,21,62] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z2006,(zp true [25,59,62] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2959,(R (R (zp false [18,24,29] [] 0 0 (by decide)) u30 30) u94 94),Z2959,Z2959⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(zp true [14,25] [16] 1 0 (by decide)),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨Z1306,(R (R (R (zp true [13,21,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1306,Z1306⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(R (R (zp false [3,29] [40] 1 0 (by decide)) u30 30) u94 94),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,⟨bk45.2.2.1.2.2.1,(R (R (R (zp false [27,29,33] [] 0 0 (by decide)) u30 30) u92 92) u94 94),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩,⟨⟨(R Z696 u30 30),(zp true [61,62] [16] 1 0 (by decide)),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1491 u30 30),(zp true [14,22,31] [] 0 0 (by decide)),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp false [3,20,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(R u112 (zu 63 1 [62,47,31] (by decide)) 112)⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 36 4 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1071,(R (zp true [7,31,59] [] 0 0 (by decide)) u72 72),Z1071,Z1071⟩,⟨(R Z1754 u38 38),(R (R (zp true [22,26,37] [] 0 0 (by decide)) u38 38) u102 102),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u56 Z2797 56),(R (R (zp false [9,24,29] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (zp true [7,31] [16] 1 0 (by decide)) u72 72),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1182,(zp true [11,25,61] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z2049,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u38 38) u102 102),Z2049,Z2049⟩,⟨Z2989,(R (R (zp false [20,29,30] [] 0 0 (by decide)) u30 30) u94 94),Z2989,Z2989⟩⟩,⟨⟨Z501,(zp true [21,62] [16] 1 0 (by decide)),Z501,Z501⟩,⟨(R Z1333 u30 30),(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u45 Z2312 45),(zp false [9,63] [40] 1 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3182 u30 30),(R (R (zp false [29,30,54] [] 0 0 (by decide)) u30 30) u94 94),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨(R u16 Z785 16),(R (R (zp true [7,13,22] [] 0 0 (by decide)) u72 72) u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1575,(zp true [14,26,35] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk113.1.2.2.1.2.2,(zp false [5,6,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 48 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1102,(R (zp true [7,61,62] [] 0 0 (by decide)) u72 72),Z1102,Z1102⟩,⟨bk107.1.2.1.1.1,(R (R (zp true [22,35,37] [] 0 0 (by decide)) u38 38) u102 102),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R u56 Z2843 56),(zp false [9,51,57] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z343,(zp true [11,26] [16] 1 0 (by decide)),Z343,Z343⟩,⟨Z1200,(zp true [11,28,59] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨Z2177,(R (R (zp true [28,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z2177,Z2177⟩,⟨bk107.2.2.2.1.2.2,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [26,31] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1383,(R (zp true [13,28,61] [] 0 0 (by decide)) u78 78),Z1383,Z1383⟩,⟨(R u112 bk109.2.2.1.1.1 112),(zp false [24,54] [40] 1 0 (by decide)),(R u112 bk109.2.2.1.1.1 112),(R u112 bk109.2.2.1.1.1 112)⟩,⟨Z3235,(R (R (zp false [29,54,57] [] 0 0 (by decide)) u30 30) u94 94),Z3235,Z3235⟩⟩,⟨⟨(R Z906 u20 20),(R (zp true [7,14,35] [] 0 0 (by decide)) u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1591,(zp true [14,31,38] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,20,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨(R Z164 u20 20),(zb 59 1 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1140,(zp true [11,14,26] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨Z1879,(zp true [25,26,61] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R u56 Z2865 56),(R (R (R (zp false [17,27,29] [] 0 0 (by decide)) u30 30) u92 92) u94 94),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u16 Z362 16),(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1255,(zp true [11,41,61] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨bk107.2.1.1.1.1,(zp true [31,59,61] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3075,(zp false [23,51,63] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨(R Z613 u80 80),(zp true [31,59] [16] 1 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1420,(R (R (R (zp true [13,37,62] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1420,Z1420⟩,⟨bk49.1.1.2.1.2.1,(zp false [53,54] [40] 1 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(m.sepC 63 (by decide))⟩,⟨⟨(R u84 Z967 84),(R (zp true [7,22,28] [] 0 0 (by decide)) u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1611,(R (R (zp true [21,22,37] [] 0 0 (by decide)) u38 38) u102 102),Z1611,Z1611⟩,⟨bk49.2.2.1.1.1,(R (R (zp false [5,29,57] [] 0 0 (by decide)) u30 30) u94 94),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩,(zb 22 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 31 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R (R u84 Z1040 84) u92 92),(R (zp true [7,26,59] [] 0 0 (by decide)) u72 72),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R (R Z1673 u92 92) u94 94),(R (R (zp true [21,37,62] [] 0 0 (by decide)) u38 38) u102 102),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨Z2769,(R (R (zp false [9,17,29] [] 0 0 (by decide)) u30 30) u94 94),Z2769,Z2769⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [7,11] [32] 0 1 (by decide)) u72 72),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1164,(zp true [11,22,31] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z2023,(zp true [26,28,61] [] 0 0 (by decide)),Z2023,Z2023⟩,⟨Z2965,(R (R (zp false [18,29,53] [] 0 0 (by decide)) u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨Z459,(R (R (zp true [14,37] [32] 0 1 (by decide)) u38 38) u102 102),Z459,Z459⟩,⟨Z1311,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z1311,Z1311⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(zp false [5,24] [40] 1 0 (by decide)),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,⟨bk109.2.2.1.2.2.2,(R (R (R (zp false [27,29,54] [] 0 0 (by decide)) u30 30) u92 92) u94 94),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨Z764,(R (zp true [7,11,21] [] 0 0 (by decide)) u72 72),Z764,Z764⟩,⟨Z1507,(zp true [14,22,61] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk49.1.2.1.2.1,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(R u112 (zu 63 1 [59,47,31] (by decide)) 112)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 38 4 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1083,(R (zp true [7,35,61] [] 0 0 (by decide)) u72 72),Z1083,Z1083⟩,⟨(R Z1778 u102 102),(zp true [22,28,31] [] 0 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2828,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z2828,Z2828⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R (R (zp true [7,37] [16] 1 0 (by decide)) u38 38) u72 72) u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1186,(zp true [11,26,35] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨(R u56 Z2068 56),(zp true [26,61,62] [] 0 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2994,(R (R (zp false [20,29,53] [] 0 0 (by decide)) u30 30) u94 94),Z2994,Z2994⟩⟩,⟨⟨(R Z508 u78 78),(zp true [22,28] [16] 1 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1353,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z1353,Z1353⟩,⟨bk109.1.2.2.1.2,(zp false [17,53] [40] 1 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3189,(R (R (zp false [29,33,63] [] 0 0 (by decide)) u30 30) u94 94),Z3189,Z3189⟩⟩,⟨⟨(R u16 Z794 16),(R (R (zp true [7,13,31] [] 0 0 (by decide)) u72 72) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1579,(zp true [14,26,61] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨Z2575,(zp false [5,9,33] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 51 5 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1111,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z1111,Z1111⟩,⟨Z1849,(R (R (zp true [22,37,59] [] 0 0 (by decide)) u38 38) u102 102),Z1849,Z1849⟩,⟨(R u56 Z2847 56),(zp false [9,54,63] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z347 u72 72),(zp true [11,31] [32] 0 1 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u56 Z1210 56),(R (R (zp true [11,31,37] [] 0 0 (by decide)) u38 38) u102 102),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2203,(zp true [31,35,38] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨bk107.2.2.2.2.2.2,(R (R (zp false [23,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [26,62] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1398,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1398,Z1398⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (R (zp false [29,30] [40] 1 0 (by decide)) u30 30) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3239,(zp false [30,57,63] [] 0 0 (by decide)),Z3239,Z3239⟩⟩,⟨⟨(R u84 Z922 84),(R (zp true [7,14,61] [] 0 0 (by decide)) u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1599,(zp true [14,31,62] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨(R u56 Z2634 56),(zp false [5,23,54] [] 0 0 (by decide)),(R u56 Z2634 56),(R u56 Z2634 56)⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨(R u84 Z177 84),(m.conC 0 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1145 u94 94),(R (R (zp true [11,14,37] [] 0 0 (by decide)) u38 38) u102 102),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1885,(zp true [25,31,35] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2916,(R (R (zp false [17,29,30] [] 0 0 (by decide)) u30 30) u94 94),Z2916,Z2916⟩⟩,⟨⟨Z366,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),Z366,Z366⟩,⟨Z1275,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1275,Z1275⟩,⟨bk107.1.2.2.1.1,(R (R (zp true [35,37,61] [] 0 0 (by decide)) u38 38) u102 102),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3089,(zp false [23,54,63] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(zp true [31,62] [16] 1 0 (by decide)),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1429,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1429,Z1429⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,5,23] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(R u56 (zu 63 0 [62,59,55] (by decide)) 56)⟩,⟨⟨(R u84 Z971 84),(R (zp true [7,22,59] [] 0 0 (by decide)) u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1615,(zp true [21,25,59] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk49.2.1.2.2.1,(zp false [5,51,57] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,(zb 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 26 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1019 84),(R (zp true [7,25,31] [] 0 0 (by decide)) u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1620,(zp true [21,26,62] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨bk113.2.2.2.1.1,(R (R (zp false [6,18,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z189 u72 72),(zb 61 2 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1150,(zp true [11,21,22] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1890,(zp true [25,31,61] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨bk113.2.2.2.2.2.2,(R (R (zp false [17,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z372,(R (R (R (zp true [13,37] [32] 0 0 (by decide)) u38 38) u78 78) u102 102),Z372,Z372⟩,⟨Z1287,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1287,Z1287⟩,⟨Z2242,(R (R (zp true [37,59,62] [] 0 0 (by decide)) u38 38) u102 102),Z2242,Z2242⟩,⟨(R Z3103 u92 92),(R (R (zp false [24,29,54] [] 0 0 (by decide)) u30 30) u94 94),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [37,41] [16] 1 0 (by decide)) u38 38) u102 102),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1466,(R (R (zp true [14,21,37] [] 0 0 (by decide)) u38 38) u102 102),Z1466,Z1466⟩,⟨bk113.1.1.2.2.1,(zp false [3,6,23] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(R u56 (zu 63 0 [61,55,31] (by decide)) 56)⟩⟩,⟨⟨⟨Z35,(m.conC 11 (by decide)),Z35,Z35⟩,⟨Z1056,(R (R (R (zp true [7,28,37] [] 0 0 (by decide)) u38 38) u72 72) u102 102),Z1056,Z1056⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [22,25,31] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R (R Z2784 u102 102) u120 120),(zp false [9,20,24] [] 0 0 (by decide)),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z247,(R (zp true [7,22] [32] 0 1 (by decide)) u72 72),Z247,Z247⟩,⟨Z1172,(zp true [11,22,61] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨Z2038,(zp true [26,31,59] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2979,(zp false [20,23,53] [] 0 0 (by decide)),Z2979,Z2979⟩⟩,⟨⟨Z480,(zp true [14,62] [32] 0 0 (by decide)),Z480,Z480⟩,⟨Z1322,(R (R (R (zp true [13,22,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1322,Z1322⟩,⟨bk107.2.2.1.1.1,(zp false [5,57] [40] 1 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨bk109.2.2.1.2.1,(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (zp true [7,11,31] [] 0 0 (by decide)) u72 72),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R Z1515 u94 94),(R (R (zp true [14,25,37] [] 0 0 (by decide)) u38 38) u102 102),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [3,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 41 5 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1093,(R (R (R (zp true [7,37,61] [] 0 0 (by decide)) u38 38) u72 72) u102 102),Z1093,Z1093⟩,⟨bk43.1.1.2.1.2.2,(zp true [22,28,62] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R Z2834 u120 120),(R (R (zp false [9,29,39] [] 0 0 (by decide)) u30 30) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z310,(R (zp true [7,61] [32] 0 0 (by decide)) u72 72),Z310,Z310⟩,⟨Z1191,(zp true [11,26,61] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [28,31,59] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2999,(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),Z2999,Z2999⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [25,28] [16] 1 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1360,(R (R (R (zp true [13,26,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1360,Z1360⟩,⟨bk109.1.2.1.1.2,(zp false [18,54] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R Z3207 u94 94),(R (R (zp false [29,51,53] [] 0 0 (by decide)) u30 30) u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [7,13,62] [] 0 0 (by decide)) u72 72) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1584,(zp true [14,28,38] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.2.1.2.2.1,(zp false [5,17,33] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 55 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1124,(R (R (R (zp true [11,13,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1124,Z1124⟩,⟨Z1862,(zp true [22,59,61] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R u56 Z2854 56),(R (R (zp false [17,20,29] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R u16 Z355 16),(zp true [11,59] [32] 0 1 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1222 u20 20),(zp true [11,31,62] [] 0 0 (by decide)),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨bk43.2.1.1.1.1,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u38 38) u102 102),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3061,(zp false [23,30,54] [] 0 0 (by decide)),Z3061,Z3061⟩⟩,⟨⟨(R u16 Z576 16),(zp true [28,61] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1410 u92 92),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u112 (R Z2482 u111 111) 112),(R (R (zp false [29,57] [40] 1 0 (by decide)) u30 30) u94 94),(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩,⟨Z3252,(zp false [51,53,57] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨Z934,(R (R (R (zp true [7,21,37] [] 0 0 (by decide)) u38 38) u72 72) u102 102),Z934,Z934⟩,⟨Z1604,(R (R (zp true [14,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1604,Z1604⟩,⟨(R u84 Z2663 84),(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),(R u84 Z2663 84),(R u84 Z2663 84)⟩,(zb 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 28 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u84 Z1027 84),(R (zp true [7,25,61] [] 0 0 (by decide)) u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u16 Z1631 16),(zp true [21,28,62] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.2.1.2.2.2.1,(R (R (R (zp false [6,27,29] [] 0 0 (by decide)) u30 30) u92 92) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 62 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1154,(R (R (zp true [11,21,37] [] 0 0 (by decide)) u38 38) u102 102),Z1154,Z1154⟩,⟨bk109.1.2.1.1.1,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u38 38) u102 102),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2950,(zp false [17,53,63] [] 0 0 (by decide)),Z2950,Z2950⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1302,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),Z1302,Z1302⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,18] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk45.2.2.2.1.1,(zp false [24,51,57] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [37,62] [32] 0 1 (by decide)) u38 38) u102 102),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R Z1488 u30 30),(zp true [14,22,25] [] 0 0 (by decide)),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [3,17,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zu 63 1 [62,61,31] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 33 5 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1067,(R (zp true [7,28,62] [] 0 0 (by decide)) u72 72),Z1067,Z1067⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [22,25,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u56 Z2792 56),(R (R (zp false [9,23,29] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z268,(R (zp true [7,26] [32] 0 1 (by decide)) u72 72),Z268,Z268⟩,⟨Z1177,(zp true [11,25,31] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨(R Z2046 u111 111),(zp true [26,35,61] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2985,(R (R (R (zp false [20,27,29] [] 0 0 (by decide)) u30 30) u92 92) u94 94),Z2985,Z2985⟩⟩,⟨⟨Z495,(R (R (zp true [21,37] [32] 0 1 (by decide)) u38 38) u102 102),Z495,Z495⟩,⟨(R Z1329 u30 30),(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨bk45.1.2.2.1.2.1,(zp false [9,18] [40] 1 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3179,(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),Z3179,Z3179⟩⟩,⟨⟨(R u16 Z780 16),(R (zp true [7,11,62] [] 0 0 (by decide)) u72 72),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1572,(zp true [14,25,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.2.1.2.2.1,(zp false [5,6,23] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 44 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1098,(R (zp true [7,41,59] [] 0 0 (by decide)) u72 72),Z1098,Z1098⟩,⟨bk107.1.1.2.2.1.1,(zp true [22,31,59] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R Z2838 u120 120),(R (R (zp false [9,29,63] [] 0 0 (by decide)) u30 30) u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z340,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z340,Z340⟩,⟨Z1196,(R (R (zp true [11,28,37] [] 0 0 (by decide)) u38 38) u102 102),Z1196,Z1196⟩,⟨Z2155,(R (R (zp true [28,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z2155,Z2155⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zp true [25,62] [16] 1 0 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1371,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z1371,Z1371⟩,⟨bk45.2.1.2.2.2.1,(R (R (zp false [23,29] [40] 1 0 (by decide)) u30 30) u94 94),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3211,(R (R (zp false [29,53,54] [] 0 0 (by decide)) u30 30) u94 94),Z3211,Z3211⟩⟩,⟨⟨Z883,(R (zp true [7,14,26] [] 0 0 (by decide)) u72 72),Z883,Z883⟩,⟨Z1588,(zp true [14,28,62] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk113.2.1.1.2.1,(zp false [5,20,23] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 56 1 (by decide)),Z141,Z141⟩,⟨Z1131,(zp true [11,14,21] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨Z1873,(zp true [25,26,31] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨(R u56 Z2858 56),(zp false [17,23,53] [] 0 0 (by decide)),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z359,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z359,Z359⟩,⟨(R u84 Z1238 84),(R (R (zp true [11,37,61] [] 0 0 (by decide)) u38 38) u102 102),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u43 Z2225 43),(zp true [31,41,59] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3070,(zp false [23,51,53] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨Z593,(R (R (zp true [31,37] [32] 0 1 (by decide)) u38 38) u102 102),Z593,Z593⟩,⟨Z1416,(R (R (R (zp true [13,37,41] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1416,Z1416⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(zp false [33,63] [40] 1 0 (by decide)),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,⟨(R Z3261 u111 111),(zp false [53,54,57] [] 0 0 (by decide)),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z958 u20 20),(R (zp true [7,21,62] [] 0 0 (by decide)) u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1608,(zp true [14,59,61] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨(R u84 Z2674 84),(R (R (zp false [5,29,51] [] 0 0 (by decide)) u30 30) u94 94),(R u84 Z2674 84),(R u84 Z2674 84)⟩,(zb 20 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 28 5 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R (R u84 Z1036 84) u92 92),(R (zp true [7,26,35] [] 0 0 (by decide)) u72 72),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R Z1647 u30 30),(R (R (zp true [21,37,41] [] 0 0 (by decide)) u38 38) u102 102),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R u56 Z2745 56),(R (R (zp false [6,29,57] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 62 3 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1159,(zp true [11,22,25] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z2017,(zp true [25,61,62] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2960,(R (R (R (zp false [18,27,29] [] 0 0 (by decide)) u30 30) u92 92) u94 94),Z2960,Z2960⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [14,31] [16] 1 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1307,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1307,Z1307⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,53] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk109.2.2.2.1.2.2,(R (R (R (zp false [27,29,39] [] 0 0 (by decide)) u30 30) u92 92) u94 94),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z732 16),(zp true [61,62] [32] 0 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1492,(zp true [14,22,35] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨(R u113 Z2521 113),(R (R (zp false [3,23,29] [] 0 0 (by decide)) u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R u112 (zu 63 1 [61,59,47] (by decide)) 112)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 38 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1076,(R (zp true [7,31,61] [] 0 0 (by decide)) u72 72),Z1076,Z1076⟩,⟨(R Z1756 u38 38),(zp true [22,26,59] [] 0 0 (by decide)),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2804,(zp false [9,24,53] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (zp true [7,31] [32] 0 1 (by decide)) u72 72),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1183,(zp true [11,25,62] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨(R u56 Z2055 56),(R (R (zp true [26,37,62] [] 0 0 (by decide)) u38 38) u102 102),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2991,(R (R (zp false [20,29,33] [] 0 0 (by decide)) u30 30) u94 94),Z2991,Z2991⟩⟩,⟨⟨Z505,(zp true [21,62] [32] 0 1 (by decide)),Z505,Z505⟩,⟨Z1341,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Z1341,Z1341⟩,⟨bk109.1.2.2.2.2.1,(zp false [17,24] [40] 1 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R Z3183 u30 30),(R (R (zp false [29,30,57] [] 0 0 (by decide)) u30 30) u94 94),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u16 Z788 16),(R (R (zp true [7,13,25] [] 0 0 (by decide)) u72 72) u78 78),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1576,(R (R (zp true [14,26,37] [] 0 0 (by decide)) u38 38) u102 102),Z1576,Z1576⟩,⟨bk113.2.1.1.1.1,(zp false [5,6,63] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 48 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1105,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z1105,Z1105⟩,⟨Z1833,(zp true [22,35,59] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨(R u56 Z2844 56),(zp false [9,51,63] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z344,(zp true [11,26] [32] 0 1 (by decide)),Z344,Z344⟩,⟨Z1201,(zp true [11,28,61] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2178,(zp true [28,59,61] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨bk107.2.2.2.1.2.1,(R (R (zp false [23,29,33] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [26,41] [16] 1 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1384,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1384,Z1384⟩,⟨(R u112 bk109.2.2.1.1.2 112),(R (R (R (zp false [27,29] [40] 1 0 (by decide)) u30 30) u92 92) u94 94),(R u112 bk109.2.2.1.1.2 112),(R u112 bk109.2.2.1.1.2 112)⟩,⟨Z3236,(R (R (zp false [29,54,63] [] 0 0 (by decide)) u30 30) u94 94),Z3236,Z3236⟩⟩,⟨⟨(R Z907 u20 20),(R (R (R (zp true [7,14,37] [] 0 0 (by decide)) u38 38) u72 72) u102 102),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1592,(zp true [14,31,41] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨Z2626,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u30 30) u94 94),Z2626,Z2626⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨(R Z165 u20 20),(zb 59 2 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1142 u94 94),(zp true [11,14,28] [] 0 0 (by decide)),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1880,(zp true [25,28,31] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨(R u56 Z2866 56),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z363,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z363,Z363⟩,⟨Z1257,(zp true [11,59,61] [] 0 0 (by decide)),Z1257,Z1257⟩,⟨bk107.1.2.2.2.1.1,(zp true [31,59,62] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3077,(zp false [23,53,54] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(zp true [31,59] [32] 0 1 (by decide)),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1423,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1423,Z1423⟩,⟨bk49.1.1.2.2.2.2,(zp false [53,57] [40] 1 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zu 63 0 [62,61,59] (by decide))⟩,⟨⟨(R u84 Z968 84),(R (zp true [7,22,31] [] 0 0 (by decide)) u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1612,(zp true [21,25,28] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk49.2.1.2.2.2.2,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u30 30) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 31 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R (R u84 Z1041 84) u92 92),(R (zp true [7,26,61] [] 0 0 (by decide)) u72 72),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(zp true [21,41,59] [] 0 0 (by decide)),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨Z2778,(zp false [9,17,33] [] 0 0 (by decide)),Z2778,Z2778⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [7,13] [32] 0 1 (by decide)) u72 72) u78 78),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1165,(R (R (zp true [11,22,37] [] 0 0 (by decide)) u38 38) u102 102),Z1165,Z1165⟩,⟨Z2026,(zp true [26,28,62] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨Z2973,(R (R (zp false [18,29,54] [] 0 0 (by decide)) u30 30) u94 94),Z2973,Z2973⟩⟩,⟨⟨Z471,(zp true [14,41] [32] 0 1 (by decide)),Z471,Z471⟩,⟨Z1315,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1315,Z1315⟩,⟨(R u112 bk107.2.1.2.2.2.2 112),(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),(R u112 bk107.2.1.2.2.2.2 112),(R u112 bk107.2.1.2.2.2.2 112)⟩,⟨bk109.2.2.2.2.2.2,(R (R (R (zp false [27,29,57] [] 0 0 (by decide)) u30 30) u92 92) u94 94),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z767,(R (zp true [7,11,22] [] 0 0 (by decide)) u72 72),Z767,Z767⟩,⟨Z1509,(zp true [14,22,62] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [3,29,30] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 41 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1088,(R (zp true [7,35,62] [] 0 0 (by decide)) u72 72),Z1088,Z1088⟩,⟨(R Z1780 u102 102),(R (R (zp true [22,28,37] [] 0 0 (by decide)) u38 38) u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2830,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z2830,Z2830⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R (zp true [7,37] [32] 0 0 (by decide)) u38 38) u72 72) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1187,(R (R (zp true [11,26,37] [] 0 0 (by decide)) u38 38) u102 102),Z1187,Z1187⟩,⟨(R u112 Z2080 112),(zp true [28,31,35] [] 0 0 (by decide)),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z2995,(R (R (zp false [20,29,54] [] 0 0 (by decide)) u30 30) u94 94),Z2995,Z2995⟩⟩,⟨⟨Z509,(zp true [22,31] [32] 0 1 (by decide)),Z509,Z509⟩,⟨(R (R Z1354 u92 92) u94 94),(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨bk109.1.2.1.2.2.2,(zp false [17,54] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3195,(R (R (zp false [29,39,51] [] 0 0 (by decide)) u30 30) u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (R (R (zp true [7,13,37] [] 0 0 (by decide)) u38 38) u72 72) u78 78) u102 102),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1580,(zp true [14,26,62] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk49.2.1.2.1.2.1,(zp false [5,9,63] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 9 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 53 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1114,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z1114,Z1114⟩,⟨Z1850,(R (R (zp true [22,37,61] [] 0 0 (by decide)) u38 38) u102 102),Z1850,Z1850⟩,⟨(R u56 Z2850 56),(zp false [9,57,63] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z349 u72 72),(zp true [11,35] [32] 0 1 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u56 Z1211 56),(zp true [11,31,38] [] 0 0 (by decide)),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2204,(zp true [31,35,62] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [23,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [28,31] [16] 1 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1399,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1399,Z1399⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp false [29,33] [40] 1 0 (by decide)) u30 30) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3241,(zp false [39,51,53] [] 0 0 (by decide)),Z3241,Z3241⟩⟩,⟨⟨(R u84 Z923 84),(R (zp true [7,14,62] [] 0 0 (by decide)) u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1600,(zp true [14,35,61] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨(R u56 Z2639 56),(R (R (zp false [5,24,29] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2639 56),(R u56 Z2639 56)⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨(R u84 Z181 84),(m.conC 1 (by decide)),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1146 u94 94),(zp true [11,14,41] [] 0 0 (by decide)),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1886,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u38 38) u102 102),Z1886,Z1886⟩,⟨bk113.2.2.2.1.2.2,(R (R (zp false [17,29,33] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z367 16),(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1278,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z1278,Z1278⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp true [37,38,61] [] 0 0 (by decide)) u38 38) u102 102),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3099,(R (R (R (zp false [24,27,29] [] 0 0 (by decide)) u30 30) u92 92) u94 94),Z3099,Z3099⟩⟩,⟨⟨Z618,(zp true [31,62] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1432,(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),Z1432,Z1432⟩,⟨bk113.1.1.1.2.2.2,(R (R (zp false [3,5,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zu 63 0 [62,59,31] (by decide))⟩,⟨⟨Z979,(R (zp true [7,22,61] [] 0 0 (by decide)) u72 72),Z979,Z979⟩,⟨Z1616,(zp true [21,25,62] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk113.2.2.1.2.1,(zp false [5,53,57] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 25 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
