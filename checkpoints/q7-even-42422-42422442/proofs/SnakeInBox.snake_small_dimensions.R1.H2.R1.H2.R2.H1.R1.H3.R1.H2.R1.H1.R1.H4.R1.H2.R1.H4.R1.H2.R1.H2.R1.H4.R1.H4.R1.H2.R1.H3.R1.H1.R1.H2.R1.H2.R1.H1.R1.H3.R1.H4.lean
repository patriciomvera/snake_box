import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s37418 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1153055660596461752) (lf 8707718976887310499876) (lf 57349)) (node (lf 101716168335497) (lf 1008916280780783688) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115691405495) (lf 8855337980866691924032) (lf 106115691405495) (lf 106115691405495)) (node (lf 1007699) (lf 8707800026287440527368) (lf 1007699) (lf 1007699))) (node (node (lf 900812293645844612) (lf 3490079) (lf 8707709972986590625834) (lf 900812293645844612)) (node (lf 61026184060971) (lf 8265006119719660945432) (lf 61026184060971) (lf 61026184060971)) (node (lf 98531217785703672605851654) (lf 14161133582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925315) (lf 6272631656766815633428) (lf 1925315) (lf 1925315))) (node (node (lf 3691192343) (lf 3424599) (lf 8707691962986127622194) (lf 3691192343)) (node (lf 4094058517) (lf 94569274638376) (lf 4094058517) (lf 4094058517)) (node (lf 14832738501) (lf 1004399485335765034) (lf 14832738501) (lf 14832738501)) (node (lf 15906726059) (lf 130853024677926) (lf 15906726059) (lf 15906726059))) (node (node (lf 1335331) (lf 10603749406) (lf 1153035866970128452) (lf 1335331)) (node (lf 12953526425) (lf 927843783054671918) (lf 12953526425) (lf 12953526425)) (node (lf 1745107) (lf 93467615510536) (lf 1745107) (lf 1745107)) (node (lf 132507192107185) (lf 130855843250256) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1335443) (lf 141304358985967) (lf 6567806593440074252326) (lf 1335443)) (node (lf 8560118009301034123400) (lf 1144030864524427348) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1581121) (lf 8855446067257749012544) (lf 1581121) (lf 1581121)) (node (lf 1728667) (lf 114358739402766) (lf 1728667) (lf 1728667))) (node (node (lf 13758734475) (lf 3326251) (lf 1153051258388316202) (lf 13758734475)) (node (lf 1450033) (lf 139648178307096) (lf 1450033) (lf 1450033)) (node (lf 114912455614661) (lf 11006631972) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443580645) (lf 6789194534027151147028) (lf 16443580645) (lf 16443580645))) (node (node (lf 10330573028832560988180) (lf 3309929) (lf 1153035865762168882) (lf 10330573028832560988180)) (node (lf 11363716799950966112276) (lf 9371765736944066543656) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 131405666967695) (lf 1098994319367241776) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823917) (lf 101166881374256) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1026915284316102818) (lf 1144021519011135528) (lf 1153055660864077932) (lf 1026915284316102818)) (node (lf 103916399648923) (lf 1144026463994478638) (lf 103916399648923) (lf 103916399648923)) (node (lf 8117540287063797563540) (lf 6789140484234552836104) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445818464107210014896) (lf 6936723459416915230756) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 13221666949) (lf 17248952513) (lf 8560136018197622521894) (lf 13221666949)) (node (lf 26941055131685) (lf 7084261376612771282968) (lf 26941055131685) (lf 26941055131685)) (node (lf 141300197744817) (lf 139651399532616) (lf 141300197744817) (lf 141300197744817)) (node (lf 778319) (lf 8781415869095107444750) (lf 778319) (lf 778319))) (node (node (lf 113260302033034) (lf 3506491) (lf 7231970450385677025328) (lf 113260302033034)) (node (lf 4362477609) (lf 1008893184392413214) (lf 4362477609) (lf 4362477609)) (node (lf 7969930299079227113608) (lf 14966980688) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257831) (lf 7010609506107596963860) (lf 15638257831) (lf 15638257831))) (node (node (lf 2080595979) (lf 3187075) (lf 1153035866164822072) (lf 2080595979)) (node (lf 105015777091735) (lf 8265060171711282511912) (lf 105015777091735) (lf 105015777091735)) (node (lf 5436465225) (lf 1098994320306765886) (lf 5436465225) (lf 5436465225)) (node (lf 110620845065368920025317422) (lf 130853829984306) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 8486322021408760414342) (lf 548910) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1548349) (lf 105565330604086) (lf 1548349) (lf 1548349)) (node (lf 1777815) (lf 7010528434717234380808) (lf 1777815) (lf 1777815)) (node (lf 8523800691) (lf 6567833613938326896676) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 13356032135) (lf 3408145) (lf 8781442906086034505770) (lf 13356032135)) (node (lf 12684992683) (lf 864774695634190360) (lf 12684992683) (lf 12684992683)) (node (lf 46734412161093) (lf 139651802185806) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942040) (lf 1153049057485979662) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 12013723795) (lf 3375433) (lf 8560226095687728234544) (lf 12013723795)) (node (lf 3959873587) (lf 7600923336363444011038) (lf 3959873587) (lf 3959873587)) (node (lf 59928820162629) (lf 950360687451242532) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145189) (lf 107763145932836) (lf 16175145189) (lf 16175145189))) (node (node (lf 14832607381) (lf 1080971123154092056) (lf 8781587031169715273788) (lf 14832607381)) (node (lf 3825655849) (lf 109962706092076) (lf 3825655849) (lf 3825655849)) (node (lf 132505178595533) (lf 78074452492296) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946281) (lf 129754989428796) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 31338833158153) (lf 12483584058) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738356211759) (lf 7822320309438543102010) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510288921) (lf 6936804508817045258248) (lf 6510288921) (lf 6510288921)) (node (lf 17249001657) (lf 9002812838871671652388) (lf 17249001657) (lf 17249001657))))) (node (node (node (node (lf 1106053) (lf 17114816755) (lf 8560226089090658467876) (lf 1106053)) (node (lf 128104984289445) (lf 1008918479804039244) (lf 128104984289445) (lf 128104984289445)) (node (lf 140200686117047) (lf 8855355995265201438784) (lf 140200686117047) (lf 140200686117047)) (node (lf 1007643) (lf 1153051256106614792) (lf 1007643) (lf 1007643))) (node (node (lf 1138699) (lf 3227941) (lf 8781505956480817807402) (lf 1138699)) (node (lf 61026184060943) (lf 109961363914776) (lf 61026184060943) (lf 61026184060943)) (node (lf 15503843527) (lf 14161182740) (lf 15503843527) (lf 15503843527)) (node (lf 8929278100447367282850) (lf 6936714443421567451156) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10268893319) (lf 3375457) (lf 7010609522600271380530) (lf 10268893319)) (node (lf 7852154901) (lf 900812289283047464) (lf 7852154901) (lf 7852154901)) (node (lf 1695823) (lf 950357389721616432) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 97867943788586) (lf 16846250155) (lf 16846250155))) (node (node (lf 417827) (lf 92369915854888) (lf 1153052359644790852) (lf 417827)) (node (lf 34638710399027) (lf 12482723886) (lf 34638710399027) (lf 34638710399027)) (node (lf 1744981) (lf 103363220307976) (lf 1744981) (lf 1744981)) (node (lf 141303419363505) (lf 130857453863016) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 2483101701) (lf 140204310388927) (lf 6936768496512700645414) (lf 2483101701)) (node (lf 25841543503883) (lf 15033720928) (lf 25841543503883) (lf 25841543503883)) (node (lf 35738222010417) (lf 9372026958916594040896) (lf 35738222010417) (lf 35738222010417)) (node (lf 9224371956932425629850) (lf 134149948997646) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 112161729888388) (lf 3211569) (lf 7010564485504485965872) (lf 112161729888388)) (node (lf 62125695688749) (lf 7084306415907579953182) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912455614601) (lf 14161412144) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676933) (lf 6789203541226405904404) (lf 15906676933) (lf 15906676933))) (node (node (lf 101715094462613) (lf 3244397) (lf 7010609525898806263864) (lf 101715094462613)) (node (lf 34638441930791) (lf 9371783751342576058408) (lf 34638441930791) (lf 34638441930791)) (node (lf 8781650092566125297862) (lf 950363986925699122) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080994218401956012) (lf 114361021104176) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1368103) (lf 13087637548) (lf 1368103) (lf 1368103)) (node (lf 105015911276715) (lf 14227767342) (lf 105015911276715) (lf 105015911276715)) (node (lf 729159) (lf 8707601867903835865096) (lf 729159) (lf 729159)) (node (lf 9445818463007429755056) (lf 1153012775078117412) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 1543577607) (lf 3162371) (lf 8560226090190170095654) (lf 1543577607)) (node (lf 59926403964965) (lf 86871619387416) (lf 59926403964965) (lf 59926403964965)) (node (lf 141300197695665) (lf 116561923440716) (lf 141300197695665) (lf 141300197695665)) (node (lf 1827023) (lf 7010564466812788293646) (lf 1827023) (lf 1827023))) (node (node (lf 5435940873) (lf 3408193) (lf 8781496952580097933360) (lf 5435940873)) (node (lf 91882494649641645491191848) (lf 6863008537417445982238) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8560262142083443753096) (lf 15839518828) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9076870068535266164902) (lf 8707800032884510294036) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1269899) (lf 3383707) (lf 1153051259327840312) (lf 1269899)) (node (lf 105015642841255) (lf 8855392010868080934952) (lf 105015642841255) (lf 105015642841255)) (node (lf 53331750395977) (lf 1062965524495695952) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735783) (lf 104465953177656) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 31338833174565) (lf 878307492667850806) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362575917) (lf 113261912113206) (lf 4362575917) (lf 4362575917)) (node (lf 1827015) (lf 8707628889501600137224) (lf 1827015) (lf 1827015)) (node (lf 2023667) (lf 7231916400593078714404) (lf 2023667) (lf 2023667)))) (node (node (node (lf 4899151881) (lf 3522833) (lf 6936777505910978658346) (lf 4899151881)) (node (lf 130304007577765) (lf 1143997876691910680) (lf 130304007577765) (lf 130304007577765)) (node (lf 117111747322053) (lf 139652204838996) (lf 117111747322053) (lf 117111747322053)) (node (lf 876647) (lf 93468420816916) (lf 876647) (lf 876647))) (node (node (lf 46730922074131) (lf 3490125) (lf 1153035865627951152) (lf 46730922074131)) (node (lf 102816619585683) (lf 9371810767442782191646) (lf 102816619585683) (lf 102816619585683)) (node (lf 12249124504285802504266) (lf 950363985986175012) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 15638241449) (lf 130852890460196) (lf 15638241449) (lf 15638241449))) (node (node (lf 10551960965571011592206) (lf 1144021517937393688) (lf 8781695117560772362300) (lf 10551960965571011592206)) (node (lf 31339772715033) (lf 116559775957036) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709085556937) (lf 6493893499862860808200) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913457) (lf 114361960628286) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 57728186064937) (lf 900827140743299136) (lf 57728186064937) (lf 57728186064937)) (node (lf 69823350956079) (lf 113262180548666) (lf 69823350956079) (lf 69823350956079)) (node (lf 1777877) (lf 7231970428395444469768) (lf 1777877) (lf 1777877)) (node (lf 17248985273) (lf 8560118002699601379364) (lf 17248985273) (lf 17248985273))))) (node (node (node (node (lf 1597573) (lf 16846250171) (lf 8707908128071660404772) (lf 1597573)) (node (lf 101716705222793) (lf 1144026468625399884) (lf 101716705222793) (lf 101716705222793)) (node (lf 140200551866527) (lf 8265069192104676802624) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810635) (lf 90169483231246) (lf 1810635) (lf 1810635))) (node (node (lf 1400971) (lf 3162407) (lf 1153029268155433002) (lf 1400971)) (node (lf 34637770743823) (lf 112160387203096) (lf 34637770743823) (lf 34637770743823)) (node (lf 1646665) (lf 1004403881905946644) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 1153011674492731412) (lf 7047258181) (lf 7047258181))) (node (node (lf 10671546503) (lf 3490145) (lf 8781496953679609561138) (lf 10671546503)) (node (lf 3825508373) (lf 1008898681950552104) (lf 3825508373) (lf 3825508373)) (node (lf 100949364644900102929465358) (lf 950367285326413872) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722712141) (lf 107763548586026) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1466531) (lf 878304193193394216) (lf 8781713142954398154832) (lf 1466531)) (node (lf 94902964506261946789871642) (lf 954868679756480558) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 102762089264516544363790356) (lf 127552476479496) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419347153) (lf 134156257230956) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 1122437) (lf 9445881518900173848766) (lf 1153018272770555942) (lf 1122437)) (node (lf 102815948431499) (lf 16107044899) (lf 102815948431499) (lf 102815948431499)) (node (lf 1441187619047702576) (lf 8855355999663247949896) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241820749) (lf 8707601871202370748430) (lf 6241820749) (lf 6241820749))) (node (node (lf 5301854223) (lf 3359031) (lf 1153019372953288752) (lf 5301854223)) (node (lf 4362477615) (lf 92369580261406) (lf 4362477615) (lf 4362477615)) (node (lf 114912455598217) (lf 14161477688) (lf 114912455598217) (lf 114912455598217)) (node (lf 15369543845) (lf 9002812830075578630164) (lf 15369543845) (lf 15369543845))) (node (node (lf 119309428007049) (lf 3342703) (lf 9002857885863061717048) (lf 119309428007049)) (node (lf 93696104730989123407855638) (lf 8265006128515753967656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8781650092016033906830) (lf 1098994319501459506) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574799) (lf 134152230699056) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 88859811084653856798556166) (lf 102265520603182) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102816351084699) (lf 16107044910) (lf 102816351084699) (lf 102816351084699)) (node (lf 974919) (lf 6789149491433807593480) (lf 974919) (lf 974919)) (node (lf 16846315699) (lf 6936741473815424745508) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 9597689991) (lf 3293443) (lf 6567833617236861780010) (lf 9597689991)) (node (lf 59927477755949) (lf 7084306412609045069848) (lf 59927477755949) (lf 59927477755949)) (node (lf 1153027620231151792) (lf 131955086458956) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 12986944728738600517712) (lf 8781496933888400261134) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 149538950201352) (lf 3522881) (lf 8560145030894435418160) (lf 149538950201352)) (node (lf 132504104607913) (lf 7084387480700872769566) (lf 132504104607913) (lf 132504104607913)) (node (lf 13893214411) (lf 2097363) (lf 13893214411) (lf 13893214411)) (node (lf 108807456308923179341512744) (lf 1153055654958497812) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12550660251) (lf 3506559) (lf 9002866895261339729980) (lf 12550660251)) (node (lf 7010591510958326464662) (lf 9371954888128416448552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510223437) (lf 1071984268823871592) (lf 6510223437) (lf 6510223437)) (node (lf 140203773452495) (lf 129754720993336) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 26940786663433) (lf 12215148598) (lf 26940786663433) (lf 26940786663433)) (node (lf 12685107373) (lf 9371954895824997842998) (lf 12685107373) (lf 12685107373)) (node (lf 1630359) (lf 6936768480020026228744) (lf 1630359) (lf 1630359)) (node (lf 17114783987) (lf 8781442902787499622436) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 110511187370119) (lf 3424537) (lf 6936804527508742930474) (lf 110511187370119)) (node (lf 12684992677) (lf 8264961083723387158552) (lf 12684992677) (lf 12684992677)) (node (lf 125908377247941) (lf 950349690455752712) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 103364025614356) (lf 1990885) (lf 1990885))) (node (node (lf 14295408787) (lf 3440975) (lf 8781713125362212110384) (lf 14295408787)) (node (lf 1089971177395601554) (lf 8265069173412979130398) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 130305886871749) (lf 1062972118612672548) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638012073) (lf 96768163708966) (lf 15638012073) (lf 15638012073))) (node (node (lf 86441664369572064459407374) (lf 819744752982736926) (lf 1153052359107919932) (lf 86441664369572064459407374)) (node (lf 35737953443865) (lf 139649520484396) (lf 35737953443865) (lf 35737953443865)) (node (lf 1008921229322191048) (lf 7010402333927667777544) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129722499121) (lf 134153170223166) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 89464347826477860678582308) (lf 1080971125838446656) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 69823216705591) (lf 123157785346106) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272217) (lf 8781496930589865377800) (lf 15101272217) (lf 15101272217)) (node (lf 17248886969) (lf 1153022670682914852) (lf 17248886969) (lf 17248886969))))) (node (node (node (node (lf 1597575) (lf 14093884496544902398014) (lf 1153051257985663012) (lf 1597575)) (node (lf 6789194545579406164104) (lf 1008922877850550356) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9371810785588751548574) (lf 8265096213702441074752) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 2056415) (lf 97866064740366) (lf 2056415) (lf 2056415))) (node (node (lf 11476885643) (lf 3424553) (lf 8707908131370195288106) (lf 11476885643)) (node (lf 91276186993368266130636814) (lf 8855446045267516456984) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729796874249) (lf 1099000914557960212) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693605) (lf 8707628896098669903892) (lf 7315693605) (lf 7315693605))) (node (node (lf 1253401) (lf 3195235) (lf 8781505960878864318514) (lf 1253401)) (node (lf 7852236837) (lf 6863008542915004121128) (lf 7852236837) (lf 7852236837)) (node (lf 131405666967755) (lf 1044957720908464176) (lf 131405666967755) (lf 131405666967755)) (node (lf 110016382146554406048989228) (lf 130853293113386) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 88255274378863047984037892) (lf 918841537642201128) (lf 8781713156148537688168) (lf 88255274378863047984037892)) (node (lf 105016045559979) (lf 1144019866924613678) (lf 105016045559979) (lf 105016045559979)) (node (lf 134704738771093) (lf 17180983304) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419314353) (lf 17181868148) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 1220741) (lf 17249067201) (lf 8560118003799113007142) (lf 1220741)) (node (lf 1053936882281627786) (lf 1144046257687216240) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 106115691421873) (lf 116561655005256) (lf 106115691421873) (lf 106115691421873)) (node (lf 14832804045) (lf 6936741461720796839950) (lf 14832804045) (lf 14832804045))) (node (node (lf 113810124955783) (lf 3506487) (lf 8707691961886615994416) (lf 113810124955783)) (node (lf 3288703017) (lf 837756396002197534) (lf 3288703017) (lf 3288703017)) (node (lf 128107668971721) (lf 14161526846) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927719) (lf 7674674278363839266836) (lf 7449927719) (lf 7449927719))) (node (node (lf 7969822186296669536392) (lf 3506545) (lf 1153025970560024632) (lf 7969822186296669536392)) (node (lf 101717107957927) (lf 7527172394363048755240) (lf 101717107957927) (lf 101717107957927)) (node (lf 62127843434573) (lf 1099000916973879352) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826438291503) (lf 104465550524466) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 127005875298439) (lf 123158389325870) (lf 127005875298439) (lf 127005875298439)) (node (lf 9224227824150620029082) (lf 7379535399074901999670) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777875) (lf 8707610875103090622472) (lf 1777875) (lf 1777875)) (node (lf 16443662549) (lf 8707628904894762926116) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 7231916403891613597738) (lf 10134610055)) (node (lf 130304007577771) (lf 7822176175558769311768) (lf 130304007577771) (lf 130304007577771)) (node (lf 1614019) (lf 123159127523406) (lf 1614019) (lf 1614019)) (node (lf 1585320401457315920) (lf 8781532962685419290638) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 149538950479880) (lf 3227973) (lf 7674728336952530599984) (lf 149538950479880)) (node (lf 131954281685164) (lf 8855274911780210950174) (lf 131954281685164) (lf 131954281685164)) (node (lf 13893197963) (lf 1004396186398179364) (lf 13893197963) (lf 13893197963)) (node (lf 16175145191) (lf 97867541135396) (lf 16175145191) (lf 16175145191))) (node (node (lf 12684845205) (lf 878294296514854936) (lf 8781532987974186729532) (lf 12684845205)) (node (lf 9076653869361651826838) (lf 11543101484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7583965257) (lf 1099008065611399276) (lf 7583965257) (lf 7583965257)) (node (lf 1144046262788374734) (lf 104466221613116) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 57727112241161) (lf 864793393975787578) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738356244535) (lf 8855301948771138011194) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510288981) (lf 8560081958509419560968) (lf 6510288981) (lf 6510288981)) (node (lf 16577781943) (lf 6936777502612443775012) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 110512261111941) (lf 3359007) (lf 1153022671085568042) (lf 110512261111941)) (node (lf 8707709976289488486564) (lf 102264782405656) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8412670170696942895236) (lf 1044951121154342920) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 127553281785876) (lf 1990887) (lf 1990887))) (node (node (lf 14295408773) (lf 3375445) (lf 1153055656837546032) (lf 14295408773)) (node (lf 3825623077) (lf 9371954882630858309662) (lf 3825623077) (lf 3825623077)) (node (lf 14027432133) (lf 140752454975524) (lf 14027432133) (lf 14027432133)) (node (lf 7449960491) (lf 104464745218086) (lf 7449960491) (lf 7449960491))) (node (node (lf 999903581552459926) (lf 1008913529518686238) (lf 8560226103384309628990) (lf 999903581552459926)) (node (lf 12416639145) (lf 12214255662) (lf 12416639145) (lf 12416639145)) (node (lf 1080987069898653896) (lf 81372987424776) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13577312604388730732592) (lf 134153572876356) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 128104447402149) (lf 13087801408) (lf 128104447402149) (lf 128104447402149)) (node (lf 34638307647519) (lf 139650460008506) (lf 34638307647519) (lf 34638307647519)) (node (lf 761931) (lf 1153025967338799112) (lf 761931) (lf 761931)) (node (lf 1153056760913526968) (lf 8707709969688055742500) (lf 1153056760913526968) (lf 1153056760913526968)))))) (node (node (node (node (node (lf 90117) (lf 2056315) (lf 1153025969217847332) (lf 90117)) (node (lf 128105521160359) (lf 13423108168) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115691405471) (lf 109964048269376) (lf 106115691405471) (lf 106115691405471)) (node (lf 679963) (lf 1153035862943596552) (lf 679963) (lf 679963))) (node (node (lf 7379454317793297612932) (lf 3522847) (lf 8781496949281563050026) (lf 7379454317793297612932)) (node (lf 34637904994343) (lf 105563317338136) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893181639) (lf 14966439950) (lf 13893181639) (lf 13893181639)) (node (lf 1925283) (lf 6493992585651732906004) (lf 1925283) (lf 1925283))) (node (node (lf 3691241495) (lf 3473751) (lf 8781478939281100046386) (lf 3691241495)) (node (lf 7852236851) (lf 819747494782418984) (lf 7852236851) (lf 7852236851)) (node (lf 15906480325) (lf 1004406082405629994) (lf 15906480325) (lf 15906480325)) (node (lf 16846282987) (lf 134151559610406) (lf 16846282987) (lf 16846282987))) (node (node (lf 303139) (lf 13087522846) (lf 8707908145663846449220) (lf 303139)) (node (lf 12416524441) (lf 954865381221548078) (lf 12416524441) (lf 12416524441)) (node (lf 1728707) (lf 96766150443016) (lf 1728707) (lf 1728707)) (node (lf 132507192074449) (lf 134154378182736) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1597587) (lf 141304358985919) (lf 6936741474914936373286) (lf 1597587)) (node (lf 8560118009301034107016) (lf 1144030866671910996) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 35738356260921) (lf 123158187999296) (lf 35738356260921) (lf 35738356260921)) (node (lf 2056395) (lf 127552879132686) (lf 2056395) (lf 2056395))) (node (node (lf 1417349) (lf 3457327) (lf 1153055656434892842) (lf 1417349)) (node (lf 26941189365801) (lf 756691601904173086) (lf 26941189365801) (lf 26941189365801)) (node (lf 128106595147973) (lf 14966620196) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 8707655917696434176020) (lf 15638241477) (lf 15638241477))) (node (node (lf 10330573028832560988168) (lf 3342697) (lf 9003074055346641010738) (lf 10330573028832560988168)) (node (lf 1499191) (lf 7084387486198430908456) (lf 1499191) (lf 1499191)) (node (lf 113813078204559) (lf 140751649767472) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057627309) (lf 103365904662576) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 8412490009117514285188) (lf 927848737165393964) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 138001394393267) (lf 1008919572671741998) (lf 138001394393267) (lf 138001394393267)) (node (lf 9003002018649834406036) (lf 6936714436824497684488) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8892402629997261095088) (lf 7674593222366639472676) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 13221798021) (lf 17248821441) (lf 8781496947082539794470) (lf 13221798021)) (node (lf 33538393350187) (lf 7379409281792660979736) (lf 33538393350187) (lf 33538393350187)) (node (lf 106115557171377) (lf 8265069198701746569292) (lf 106115557171377) (lf 106115557171377)) (node (lf 1040479) (lf 6936768483318561112078) (lf 1040479) (lf 1040479))) (node (node (lf 113260302033030) (lf 3277117) (lf 7674692308155511570480) (lf 113260302033030)) (node (lf 62126769446953) (lf 1080950779504082974) (lf 62126769446953) (lf 62126769446953)) (node (lf 8560226109437932765320) (lf 15570985064) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911047) (lf 9002857866071852417044) (lf 16040911047) (lf 16040911047))) (node (node (lf 3959676955) (lf 3219847) (lf 8707908139066776682552) (lf 3959676955)) (node (lf 135802505339063) (lf 8855355982071061905448) (lf 135802505339063) (lf 135802505339063)) (node (lf 62128917192783) (lf 1062965523690389572) (lf 62128917192783) (lf 62128917192783)) (node (lf 110621361574202983892762670) (lf 134152364916786) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1035927981061849222) (lf 1597486) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362575931) (lf 9371810780636921724982) (lf 4362575931) (lf 4362575931)) (node (lf 1728711) (lf 7231889363602151653384) (lf 1728711) (lf 1728711)) (node (lf 7986896951) (lf 6789194542823244169252) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 7305658333200028598407) (lf 3440913) (lf 9002803834970951778346) (lf 7305658333200028598407)) (node (lf 15906218155) (lf 900803493190025240) (lf 15906218155) (lf 15906218155)) (node (lf 97926681079912863791333380) (lf 123159530176596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942032) (lf 1153051256509267982) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 12013756563) (lf 3424585) (lf 8707800048277673082928) (lf 12013756563)) (node (lf 7717969971) (lf 7822284265248361283614) (lf 7717969971) (lf 7717969971)) (node (lf 59929625468997) (lf 1004403882979688484) (lf 59929625468997) (lf 59929625468997)) (node (lf 132506789388489) (lf 114360215797796) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1810621) (lf 10939990040) (lf 9002947960054632546364) (lf 1810621)) (node (lf 3825655833) (lf 112161729380396) (lf 3825655833) (lf 3825655833)) (node (lf 123709085573321) (lf 6051171642093026263048) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946257) (lf 130854501072956) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 57728185999397) (lf 13087752250) (lf 57728185999397) (lf 57728185999397)) (node (lf 35738356211743) (lf 109963645616186) (lf 35738356211743) (lf 35738356211743)) (node (lf 5973286937) (lf 8560117987306438590472) (lf 5973286937) (lf 5973286937)) (node (lf 16577798329) (lf 1153019372147982372) (lf 16577798329) (lf 16577798329))))) (node (node (node (node (lf 1138821) (lf 17114816747) (lf 8707800041680603316260) (lf 1138821)) (node (lf 101716168319113) (lf 1080976073842098252) (lf 101716168319113) (lf 101716168319113)) (node (lf 140200686117023) (lf 112163071557696) (lf 140200686117023) (lf 140200686117023)) (node (lf 104576584825608356753915930) (lf 1153052355618258952) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 2885804043) (lf 3260709) (lf 1153025969620500522) (lf 2885804043)) (node (lf 34637770743847) (lf 7600977376260437671960) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893165191) (lf 14966489108) (lf 13893165191) (lf 13893165191)) (node (lf 1876069) (lf 7674584206371291693076) (lf 1876069) (lf 1876069))) (node (node (lf 12282175639) (lf 3408225) (lf 7674692309255023198258) (lf 12282175639)) (node (lf 4094107685) (lf 918826688060964904) (lf 4094107685) (lf 4094107685)) (node (lf 61028331806735) (lf 1004403883784994864) (lf 61028331806735) (lf 61028331806735)) (node (lf 15772246187) (lf 101166478721066) (lf 15772246187) (lf 15772246187))) (node (node (lf 1351843) (lf 819747502097350696) (lf 8707908152260916215888) (lf 1351843)) (node (lf 34638710399019) (lf 1144016568389681198) (lf 34638710399019) (lf 34638710399019)) (node (lf 48933972254741) (lf 104462731952136) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507191877809) (lf 134155988795496) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 4630585349) (lf 9445881521099734106334) (lf 7010555472807673069606) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 15033172035) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 11806208975238779568176) (lf 139650862661696) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1810525) (lf 17181032462) (lf 1810525) (lf 1810525))) (node (node (lf 1171471) (lf 3277107) (lf 7674647272159237783600) (lf 1171471)) (node (lf 35737416622121) (lf 7379454321087469649950) (lf 35737416622121) (lf 35737416622121)) (node (lf 128106595147913) (lf 14966718512) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676901) (lf 6936777493816350752788) (lf 15906676901) (lf 15906676901))) (node (node (lf 101715094462601) (lf 3342701) (lf 7674692312553558081592) (lf 101715094462601)) (node (lf 34638307680295) (lf 7527136365566029725736) (lf 34638307680295) (lf 34638307680295)) (node (lf 8191291231262545068174) (lf 1004407182454145074) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1067481769849749676) (lf 127555160834096) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 30239724216359) (lf 1144021519279570988) (lf 30239724216359) (lf 30239724216359)) (node (lf 138001528610995) (lf 1144030862041055278) (lf 138001528610995) (lf 138001528610995)) (node (lf 974937) (lf 1153011673687425032) (lf 974937) (lf 974937)) (node (lf 16846332147) (lf 6494019616045590200356) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 9002947947960004640806) (lf 2617319431)) (node (lf 59927477723179) (lf 756688303369289752) (lf 59927477723179) (lf 59927477723179)) (node (lf 869299194305118384) (lf 8855446073854818779212) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2089183) (lf 7010591488410552565774) (lf 2089183) (lf 2089183))) (node (node (lf 5436219407) (lf 3440961) (lf 9002857881465015205936) (lf 5436219407)) (node (lf 106114751766697) (lf 7084369466302363254814) (lf 106114751766697) (lf 106114751766697)) (node (lf 5302231115) (lf 15973638254) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 9002947938064399990804) (lf 1908841) (lf 1908841))) (node (node (lf 1532059) (lf 3408255) (lf 1153055657374416952) (lf 1532059)) (node (lf 105015642841239) (lf 116559507521576) (lf 105015642841239) (lf 105015642841239)) (node (lf 62127843418185) (lf 1062972121565462608) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192058063) (lf 107764488110136) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 22542605918217) (lf 900827140072210486) (lf 22542605918217) (lf 22542605918217)) (node (lf 1423172670715281452) (lf 8265096208204882935862) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 2023647) (lf 1153014972222357512) (lf 2023647) (lf 2023647)) (node (lf 2089207) (lf 7674638258362913259556) (lf 2089207) (lf 2089207)))) (node (node (node (lf 4899282953) (lf 3358995) (lf 7010564482205951082538) (lf 4899282953)) (node (lf 12685025453) (lf 7084369463003828371480) (lf 12685025453) (lf 12685025453)) (node (lf 125907840344261) (lf 131956428636256) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 96766955749396) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1677893637) (lf 3539277) (lf 8707908134668730171440) (lf 1677893637)) (node (lf 133603213631667) (lf 7822320294045380313118) (lf 133603213631667) (lf 133603213631667)) (node (lf 12249124504285802504260) (lf 1044951123033391140) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16175145161) (lf 134151425392676) (lf 16175145161) (lf 16175145161))) (node (node (lf 10551960982613777399830) (lf 878294296917508126) (lf 1153049060572987452) (lf 10551960982613777399830)) (node (lf 4362543145) (lf 123156845821996) (lf 4362543145) (lf 4362543145)) (node (lf 132505178579145) (lf 6567680476157833232392) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856716849) (lf 127556100358206) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 57727649128457) (lf 918839888039215168) (lf 57727649128457) (lf 57727649128457)) (node (lf 69823350956063) (lf 9371873833230728282170) (lf 69823350956063) (lf 69823350956063)) (node (lf 14564368537) (lf 7674692286165279014920) (lf 14564368537) (lf 14564368537)) (node (lf 16443580601) (lf 8707691955289546227748) (lf 16443580601) (lf 16443580601))))) (node (node (node (node (lf 1138823) (lf 1144052310303654074) (lf 1153049058962374692) (lf 1138823)) (node (lf 128105521225897) (lf 1008919579315667022) (lf 128105521225897) (lf 128105521225897)) (node (lf 140200551833759) (lf 8855365002464456196160) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056413) (lf 91268994875406) (lf 2056413) (lf 2056413))) (node (node (lf 1663115) (lf 3211559) (lf 8560226092389193351210) (lf 1663115)) (node (lf 61026049810447) (lf 7822347312344609701912) (lf 61026049810447) (lf 61026049810447)) (node (lf 57729796874309) (lf 950363984912433172) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 6494019607249497178132) (lf 7047258149) (lf 7047258149))) (node (node (lf 12282224791) (lf 3514795) (lf 9002857882564526833714) (lf 12282224791)) (node (lf 7852204069) (lf 1080956277062221864) (lf 7852204069) (lf 7852204069)) (node (lf 100949364644900102929432590) (lf 950373882396278832) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722662989) (lf 114360618450986) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1351717) (lf 864783498371137576) (lf 9003074071839315427408) (lf 1351717)) (node (lf 94905178124558541550665770) (lf 1008911876090232878) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 102762974726248130400632852) (lf 129751499767816) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347121) (lf 17181802604) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 10000343173) (lf 9408965512754617893054) (lf 6936777503711955402790) (lf 10000343173)) (node (lf 129205167038635) (lf 16107462768) (lf 129205167038635) (lf 129205167038635)) (node (lf 1441187619047669808) (lf 112163608428616) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305045) (lf 8781388847497343172622) (lf 15101305045) (lf 15101305045))) (node (node (lf 5301985295) (lf 3408183) (lf 6936804530807277813808) (lf 5301985295)) (node (lf 62126769446959) (lf 9371702681051725103134) (lf 62126769446959) (lf 62126769446959)) (node (lf 128107668906181) (lf 14966784056) (lf 128107668906181) (lf 128107668906181)) (node (lf 9003074085041038983332) (lf 1153019371074240532) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 828746454143238280) (lf 3375473) (lf 1153024871048380472) (lf 828746454143238280)) (node (lf 93696104730989123407757334) (lf 8855301938875533361192) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1712209) (lf 140751649783858) (lf 1712209) (lf 1712209)) (node (lf 69826572574767) (lf 17181311024) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 88859811120682653817520134) (lf 105564055535662) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 138001260109995) (lf 1144046255204073518) (lf 138001260109995) (lf 138001260109995)) (node (lf 581655) (lf 6936723444023752441864) (lf 581655) (lf 581655)) (node (lf 9224480056519836713138) (lf 7010528450110397169700) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 10134560903) (lf 3326211) (lf 6789194546121779052586) (lf 10134560903)) (node (lf 59927477723173) (lf 7379454317788934766616) (lf 59927477723173) (lf 59927477723173)) (node (lf 1153027620096901296) (lf 139651667968076) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 12986944728738600517712) (lf 1153024868229808142) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1225023082331226120) (lf 3547567) (lf 8707718983484380266544) (lf 1225023082331226120)) (node (lf 105564995944616) (lf 7379535385880762466334) (lf 105564995944616) (lf 105564995944616)) (node (lf 15772262603) (lf 2097375) (lf 15772262603) (lf 15772262603)) (node (lf 13282128667113555558440) (lf 91270471270436) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12550627475) (lf 3539327) (lf 1153025970828460092) (lf 12550627475)) (node (lf 9076653869361651925158) (lf 131952670539816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7583965261) (lf 140753059340392) (lf 7583965261) (lf 7583965261)) (node (lf 9372026984762366017742) (lf 130854232637496) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 57727649128487) (lf 13087719478) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953559213) (lf 131953610063926) (lf 12953559213) (lf 12953559213)) (node (lf 2023575) (lf 7010555456314998652936) (lf 2023575) (lf 2023575)) (node (lf 16577880247) (lf 9002803831672416895012) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 110512261111943) (lf 3473689) (lf 7674674290458467172394) (lf 110512261111943)) (node (lf 130304812884133) (lf 100065759117336) (lf 130304812884133) (lf 130304812884133)) (node (lf 8412670172896167502018) (lf 1004392885984198664) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 104463537258516) (lf 1876163) (lf 1876163))) (node (node (lf 10268876933) (lf 3457359) (lf 9003074054247129382960) (lf 10268876933)) (node (lf 1089973376418857106) (lf 113260301500446) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 13758980293) (lf 1098994318561935396) (lf 13758980293) (lf 13758980293)) (node (lf 8855486620552901755048) (lf 97867675353126) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 87421577519247) (lf 878301993499017246) (lf 1153055657642852412) (lf 87421577519247)) (node (lf 106115288719513) (lf 837769590141796398) (lf 106115288719513) (lf 106115288719513)) (node (lf 1080978823360118984) (lf 7674485120582419595272) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129454063665) (lf 17181425726) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 97318121824421) (lf 12885426211) (lf 97318121824421) (lf 97318121824421)) (node (lf 34638576082975) (lf 9371954898024021098554) (lf 34638576082975) (lf 34638576082975)) (node (lf 1777865) (lf 1153024867827154952) (lf 1777865) (lf 1777865)) (node (lf 17248755897) (lf 7010609514903689986084) (lf 17248755897) (lf 17248755897))))) (node (node (node (node (lf 1204363) (lf 14093884496544365527102) (lf 9003083054849314373668) (lf 1204363)) (node (lf 8560118009301034123428) (lf 1080980471888609364) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1144019871287689374) (lf 8855392024062220468288) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1826971) (lf 101164599672846) (lf 1826971) (lf 1826971))) (node (node (lf 13624500363) (lf 3162411) (lf 1153049059365027882) (lf 13624500363)) (node (lf 91277957943850287122169894) (lf 123155503644696) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 99135164195684672269221896) (lf 140752454844436) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 9002776801278559600660) (lf 7852564549) (lf 7852564549))) (node (node (lf 31337759285257) (lf 3342691) (lf 1153025970157371442) (lf 31337759285257)) (node (lf 7852236821) (lf 7084369471799921393704) (lf 7852236821) (lf 7852236821)) (node (lf 114912858300559) (lf 1062965522348212272) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057873101) (lf 134151828045866) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 95119098552453) (lf 1008913530189774888) (lf 1153051262549065832) (lf 95119098552453)) (node (lf 105016045559963) (lf 13422362670) (lf 105016045559963) (lf 105016045559963)) (node (lf 134705007206597) (lf 6125057697579801018376) (lf 134705007206597) (lf 134705007206597)) (node (lf 132506789224625) (lf 6272640672762163413028) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1351813) (lf 141304358904033) (lf 8707691956389057855526) (lf 1351813)) (node (lf 8633913990596238000266) (lf 1144046259834699888) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 141300197744829) (lf 8855446071655795523656) (lf 141300197744829) (lf 141300197744829)) (node (lf 1810645) (lf 7010528438015769264142) (lf 1810645) (lf 1810645))) (node (node (lf 86871016292486) (lf 3522871) (lf 9002839867066505691184) (lf 86871016292486)) (node (lf 4362477613) (lf 864777994169073694) (lf 4362477613) (lf 4362477613)) (node (lf 119311039013001) (lf 14966833214) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040927463) (lf 8707691946493453205524) (lf 16040927463) (lf 16040927463))) (node (node (lf 972878684850667656) (lf 3539313) (lf 8560226100085774745656) (lf 972878684850667656)) (node (lf 101717107957911) (lf 8265042157312772997160) (lf 101717107957911) (lf 101717107957911)) (node (lf 5436465229) (lf 950373883201585212) (lf 5436465229) (lf 5436465229)) (node (lf 69826438094895) (lf 114361155321906) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 819747502366670982) (lf 131954482479150) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 9224227824150619963546) (lf 102266795671606) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827033) (lf 1153012773199069192) (lf 1827033) (lf 1827033)) (node (lf 16443547861) (lf 8781415881189735350308) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11208351879) (lf 3293449) (lf 7674638261661448142890) (lf 11208351879)) (node (lf 103915460059301) (lf 8264898033328603856920) (lf 103915460059301) (lf 103915460059301)) (node (lf 1630403) (lf 9371954909019137376334) (lf 1630403) (lf 1630403)) (node (lf 141302345441489) (lf 8560226076996030562318) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 82814444134824463330082835) (lf 3293509) (lf 8560172052492199690288) (lf 82814444134824463330082835)) (node (lf 131954281685160) (lf 102265185058846) (lf 131954281685160) (lf 131954281685160)) (node (lf 8634004080183119200394) (lf 950356289404665892) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789404873) (lf 101166076067876) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1548443) (lf 107212584632344) (lf 1153029269363392572) (lf 1548443)) (node (lf 9076653868811560468630) (lf 100067101294636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7584096337) (lf 140753462091886) (lf 7584096337) (lf 7584096337)) (node (lf 1144046262788341966) (lf 107764756545596) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 31339370061861) (lf 1008908582051905594) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356244527) (lf 105565599039546) (lf 35738356244527) (lf 35738356244527)) (node (lf 5973385289) (lf 8707655911099364409352) (lf 5973385289) (lf 5973385289)) (node (lf 17249001717) (lf 7674647265562168016932) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 110512261243017) (lf 3408159) (lf 7010609518202224869418) (lf 110512261243017)) (node (lf 26941189349415) (lf 9371783742546483036184) (lf 26941189349415) (lf 26941189349415)) (node (lf 8412670172895966150788) (lf 1044957718224109576) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 129752305074196) (lf 1892547) (lf 1892547))) (node (node (lf 954846693886673028) (lf 3391829) (lf 6936804531906789441586) (lf 954846693886673028)) (node (lf 3825623061) (lf 131951999451166) (lf 3825623061) (lf 3825623061)) (node (lf 14832771277) (lf 1004399485067329574) (lf 14832771277) (lf 14832771277)) (node (lf 16040960235) (lf 114360350015526) (lf 16040960235) (lf 16040960235))) (node (node (lf 999903581552459918) (lf 1080971123556745246) (lf 1153052359242137662) (lf 999903581552459918)) (node (lf 12416639129) (lf 864793387331960878) (lf 12416639129) (lf 12416639129)) (node (lf 696403) (lf 6493920521460625080328) (lf 696403) (lf 696403)) (node (lf 132507192107241) (lf 17181474884) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101716705222823) (lf 1144019869408149568) (lf 101716705222823) (lf 101716705222823)) (node (lf 69823216672815) (lf 7527172407557188288576) (lf 69823216672815) (lf 69823216672815)) (node (lf 1007709) (lf 8707745983091911983112) (lf 1007709) (lf 1007709)) (node (lf 1153056760913395896) (lf 8781496945983028166692) (lf 1153056760913395896) (lf 1153056760913395896)))))) (node (node (node (node (node (lf 90119) (lf 8523833459) (lf 7674728330355460833316) (lf 90119)) (node (lf 101716705222821) (lf 13423370312) (lf 101716705222821) (lf 101716705222821)) (node (lf 140200686117051) (lf 7600977398250670227520) (lf 140200686117051) (lf 140200686117051)) (node (lf 1007691) (lf 8707908112678497615880) (lf 1007691) (lf 1007691))) (node (node (lf 900812294652502150) (lf 3178789) (lf 1153024870108856362) (lf 900812294652502150)) (node (lf 26941189316623) (lf 9371810764144247308312) (lf 26941189316623) (lf 26941189316623)) (node (lf 15503794375) (lf 950356287928270862) (lf 15503794375) (lf 15503794375)) (node (lf 1990851) (lf 6567779561946705330196) (lf 1990851) (lf 1990851))) (node (node (lf 10268893331) (lf 3391835) (lf 9002839868166017318962) (lf 10268893331)) (node (lf 3422855189) (lf 837761893560336424) (lf 3422855189) (lf 3422855189)) (node (lf 15906611405) (lf 1004417077522071594) (lf 15906611405) (lf 15906611405)) (node (lf 16040943819) (lf 17181229094) (lf 16040943819) (lf 16040943819))) (node (node (lf 319523) (lf 1144003926154002462) (lf 9003074065242245660740) (lf 319523)) (node (lf 864792845495894168) (lf 1008908577555300398) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1990867) (lf 97865662087176) (lf 1990867) (lf 1990867)) (node (lf 132507192074417) (lf 17181573200) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 7158066364012550996100) (lf 141304358953199) (lf 6567833615037838524454) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1080987068958376032) (lf 1400875) (lf 1400875)) (node (lf 35738356260913) (lf 9371954901322555981888) (lf 35738356260913) (lf 35738356260913)) (node (lf 1663131) (lf 129751902421006) (lf 1663131) (lf 1663131))) (node (node (lf 1679493) (lf 3522863) (lf 6789203556619568693296) (lf 1679493)) (node (lf 35737416622125) (lf 6715371534432717832222) (lf 35737416622125) (lf 35737416622125)) (node (lf 110514274869385) (lf 14161362986) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241445) (lf 9002803822876323872788) (lf 15638241445) (lf 15638241445))) (node (node (lf 10330573028832560971784) (lf 3178861) (lf 1153052358436831282) (lf 10330573028832560971784)) (node (lf 34638441930803) (lf 7379535391378320605224) (lf 34638441930803) (lf 34638441930803)) (node (lf 131405532717199) (lf 140752455073840) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080994218402152652) (lf 104465416306736) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1026913085091496068) (lf 1080971124496269356) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 103916399583387) (lf 1080977167783411758) (lf 103916399583387) (lf 103916399583387)) (node (lf 9003002017000365523092) (lf 7231862342004387381256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445818464107209818288) (lf 8560036937906308562980) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 1105927) (lf 141303419248833) (lf 1153024869840420902) (lf 1105927)) (node (lf 59926672416811) (lf 7822131139562495524888) (lf 59926672416811) (lf 59926672416811)) (node (lf 141300197728441) (lf 8855365009061525962828) (lf 141300197728441) (lf 141300197728441)) (node (lf 778271) (lf 7010555459613533536270) (lf 778271) (lf 778271))) (node (node (lf 927828394254614662) (lf 3350935) (lf 8560136023695180660784) (lf 927828394254614662)) (node (lf 7583703081) (lf 10603577374) (lf 7583703081) (lf 7583703081)) (node (lf 8560262138234951729288) (lf 15571083368) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911015) (lf 1153024868632461332) (lf 16040911015) (lf 16040911015))) (node (node (lf 1302683) (lf 3416479) (lf 1153049060304551992) (lf 1302683)) (node (lf 101717107859607) (lf 112161460944936) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510223439) (lf 1098994320709419076) (lf 6510223439) (lf 6510223439)) (node (lf 140203907735787) (lf 17181327410) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1384489) (lf 139651063988270) (lf 1384489) (lf 1384489)) (node (lf 35738222026797) (lf 109963377180726) (lf 35738222026797) (lf 35738222026797)) (node (lf 2023635) (lf 7674611221371986198536) (lf 2023635) (lf 2023635)) (node (lf 8523800679) (lf 6936768495413189017636) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1122313) (lf 3457297) (lf 1153018273038991402) (lf 1122313)) (node (lf 103915728511141) (lf 1008889885857529880) (lf 103915728511141) (lf 103915728511141)) (node (lf 97926681115941660810297348) (lf 9371954912317672259668) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564909264) (lf 90169885884436) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 7748434236364146507923) (lf 3391821) (lf 8781587024572645507120) (lf 7748434236364146507923)) (node (lf 63225610002451) (lf 8855301933377975222302) (lf 63225610002451) (lf 63225610002451)) (node (lf 12249052440094493458500) (lf 950362886474530852) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 132506789388457) (lf 127554355527716) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 120958896783508) (lf 13087473688) (lf 1153035866433257532) (lf 120958896783508)) (node (lf 35737953558569) (lf 8855364991469339918380) (lf 35737953558569) (lf 35737953558569)) (node (lf 132505178595529) (lf 6124958618387998687240) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946225) (lf 134153036005436) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 57727112224777) (lf 1144016570873266234) (lf 57727112224777) (lf 57727112224777)) (node (lf 69823350956087) (lf 112162668904506) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101272277) (lf 8707691939896383438856) (lf 15101272277) (lf 15101272277)) (node (lf 17248985321) (lf 6936804524210208047140) (lf 17248985321) (lf 17248985321))))) (node (node (node (node (lf 1204357) (lf 17114816699) (lf 9002947946860493013028) (lf 1204357)) (node (lf 128105521160357) (lf 13691543628) (lf 128105521160357) (lf 128105521160357)) (node (lf 105015911309471) (lf 9371864829330008408128) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827037) (lf 1153055654153191432) (lf 1827037) (lf 1827037))) (node (node (lf 1171595) (lf 3309861) (lf 7674728333653995716650) (lf 1171595)) (node (lf 25841409253391) (lf 8265060162915189489688) (lf 25841409253391) (lf 25841409253391)) (node (lf 15503777927) (lf 1004392886789505044) (lf 15503777927) (lf 15503777927)) (node (lf 7315726437) (lf 8707601874500905631764) (lf 7315726437) (lf 7315726437))) (node (node (lf 10671546515) (lf 3440993) (lf 8560136024794692288562) (lf 10671546515)) (node (lf 4094107669) (lf 927833887449923624) (lf 4094107669) (lf 4094107669)) (node (lf 100949364644900102929465414) (lf 950362887279837232) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224444023324234301610) (lf 103365502009386) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1368227) (lf 878301994170105896) (lf 8781695128555888640080) (lf 1368227)) (node (lf 33539064487979) (lf 918839882200645678) (lf 33539064487979) (lf 33539064487979)) (node (lf 64327135043605) (lf 107761266884616) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347177) (lf 17181769832) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 4630683653) (lf 9445881521099733975230) (lf 8560081975002093977638) (lf 4630683653)) (node (lf 90068884532267570048622626) (lf 15033983072) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 11806208975238779568176) (lf 7600977402648716738632) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510321749) (lf 6272631653468280750094) (lf 6510321749) (lf 6510321749))) (node (node (lf 5301723147) (lf 3391797) (lf 8707664940288851722288) (lf 5301723147)) (node (lf 3288719401) (lf 7600815249972386922526) (lf 3288719401) (lf 3288719401)) (node (lf 119311039013061) (lf 14161428530) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443547845) (lf 7674647256766074994708) (lf 16443547845) (lf 16443547845))) (node (node (lf 101715094446217) (lf 3162479) (lf 8707709980683172020280) (lf 101715094446217)) (node (lf 93694038668630720082395158) (lf 7600923341861002149928) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8781650092566125297806) (lf 950367285460631602) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080994217999302828) (lf 129754184122416) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 88858040197222780681601030) (lf 100066497314862) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015911211163) (lf 15033172014) (lf 105015911211163) (lf 105015911211163)) (node (lf 729111) (lf 6272640657369000624136) (lf 729111) (lf 729111)) (node (lf 16443662515) (lf 6567806592340562624548) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4764803079) (lf 3260675) (lf 1153035864956862502) (lf 4764803079)) (node (lf 33538393350181) (lf 6715371531134182948888) (lf 33538393350181) (lf 33538393350181)) (node (lf 9445602264933595545776) (lf 123158993305676) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1826975) (lf 7674692289463813898254) (lf 1826975) (lf 1826975))) (node (node (lf 5436219401) (lf 3473729) (lf 1153024870511509552) (lf 5436219401)) (node (lf 132503030833321) (lf 100066161770526) (lf 132503030833321) (lf 132503030833321)) (node (lf 7181279307) (lf 16376291444) (lf 7181279307) (lf 7181279307)) (node (lf 62129453998121) (lf 9003074038853966594068) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10671579283) (lf 3441023) (lf 8707718990081450033212) (lf 10671579283)) (node (lf 135801968418983) (lf 8855446054063609479208) (lf 135801968418983) (lf 135801968418983)) (node (lf 5436448841) (lf 1071979320820219984) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735759) (lf 114361557975096) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 57727112241189) (lf 918841538581725238) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115557187757) (lf 116560447045686) (lf 106115557187757) (lf 106115557187757)) (node (lf 1826967) (lf 6567833598545164107784) (lf 1826967) (lf 1826967)) (node (lf 2023655) (lf 8560081973902582349860) (lf 2023655) (lf 2023655)))) (node (node (node (lf 79791760605869319544422404) (lf 3375385) (lf 8707664936990316838954) (lf 79791760605869319544422404)) (node (lf 130304812916909) (lf 7379517368183718068248) (lf 130304812916909) (lf 130304812916909)) (node (lf 125908377215173) (lf 139653010145376) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 97866467393556) (lf 1892581) (lf 1892581))) (node (node (lf 5704458261) (lf 3359055) (lf 8781695110963702595632) (lf 5704458261)) (node (lf 837769598262853778) (lf 109961766567966) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912724082885) (lf 1044957720103157796) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145129) (lf 17181212708) (lf 16175145129) (lf 16175145129))) (node (node (lf 10551960982613777399822) (lf 878296495940796446) (lf 8781713131959281877052) (lf 10551960982613777399822)) (node (lf 4362543129) (lf 131952938975276) (lf 4362543129) (lf 4362543129)) (node (lf 132506252353741) (lf 6789041405042750504968) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722695761) (lf 129755123646526) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 57728185999369) (lf 954870336271843392) (lf 57728185999369) (lf 57728185999369)) (node (lf 34638576148527) (lf 116560715481146) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101272265) (lf 8560136001704948105224) (lf 15101272265) (lf 15101272265)) (node (lf 16443449529) (lf 8781478931584518651940) (lf 16443449529) (lf 16443449529))))) (node (node (node (node (lf 1204359) (lf 2089087) (lf 8781713118765142343716) (lf 1204359)) (node (lf 128104984289417) (lf 13825761358) (lf 128104984289417) (lf 128104984289417)) (node (lf 864796144299327646) (lf 113262583201856) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1810587) (lf 93468018163726) (lf 1810587) (lf 1810587))) (node (node (lf 11476787339) (lf 3227943) (lf 8707800044979138199594) (lf 11476787339)) (node (lf 61027123585063) (lf 113259898847256) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535120437257) (lf 950367283447365652) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852630117) (lf 6789167512429386874900) (lf 7852630117) (lf 7852630117))) (node (node (lf 12282159239) (lf 3539297) (lf 1153024870645727282) (lf 12282159239)) (node (lf 7852204053) (lf 11274666024) (lf 7852204053) (lf 7852204053)) (node (lf 100949364644899552838074382) (lf 1004417077924724784) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722466349) (lf 127554758180906) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3020234789) (lf 878307491728326696) (lf 1153051260938453072) (lf 3020234789)) (node (lf 94905178124558541550665754) (lf 1080969471201902638) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134704738771141) (lf 130851011411976) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057660081) (lf 134156391448686) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 11074084997) (lf 17249067249) (lf 7010564480006927826982) (lf 11074084997)) (node (lf 837764100167843978) (lf 16107044931) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1441187618913452080) (lf 8855365006862502707272) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15101305037) (lf 7010510423617259749390) (lf 15101305037) (lf 15101305037))) (node (node (lf 43433863667727) (lf 3424567) (lf 7674674293757002055728) (lf 43433863667727)) (node (lf 7583703087) (lf 94568603549726) (lf 7583703087) (lf 7583703087)) (node (lf 119310502109321) (lf 14161510460) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449944167) (lf 6936804515414115024916) (lf 7449944167) (lf 7449944167))) (node (node (lf 972861642219094152) (lf 3457393) (lf 7674701319752812838968) (lf 972861642219094152)) (node (lf 93696104730988573316399126) (lf 105564391079976) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 44535523156041) (lf 140752455090226) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856700463) (lf 101167015591986) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 100616656707719) (lf 107215269134382) (lf 100616656707719) (lf 100616656707719)) (node (lf 7010609527555859234970) (lf 17046683694) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 974871) (lf 7010510420318724866056) (lf 974871) (lf 974871)) (node (lf 2007157) (lf 7674611236765148987428) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 6936768498711723900970) (lf 11208302727)) (node (lf 97318390292645) (lf 7527028270378879615000) (lf 97318390292645) (lf 97318390292645)) (node (lf 565315) (lf 116562057658446) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 8781505941087655018510) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 149538950479886) (lf 3178821) (lf 8781505959779352690736) (lf 149538950479886)) (node (lf 1080969475564863656) (lf 7527109338470707314718) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 13758980235) (lf 1004393987374891044) (lf 13758980235) (lf 13758980235)) (node (lf 13282160193960348811304) (lf 93469494558756) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 12550627467) (lf 1335363) (lf 7674728343549600366652) (lf 12550627467)) (node (lf 9076653869361651925142) (lf 9372026945722454507560) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 62128917192777) (lf 140753059438696) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144046262788374758) (lf 134152767569976) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 31338833174537) (lf 1144014371850010678) (lf 31338833174537) (lf 31338833174537)) (node (lf 105565801365676) (lf 139650191573046) (lf 105565801365676) (lf 105565801365676)) (node (lf 9076798002143725928598) (lf 7231916385199915925512) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114783975) (lf 1153018272636338212) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 92919001325701) (lf 3490073) (lf 8707691958588081111082) (lf 92919001325701)) (node (lf 15906218149) (lf 7379535382582227583000) (lf 15906218149) (lf 15906218149)) (node (lf 7822338331541218279556) (lf 950356287525617672) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876131) (lf 107762072190996) (lf 1876131) (lf 1876131))) (node (node (lf 14295441557) (lf 3490127) (lf 1153051258790969392) (lf 14295441557)) (node (lf 8929061901273685835922) (lf 116558836432926) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15906480331) (lf 1099000915631702052) (lf 15906480331) (lf 15906480331)) (node (lf 7449976939) (lf 101166210285606) (lf 7449976939) (lf 7449976939))) (node (node (lf 105014031999119) (lf 878307491057238046) (lf 7674728344649111994430) (lf 105014031999119)) (node (lf 12953526455) (lf 864791188308672558) (lf 12953526455) (lf 12953526455)) (node (lf 1080987069898670284) (lf 8781289765007005958152) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 13577312605488510795824) (lf 114362363281476) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 101716168335525) (lf 12886237248) (lf 101716168335525) (lf 101716168335525)) (node (lf 69823216705583) (lf 131953878499386) (lf 69823216705583) (lf 69823216705583)) (node (lf 14564270233) (lf 7231979435594699227144) (lf 14564270233) (lf 14564270233)) (node (lf 15638143161) (lf 7674692301558441803812) (lf 15638143161) (lf 15638143161))))) (node (node (node (node (lf 1335435) (lf 14093884494345342271550) (lf 1153052357497307172) (lf 1335435)) (node (lf 8560081976655523119240) (lf 14228414548) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1144019871287656606) (lf 116561118134336) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1728715) (lf 103363622961166) (lf 1728715) (lf 1728715))) (node (node (lf 1417355) (lf 3195179) (lf 8781713122063677227050) (lf 1417355)) (node (lf 91277957943850287122169870) (lf 9371954879332323426328) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 99135754527527676485877768) (lf 11006533668) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6778560549) (lf 1153014973027663892) (lf 6778560549) (lf 6778560549))) (node (node (lf 10330428896601853558792) (lf 3178857) (lf 8781587025672157134898) (lf 10330428896601853558792)) (node (lf 7852040213) (lf 8264961092519480180776) (lf 7852040213) (lf 7852040213)) (node (lf 131405666967751) (lf 1062972119417978928) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057873069) (lf 17181261866) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 125905692598437) (lf 11275624488) (lf 1153052362060709992) (lf 125905692598437)) (node (lf 138001528627387) (lf 1144024264971190318) (lf 138001528627387) (lf 138001528627387)) (node (lf 134704470204565) (lf 6272631650169745866760) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419117745) (lf 6494001601647080685604) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 1613957) (lf 141304358904001) (lf 7231970444888118886438) (lf 1613957)) (node (lf 1053944578863022218) (lf 17046986878) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 106115691389105) (lf 123158724870216) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810637) (lf 7674611224670521081870) (lf 1810637) (lf 1810637))) (node (node (lf 927828394254614662) (lf 3359035) (lf 1153022671488221232) (lf 927828394254614662)) (node (lf 62126769446957) (lf 900806791724908574) (lf 62126769446957) (lf 62126769446957)) (node (lf 128107132035209) (lf 14161576004) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 9002839851673342902292) (lf 16577798375) (lf 16577798375))) (node (node (lf 972878684850651272) (lf 3252619) (lf 8707800052675719594040) (lf 972878684850651272)) (node (lf 135802102669491) (lf 109962437656616) (lf 135802102669491) (lf 135802102669491)) (node (lf 53331750412361) (lf 1062965523153518652) (lf 53331750412361) (lf 53331750412361)) (node (lf 110621361578709332567834702) (lf 127555295051826) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1035927981128999074) (lf 376867) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 9224218816401005428890) (lf 9371783759039157452854) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777863) (lf 6494019600652427411464) (lf 1777863) (lf 1777863)) (node (lf 134706416615636) (lf 9002776810074652622884) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 13355835527) (lf 3326217) (lf 8560081977201117233194) (lf 13355835527)) (node (lf 11611234469) (lf 92369177608216) (lf 11611234469) (lf 11611234469)) (node (lf 1663171) (lf 131955220676686) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005191888) (lf 8781587005880947834894) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 10134659219) (lf 3342661) (lf 8707746005082144538672) (lf 10134659219)) (node (lf 1080969475564863656) (lf 9371783745845017919518) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1679437) (lf 1004399484933111844) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 103365099356196) (lf 15638257865) (lf 15638257865))) (node (node (lf 1548437) (lf 900827138058944536) (lf 8560226102284798001212) (lf 1548437)) (node (lf 1515577) (lf 102266124582956) (lf 1515577) (lf 1515577)) (node (lf 114912858317001) (lf 140753864646772) (lf 114912858317001) (lf 114912858317001)) (node (lf 1144045712696983758) (lf 114361826410556) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 26940786647049) (lf 1008913531397734458) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356244511) (lf 9371810782835944980538) (lf 35738356244511) (lf 35738356244511)) (node (lf 5973385241) (lf 1153018270757289992) (lf 5973385241) (lf 5973385241)) (node (lf 16577896633) (lf 8707664933691781955620) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 756688309476966532) (lf 3440927) (lf 7674692304856976687146) (lf 756688309476966532)) (node (lf 34637904994347) (lf 7527136356769936703512) (lf 34637904994347) (lf 34637904994347)) (node (lf 1630279) (lf 140751649439752) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 134150351650836) (lf 1892515) (lf 1892515))) (node (node (lf 1237015) (lf 3473749) (lf 7010591508201761865778) (lf 1237015)) (node (lf 7852204083) (lf 9372026940224896368670) (lf 7852204083) (lf 7852204083)) (node (lf 15906513101) (lf 1004403883113906214) (lf 15906513101) (lf 15906513101)) (node (lf 16846266603) (lf 127554489745446) (lf 16846266603) (lf 16846266603))) (node (node (lf 999903581552427150) (lf 10603487262) (lf 1153055657777070142) (lf 999903581552427150)) (node (lf 106115288604825) (lf 900822184887795758) (lf 106115288604825) (lf 106115288604825)) (node (lf 942163) (lf 90169080578056) (lf 942163) (lf 942163)) (node (lf 141303419363565) (lf 127557308317776) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 97318121824393) (lf 1144021520621748288) (lf 97318121824393) (lf 97318121824393)) (node (lf 69823216672799) (lf 7600959383852160712768) (lf 69823216672799) (lf 69823216672799)) (node (lf 761883) (lf 1153029265873731592) (lf 761883) (lf 761883)) (node (lf 1108019664322756792) (lf 9002857874867945439268) (lf 1108019664322756792) (lf 1108019664322756792)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8523833403) (lf 8560172045895129923620) (lf 77978150488493595035746308)) (node (lf 97318121808009) (lf 1144024269602144328) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115691372703) (lf 8265060184905422045248) (lf 106115691372703) (lf 106115691372703)) (node (lf 614427) (lf 1153049057083326472) (lf 614427) (lf 614427))) (node (node (lf 900812294652502148) (lf 3195173) (lf 8707718980185845383210) (lf 900812294652502148)) (node (lf 61026184060967) (lf 7822320290746845429784) (lf 61026184060967) (lf 61026184060967)) (node (lf 13490512007) (lf 1004417075643023374) (lf 13490512007) (lf 13490512007)) (node (lf 1990819) (lf 6789140490831622602772) (lf 1990819) (lf 1990819))) (node (node (lf 10671562903) (lf 3318163) (lf 1153022671622438962) (lf 10671562903)) (node (lf 7852154917) (lf 864783491727212584) (lf 7852154917) (lf 7852154917)) (node (lf 8707854109071898132676) (lf 1062965521945559082) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943787) (lf 96768432144426) (lf 16040943787) (lf 16040943787))) (node (node (lf 352291) (lf 1144021518340046878) (lf 1153051260133146692) (lf 352291)) (node (lf 1531963) (lf 1080966172666970158) (lf 1531963) (lf 1531963)) (node (lf 1728659) (lf 101164197019656) (lf 1728659) (lf 1728659)) (node (lf 141303419363537) (lf 129757942218856) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 1409359877) (lf 141304358887615) (lf 6789194543922755797030) (lf 1409359877)) (node (lf 32438747504683) (lf 15033172003) (lf 32438747504683) (lf 32438747504683)) (node (lf 35738356228145) (lf 131954281152576) (lf 35738356228145) (lf 35738356228145)) (node (lf 2056347) (lf 130851414065166) (lf 2056347) (lf 2056347))) (node (node (lf 1679533) (lf 3178801) (lf 6936777509209513541680) (lf 1679533)) (node (lf 3288719405) (lf 6862945487022662680606) (lf 3288719405) (lf 3288719405)) (node (lf 128107132035271) (lf 14966669354) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443613413) (lf 1153018271562596372) (lf 16443613413) (lf 16443613413))) (node (node (lf 84122774184073) (lf 3195245) (lf 1153055656971763762) (lf 84122774184073)) (node (lf 31339772796967) (lf 102265856147496) (lf 31339772796967) (lf 31339772796967)) (node (lf 131405532684431) (lf 950360688390766642) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080994218402152620) (lf 107763951239216) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1026915284114751620) (lf 11544059948) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 138001394393259) (lf 13825065006) (lf 138001394393259) (lf 138001394393259)) (node (lf 729171) (lf 8560027915313891016712) (lf 729171) (lf 729171)) (node (lf 9445818464106941382832) (lf 8707610890496253411364) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1006706695) (lf 1157564758318907584) (lf 1153029267886997542) (lf 1006706695)) (node (lf 33538124898341) (lf 8264852997332330070040) (lf 33538124898341) (lf 33538124898341)) (node (lf 141300197728433) (lf 113263388508236) (lf 141300197728433) (lf 141300197728433)) (node (lf 1843423) (lf 1153018271159943182) (lf 1843423) (lf 1843423))) (node (node (lf 3288457225) (lf 3375425) (lf 8707709976285125509168) (lf 3288457225)) (node (lf 7583834161) (lf 1144001175226794014) (lf 7583834161) (lf 7583834161)) (node (lf 8560262142083443769480) (lf 15839420524) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503777959) (lf 1153025968144105492) (lf 15503777959) (lf 15503777959))) (node (node (lf 1269907) (lf 3359103) (lf 9003074058645175894072) (lf 1269907)) (node (lf 135802102669479) (lf 113260972589096) (lf 135802102669479) (lf 135802102669479)) (node (lf 7583965263) (lf 140752455237700) (lf 7583965263) (lf 7583965263)) (node (lf 132507192090831) (lf 103366441533496) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 26940786663461) (lf 837769597188259894) (lf 26940786663461) (lf 26940786663461)) (node (lf 4094124077) (lf 112162400469046) (lf 4094124077) (lf 4094124077)) (node (lf 1728663) (lf 8560054936911655288840) (lf 1728663) (lf 1728663)) (node (lf 8523800631) (lf 7010555471708161441828) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 2751668233) (lf 3490065) (lf 6789203553321033809962) (lf 2751668233)) (node (lf 11879686309) (lf 10200924184) (lf 11879686309) (lf 11879686309)) (node (lf 97926681115943859833552900) (lf 131955623329876) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 91269397528596) (lf 843877) (lf 843877))) (node (node (lf 1220629) (lf 3457357) (lf 9002947953457562779696) (lf 1220629)) (node (lf 92487031319406406267060242) (lf 105563719991326) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12249124497688531386436) (lf 1004406082002976804) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15638241481) (lf 129753378816036) (lf 15638241481) (lf 15638241481))) (node (node (lf 1302559) (lf 1144003925751349272) (lf 8707908141265799938108) (lf 1302559)) (node (lf 35737953558553) (lf 113261241024556) (lf 35737953558553) (lf 35737953558553)) (node (lf 132506252353743) (lf 6272532570977943535624) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913489) (lf 17181409340) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 31339370061833) (lf 1144021520219095098) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738356146207) (lf 8855364999165921312826) (lf 35738356146207) (lf 35738356146207)) (node (lf 14564368585) (lf 1153022668803866632) (lf 14564368585) (lf 14564368585)) (node (lf 17248985305) (lf 7674674287159932289060) (lf 17248985305) (lf 17248985305))))) (node (node (node (node (lf 1335429) (lf 16846315707) (lf 1153035864822644772) (lf 1335429)) (node (lf 128104447385737) (lf 13691805772) (lf 128104447385737) (lf 128104447385737)) (node (lf 140200551866551) (lf 7822347334334842257472) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810643) (lf 81373390077966) (lf 1810643) (lf 1810643))) (node (node (lf 1269899) (lf 3326245) (lf 8560172049193664806954) (lf 1269899)) (node (lf 61026049810471) (lf 8855355973274968883224) (lf 61026049810471) (lf 61026049810471)) (node (lf 8486430125394151096454) (lf 950356288330924052) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852597349) (lf 9002749779680795328532) (lf 7852597349) (lf 7852597349))) (node (node (lf 12282159251) (lf 3473761) (lf 8707709977384637136946) (lf 12282159251)) (node (lf 7852236857) (lf 954855485616799784) (lf 7852236857) (lf 7852236857)) (node (lf 100948774286038799349235726) (lf 1004406082808283184) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941613) (lf 104465013653546) (lf 1941613) (lf 1941613))) (node (node (lf 1400995) (lf 837761900606865448) (lf 1153049061915164752) (lf 1400995)) (node (lf 34638576115755) (lf 927847081589604398) (lf 34638576115755) (lf 34638576115755)) (node (lf 102762974726248130400632900) (lf 114358336749576) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856689) (lf 130857722298476) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 4630814725) (lf 9445881521099197104318) (lf 8707655927592038826022) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 1144037463741677664) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1441187619047702584) (lf 8265060189303468556360) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321741) (lf 6936714440123032567822) (lf 6510321741) (lf 6510321741))) (node (node (lf 3154370575) (lf 3506485) (lf 9002812845468741419056) (lf 3154370575)) (node (lf 62125695688745) (lf 8264898036627138740254) (lf 62125695688745) (lf 62125695688745)) (node (lf 128107132035269) (lf 14966734898) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547813) (lf 8707664924895688933396) (lf 16443547813) (lf 16443547813))) (node (node (lf 119309428007061) (lf 3285391) (lf 8781496956978144444472) (lf 119309428007061)) (node (lf 93696104730989123407855654) (lf 7822284270745919422504) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8781650092566125265038) (lf 1062965522482430002) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 130853695766576) (lf 1957999) (lf 1957999))) (node (node (lf 88859811120685952419553314) (lf 107214597963822) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 138001528610987) (lf 1144037459110920238) (lf 138001528610987) (lf 138001528610987)) (node (lf 778263) (lf 6494001586253917896712) (lf 778263) (lf 778263)) (node (lf 16577880243) (lf 6789167521225479897124) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2617368583) (lf 3285391) (lf 1153049059096592422) (lf 2617368583)) (node (lf 59926672416805) (lf 6862945483724127797272) (lf 59926672416805) (lf 59926672416805)) (node (lf 1153027620231151800) (lf 9371954907919625748556) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843297) (lf 8707709957593427836942) (lf 1843297) (lf 1843297))) (node (node (lf 149536802717704) (lf 3506497) (lf 7674701315354766327856) (lf 149536802717704)) (node (lf 132504104607917) (lf 9371765731446508404766) (lf 132504104607917) (lf 132504104607917)) (node (lf 5167996939) (lf 16376389748) (lf 5167996939) (lf 5167996939)) (node (lf 13282160193960349040680) (lf 1153051256911921172) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10671579275) (lf 3473791) (lf 8781505966376422457404) (lf 10671579275)) (node (lf 135802505322663) (lf 123156577386536) (lf 135802505322663) (lf 135802505322663)) (node (lf 62128917192781) (lf 1062977069569114216) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485263) (lf 127555697705016) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 31339370061863) (lf 1008913531129298998) (lf 31339370061863) (lf 31339370061863)) (node (lf 12953559227) (lf 123157516910646) (lf 12953559227) (lf 12953559227)) (node (lf 2023623) (lf 6789194527430081380360) (lf 2023623) (lf 2023623)) (node (lf 2023607) (lf 8707655926492527198244) (lf 2023607) (lf 2023607)))) (node (node (node (lf 92919001325703) (lf 3408153) (lf 1153019372550635562) (lf 92919001325703)) (node (lf 15906250925) (lf 7527091320773662916632) (lf 15906250925) (lf 15906250925)) (node (lf 117111478853765) (lf 139654083887216) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 101165002326036) (lf 1925349) (lf 1925349))) (node (node (lf 10268876947) (lf 3408207) (lf 1153049059767681072) (lf 10268876947)) (node (lf 1089973376620322978) (lf 112160789856286) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14027432139) (lf 1062965521542905892) (lf 14027432139) (lf 14027432139)) (node (lf 132506789159081) (lf 93469628776486) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10551960982613777367054) (lf 107212987285534) (lf 1153051259596275772) (lf 10551960982613777367054)) (node (lf 3825541145) (lf 9372026947921477763116) (lf 3825541145) (lf 3825541145)) (node (lf 132506252353737) (lf 6936615357632695353352) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695729) (lf 130854635290686) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 89462576903014139050622984) (lf 1008913531800387648) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 34638576148511) (lf 9371900854828492554298) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843417) (lf 8707709954294892953608) (lf 1843417) (lf 1843417)) (node (lf 17248887001) (lf 9002839860469435924516) (lf 17248887001) (lf 17248887001))))) (node (node (node (node (lf 1335431) (lf 14093884496544902529118) (lf 9003074047650059616292) (lf 1335431)) (node (lf 128105521160329) (lf 13826023502) (lf 128105521160329) (lf 128105521160329)) (node (lf 1144019871287689398) (lf 9371873836529263165504) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1827019) (lf 96766553096206) (lf 1827019) (lf 1827019))) (node (node (lf 13624270987) (lf 3326247) (lf 1153035865225297962) (lf 13624270987)) (node (lf 61026049777679) (lf 116558433779736) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259970569) (lf 1062965520469164052) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 7674611227969055965204) (lf 7315693637) (lf 7315693637))) (node (node (lf 6715326495144419672198) (lf 3162467) (lf 8707718984583891894322) (lf 6715326495144419672198)) (node (lf 4093943829) (lf 1144006672784932904) (lf 4093943829) (lf 4093943829)) (node (lf 114912858300615) (lf 1044951123838697520) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429734148749317144620) (lf 129753781469226) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 6778363941) (lf 900827139132686376) (lf 1153052360450097232) (lf 6778363941)) (node (lf 105016045559987) (lf 12885426222) (lf 105016045559987) (lf 105016045559987)) (node (lf 119311307415701) (lf 134149546344456) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419314385) (lf 17181818990) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 13221568645) (lf 17249067233) (lf 6936804525309719674918) (lf 13221568645)) (node (lf 1053944578930204834) (lf 16107724912) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 106115691421881) (lf 113263120072776) (lf 106115691421881) (lf 106115691421881)) (node (lf 1843421) (lf 7674593210272011567118) (lf 1843421) (lf 1843421))) (node (node (lf 113810124955787) (lf 3473719) (lf 8560118009296671146032) (lf 113810124955787)) (node (lf 35737416605737) (lf 819741997224280094) (lf 35737416605737) (lf 35737416605737)) (node (lf 128106595131529) (lf 14966816828) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 7010591491709087449108) (lf 7047274535) (lf 7047274535))) (node (node (lf 972878684850667668) (lf 3482023) (lf 8781505964177399201848) (lf 972878684850667668)) (node (lf 105015777091763) (lf 9371810772940340330536) (lf 105015777091763) (lf 105015777091763)) (node (lf 53331750412365) (lf 1098994319904112696) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438324271) (lf 103366038880306) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 127005875314855) (lf 109964249595950) (lf 127005875314855) (lf 127005875314855)) (node (lf 9224227824150620029098) (lf 7084387493895012302902) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103367511432038938879508502) (lf 8560036922513145774088) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7852679253) (lf 8560054952304818077732) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 7010555475006696325162) (lf 13355786375)) (node (lf 11879686315) (lf 7600815246673852039192) (lf 11879686315) (lf 11879686315)) (node (lf 581699) (lf 8855446074954330406990) (lf 581699) (lf 581699)) (node (lf 1585320401457348688) (lf 7674728318260832927758) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1225023082331226120) (lf 3195205) (lf 1153025970023153712) (lf 1225023082331226120)) (node (lf 131953275011240) (lf 7822257243650597011486) (lf 131953275011240) (lf 131953275011240)) (node (lf 15772278987) (lf 950352990869733412) (lf 15772278987) (lf 15772278987)) (node (lf 13282160193960214593576) (lf 96768029491236) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1269909) (lf 878288798956634136) (lf 8560172059089269456956) (lf 1269909)) (node (lf 9076626847213796245654) (lf 139649252048936) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510223433) (lf 1071986467847127148) (lf 6510223433) (lf 6510223433)) (node (lf 1080995317913796814) (lf 17181376568) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 57728185999399) (lf 1144021519950659638) (lf 57728185999399) (lf 57728185999399)) (node (lf 1564735) (lf 8265006138411358617658) (lf 1564735) (lf 1564735)) (node (lf 1777753) (lf 7674638242969750470664) (lf 1777753) (lf 1777753)) (node (lf 17114783927) (lf 6789203550022498926628) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 110511187370117) (lf 3522841) (lf 9002839863767970807850) (lf 110511187370117)) (node (lf 15906349229) (lf 7822257240352062128152) (lf 15906349229) (lf 15906349229)) (node (lf 8412634141899923931268) (lf 1004399483054063624) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 114359142055956) (lf 1925351) (lf 1925351))) (node (node (lf 117108257235077) (lf 3539279) (lf 1153052358302613552) (lf 117108257235077)) (node (lf 4094107699) (lf 123155906297886) (lf 4094107699) (lf 4094107699)) (node (lf 130306155323589) (lf 140751649669156) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742763) (lf 103365233573926) (lf 7315742763) (lf 7315742763))) (node (node (lf 999886538786652302) (lf 900827138461597726) (lf 8560172060188781084734) (lf 999886538786652302)) (node (lf 101717107875993) (lf 1008906378532012078) (lf 101717107875993) (lf 101717107875993)) (node (lf 1080987069898670280) (lf 9002650693891923230728) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13577312605488242360368) (lf 129755526299716) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 92919941079177) (lf 12885450816) (lf 92919941079177) (lf 92919941079177)) (node (lf 69823216705567) (lf 9372026955618059157562) (lf 69823216705567) (lf 69823216705567)) (node (lf 1777817) (lf 8560145008904202862600) (lf 1777817) (lf 1777817)) (node (lf 1153056760913527000) (lf 8560136017098110894116) (lf 1153056760913527000) (lf 1153056760913527000))))) (node (node (node (node (lf 1597579) (lf 115457101795695841518534718) (lf 1153055656032239652) (lf 1597579)) (node (lf 8560118005452542083208) (lf 14228676692) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1144019321196298398) (lf 9371900858127027437632) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 2056403) (lf 104463134605326) (lf 2056403) (lf 2056403))) (node (node (lf 1679499) (lf 3244331) (lf 9003074050948594499626) (lf 1679499)) (node (lf 91277957943850287122137102) (lf 131951596797976) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 99135754527527676485861384) (lf 14161313828) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906709733) (lf 6567833605142233874452) (lf 15906709733) (lf 15906709733))) (node (node (lf 10330573011789929414664) (lf 3211625) (lf 9002947954557074407474) (lf 10330573011789929414664)) (node (lf 11363716799950966112292) (lf 100066832859176) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 114912858267791) (lf 1071972721602969648) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057823949) (lf 97868346441776) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 774711505958748292) (lf 13087604776) (lf 1153052362329145452) (lf 774711505958748292)) (node (lf 103916399648939) (lf 13690830894) (lf 103916399648939) (lf 103916399648939)) (node (lf 9003002018649834406084) (lf 6493992579054663139336) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445818464107210014928) (lf 6789149506826970382372) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 11074183301) (lf 17248952545) (lf 7674692302657953431590) (lf 11074183301)) (node (lf 1417261) (lf 17047249022) (lf 1417261) (lf 1417261)) (node (lf 141300197744825) (lf 131954818023496) (lf 141300197744825) (lf 141300197744825)) (node (lf 794719) (lf 8707628892800135020558) (lf 794719) (lf 794719))) (node (node (lf 113259295359110) (lf 3391803) (lf 7010609521500759752752) (lf 113259295359110)) (node (lf 7583703085) (lf 954849988058660894) (lf 7583703085) (lf 7583703085)) (node (lf 8560262142083443769540) (lf 14161674320) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257863) (lf 1153022669609173012) (lf 15638257863) (lf 15638257863))) (node (node (lf 2080595987) (lf 3449251) (lf 9002947957855609290808) (lf 2080595987)) (node (lf 105015777091751) (lf 7600977385056530694184) (lf 105015777091751) (lf 105015777091751)) (node (lf 62127843434569) (lf 1062972120223285308) (lf 62127843434569) (lf 62127843434569)) (node (lf 110621361578709332567834670) (lf 129754318340146) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1035920284480454790) (lf 1335342) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 9224227823600260169882) (lf 7822284278442500816950) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023641) (lf 6936741458422261956616) (lf 2023641) (lf 2023641)) (node (lf 2023543) (lf 1153014974101405732) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11208417415) (lf 3375377) (lf 8707655929791062081578) (lf 11208417415)) (node (lf 130303739125925) (lf 94568200896536) (lf 130303739125925) (lf 130303739125925)) (node (lf 1613893) (lf 9372026966613175435342) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764496) (lf 8781695092272004923406) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 12013707411) (lf 3293511) (lf 1153029268558086192) (lf 12013707411)) (node (lf 1466419) (lf 7527136360068471586846) (lf 1466419) (lf 1466419)) (node (lf 59928551710789) (lf 950357388916310052) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257833) (lf 104464611000356) (lf 15638257833) (lf 15638257833))) (node (node (lf 1810581) (lf 1008913529116033048) (lf 8707800054874742849596) (lf 1810581)) (node (lf 4362543159) (lf 105564659515436) (lf 4362543159) (lf 4362543159)) (node (lf 123709085573325) (lf 140753864745076) (lf 123709085573325) (lf 123709085573325)) (node (lf 1974385) (lf 127555966140476) (lf 1974385) (lf 1974385))) (node (node (lf 57727649128485) (lf 1080966176089964602) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823350956091) (lf 7527172404258653405242) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510288969) (lf 1153019370268934152) (lf 6510288969) (lf 6510288969)) (node (lf 17249001705) (lf 8781451909986754379812) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 900803497552822404) (lf 3473695) (lf 8560136020396645777450) (lf 900803497552822404)) (node (lf 26941189349391) (lf 7822284261949826400280) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302198343) (lf 140752454746120) (lf 5302198343) (lf 5302198343)) (node (lf 1990891) (lf 17181081620) (lf 1990891) (lf 1990891))) (node (node (lf 2080579607) (lf 3359063) (lf 7674674294856513683506) (lf 2080579607)) (node (lf 4094058533) (lf 139648580960286) (lf 4094058533) (lf 4094058533)) (node (lf 130306960629957) (lf 1044957720237375526) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726091) (lf 129753513033766) (lf 15906726091) (lf 15906726091))) (node (node (lf 8191210140077751713934) (lf 10940039198) (lf 8707800059272789360708) (lf 8191210140077751713934)) (node (lf 12953526441) (lf 918836583665713198) (lf 12953526441) (lf 12953526441)) (node (lf 679955) (lf 91268592222216) (lf 679955) (lf 679955)) (node (lf 132507192107217) (lf 129756331606096) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 128104984289447) (lf 918844288233209928) (lf 128104984289447) (lf 128104984289447)) (node (lf 69823216607263) (lf 8265042170506912530496) (lf 69823216607263) (lf 69823216607263)) (node (lf 778267) (lf 8560226073697495678984) (lf 778267) (lf 778267)) (node (lf 1153056760108089528) (lf 1153024869706203172) (lf 1153056760108089528) (lf 1153056760108089528)))))))
set_option maxRecDepth 524288 in
private def p37418 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2442980c0df05d94bfe8e48120810f121c2ea4085810a002404352fd901a0f5294fc6e1253d4bee1b38432a5f316b432a52f786ba1ffa97ac91f0da54bce1598432a5e30b8488452ef8e8a1d2434452ed8bee04da975c73310354ba61b18330a54b190c95252e792922422972c87902d54b8e3268407022605e2952c6551212252443c894725494a762fb929ca5c318dc0b252a78bba15ec95348bb91a622ea96fd1b325bb10bc96dc91125b3244c46752d78f6a4aa296ac5f30dd61ffa957c6470bde4aba969c90925a325244a352cf8c861f1c1f28818a59b054432691bb0772043408982f0a59703d40b252c982460c3408f52c78c861f1c1fe8818a58b103408991baa587178432a52c190324afe4a38949118e10ba95ec3ed22354aee07980ef00494ae608991b0a56f191c95ac6370cc14ace24184c6a55317742bd862d25514ac632283dd028605aa954c0ed25514abe31b88430cc14ab62fb838125414aae2bd85d92553164c36b91b2a54f164c09088fb91f6251443752a582d616d440c52a3901a1f2c3258839080a20b2950c107026d4a7e3e5864b0db21a24405874510554a760858136a53702c406b52998b021eec8f08688a52f0d7c217529592262202949c42f252321e4947c949118d48163239204a51b17a43fd4199805e0662945c5e70c761682944c63908d21682943c09124114a163838754a50720348d3c7d710591b1e0c686c7234d499e0c69283068e17543639266a50706340de893d8f9a24f2940c67f0d06038c1794875922621d293fc18f0122098411d527d8e020244131823aa4f71a9c3954099813218a293cc5f30ba949de33f8726a4eb17dc3e587fc9257064449552738df20a4c045822ea4e302ec497c0590ba9230e49788c2a4df1aec3aa526d81160a34117526b83220d240de52698be61bc43fe526780c206fa932c0950471498e44d8884a4c306443d682f0a4bf06443d882f091b7241c46d525d9122221292dc4f50a0a18a292cc4f30c51495e12b8091046949562808628a4a710f416d52478ec2491a492c761124949462438024a49f11542c68464a49b064400a82f0a497064433b867f0386005417a52498322004c00d81c30cf20bd2923c6f50e2d49163af8724a3cb179c2ea51a780c2070249ec6c70ba9200602091e48ff31fe42df880092531bec393415382aa054c012489f8d4a4892425c89f1096480a424c849000d21de38486288d3724f4494447b88b2140c23d446788aa1a6c2c6846689ff062c8d344f189fe13c431448598246216443b49258dea1ad449241a583160692492c7170cd624944a08916834b1a940d252438d5649060c581a4a47f116423d523d8d761bca0cfc18b007609c40cf523b80b606fa91cc1bb037a004c33b823ca46f1abc0d0c18b0341481e0c592069257037c90a485590aa24aa448c941112148d60c580430d62069244ac77d1c05212e4258894923719ac42a891a8a4f116c02e85270d86123a116c6f7045948ce39292318dfa1bfc314522f82c218a2916c2c9114f22444a088a683731a2401281b90d1200943ec811506b148ae449889d9286227290ec1f3031648ac0d1866d0cde4872915c009001606fc33b8238a4531c0411c48ab8f261c9a0d3c18b0016069a427c84f1155489e0a583b8a44b062c0d3522388b2010c3588476a443116402186b108f1487e0c586a50341226e4a0889aa43b06fc0098238a43717041ac52198bce485e31d85a2a42b1eb41795213840a48460c5819ea41f062c02186b103452226494893d11114836385809b0475482e04a92098e0e08e2903c2ed05de003433881a6a40b18cc2f2865e8e5b09dc394c7290cde1cb2901c187009e0a340d84dc190be30d64a48878818716dc43e893f120103060608013018530b66e08c2d186214ec61a4c2d8aa6151c6164dd38322051c0a582f29b8315642a68541188936d602586b7036136b66da8dad1b7a0a0c6e04db59ba636d413e8dae9ba70a2c13d8dd2a403026c31451ff812e18a28fec79d05b547ee32385810bca17528fcc1d3038e369a8fbc6470bde20fc33051f5828a05da297c6490a5d12ce0c28183030e3e6a251c4b3094617528f9c7070ead47c63848238a3df47bc3b98771228547be85b876d217147b68f08752a3d70ef48f4c811101e1a228f3d1bd02fe13260a78024898713242de84c2a3cb11642ce86ad08f5478e0c586b1034d478638287030c51477e26b86290e0614c28eec5f5027105260a381490049476e2fa813a8daf242c36ac94511f5199e36b86670da9476626584e4a3af136429851d59dc2081479348f58316063410f485790ae23d22d7c5b50b5e20628e9c649090613442ae852aa3a3191c2b1852f890614ba8e7c4d10a0d473640687b105e5472e6d78dcf03ae37623adc70704791d663ad86770eb1472643c894910d9471e1bd91c58bee04ea8e1c819238322044898950876f08d411c814b0e1204f63858628826704f42e08132876b0edc31383b4a37f1ad437c8740a37b04340a6817ea37705440bc51b986be0f641708330a36f173c2df91b580f61312190c2e107860c828d9c63f0bb218b432a51b1828a05e28d7c10302d546b631f855b0bc219628d5c62f0c7e1544328c5e10ca1023e04780930c5146a6341866f234f00fc0d351a581be0bc28d1c1830331) (ReplayFast.packedGroup 6 0x19140b641ad830a06b2173c63f0cb106260c482e6836306140d841af830a06ba117c187045d08ae0c3822a88c71154231446588aa1192287c6410a1d164e2bd85928b1f15ec2c746578c7e195a40cc643103105c6322817082d319140b4416f8c8a05ba40dc6431035205e3218816903f190c40f45158c821452289c6410a251436320850c8a23190428848679226219a435c94310d5235e4a188d6910f250c44349039286249a473c93711cd219649b886490a724fc4294899927e2262305c9450c1523964a288e4915b251445640db9292036a45ec9491179231646289309203231449148dd918a2372240c9070901216e483885a8cd7250433548499282212246fc941125919ae48b866a90d72464335460b920a182a2dbc9030b6d214e48085b68903237c24040db90d6036a003c853000d21364268006a6cb201c0a19364a7ab1adc0d9c18503654f4e081816b8c8a05aa9e8c5e10ca718fc32953cf875208dc33f8235279b006c17953cb828a4f260838178903b190c40e53918bee4e4294ec37b25394c060c89300a51716049454467805a119a939c18724e549960c79264a477063491d5287831e4a1a8fac64d23e948560c89214a3e71b148f951f1831e47c28ebc64923ad47360c891cc8eb7063c3ad447388b211ca23cc45908f11ece2c287b281cb161c07241a38316068a0e0c18d0381070e0c681c2846b063c11a46638c8e198a330c6470cc1197e323865e8cbb191c32e41bf831a06fa0dec18d037906ee0c681ba8b4b16042d245a18b02168226dc45d09b511d622c847488ef116423b452b8c9214aa332c6470cc9123e22d848e847b063c11e4237831e08da11dc18f047508e60c782388a5b192429645298c9214a2298c6490a6120ce32588329057192c415482f8c9620ba179c19105e50bd60c882f485e3064417842ed83220bb2177c19105dd46960c891a4a38f042c8e3417d8c9a05f20bbc64d02ed46ee32691ba82f319340bc417b8c9a05ea416c64b105920c63258830a75f17b49d75363881a4d8a93ec18f24f948360c7920ca43b095490e51bd8c9a46f29e3c0252576041409a417f8c9a05fa9e2c3d7236319348d853c381da04829e0c1690c0e143a9dfc01501f54ef608086518bc218fc09193290ca1216642c8914a7771bac3fb52b98c96104c95c53b98c92120c2ea53b7862a0c747f253b5917e21ea9d9c4ab0ba94ec62c68d20a75f191c31a85690cbd4eb632385f3107e15bc33253ab858a1dda46cc7190d371a6c46c48e9922623a29d4c10b02714e9e08393468cab18fc32a53a58c6a157c28353a38c8a03fc0b5538b8a7a4e2a9d0c0e702394e7e4388122a73b4a3c219539ba51e10b29ccc8c70861238e49f88e2a5b34ca408e488191024b6421553978b564b024a3c9490c86251c40c5395900e190c1f887c710314a9695293938b5a16ac8e153918f9e0dec3ff538f8b0e17528d3c64d0826469a470c8ed11c116462bd8590a71b4df421a535d8c8a4d729c5c47f09394e263e587fa90a3001c4838850a58719149615209831e48229c3c0ff02414e160e38f20a35f19141fe91aea507192c941538383da36aa98fc483263d234e06c886991a621a2914c11d10e2218a476c94911d904960c79228823b04942d6811ca7030fec9b653138fee4c4c94f537f9162231a9bec12126f721c446552898b024a229bcc91511a210d249ac93712694dde2e085d30ff5482e3eb920b26154dd6155937387d210ca9b8c8b112114dbe4638432a39740b40f691ca914b234c452536d83560cca9b5c94f114724dc45152938c8a4a4a9b4c3dd01fe4d9e217929125614c2632282b1015e4c24218520b901a103c0a8920b26c54d961fb91c38c86470a960c64325814d8e326811302a205fa1a9c4d10c510d461a885d306a5470e8e1816aa6c303d408585eb026d4d7e309861507714b1632692c4a507103c941535d82d64d6e9488432a6b34a3c21848b3828622ca90cc581243122ce1988395116622fe4a288bea6af15ec230858ea6ab00c405448b1929222c2965c63b259523fe4a488ff0b6d4d4e3e887d50d114d4696d8432a42f160490b52c78c124b1a9a7c2ff1db5234646988d0a69b0ac4219534b929e23ce49b88f2a69301a4091520ba4160eea9a3c64d082246ea9a2c0ed023d4bae32183ff25d54d0e18a811ea68310041e7844aa5c70514971533f8b0a18a299ec0691b1d4cee0478024a67301a46c152b58c8e17bc95a53378f9e1fea99ac069023d24463268910a667177c2ab8652a5f3172c2e98911880646ea43cc8c7119e2524489887912224be40b552c3a58603fc48a816b1107234c44153319e8e3d941898edca65f0c647f1532d866222d649f88b4a6570484994c90d10e324fc43853278f9a1f2434453258c6e168a991c0f100494a4e949816aa643231c4678949122621e4488816b0bfa195295fc3e5257e4b3a947d28f128d4c7e3a68528a63b192c205882d0c4e05e298cc10107de4c62972c63f0286194c484894901fe0fcc972531b8c96102c8d852e7a5ce21e298cc5e10c7e050c97f816aa62f14843ab53159016202434453138b0a20243d953118d3e1bca987c88125b210c2986c29321914c2e325880d082220ca2d1c5810b454c26467929502d94c1e34f8726a60b3d242148f248b3f16042cf53039226)) (q (ReplayFast.packedGroup 6 0x4be640692f9105955c62908574aadf132c288556d8e6220729fbc11127ed55ae034811caad31cec71355678b7e170498e544b8c2a184c205944b2acb102c41655178c6a545aab1c065098155860a384db0c51557e0a382ecaabb4a5445c54f1a9e205c2aadc14702c955660a583cf02c9529631884612949555e73882ff1cc955560638e28a8a311fca2855538b821982aa8c241049e093484050c7848e092486353bf80124efaaa7c03f2a9b1abc912554b8016006c07d54ffa9fe048297fc0ff25fe4e8aaa4c5650f4d551e0348650a8a301a4a2855458bf61952a93c81d25a6194a35fc4b9094e175235ec6bf0d7a17522c9c62d0b25547647284e8a65f091c1269064a2e745cca8e932f2229547618183071ffd45ce80f951d22e55486a909526aa4b18b42ad8947928e194aa90d52106065492aa1c6ab04ea4892aa0c64d0c96107aa9fc2ff1dd954f699591aaaa77040409055279eca549c7a1553981be03eaa9bcf59087e3d9aa9ac4610b2154ce16591f0aa631ebc8d2552f8f5a4692a96c3b923e20ed2a95c00b047154a60348d96aa4f0bfc775552586323b62a90d5211e6d548e2b38662aa430c1c76e551f84c60492a8ec2ff224d546e1198688aa3300e407d48bb9176254aa8bc56d0cc5545643a8120aa2717b43305511892e3deaa87c4830aca131aa86c55b0cad542e1f181032a1318fc21754b7829652da945c46f01f24a2aa83c8550e315416a378b5caa070dd43e794da928f251c484550180ce0472a7fc871121a46caa7ec5f30dd612faa7dc00b00fd4cde1ba9336a9f31ccc40e54f7856a1ccc3bb54f5812a0092a79c2b501ad53c6a1a8512a9df047c964812305f60e52a76c0ed29d70d8c09054e9812208e2a73d1b329cb4b1c48454e3916221b2a70c01b001a02a249fc62f0aa224faa6fc45d0c51537648a886901ad536e42092d4a9b30ffca6354d78c5a194aa6ac74d0a51534e8e0881ca9a30ad4a67c0af01ad533635d9314a9971aec3508688a8670fd4a1954c987f2531e057816ea98b4c5441554c38e16026c11c54c187e605b28d7c8b9116a4a544a691aea54b050c1fb8807254952fe35594bd80764892a5dc6a70df61a22a5cc839271152de40683b8a8cb02c4a328510a96b1bc43ff54b3816205a2a58c63d0c5151660a19458a48f019c92354af91ba223aa56c6ed0ff11d3e3a8874f0d1152ae3548476a953053c05b8176a94f123c2ea53e782064f9aa52c58f11ce13aaa38d47102d1528e3568472a9434c0c32a549f82120202a4ec0b11c41526e4068832a933042c09d5497890614a2a4ad3030cad51fe037810928fd524e2df85d30269524601e8474a91f174c09b548d816205b2a45c47f264152262fb86ed07061ffa9fcc62d0bb2152423093f8a7fb4ff42c954878c7a05240b251cf8ac2473aa42c8350f961ffaa41d2e70ca552063e5882a8f670bac3d946e98dd21a22a3fc5f7070604e2a3ec6b1247d51ee08391f4a8f33df477d81cd1dc551de2e9813aa8eb23cc4875473820e04eaa38c5b30a1d51be1f7814327a551b605b80b9257551ae08493c6a8d31cc4a33c5130a2216cca32c60702d1518e2418574a8c3015410d545f882605e2a2ec5810c52168401e84f32851139622f84e4a8b723cc4a7881ca8b30fdc9d15457807a11daa2ac7b12349506ea0d894ea8a718dc8fb545181fe02c408f88f190e223c2a27c0b923e9513604680a8a897174c0bc54498bda197aa23c11323e9511608987d708260d52a21c45f01ce1682a20c5b3024550fe3e787fea87b1f5c2098832a7cf050c9f3543b80a201faa1cc411286f2034416543591e621fa043c059010d4a9e07692a6a8671ccc40d54318b9e1ffaa17c8fb023950b63028816a857182440c5429811e02a2963cc3525a246be96391aea3bf17948ef54278d12509626b87470a51508e1dc83b510224992a10c6f50d1a1b44a0fc719283b240c48f541b91e61442a0cc3b30c51505e0a8817e928b025490448f190fa23c44a253458bba4d12a0ac5b3093514968f0852509b5504e1ae8358a82302cc72e540f813e0092a06c10106c6048aa05c47f0a1d5026367886b123d501e01b8474a80b1a9c393540389a618a2a00c5ef107e19926dac1151b694ffe61a89090ca91b5e36b858ea7fb1b54485865491cf239c47e53fb8a264d2c40d53f98b221b54485865290af215c49c53f7821a00929fac17702a2105a9f9c5e105cd4fc606f8f3aa7df1ab423b53ed89a214a29f5c5ef27d318dc32f53e7900e0fbc8e153e58996143a9f1c6070a1d4f8634991a2a7bf194c36b8592a7bb043407253db8d8a070a9ecd1e10ead4f5e3eb882ca7871a8c23b53c181fe4f0a9dbc12310e224341735381986a4cce48482e6a643132c286531f808211da972c73307f62072955c6f109854a7e3518472a5331f3c3fe526d890612fa923c369277948e601980370b4147e608a91e780ae17528f1c7e10ba9477e319865c9b6b043c01249498f724a624a2c641278118fe31f932090f318fc43c49438c9a479a1dbc18f076d25063e39380927f17849724937906a4a7a498c62d255524b632491de924f00ec8f1432186be0c82491c31b276d24662b2931e922f18fc99941998d3a0662489c18f2471241e3469246920b0614936465983a247e2322c1d91b6908b60c3822c82db) (q (ReplayFast.packedGroup 6 0x270c344568f81622e8ab46cb710e762d9ab45c0b315e558fe65b8cc904a6328aa8fc191031e0ef2322c0912a3d06160c2864498e731ccb1f56778c361864325864d2cee0ee2b44d58b0d9d5a1e219928f10395a160c7823b0d020092673c24119cd34fe69f8d0f049e339ab41c62f25495a0633781a2acfb59f4651567f812208d2b3eccab0482329ab3dd379236559e66518cc9049e32aab3bc33f083959d636081bcace71b0419f81bcace349740d6566f82864e8ab36c6ed108d59ae352820f006a068ab34c8df123933b642d888c98f7192c3238793108d31ce6398c7b03ba33b2639c1df18e558fe66e8c7703ca3462685c0b1190533f6b1f8ae899f70fdc5db4cd599aa342c66e81c919f53356b348cd503b633f2b34c1cf038e338ab33c0550381599637b822e97bb1934b1b8bdd07fe0fd45684bdd8c96193457483f317b931ce0f58c72acc72e5c615873b182959863988ba6acbf1b140de565780b606eab1bd6372cad2e961ff8bdc958719243268ac301622e92b2ec0b1171d596e37a8718acb30fac1fe8b74acaf192c326965717160fac55c56578c9619341ee83df158d595628591beaca700cc040565180aa06fab27c0550375593602a8cff8d8206fa586cb0d2c9a33540ef8cfeac9b074c0e38cec961b337468c81cd19f52ab65568b0c954b2a9455983f916412a961ff83fb15492ab6324864d016602bc55653e78f8e4f9ab25c3eb07ca0f7c5645649996e32ac2148cb2ac8f186c30c85cb0c96173432683b906ae107259bc1bf00321a22591c64b0c9a2c8c325864d2c8e2aa41fb8b36ac8f192c32683dd07be2acab22c3fd07e22b42b21c64b0c9a2dec55d83f71731590620d8354ac4f012cb13563f87de2f72b1ec1fd00aa58ee36281beac73192c326841aac6f192c32683e907ce0f6c56e5635809606cab19c6490c9a0302b18c7692c5f1ad4368562d809e0a5cb13562b80aa0092b14cb05162e0fdc5514b2396462a9c1f58b28ac4f1ae40d856258ebe57eab0ec7072c39588e3c387588eb702543ad56218a8a154459f561f8cae0b9c2fc85a90a1d535e2ec94d6961b19243268aa301622c32b0ec6c50eb9586e36896199202225ab0bc75f0eb15856362923aa4c7498c11756138be21982b08c5f70ffd583e18683111ff90cbe1cb834905dd0cb619785b5065958360ef81e51b9d582e12096098052468ab03c6ab04be1caa12cc70104b24992444c8890e314c5e37d86c50efe4c5ab02c4b124453aa6b028ea9062e3f5ab02c30105fe3a1ab01c73b103557fe39a85430a213ae6aff8eb91fce0c1487f560186220bec7e055ffabfe3ab41888fdaabff0be417d8e8aabfb57f418882fb1fb957f67f5830522010d2e070834b05e157ee37d8724abf339fc77683111ead1d2e3a584890a5157de31c84d10ac21c7c2388506abeb12dc351803708f112ae2e884ab026952962ed94a4abe71a7c35387f6abe3177c17349258d1a2492a19c807286557be2d485b30ca64b9c0b555ed929e254447993030a1a16a4329513d8bbe15544a3513b812208f2854c0370d4612dc23b506ba27a42d43b7913a9f133e3c797876f1f11414607a85a0a04b24d44875021831e06340c8902520d6408414190509b5f0a2c4d84d9b9b5e077c0e981eb1b3536be85481e5039a36ba854d0a91b3d3ede7db907f1fee09048624fb7abda090c1268fb6abdb3f34123905cabd71d342b887a8abd3364477e81cb1dc9579e0198082abcb3b6477981cd1e79422e84595e5200209447f955e5849a093c8a6508b9f8e434c12990be94270e348454a0b8aaa1524505453f944a280429f8a12a7bf17649ef55e390d2245232ec55f0cb9578601d9210a16342c485e82fd05f60be487c8ea72a9e3f527decfbd202e09147e955df860e3b42aeec38f1e39576e17c8eecabb31c1c11b55d7849239ea854c1d91f3940d610392109f5b3eb481a90ad04823f7281ac24504923f027d6d06d20a2093c7d65025a06a09f41459024a06b42a413d9034abab06541b08fd6aba7574caea8fe1062a3a12aeac31306223ac2ae9d1051d520c747eb55d18d560682ae7c6330bca1982547c5510ab62a3aa11c1512845573628895cb8bf2194aae4c82f10621f5498a55c78dde543aae2c62f0ca5570e317854f0ca5570605c80b7004956fe0638e2aab7b248436855bb831a062c10e55b9807e010c2d055b78cf61a043ab55b58cde1d5aad9c63b0b3d5396a728654aa3b547448555b18bce543aad7c63b2ab156b6302850ca847508c0bd55ab85de1ec43d7882cab53184c30a83baab4f120c29084c6ab4b24f40e152898bce4a22ad1c6ff09b556862f384c6ab3f08e438387010f493c061428f00ab3b20f42058450ab3700e401e85a0a8ab0eeca2a83b4899355dc0be817b02221322accd3531061565e31d91b12aee05142e0811102f61684046803d0049550e01d9542ab2b023405f5593857e3cb2aa3c5572a8d56462f08654ab1f0f3c228558d8ce20bbaac5c901111d56260a2863d02c9561e4038946ab0b188c283558382a205eaac0c5c10ba21312abfc693234649740d8510b878e442aaabd57f2aae0c141808edcaaff39b479b83171db14ed69da8394a7fb18b49fe557d8f8e0cc2abdd4af08c54f760a693dcaaf304344885577821a46c2abac14502c955ce53982e114f1) (ReplayFast.packedGroup 6 0xdfc16584529c9f0afc7275797896212bc111947d808651f2bcac47508e6488c01b86a304455e4e3bf882aaf2301a46cc578f807e4902bc6c7150ef15e2e0a382f4a587089c38a92c2af13023405d57878cde19c4409578581be0bcabc1c1bb037a5e0602f893caeff179499293ef1a055df60df805f06a95dee258923908ed5de60ab8628aeef10f47b95775813608f2bb9c24d20315dc6380823aaedf0bfc7f7576d87fe0ff45bb576b83220ba40dc44eb87a61ca2273c4e70bf213aa9e1c4af27855da6b5984daaecf052c40683baaecb02bc15a80d4aec70f4c3948f90aec319dc392575f8e0208f2baecd992b7f56fc799575b908a0b3c22957598f56204ababc48700e61312baac0b10a1d5d4e028807caea33d4473d811b1b255d3e1348728ae9b44c418b8feeae970d441ac810f05e55d2633c81beae1f086cb878222ae8f56a4aac574584ae5cd2ba1c6ad007a48faa59c0ff296557f6afe8ebb1d1a0be475757418fae20c2b9fc26f0e515cf62dd8628ae771a9c35485a4ae73132c29b873b2bda2072ae2c5372b895cde3559224ae6b0244054573384620eeaa63cc35298d5cc63369240ae5f1abc920570d8c764864b86572d986a1202b95c3f9175d5ca68429065049a3efab93c48b0a6156f631d8628a3cb192424191e488af115cade5725883e112aa30d46104455c8e620945917c55c8618b8eecae3f01a45e2571d8e3a1a2290dc5bf24355186a30807eabd757ac3d0571b815e0a9c06a571987fe2e22b8bc0ff298d251e4038551128d54f6080953cac8b05148d8817b011a5912a31c4c528c6130ab8ac03108960d640fe971380aa0202469c9150aa2234a36bc54908c21b5c32957118a5a14c42418578ae1f01540e1570da4461692b85c5512b895b962f596e4ae134ca4ac857078c1205b2b82c0ff26c9592e1f183dd177947beb2591ef15b9215e39a970310ae1dd2b81c7352add5466004800b01754d6e05783e726b605ba580c2c105762c029bfc43326fe0cc288bc3c326d1443e1e482bb086921ae1f592930c124b02389c0f101f20092388c7130e2221aa840c71517e9393e2a9871509d61de4474c8e9127138fea8c81649aaf3f3c2bf905e9a9f346c6a787691aad38c67278e31048e38fa836d06d210e445c1c6914ca0db443c840838920d9443e1c7838b221d558622d85830ba951ae00d85872ac143ce38a8774a13f41442f593ef2dc9418e2e0946a9f7b3ef4831824f0482427a831d0f30492418ab80c10501c95bfe2dc85c7026d523e2df948eadfb06440c68356adf717142c296f985e60d5a8f7c3dd23dd5bde351923eadcf18ec2f596e6adeb0144b79c03101015bc684b9121071a4592b77c94b117e0e52b76c57b0c62182a4b9c81d269655ba4b8c97112e60092b75c97f13060092b74c10900e204d2b73d0512dca1ab4acd8476adcb03d490b555382f605f430a9552ad6717b42b1865eacb316f432f55358c6254d2b22c11101ba00928f7c3d907be2b3a59bc18d166d41ae8f7906a8a4b1844292530987ce4c22b21c37f2d65583e1f29644ac1b0ffcb2c4bdd97ba590ab05c1e32c194b963e392e4a7bf18b49ef56078e02581aa64c1dd2c154be618a960e895716f425550c788224be22bfc241218d120608194c881b715fc06d445788ae1202b6ec64b2db90e4e35683928cbb18d432e5035806a40d2a2fc09504692466089945e8333192c48c41838306066292bc18f24ad5b8e3d7867f0cf21d5c3d88832ad77041c4884d038bca340aad6c7312b5a206a460c395118222fc94a894b2d7520be987816c8fab1f543e8931525de20ba8f2c58123c95b862c0863b0c52149604b8524adbf05440bb54f380d253cab6ec58308b617dcb6dc7cb0ba94c169828423084a3c82b6cc3ef07e626bab6bd09521c6090c8af56d58bc2177450c56d39082114ab68c2e12ba54e962f495b2a0a318ec82849ab88b211749d249a58bca18cc2cf49a3934626ac39889a4ad9f0e043e588392c215b364098628a9730e042fb94b8ad9701ecb5f518da31643843b2918cad93574c75e82f91d1d5b1e3aa8530ad8b081c0d156c3867e1962b60d6a714761cec4dd56a78e6a1cc44e24d9b8c5a251a32ccd9b2d4e19647d281dd1b6d5afe22c845b0bea1312b5ed5b729015aee0a196b987ee5ade40c96b58b6a05aab59c2d10dda0882b58c0670ca15abe1688452875b0eb431456ada17241d41279052a173090412490b8ad5744ec13c51b58bea116422d86ef23695a6e3eb969aa91b0fdca4650518bd64142a8ec62f0a6e132ca8e94d6ad53117422d94d4ad4f366c6ec8fcd039640b2a7ec45908b653f2b52c209243d5a8e2f496a18c761682b4fc5e90b415a762fb858308b61f3cb4dc10b0ba9584e1c092eca25f02c470c510382260d627f6ce6d060e39927efcfdf22063fb417f912ea2070be417b8ffa9fbf3f7c881830b22214e0691282cb24814b0e154905e9a7f20d4a404d0f8aca49b2681c6330b410e4e2ce847887230e4c30483908dd31b7c3744d018c6e584a673d38102dd33762fd86092585336666e8ce71a06093466c4ce78486339a66ecd0f19ba091c6804d1d8012004c0544cf19a7e33c412682531a3933c666e825119e15a66b3a8c7288f700f4354847aad2f1a0411c5695995632dc1288cc8ad27019406c5691937e)))) (q (q (ReplayFast.packedGroup 6 0x2452c78d2c731a163be23f95cab1db1b843fe55f5abea00dc23c86ad0ff963ae2a298a88b5f05b40b786090b5d63a62ab95f0b1cf0dac21a58e58a8a195cc548908973358345cc8bc2b1c70d7c43553df81da4f7ac70c36d06c62f02a85c35f2a154cae99582e6b1bf4a2424758dd8dda1ffab5acc3525a2206c40e86092d69636e35787bcb1b30fac46388cf0c7e4b4498198d7aa8a16bac6ac35f257d634e9688c3507fe16bca6c58d19212195ac67c48125ce195ac66c0110d114ca6994811eb19703b463458c9872e0d62c63c6a70f7911c6aa6847124495dae175976aa6874d0c09158c58b0e161417858c386ca10cac60c81d0b6256b2c5fc8350f964e243fb86ed070962f641a9282b1771ed449858b98bc20d9ca8558b590da21c461a890d31695cb6a3a850e92835cb4a6b436986d22502b93c4d12e4d62be03398aeb16f4c0c94a98b5ab2217f49d151c38bc203fc1fe87c729ca33742fe91c2b1671f1c8e158b18dd6130aa4ad49512a1164e2ec8592b15f0da409158ad87fe580ac55c019003e116c05d852ab15323b461a80b127c705bc0b685b327c5629e07f816eafd3156c96dd2db05cd448617b91208dc702bcbf446db8dc61b6ac00c03b30012ede1f98bb6b14b20340a5864b0776480494385c529354ffe31793ff29811b6e36d8688a9bf160ca6f58a3a9822d62c50c62123f1627e2ad82e68b271ed42c9589d8a8a2ff2c4dc5570ab63002bc9c7912f2562661e38bdab0531344296458f8c5a163ac0bc3dd305157de26898170a611d2e2c0864909a215843a595f686a719241a9533f8c9213442b0874b239e1c7c38d933ea76f155c03493b6a8d302c4a34429d856a02bc1ff87330539625e2408bb4b12b13f427a8528b1271b44231989191ae247aa33c0b128cd5e3615f978ca1e70afc879588f815e1cd4a33588d815e53caa60c1432981622e268855d292d572e43f8c3511e62424ae5850eae5b5cb448457e78a8a18bc3298909186a23b4a3855f7abee5f9ac44c56109a21d2c3248483284a4cfc38f846b239d4cfe34491e9267d621e2fe8652b10b1f5c2048830a8e3132c0589470a8cb05a4a3285fd11da24249e8588390fe30d447989092b995356268856129a9530605794c0833313440cc504985d203926ffcdff2012072c824533b8b8e042499d58818e762e52c3fc4890ba9516e398945b26415ce63179738b0fb03d409954778b7e51da3eac7d5105961ee354923eaa3f052ca8f587984923c32c3bceed038e3c12c37d86f1ead61d61f38bb2b0e70194110439380820e4a0dac1b500c561c646793032be115562aa82e6b0df3ccc2148f66b0db1ac423c586ba5fe4e1c2fe9708b0d3231444b586788523c7a2d0c5a127de168ac32d4a1119d618e01f9210b0c3366477681cb1e09617e08183e302dd617696d91b2b0b706440c6835ab0530f8cc14564b87d6592ac2cd0250eed615e0e896268847108c2138f22b0ab3e144138f68b0a74c147ac58518322063c1da584f807e5cbac26c3e725e5612e309882cb09311fc29a849aa6db040c1fc936cb08f1aa4353859e91ef23dc441816889cb132c27258458cee1c9ac21c6830e4d24be02e892eb0831e4c394583f80a20092c1ec0ff020629cabe2c2b12f8960ee1f1810326b960e615982c3162960de9d78c40ad0300ec048825d2d0208e2c1acdc101ad60ce0588ba6b0630a94533582f8562035ac16c673004960ae2ab80d8b0530f9c5b9447188e21692c13c8d1086160961638430b0474dec21a482f858e02c41ee882eb043023c26d581f80b602ea987c0fd06b105ae987816aa91714d4a45581d88d24142c0dd1ad18dd60661e18bf0b02f170c31456598c6a157cb2c93eca99f0ac4a6758158abe197ac09c20b033d604605383d4b01f0f9c1f18b78b01b18a48f084da8a3b14742ea580b81fe05a2c04cf331b320774776580787ce2ed2c02c3e72699600e1608432a7cb14dc9f24cfb87fa33eabf1c4cb2fc5571e03d95c6b0030974b9a57ff85620b0458857fd847e50a2bfdd23902715fe63eb840f29355fde20a882cafeb06ac5d657f3821601ec1bb91dcafe3016c10e57ef857a43ca274c2790e1e13a2bf6c70b09b55fae1638434a3b314ec8ec57e985620352bf3d1e90c515f96397949aafc714ec28757e187a20592befc31b1ea935266a48628afbb0cec2ea53258bca4c92bedc5ed0906158c260525188b64942becc87107ae5efabebc2bd079210d2beac54d01b15f0607f97c0afa7217c06b48578aa60ad442b57d1807a13025ccc3f917315f3e05782b52f9b217c06a57cb85b23cb2be4c0e7242d5f1e9ad8b88af8b0b1c5d857c3858e30fabe0d35b17695efe4658432af7b219406b57bb813a36d2bdcc5530e2a13a2bdbc7d710555ed61f98b98af67208431457b184823ffa900d201076d5bb626596ecaf570facbd557af879210b2bd6c48d0d914d6e158935aaf570f9c5d7551591da1452457d515115d5ea601d972e9d533aa47f290fb060a3ad2bd3c93d03815d863369760ad9b1a14340845d2d995e9622e84d925755b1e33d845b0d021174b6357a3801202a2bb6c5310f0e14aab95c08d2f392f46bb6972b17a15e860858358af3f099c81a579d80a202eabcdc35906a21f4c1794c9b99f2326c1828d3486fb03d4828837d026601ec01b909eaf33) (q (ReplayFast.packedGroup 6 0x66c61438740adbf041cb6f541b8e7602cca0d8816b35f23b496893210b62205acd6c3750f9e0d52b22c0392c8966ae0858354b02b18d4c0a59a986e64d02cd3c403089d66962a78656b34719b436099a18f7a1ff2ccfc36126d9667642295169183201c0a183f711815bbe40383f105c25bbc9ca55ed8e76132caf69602b337619421854a18b565282c81c5e10caa24544689902b3330f7c2175997ad6a231accad4030d11664e03081beb32324dc4048d3eb31f18dcc85598d906e3402cc5c3c326cd66262f893e8b1b364e44844879918e636443c92d1285716aca155987881a4f2acc2c4172795660e08991b0b303042403891dab0a70d9c95f577fa51e4e529e9d16f1ffe09248425393a7265ae448452db86da178496d842ea60b0facb5a939891030d7c44093d28e3f1c7c34446338c6648e4bbf4423b0a64c142118f469097212c482597f8f9620c2b9dd73b0b4a168c28185e728ad65f64138758b2f71b0491d57dfafbe39c47b283151e8d5f7ebef8e6f061e39f2befc30d2fbd65e6270849508c50a467088edf05223b52cbbc30506123baa9faccbb19721752933cffd1eb20e241c78f0ca2270d149334ffd87120e3478746c78d821b1c0e0805f0ba93f869fa841c9e033f847978f011c4d3f867f08289052e3bc27f0ce17050e384a758cfe1222665dc18c82ff1d613f86cbc8fe11ffa0c247ec4fe186020c6c7f059799d0a3a241818e8eb2ef444c75583071d85444e18e8317060a444acbac013001601f2b2dc7632cb565ce44b88a132e306c4002822eb2df3d9c7b984391e6565b6313817eaa770d9ca9d596b8e9a4d4ca6253498bc64d22a91c8452a4565a69a59602b2cf24249689432b2cb0144aca414d829a05dacb1c4dd0b121184a488d8ca85f50bca9a549f826e527c099577badca414435680f50c7617ac099977b2409658607a95aeabbb3dccaee8f44b2bf0cdc176595db2ba0c441829106b2bb3afc17c8eb2b2b739fc1828f44809b01340365959b2b2656c74883011fc5656e18b82ff1d6565667ff8ec5060a4452cabcdf3092e456acaac01f002202a2ca9c6ad28ad65462f985ef0af1653e26b8530972b0b041628b94b29b005400d80bea33f1da43b7919ea8b714e4a2d594b85da4c040708134ad335a64bc15949a46a490435284c4b24b53e4af1d5e301a96486c909924845708ac91581aea637041c98d582d831660b49205947b28e43bc3b390e8b28f1dac3b4918eb28b1eb417759439e5e209c79959418d1a1adc24c876d0da164fe348818508c6235c449593d9dba090478658cd812a08f2bcec5ad0b661272bb7c08d00fa0094bce814d2e0144c6384823aa20b44c47f0911306164412898d76f1ffa0be4898576f85ee5dba885c2e122154e060c598cd270164ee326814529bd34cec628d32b27323b49688600b26f0dcc9b059358c4e051c99d5933a79655d421b92a0b26306ac14f46658bde1992c97c5290a5a122c05d592d8bee1feac95d69f0f7964a601a81a48107020c1c287cf0fe647e2027c04f050a06c2c93cfc31fd2074c7cf59259dae3b6c0f48ee49d0f3a1c1848feeb24705140bd5921b242077c0ed8f4eb2433cac0f18f20b23f3bac732858d1dc10cce3e38332b23b1c2411b58fd8f565e1c3de526d8aba49b2a7cc62f0aa2195a286c933127223b4981865705ce17e42d4850c9da33b448a58311203d53ce2c085850f79520e1f494f8a85b1564a7952f387c24bca94ac55129061202429c145080655e41e795591c7e03e4b2246038fae20ca300c5130a2216c4a1640c3818620644a6895110a64a5430181708187182430080c302e15a1e39d83e905625a1a47bc54528ce2424c7e88f6b23705bc0b685b30b6a181c30485152696207ac8cc54531d65c0cc8bc9092ee96456406882ab21b0cfcc865913801a002c1cf825b0476644633f82f2b21f125c231590d83ea06eac4dc05900ba175409785e9277d5abe17682ef002a19e40e15495a92a4b9275ec37f2d5d3086c4d8bff0ab2308275aceb51d7a0c64743564d870217dc08591c7253a1f3c9c8933712560854b268356b21717bc41b8660b2131f2c41a9488b20f0b1c9bc950cb20b1cc4797590386da10bac80c13b089601540fe81beaefb0d4433c87d32ef963be0a183dd02d916be1f585aeb10f042c3e7988688570d7c215588786f65bf2c41c6e70dba4c529c9c143100e4e4c17345afa5a230d42d7577582de05b42d69886a8cf23b461a9466ae0721fcc4188f30b52144a47bc65705ce17e447b56e987d61514b25d8a9121250d288bc36d222d58de29c9702a3df592c8f745258c4a14922c7c5d90b1d1ece3e987b2aa6b176ca9a524b8bea5ba25eed63717b91c2e3859774a4930d241d49249249608f2a2ec63b28b94b36c2892ccabdf0dbcb5855cb891214c2a46c3f7028602c42a2948d2bde572ac72c5df31c9558e234928b2512179c04f80e701e24944ab1811eb1cb155c05898eeb1a71eb43de570787fe5c1a592c067164950c62de9430ad73050c9688c35100e5ae2c59c10331655c1e61a970731a550d6058854531ca0b9c2fe85f90b5205b4a1a9754b1ff0254c0f48f78b5a23dab83c0af2e0d63f62fe865691ef02c447b8510b1f70f9c15880af053d63e61af935ab1ef0afc5af58f586be10ca9fec5d9061a0c3c9fe58f3b04e) (ReplayFast.packedGroup 6 0x1adc0ec81b288e368e4734446783263b5411f803b24223c1c1288f0d02ba08fc0c98ed50076119c6c08e69004e3c44911986d0a0211c2013c23f03263b5401d8f072a9a3c6c34a802711b6248444f9a38994f1a94a5e489f838a07d41068eef1e2a1adc24b876f0da1009e013823f03263b5401d954d1e361a549278497113e3c52233c1931daa1c3c11f80352cd63c543469a5f1e0e1dbc1288f0d2a9a3c6cd3181c503ee3bbc35b86cf123a247c44888d7009e38540288ca700fe5b940ae84dd30da39a42338f10b4c708fcd30c0352421697e0c98ed5206b08fc81a5a5d888608441695a5980a604ac03e55d789ba118a0c9c2490e1e61e4aeb81933491575e12495d734b23c6ad2dc49109f2515ad2cc7e91e39575e387987902ba0c74aeb5a5787460f520c9c1930622695676d82491e15694e11f9a518d5e52f2d27c8d71202118c38a86d0b49b3b54773824b1db9575eaeb8e68b49711846c65219807a11dc90c923eb0f3692c1299878b4973c5c1238f609caf1adc72b5a4982ba39a2b62c0352d89691e33f86a707aa1ef431d814b246169162e787f6b4871fdc3e787c905e1690633f87bcb4730c5478559f99f0e125c7bb59d7b122199ac9ec67f0e553326653823f199259f4ceb9a3f327a058c0ad9a3924621caac9ed9f9048664f2d1fcca90482327ad1cc15d347239ac1208e64b4731a9cd1c8f31063a3b5ad1ec49100fd68e611f8729048268e46be8031347968e60669a38b47b08fc12087290152023470880cb34733b8c3c88eecb3af3324b3e823f194e32947838ed5049a3c340ae816302b639a4918872b0d4e0c7478d4cc9aa86329e11f99d7194e33246638f17048609047b08ee702ba058c01d8e7b285202a4aa6801b1f2268f41848f3e994f08fc128824f048a3b546538f0d194a00ec0ae8163015250a400d954d347a68e47845a3d87461ec41795a399cd20c2478d59d7847e3c1c7968cab195209241258ed71e4600ec0b180a92852006c0ae8e6b007668e4a5e954d0ce23cc417999d6b4770c547905a3982ba39ac01d83a32a9a3c7c1848f30b1870b04c61582f80d260bad1bc2b11b054f169e2842eb46b0facb5a53e3a13e11d2300c88312a621fc47980b10e621802477c8ef10f64f8ad19c5f30f9e0de4a5a54af8d3a1194a578182b46316ac0915a2f80b602fad16c03100fd6866d0c9534b4574fdc2ea5a29ae0e217ca685a238bee688a289c47f0a82144a9fdc73b27f5689e403881ab44b1cecc6c94d6b4470e0c09d53138f964c4ad10c2b10861687e2fb87cb106a66443fb5811b0225622c99c63b01ea17acc995871b0e210cad0ed1f50032007c05f56f38be2041c8fa944f016e4aec976813507065bcad0dc1450c9a160cc9d839d2d9935463b2876f1aa15dbe02880312edd686647c88ed2915685e41b9a158f9650dad09c1510c5150661d89418b4234dec08e5a0f8de2612ad06c2c101ad672e42199cab4171244230854d29223dd20b6c3ff02d9682635e86f2b40f578c32b5a0587d25ce2c15c0693055680e23090d8b0bb6174cccc3c33331680607692feb3ff17bc32f47058d4e1c9226dc70509b55f66bec811caf7f21c4bdf577badca1fa4bbd486790ce233acfec5f3277157b631785372bd967ee0358d8eb2e30414976590fa0c604eac25c5f3098d2ace2908758954f2a9c1f983f515652a9e55383ff16514626357978f076a56a43d6923532553e8e3e5984b3215397e0c8818d06a1396e348990e9cb3054440684110775241635c86f9051e65c2334c8911136480c33489049bff39647d181d91bfd39660c981e51bfd395e0d896190d9d35d62a08d750f16395c72d4d759cbe396424b8d74a11b382c8ce84972311395e6b984971cad371684684971b89401624b9004b3f33c1c79182471dad665e3999997309967de34f8724b3eb66443cf55f78c9218f4afb59f3a51a59b43fe59f18f9e0dec2fb93910ff61a84c6959efb18a46943d88628a3b701ec8ed59ed855a64c2cf5d6dd13f9513e084944ea5b34b6432a59e987a20b62cf3c017003a02facf2c3c315b5135626a80beb3c71614179565382160d6409d813700aa594acf0c10702ed0ade15b8b12b3bf2c045af99dd85720afc59957e182965f82cedc097017d605ec0b99db15920f6c55b59db87b20f8455c50d58c96208404799d10c51434686890d50ec2434ab4dc64b2d35676608491e6b3af0c2478f5821b04218a2c22c66d30892dd65bd8abb07de2dd2ceac38f05160cac5b959d38216041c20a472d89fa1cb299dc105267567468f0851909b5673e3ce82d896cb1ccc39d8b64b39b052c1d79200b39717bc33059358c6a47daba6c83f1a0149e69578b5e90574a0cc8e95d9105511e62f484789ff31bcc3e792788aff3fe4aa8857f20a93fe67e28ff9048a3ec2ad7c785332155062f580f52b5e4144965863b026604dcaa080373269053e0a781769d6b07840ea8fa092473ad4491974cb3930c647eb59c786064412ce2d9c505fa0c4c7ec59c59fca0c1c87d59c381be469420082f2ae6700940a99732b3831d1ca4b54f188fe150405894f0b37f17dc1c194b4b37b1e0ccc8468f804e1a3c24b858d08ca66eec4886d2b36b04b4cda525d805258d492e91a2b373052c1d39200b36f099481a59b580660844ba95113a2265e0acd9c39f05e5))) (q (ReplayFast.packedGroup 6 0x6645b345ff8162519cbe945b78bc2019c15685450166035c42f886511da243cae6451187b24bc21cdc2e111650b965b88413156907ee39d9a1881d30dfc5af837916b604044d389a907060d742088b5d07aa0f0c17082e5317e1ed40fd80e916d10b9608085f30bd22d845b4862d2a8d07ee1bc87bb0f724bbc177948122226474834828f050240cc0fd90a6832703b4d0c40e98c5a4a9a06dc69f0ef61c9a024c39705dd00b61cd839d24b5009e387819301d2693411f802707aa00b4770815b02c6328c64f80490746115a024c19301d21c3cd26804934aa057473282fb1db1009e0c980e90e1e6934013824501b63b5a148c4f92785061e351945681d3012401680e908e23d2c11f803b2a9a3de40ae83151ce903a60168027049608fc4938f5a809300b401382450496064c387823f009269347ad8f23040a483a024c049297a067c35891d4809303a43468ed71dc200f40248ee309f202a40b1815d0126023470882e5030e07140fd8ed30d6e0a340c2889712020a4424886d2852311d49f793250b4215e42b885bd0f1614c2024c0490521119e2ea83472f4d084e35b821280931db4221868d09320324708851100923b4c2be8ee908ce0b622bec6b50da22474448828f030901260fd80488a2307140ec80491da5119e3c48eec84271b44b0c920281d3084c0744457807a4964a1442138426249c793402d804e09140c9823f08ce00b422b80e90426329c7954213840a067a074ced71dca110c10980e905a9115e01684670326115cd2a8ee50a22117c73282fb1db215f42c5c3151dd515f635087ad02c664aa288c15d08cd115e016846708aa057411f803b2a9a3e2c7a783151cf1115611f8ca681d31e64776402d88ce009c1228193047e00b424b815d01d20b96172819f040a082c6c142e59dae0a46d2e8d7c81d300b424b8467004e09140c980e91cca35e4cdb8e6a81d3064c01380e9005a119c2498ee3047e091476b85b71dd903a6016849708ce009c1229a5301d268ec07499b7062a361a074cf31336e365a016c467004e09140c9802d01d2067c76b40e9805a119c0cf80e884530764333418788860b7408dc79d1dd903a60c9823f08ce00b416980db888e3bb2024c08d303e0b4c9719656805b119c0138193009200ac016889f01b6091410382e481b709142888d828093119c0138245032608fc02486b701b63b5c778803b03ea08a206dc0490d6e119c11f80e90326009c12284670092036c35b857d008e02ac35a81c50d2e08fc7698ee903f6695408d846332f21c54771878b05b210e41488bb08237237442e806d0236227a06dc6b50d6e071434b80db0afa061c7088ed31dd2016caca85211dc61db4ceb9978830f1adc11f80e9840a07cc77a803b2a9a3c0c0ae83151ccd036e35b823f1dae385c778818b0076023402d81f52a9a3c84798831505fa52f47358f1f0ce6037c0124049838a119c0138245032608fc0248ed70a2200ec172954d1e621a3c026c15d1cd5012607480db038a1a5c11f804903e6384c369803b011a247c05488d72bad01260c980e901b615f40e284670d2e009c37b8245030e08fc7088ed300b607ecd2a95950092118c46d89210da21d7c776844705b101262848e11193a328434b845509c21c540ae8ee30da23994290891d123e248408d8ee911be19ac46b885b009a1cf4232806d01aa1f042c5804911fe217a074c1c508ae119c34b8455004e061c0c9808b240617fc48e891f1242235c42d846508c61374664857d008e01b442480e90f8607cc44fc15d1cc91f0e0ae8e668bff071444f45b7888e673a2bec57d1afe07cc6be457d83fa081c76944578d2e224cd27889681b7071406d866708ce1a5c0138245032608fc172851108ae1374cdd84628a2308fc76b8035041608a6aa68f2102ba3cc418a8e6a81b707142338697004e1bdc1228187032608fc114828d051e0a2c06d82e50a221b4448f88d708c6137422b8cc88a231d7c3b684df040e3b7c7718eed0872673a26fce171e5e3c9479499431565115e1038e1100625132172c23f1afa360c102803b1b0e55340ae8d97062a35e206dc69708aa012c44f891d123e2484448866b1092235c42d96350afa65e472d846500da040417287c30e2a137c2ee80e901aa217c43288ed01b614442ff84570b6d227e34b86d288cf1a5c01382450496064c387823f349a3c8c01d8467038a081c10481f31b123d7c77b802b092e1adc333828d1c3a023405484dd3376396a333c6b7092e00ac34b993f030a1c54b0d44678e1e064c34a9a4c836708fc9084027832608fc76a86671e16009c786803b04a2484c78340278cce3c2c44f8f1108ce064c76a823f34a606cc10582051b02009cd2441b39e361a5c24892110342003401f80350ce21a947348d811e2a493c46a88910365199e0c98ed5047e199cd298f1b242200fc18a8e688ccf064c76a9a530cce61b47864667838a227c78881931daa08fc3339a532d4a66dc0f98f1b1e2a360477786b70d1e6922333c1931daa227c788869708ce12440e2823f1e0e00ecaa68f1b297a1a9478a876f0cce247c46b9a49249f00b4927489f83263b54238c23f124d119e0c98ed508ce227c10284711e1a3c2cd29986d861e3c6a238da531e360574238489f83263b5434ac23f2bc106ce1848f0905e20c8c19c8eef0096) (q (ReplayFast.packedGroup 6 0x26a45b3c4df16d526a64d48b6716e20fec5ac4b67a5d22d7c4d483d732460c8c41c90c72b562d74a2f95dc93534ba45af89a90f8e2dc420588391ee526a61728a5f06c604049748b5f0bc226a44d38b6716da156c1738909116211f41988b5d05be100c1e7935f10a52d9e1728a5f06c604049748b5f028a1784a388b7116ce0b9c48488b125a211f4198881916ba0b7c4018403079e0ee2a38c40b107a3dca5b3c2e514be0d8c08081450bc226a44d393b70aa215145b08b6316ce18f4c4598890e5e2d74452c8a510394ba61728a5f06c64ba45b887c707ca5a1c2ad80e916d94ba6c7382e514be03a45b692e916ba0f0ca36c55b25b54ba61728a5f01d22db41b185e11352269c2088b5925e6232c4678871260654ec8d980e72b2e2da2452c94d116a11f608082e125d10b964528ab528da2d7cb5d8b5d05ca2d6c26f8b6b08fa46cc48492d1272a4c6c5b8546d85ca2d6c23e84df16d646cc48a88d128e22dc41f2946ca8e3229455a93a708fa137c5b591b3122a23441728b5b16ba0f64a36cb59056263d2172c8a5156a4f2c1bd85f708fa137c5b591b312124b444528ab5020e26a44d383d7081a0b945ae880716b2580c8fa92a128da2d9aa2ec7d305d60d52452c47d09be2dac8d98909186a544c23e8589021651745ae88a506e666a420085f70f9e66b48e3835905d601540fe99a3037d229623e84df16d646cc48a89092c3622945ac545d88fa137c5b591b33146242223ec4df16d62da42c085eb28ba2ad4c7d8b630aa253e44848c3511da51c45ae950516ce63ac05884cb2eaa11f4cb08b5f30be0fac5ad969b16e1541626f8b6b28ba2ad4c7d8b6329f224245b4950516c217ac2c0990516e24b1c5ad810b0f9e4ee2c82d45d156a137c5b598fb16c653e44848c3516d217aca828b6109061604b4d9512a8e3137c5b5945d156a63ec5b194f9121223b461a85510c5e2da4a828b610bd616040a192a528de51c45b88b5b16ce120cb4d58fb96d25414c0e8b60b14730d4c51545d96d219342f580f50c7664cc9e581452aea51741ce83d4aa0b137c5b598e90922242461a98fb156a6414c9b99612a0a2d6ac82cb5f09be2dac2ab8915092263ec55a88690dc62d62c7dc0f50bd6235646a83832541639e1f08b58b1cb0b04c7358dd86e65262c60c7c7340961b62f88845256d544ea898b5aaa1f040c8d7833281d3108426f8b6b02320db4a8787cb106a61b4a638ab528722d645ae83d50786454c899841301d20e12c36c3d7286e2d741ed8b58aa1f543c5ac56878202178417392db12122434458887106620c04a9d550f96e20db4b468b5b07ca1f1c08084df16d6178415893b72d0e10cc5b08b67119617cc375950f10e20194a06568d96b22dc426f8b6b07d25a34a638ab4ad1b1f3c26f8b6b02265a349628b5cad1b2dc41f485e130ba0f0c403999916d24b0446385b525a2206cb4691e5276e2d82c35c36d26b55bce2f7883f31b9586e5b89413ae0e2d629ccd6b927314fa62a3961a89bf4abc5af84df28a62db226fc4210bde1d7c16393e90c6e5bccc858661156a2dc4a098b6d0a662d64ce780af0e66137ab79c63723ee2db4163990b16e2504c2f7865f0a662d942488661084226a44d38b59339e1ccc26f8f2f0156588c8fa96f30222297cd169338a827504c1ef8b5ca86b4b4447687310a8e6302a09c3d7342e2dc495a884330da2d7a0ccc0ff28262d844848b6516d646b48d5943516da06645b154c78bc261ac0768b6901fe62d4073934916c24a245b194f91212504ea638b58a52b17a490b48a5914a23444418b5f05621f5c20797f90e5e482c55a80af07ce63ec0b78433035203f4a09520b881e2d7c4d3920b078210d49e59294aa2712045ac527980f6688a5b2d51316c24eb45b69279331218dcb5993ad331a3404163842116ca2d9ab0dc3eb0c031cc430080b13235544e5b08a5f2c364abca894b6596b2588c16c8b651e5d544e2f686372d66544cc728b5f058e18dc32f853316ce645c5ad9905156a03fc058816f321618045b8590596ce1d7c95c8b712c460b64c825917858e18dc1b38433118e4b44c858b710e621f1c40e58e58c6e544c5af986d106e2dc2c36c3e916b15d069ac881aac374eb45b64b658a122d9439a8b6e993b0db464e53c186da4f0299ac5e326694bc6209974091e302c42a0847f01fe23c49a4417181fe02bc9788170ab7356e4aa65619831a062c10d55d78b9e1f24a1355cd8f9e1752aaed9c32a5e551e3e4992c827b04f41df54d982160d5c200892aa99b02c4c7298eb322d47763e687c9299946de2e991b700f620048ee54cd8f5252ec3d3546785a25224a5686ed0f9a553cb87436982020da29a7cf35269e3d1aa17c6790fb250b61798354a5e33704a16529586da297a92cc62f2529493e00c8023022e5582923c40906b1484e2f487fea40740e40ef9026a3ab3ad46d951118f9665fca66882ca14f1f2ccc896109e97187ca404e759da6077c77e4e5baaba0cb26bcc5870b02188471f4ca7867e597a650c03301f53276076942e91bb04b440084c491ab041c8fa96f5026922ce0d48332913f178442ec101315d1d2e31c874a909304041b4955d29b11f0e9b6955d09011cf609781290ba905ee0be817b0ba6189cab246d3837a595c0dd867b00121322335c565292d199e2a892468333) (ReplayFast.packedGroup 6 0x8c2d389cd11de2cde08587cf285923be33d8019131a070447749cd803e0064083951691df4ac44e78a170022008c00f8019017a25c4b6c80b10a8a392c71a98eb03aa073cbe945a7966e21041c092b1142e0044011801f00320f5c99b89cf0a8a169c2e9810725aa25c4a6689ca8b4f2cdc99b92b1139e0f5c50b80110046007c00c96dd13ae201c8e2808129fa15ac4e685a712e2182e0a295d48b4f18bc26585450c82050c05888ef2fce169c30551c58702471299bc841070217dc008867b0032042c3e79503266e02040df94d902712cde2fb92b1142e160c22d966f144a273c2a3969b295a2cdc517897907ae1802b37c3810bee0e1c50b80110046007c00c966f166e2f4c4c68547058a5a344b8931b020e51cc0be89d700ca02ac39899392fa55a36b2588f707ee1cbc4eb9687907265fa59bc3810d021a1433d867302161f3c59b8358acdf0f5c50b80110d02008c00f867b003259bc5e985472c9625c498d80e90ea602fcb5380b31c4d59be1c08685004619ec00c810b0f9e06fcb7c561b86223cd2833c0110046007c00c96ea9faf3f5c852824120cd575600f8019020e02fc0bb52b18642255e95789f886430c844b289572562191cb4e89d292af4ac4aea89570642586ccc693e7147d586e19185ef0c8e493c3e593e712d1580e41b883f14754ac69588a2cabab4ac419083872baa257caf6c5ef0c9a160c31b8145256e20dcb66436586ca0b0c21655d58c9a5a74acb8421070e66124abca17256225e419089572e9a25ec00c801f0022008c323969d12e20f6421083870d0219eccc689870ea610643988f6ea56357549588982ab1b0d7c96f539387be51c2958d5ed272628fcb6e80fd256230d448491b308b2414450f539387ba285c9c985432b1a28daaf6c32112c9575619095d52b2e2592aeac64d06420e1c3408685147e2594409969d13a64e544a893032baa18acc9d55d5942e151432b5597820e5b72ac6ca170a7a14cca7e8a04aac715bca7e555d8f7e5c12190ca1706420e1c3408685222e557440383df1306204cc9d86370c7a28b450795ed13855446a888f8caabb0c8451f54118aee5042a38c8070e62206a190c321222e260a190c3212572274a87ec45908ba18f4283432187b20d9ccc78321145a0f0c96f4321943e0c841c380230d0a1f2c2f4947105ea192c22c842108ba160c0a293a50c7618a43f4882331c2274c457c2e107b243f2190c64b0f9617a4ab080fd28e2557407385e908b2108495b93a50f6a638451689d306421784457555d88b25a82a96c80d2a4b191c31b814b29bd548e1b6985caa2f02fc0be551382961062a82d90106b13fbeae996c905f60c147f754ff841e64a2a77c7bd297153ae2ec80ed02020d8ca7f54c7b0f26932a56c7cf28e319340899560a8bf187c30c85d4a717177c9c54c5f95fa02c462f4bf3975e0f6c5f9541387ba2fda132c265246d4dee390971ca5d32314450520ba4624c1a422c6af31a5101e105972e81d321149578403080e102c0748b89175a2ed45bc939512a24c0c8d6993314cd03a60748bb0908b03a45d8840b108a2ed2470c10129d52116201840707ae21145c48b791752201c3e385d92a49164e0738592908b4abc5d640e981d2211431b9522908b0514074884511c205dc2e092b6993b5cbc3fb48e191c26534074884530da10dcae786371c7d238607488452a2e18dc95b95230b8247d4470808d2f465652470c3d32eb5143e23f846109966124470850e96133274525806916113276033806b14c503a62058bad193a2ed490580e910820e0495684072aba2de44208ebd0702114c16792ad0bee041c09d803324220b8488a8fe30616441a905ca67080e03a44208ebd16f21f1c905889f1629482e1eb886d116211f2074c0e9193b100c5c440e9887210dc4208403080e0f4c5bc80e905c2482c53392ad2aba519c0798c9d1629482e5bc83631e423cd415c9945295a2c5264ed2112ba92dc6ac6924096db54b411c867f05e12daeb7182f096d302ac8fa4b6786ce4bca5b1c2b32e8104862f0842f118e232c46792d110e24c0cc6b812096c30fecb9c4b5da72a253445a8b5b87e21f1c23e4ab582022ad25acc43326f64d2255ac0690bc60d9c52fd7bf024526a616383e5286a4dba4d3c0ff30d522fe0348c9c90f7072485b463f8f9e0de4b7944df8f9e1bb41bc87fe85cb2acc7cb419996ce03a60cc8b5f05ca297c2f084df16b62d640748b6d056618fc55a855b05ce2454468887b16ba482c1b6968c90f70b9452f85e103322d7c0748b6d0c7e2ad42ad82e712124b4426f8b5b16b250cc95c8b708c7f0b9452f819916be03a45b68b590bc203fc1f3863f0aab0db4c26419989be2d6c9718ab503322d749518b7128260b9452f84df16b64b8c55a80ff0bc2269c4368909235646cc17398e916c62da4299956316c1066626f8b5b25c62ad443d8b710aaa0b9452f88bf0331155626f8b5b10f62dc49718ab50aaa22fe1f98b588aab137c5ad840905ca297c2f0966f1ee630d441e89090aaa2db243dc4df16b64b8c55a814305ca297c07f85e1134e4a94b5c9459100e0fdc317862d10da242443d8b6316d20b9c45f85332ac653bc0348b6089bf4ba426f8b6b13522ad41728a5f06c6531a974c9a9156a0b9452f84df16d6470c5b883ef07c62d749518b5e9353))))) (q (q (q (ReplayFast.packedGroup 6 0x48947b18ee905fe3d024bbc403017e560a4bac63d3276359c32784590d0a19ccaac86392b12211c1d187bd1cfe3d141848f9892db006400f80bd142e15143278011144a01fc053896d0aee52744c1496d8a8a25b40588d4d1ac125b64bb896d00d2363c6cc88410f3a25d415d8d82944b1a046b88d671ada18f40a58019003e02f450b801108ba160c33980a7130602c45128d0b134618a43938e25004e0e9c70e8253244a38426b8c11713c535b62b594fc82db02d40b646398c725a7a6b5c7cb106a50e26b4c7931f09359e406864b08ba160c0a594b09acb019cd064d638e760fec72a4a2581fe02c42a2970328c9272600f8019017e5b7a4dcc01f0032263605f936292f3384c70a828f1c4d25768419061049a3eea4add07d20b609347da4831816625ba090c3df024118aeae1947529150c864e4895884e7044c0be4171a10a4334122916e82d3104c8d3811332d9045e19089f9142e05a42a2827325620e1c22c80110d02007c33d801902e201fc418895d022e2564035823d017e06fc4ad80b3055a35cc6b38d651ad215dc147879b1ae9045e418811704e6004400c817100fe285c0b485450c564ac41c38681003e19ec11e895b131a02cc0e1897890630e1c95882730c5605a40b881171062004400c807f1072285c2a2867b131a070cb2185771f0926361bf87cb0d0a008c204942c92f3007c00c80bf0d0219ecb2185770eae38f471b828f1cb920c63e5864b2ac2004400c807f142e1a14011801f0ce6272405f883106ea1fb417a89c3248202cc6b18d6b060e35da418c67b003206fc340801f047a1a14011924705ea270c0598d671ada35946b58327051e16dc4c6411784e6004400c817100fe18ac41c8a1702d215143e5867b0ce6170441881170ffe25e44dc86f30f06363c4e4c06900ce265a4dcc2730c561f2c41c8831022e17043ff86810cf626e24bcca170a8a1a0433d897913731bb43ab497992ba004400c807f0cf619cc37989590f0667ea08bc273003218ac0118375022e102c00c801f139105c631588390f96192c13985f32ac205c4418c02300326214418840b022d05c631587cb0c9617ccab089b92b6d05a631587cb04e64ac41908387142e00443428023003227bc4af883902d2102cab2862702e20bd44bc85f3144a01f41bf94b4944b17cc4e7845908b619ec00c84c50de2266c0e080671b7637e41958dde937317cc22c801108b6536c375837f34b213124bcd2b10c561f2c19089ef142e09cc0b4840b107255943138171139e257c008801f003201fc5008069017e26e405983ed1ae105c600f8019022602fc0bf41699072257c3e5864b002219ec00c8979028602c407f816910fa21c4743872f310a20c44e7924f07ae175c2f989b9038662bc03f8a0102e2266cb218a249d0f25e44af80ff028602c40b4887f126a23cc74383750a2628042f9950334661ffc512899b0d96151c9d54e8792be25e407f8143139e493c1f785f329e2280236bc5d90dad366e4b28d4d80d22812695ca170d0219ec3af87310ea615d48cb4b5b9eb23ff479c462ba56228b401183870d0a0bcc50b832104e628fc22c8681003e00644fc881312ca17845ad862b0bfa18b4c9d8a1f017a419cb4f83f70162342c89780e715864bfc17b8e1c96b717842a280110046007c00c93d1291a2424b7588b125c62d6c4e94d05828652ca4e4c0bf324525ee3de853f9fde574c17e83071d0d0e3648495c484e714fc1c0838700461a14139832305ea17dc22c80110d0219cc828838d07a648943de94b91026182c4bd89c915865b424e4c38700461a1419182f50b961fec21d82e11a550e3629f8273071a27241c0838700461a1419182f51a0a53fc1708c869a0b1a0433d853f04e62724a5c8381070e008c342832305ea17dc339947305c2321c9c09724990f441461699c9338930b6882830f3389272622c90510d0a19cc3de438d88b2414429f83810d0a17dc339838d0ba666821c6c6810a7e5b3c33d827313921d4c22c905107020e1c011868506460bd42fb92b1142e004422e845b0ce60064b09813b343a107c40987bd0ffa172c561844b12f60e3429984bf010230b4165863d0e4e141a4bdc3ef07e2261a1c6c681070e007c11e897b2d4e422488c838d229d2b0e22e8583139b0564917497b944a592c4bd49c988b241441c086850ce621042d3c7bd0ff114fe13992b10642285c22c89ef0a8a14fc4ba810733d6201c3e383f120a227b42ec8d9a8a7f27bc2a283ef2c9509ce2fb8321142e007c00c827313925a74a568975017a342a139c5f725620e1c50b86810b06116c00f867b0032169c4e682732d365a743e794ad11de02f411e875d166e15dc56185450a7d2cde03d86f12d7d2b0e6a68c871a0a5a9c1498ac284e70f5c1c08a1700221a04011801f0cf600644e7854504e62f4cb2589712636041c074875323b602fcb53941084e7285c2a283d7070200443408023003e19ec00c88410dda64248da82d1139653344b892ad1d7a5c3c3ae946704e61e824e6c5a725620e1c50b80110046007c00c8b37139e15148e29909236a27344eb89cb12e20fdca6651c5942e4ac41c385a7166e273c2a2838100221a04011801f0cf600645e9968d12e24c6c08389d70ea6476c39885771f012cde1c0868500462cda477c8412911169e1c083870d0a) (q (ReplayFast.packedGroup 6 0x2422747d707121130be2a9855b185d20a62e788290a51148e32485c30a4618a2643c0950175248e20a97b7083508b6491822d25f23a241898ec28df31be4ce291048df3671c643422d92464be4185830f1d1d06b60d6922b045908be37c828f045d43ce3e787cb083908beb13922b045d0eb61d783aca15b0d24b5744279dbe3b5c2138eda84db09b416c5089815e60ca830c3eb332d40e61589707015e5f4a816c0c50acf159ca004e01892e3802813c0e9279526ee055817c936b26ec4f882b5136926ee16382b113753ff624b84649fdf02342909a2e920f1a3435a8907283a1b427d2c78b2ae121e61f5887896eb605c5ba4fa3805664fa7cfc5e3276d1c66017871892af178c4ab46678c5e199a7cec4032b1d05ee205817a9f1300bca5746338bca18ca415c7d710553d061e799a69d7b1a5ccbc4e878162646236bc62f0dad35ce2c38d729cbb18bc51640db8df6036a72ac26d3081012619b80489c9720dc7d14e4989ae6702101c2032ce535c622e8d709c7b5b1c06245258c3a1492203c035080d38ee13396a49c6f09d4ae8409b81365fb271ad6a9018926ae4d580c49bf30ac41538b5e8373397c0dc4ddf8a8e623a6e7c54728d136de2f0953c9b63154c8794d778aa65e3242bc0b310ad35d6bcb97949ae7171cb7d4d71b15603126b1c5e1270d33ee1f58cfa8a27205c9a585129a9b484c3de4d2b8aa26492685c85f10ca30d4487977495330b1c0b584310b5a5fa2407c2c7307610cc2fe88cf260654323d9c80f0f652a3e31e863b247d1c6634e957b030500162a685590e31000e00280032ce2468a51dc03d08f6140cad094aa944b1a648d14a17860a0c2480f49fd93fa285c8e581e903ce36da50bc9fd1b62409c0f5903893fb27f450b81d103a6378a50bc9fd1b9e076485b49fd839e075c0ea8dd890f727f443d9927039e075c7e649fd93fa480c0ed81e3205927f67cf8f9d03d23e9243dc1c7039a21ea4f6c64d0c52171c0bc49e98cde69024f3d5df1d2127765478a990aa62a324ebc18f0016007c04a84c893971a64b0449c9a15a3f3c1828ea2938b3e244e287650ed23e1a4e2cf2d0ec23caa4dcc5f500ee04d2454c3052c35229e089979a859322a416441af8592229c0d749b785f23b5a4d7cef71e460a1c7b149a99eda3cfc78b99d51dfd268e7cb8f850ec63e4a4c8d3470ba64c2a4c6c8cf260663a24bbc38112d317dca3949578a825142286c5832d99045e39d83e9103903162868983018a27e49578976818b25dc08b8957018a663c4f340c592ae25dc0628a1712d21d7c4c68a3e92d3191cb4e9603250625a451d95630c7e281c4d0837111e1255e4bb895727d2285a062c0c513a518062a38600931b25dc340867b0f9620dc3ab9914818b270c00c867b0386007c28680c507c610844bb85ef0c8e045c50b86810d0a008c05a898d05ea105411e8e491c6a38ec19381ab051e392c4c88e5507061d743e5924e931b285c05a83e3084225dca9680190cf6070c00f850d018a25dc50b86810eba10746b18e551c6a5a9c143828f0356549451d8e451c76268416691f091df009c796450d8a1a28b4477898d13461d7c51f88373216184cb5e49a3931a17bcb0192b6931b57b42f794ad142e27244ab89d312ca261e1b389a892af18dc8fb8a3691df255c28689ef0a1a045c47789dc92ef14345164975b2726342329c5370c5e16ac2d8865328ea4c82315c1e903c6367a2bdd5f1346a24221c6c5df291623b41c6450d8af6045c50b850d0c5625d43978a1711ee260a4bac5450d021a1433d86731306278c4b88a3f0c165a424b8c7cb106a6452418c91510d20342315c831142e045c4f1862b0f9615144c1964b11ee0f5cbf2462b8c9e285c2a2862a9063193c2ba8019003e02f450b81170d0219ec4f192a30ea620c42a296c11cb9143628688ef1ae114364fc857b0a1a35c450b86810d0a19ec3398a3f141e26e44e998c12d2125be34894088c5728fc4238d2b146d14366b88a170a8a193c22c845b25461f2c6b59597261615d451b89f9141e259439782c70bc218ac2868777140a1b2c2f984be92db17cc26248ff87c24bea477c01f003225da305c0b50e760ffcb81991a8af715ec00c801f0c1602f450b85451ae2193c00880230cf620c46418e212d3a070c70988ff0ba625b44b78971035625ac1c18b371c3615dc19488ef3212107470f496f942e35c44b688310032007c05e867b0d0225bc6b3875d2ad2275a4b7c54507f2592a4b6c83112de26bc4b68d67138925b62a283fd3232533439889b71ada26ea47fca170c1620c400c801f017a19ec641969d0386384c2fb86812dba1d74ab08e272d4e23fc2a2873b052a261c51d94cd1ada281a47fc96f135e151471587e11c360ca4b254831816220c22bdc965142e15146b88459004617844b689750c7a359cc9d88030af617a42cf8639295a4984073898d05ce242447f92d1140e272c96789e8931b0f3c20180a7284523fe4868871266a04044e9457b92da35c400c801f140a263450b847f1ae225b432098e91ace18f42f080231346274c4868871121204049a488ff06ce15ec4f648ff82020d9c47f87c713f9268e0a883cf1c7d25d64b685f3295a35b46b880110d021a14011801f0cf619cc6b380a70ea61c9c4ba815d244a0bc451289a30472531a512c6730022) (ReplayFast.packedGroup 6 0x431c749531d804e3d42749ce931f854b4e2a5926f88c2139a92fc02724ce497c7965267804e3c5a92fc2411dcd48ee01a966b2a9a1fe20d3c237046a19bc0d34f099e12644c91251d7ab72167a8c4c6fb0ef649ba863d6ad1f5e09147f550b99d0209147464e91b2ba51d474850a580f61bc41114ed1900e050c1fb93b528b13a8689886289d3f3b4474f8ea1060a429274fc31105f23a7a768cfc32c023a0a66fc2fd19bd3a5618e8ea104823a5275fced11d7e0c4c18a8e909d7f3afc18e8ff09e1319bc33893cd04753a8e17782ed0cfe006c11d4e9984923a8a749d0b920a53a0674c8e93049e3a02760cf871eee124c7bf4e5d85ca112a725c14b0775350e6be81cd1afd2d6e2ad94dd23592d562ad95e323592d0e12b95a8963b24f4b284b05a5a64b92369cb1d16b62c14bef800d24c10b963698b4305ca100421c82cb163a2d545ad97df163218ec4224b5b963a670ca9786712f1e2c0a5aad7e104ce54bc5814b438da610e417282cb15452ca69b095409643573c68080fa95472c745518b0312562c62551caa3163b2c845948f37163a0c2c1878ed9309e3d0a594c2f905fa0bdc17d8f651dba613c7384b219e8e3cd49a78301060639bcc278f54963b3cd479b830d1cd92c5e23e937123552c16bef972f16312abe05b91d694b319d434387bc93330ed492f83ba8da71b4c4cc844705ca2964abb92c5155e09541da926116092abe3698a59258a2664223815105ca2c6412b945494b31b4c4cc844705ca0b2c58b8a5925462aba58ccb191e8e3b741888e7096332c6476d83171cdd2c66185830d1cc92c5e1658447160a09548c44b0584ce2c0e9988b0306320c3c76d4b039eaa0c2c7754aaf95622c541ff8b56954f2c4455783ff16a12a962ad855116851b4e13386d295472a8cbef9215001a5cba551c03f2f0a19c492048a796b6499ca45838b1e111b4e4cc82e505962a8c41c86d3114e0c82551c999088e0b9452c4a0ba2523fcc5058313062245444958ec094b33d647a4830b1dbd282e8948ff305f244224ccc2e507a6113a4acd42d27ad229eabb811302fa229ca17923a905b1f2c41642e5859e0b2c2218449087a2a9417283751c96672c52c83210c2a05e408895532aee184c2f786652b524d7c96694b124c2690c33886790ac61bca369caa72c510b961c082e4864325645818b0507e22c5a172caa505960b9419086d313322ac41fc83f3163126661658aa505ca0c842218449087a1b4c55387d7105a3d9c309862710120594bc28267131754fc7a2432185ca2a941658aa306422c14369d2a306ea2962190c3ef06ea2c0a172c2cb162a2a9421e844908860b3c165832130a2431cac192c50da6262c1fd8b5516a2156c7828f85052a0b924c5cbd3163a2c842ad873305ca3e12190caa505960c841ba895992b20fd41f68b2092b32c641fd8b288d430bfc7a243218892559ca25817b087a55dc552844306ba0b3c16583750f9665fc176931d01fa17440888173014e38fc0b2809d2ae21a84cda978f2a421facc2583210e26263c1f6898a86430c844ac899b1332265c72e8a0b0ca12a96224977694b32a946a18b0294ab29542308a58a16f42dc0f081e71f9942de85b81dd1fd14fee05993faa9730bbcca287af32594dfe0838134a1772424a7c46638c6a198a85ac80d077d0ade15e82b6a15f0ac41f0937e915f0d7c457501f8ec61dac7964fd385f20bf480f41558472530c11b81550c512ede7698edf06563b625bad81716ea2edc1f683f915a12ede5db8aca9f8342d47e090af05f23f4a7e0c31305fa3f0285ad0bb1f860c1c85250aba15642d417e90e6a77717cc3e58835277523562fb88d480931eb402454b586fe1ba43fc54b3934a4c7c99254418bc6238c4389441093550863b09420a963025405f4d619ac2363c71080c71e513586a5880cb019a3582a58cd830192385aa57c8330f1220b2a55c69303ca468a351d4f30fed11e635184a308f21752a50c5e90ba90d061a085d4a85b202440687d72e96621436281bf002a0454a16549d8d6e212aa46d153210a0a2c822548ba4ce3cdaa44d15329124452977c80910164bbcacc5489871e42124dbcf21136e3c7aa3acff105f63f8aa03d84f280d06de0db8358a8d317a4350546788b60314897874d0a611a8635087bb0fed5196234926ca57b0b8495e51cdb29a4732350c6a30d42167aa28d88713a150e600680808e7f1a3437a86cf2cd21cfa762c2fb1d89508e361848ea83b1eec99254118ffa53fc116540980b65692a03d2350d5e64aaa00c03f03494ede1608b14a7570f845c45381917a231a9abc58733c54d2e40383df085e4b04a5088ce9a872c5c1fe8aa299d712c4a034c79992e35642c68d4298e331c40ef81dd18f131c663881eb19d5013e0e9804ea66f16142c194caa63714843c3997ca6171dfcafd52ff8b0a160ca5d52fb83ee594297cc5c70b7204ea958c20d0349493e3c88724809f1adc0275247806e61ea917c693039a1adc368522b89220212909c28730ad32860968ca0a4070cfcb274fa3892e3e8a8e5c7910af1341e01885830b0e0234c1f4cd79a0e33bc1258cd69a0f094c1238d06a38b16e4b9e4741b0d21d028dac6a729e545be336866f0ea930c62ab855b1861453e2c095bca25f006400f80baa233176c9ab510586820d0ca2f4ec38b5e))) (q (ReplayFast.packedGroup 6 0x2b32676c02900da33b4a5554bf847e0904a5f8edc94df228c45b4a6d94da11845374b1385622c4a5d9c2c705622eca155c2ab17294e6e159948307d24e6aa8dd51b07755f9e034806b149d241e3b08906aa1f0ff4a8757b1906a5ec2bf2c6b9336149760e5925caf2f1874bcb4853ad76214a7fec6911ff930b61ae8c2cacab1d9cb2a4d798c1e35e2be9c1d9328159664069658a95700a4a554ebd80563af2bdfc05b32190a4601e82909c93159472445258c2e1492bdec7490e8a1d34062868887370fbc1cd57b78b12682aaebc6793345190e24899628187190c061457d83b215f246ec7cd2bad04be09788dca14f20d485357b19aae67d2bd1c5dd34014c4e41a9312af370f44cdc533b8b9a4ceabcbc61133a12fce2ac988c970b2e145f95655852659526ffc0651bfd508635a9420af2b2f24b598bc4af1f49442635777aeee2bfab53d6a7176a0f6c5fc54278b9e1f4ca134acfb01e2b3abc6c3e115895d0608485d48fa31f44bfb41178166045aa8ac36d2fd5045e39d83e905624d6408b9741118e16c430295148e8f0db408e42338e8e08cc26b577f8c921f64c3f54dd8a3e1752a05c4cb28154e661639398a7b3116c22e94dc86a70d4c9ec5777a22e2fe2badd1e9027a1a22baad2d125ca2b1279ccf711dbe0c1c79c574d9e3e3cc41838ed6901f0f8c407574b8bd21eecc76573d86be2b32b9cc0ff06da4a4aa05c53528152b3e56783e507c22b1a9dbc2b1276d46f6ca691bcae53019c1b88122ac531cecb145725a512314ab8ec74d1a7d4b7696e94f8ae0b47a4cca54038f9a4c9c8f49402ae0709ac16c52f3a5ca4a3c97956a787d25a9a9bec7cf0bd20de4cf94bf7a58210bc2da85ab26f92fae5fb8b8b0e6a2faab7dc581308e48cab79c04309855bb65cf8bc703562d12b75c52b01895b8e91887268a1f176c29a850eadb30f9c152999aab8f17d4ae3539987d64e62b68c3e907be2ae2b67d70716f10d561cc839f06a95b361f483eb15812ade1f48ab6abab041c32694a92b42575401256c98c4205fa9acc3e93441045e9ac8116ad8f1bac68756c18b82174c3fb537586e24dd2b5ec6eb0be6343a5c2c3e917095ad61f48b78ac1b619c79a4ab788420f94b068ab6ad5f1f3ccd556adad520d5aadbd2e5251e56daa5dc36729755756aea99d8ad53175449e9992ad4f0f7c5c44b8587be2e12b46c557187d59cebbf8364ace30b7c11283b4959f2b3c1f48ab696c71ccc1f48b62acdf5ef4466566986ce608ca9d5599859a5662881c7d70826440ab30da3f194916367388f5b0b1a3d92986ce43261a4152b2cc41102a20efab25cef11e5607646c1560186f603142fb88350f96192c37587eb126e4c4c2c2960105d958a605999ecac3713bc27d8628ac07069413c5601802a0414a5355ffaf5209e2afdd467082a1f52af6c35f14e5577e1af8a70a8cf1174a3355bd8cf256f2894d31529010cae87d9037065644a2aeac62102ed4e061af938091030f8c44055d3816657faae8c5f30fed56f633f8756ab731b343bb55b785660f8421855a1a95202e401255998e421b943d4558f80d2150406b558981fe21aa55ac3e5156948a691480d0aadf201cba0539f919616d49cf48e99b6223a4bdc470d8a7255ba26bc4d70e1955ee084813aaad31c540cc5565890a1d72ab1c76f1ef9558633e86830ead54061b7950096c31f1c5b05553ae2215d2a71c85d29c60da2aa8c0ab2c6d55063fc87c90f7954fe39885fea5df1d9c86247d5a5de1f52289c7310a2554f6c8e9480a7030f641e182e1270210b2a96d907085e17f42fd9380aa4b156cc675365ad722424c4f85ad0b564d92a8bc3db34414e069c08394aa1b0dec3e7992ca917209c7b14a23a9165432510ca231442009238fc41325de469a38dc71b0e3d0ade15282b6a9fb1a9435787fc8d871c1c361875ca9bf19147d554dd8a6203128eed1dd0ff152562ad9494a9b31f2c41954bb87ca178421794bb30a55336cb391aca73b17849678367273a04044a6895110e24c0c09180cd05cd532e1ff87332d6952ee2fd9864a9170b1cc795475858e4de2a38c73305664c12a2cc3c302864c229ced2cf06ce4e7252ac2c106e2019c21892c1119616d42d5939e94a72954529542d87ee51c29ebd3cd18c21cd45da53cd8e665982429c853079e100cc2853b58be24dfa9b8c06906da48a406c463580ba170c314852333b5135631a965909aa18a29b0c64d05e20bb4c6287b134254d7e1788eb0a48721ec4fe80352485069601d81a4a65f1524af84b1b831606447584a4d96360db41af8a4c96372c6c1b18a50a5b3178496c5107818a1924a6f4fcb9e363bac1208f3092b7256c7e58247265d3f2e7e58ff49fa73f4c8838fe30626449a762d35f05ee3b129afd115061a3aca8a5cf99063a39fa7e9cfd31fe20c1c8a55059848e41629a7d083051238e27e5c95b04863f2a997d07d0482430a7dccfb9265e091c1268f06a65f3b5c1218ed49f733b7478682411e453eaeb948fab2f6243327d5d32f04863f526abc45b08ba14a4062457f8afe355c7d5824304a23ee27d5cfcf04963eaa6abc57f2aa2094c6ab5119a23214a2998c5bd348944664a294c30a5542e63189118a0a7414c7f29071048242ca829d0b920a609347d750b9848e090c7e146418c825bb2741d0b91d05431ec3b8f329d27) (q (ReplayFast.packedGroup 6 0xfac9f49305314e2d645f4872f01564744b91485196b22bb2367c637107e191c1e08a31146a2bec07f883718de0fac88b8bf502960f440cc836d2e72645c217886b0c1204fc0a08c67118e232446585ab0f821f1c3e28bf70b0230d4d1a88ad10e2048c07380eb314e4c94a0e80470f6a1f943f496e3109a2144003884f1242062418f8197032a246c36786f5228564f641f83c1153e20dc550829f327a4b1453995b714cd64f61e08a49321a299a386ca49153e4fa4c0a8a94853f2a8431b99ff153e29e41e085ef327a65044a988d1129e228c4798533327e2a441ef8647058e10b41ae8a7907be0d7c53987cf0226299c8fa873301561c3414f8a950352147c6b985d4b28350cc533593f8bde201c1ef93af302a2a2454a847f27f6299ac9ed39914910d061a18340b26305144068411132227b42929922b2530f649d5482f828620baa13c46d284d649e1fa8abab24b360c79384971e55646615d8cc907323c92c8bc3eb06da03b4b9c860917ed4ce615d9338b22718dc8d885c10cbd6436b8388c726b164160138d92a6bf15940425155801a00e49af4de99bd245521a3c345068d152627e85788a6b301c29a85490a6e2ff27fec02b1ff964062de85cf2be563ee29d85511821639e1319354aba31f2cae840e181c20bb28aad15d1bd6125c8aa58ab810a5d4c2f98037097d0536086814caa270514a8956eb88b61174b7554fb802653eaa62c00d05d94d56048935497ff09ec0c248298a5220a424494c48a6b2ffc29a8c10a6a74d4cc555891801e008407d530d813e4aeca434ff98aa22caa67fc1f90d4a33fcb3a427f84fe4c326b7d8911f8a37440f290c4966735bc5998dd0984b0fd46124cff8d8233fc0308ff8acab05e4a8c52e9a5d2595211cc23f047119a61248668afa7639c838541f8d1a5f4c37b941e96672ccc8614e519ca23c8aac5c9cb2b165f4a916c4910af119a6334888513950a1602991e6809f0a14916804eb09700d4b974e578096395aab2c7e30fea69649d998a2aa5701ac601521183424844337952aa4ab13cc92a52b38be6612c95995649ff3017c7fc58f5acae4b8cc0f512da0e244b41248fe4b1e740fc83e828f22c149c6c669270a3ab0c4c8b14c2f8ab230ba81bd8f323aa40dac79d8f303963ad47f258f39b4607246f058ed8d62010c92082cd244950c6a189a0eb1cf0c9c83450839ff60924841515780b656526f4d8e722ae12646f458e7892612546f656118a9a154459d515f825a5842744ceab1fb20bec7444eab85f20c447554b95972a457ac6bd07b1fe609248a658d18bee0e12384c9710e125202c67c5310ae154f64b8953c9c7342245624e2f9c5e092471c56898d260794b4494aaa943021caca4e438b0252826fcd6f50aca65925cad07d04923fd2599c0c91c851aee35d928496271ee49464b0196020ab45ca4b0196262cca11bc23f046d0ae65808df905722c1ac66c64d345539369fb91f482ff4fdc0bf4d6f9c9a37ac0658d6eae1f086c362970e9ca3394470e5857b0ae088aa1fc379287d63066da8356b16700ec0539210b15f1f3c1c249f1857627c21cdc103073562ae36494c49a9b1fe4a4087cb10123532c51c081010a17dccec40bd80b202f29a7c0cd1eb9241644d8904a427484c143922c9ca3031c6c4427fa69e0a0413f8e50a2cf093c8b3446780aa00c42335891b122368c0f58ff6b123077c0ee8decb11f1424c46c4910ae548be34e802f08c6624491758898d6a1ae482048898d3222244e54477892211dab13d58b2c61393606680c71c991d0635c87412c4d47a60c791e922616216383965ab10312642be565b84ae53a234dd65b005e1a6c23141b18c7a0eda000c91d123e224446b81b10002118ac3fc23f01b5541e37b827b2a0e65caaf3c12d2bcd468e0ef827b0d261adc917891d123e224444381b10002468a1a3c3470ba9119ed2c8081095212ec2334c318aa230c2c3cc66d037d61a613d86b70da22404cb956c5a42661a4bf2562f8ec258ba134c6ab04d25b12b9bc23f2e6d61de11f8728a7ab1aa4a2b432986524f52155c42105552e665cc8acb15760fec574586d892215c2aefc36d2bbd4f062ee93c0acbb10bcd1a88c6a8271f1c4355281847e02a25d7c0312ea52e8ecab916a8e131c24c6647358e6a1ccc5d1473598b61cd45d74ae195c202bcb2e4ae195c202cc55d4c29828622025ecd2810c512b6656c8bd9282630a2572d86b18552b665728afd07be2b625ecc3eb07ee2f62c35c3f707d62f6a43bc70b10ed55a663595691899619e3b78e578d1a395a4d4c027135149de56d939515993a6633892769d071c244094e819d063a041208e98a85b009c73d4641900e19044a5942ca82b01a42f188e310e25052c32c0271ec1617611f82d8b0af00c4a30584db08e5b8a5d1c73117455936220964cb0936984908803f02656106338993ca9a70ffc0b6873b29a560fe613871518152d3615a82ad169954dea9b8f4691771f1c97288bb333d60ee1fe98b2b0670f34200844ab0475c1c5cb470d8e621c32c0bd8170e661cc45c75817b102304aa8dd1e92a3544de1fd9136a82b505499a57ed855e64c2a13c565284e47924b9c73b0a7602cc4b957eb859e2104226540b8166502ab69c2cf2da55b3621f844121651f66cb49636836f1f640db4af9af565b3457c578daf1a) (ReplayFast.packedGroup 6 0x5c0288e4c8e5b4e5c217939f2581190615e85530862176e43380d884d7151c94d4219806654e20b5c1430c81030e41b92af02d620fc613816b255e030c2ed826b06ba33f439683d1150618dc0a286470a1a35eccc187cf02260f5cb7e91f5015630ac5ed8c0b172e0dbc40382b528661f6459a894b182a086436a96b3295202e40738c030e2654d460e4d7b86ba33f41e893208bb74abc0b5883f184e20dc39692af0c6e05ac6bd96b3255e18dccff865b07a209ac1ae816b07824da46158bdb18062b9c2ed8a82a6d30f441e094991da32b9c6158bdb1782050cb77472d82d64abc41f8c27255e20fc0b580c30e522d7cc1f872c8187029c0614d7b87a233ec30045dbad723b4407f80690bc621b417d811e81874abc0b5883f184e4abc0b5826b07aa0d740618cfd258a11fec708a82818705ac95788370bde605431b99ff0a662d7c135835d01862a0c9d782bf1856300c5738c1500d254fa061d815275e04ec07e949930fa30ac6018c1d15ce30545e093690bb611fc05887c7018518066158ae70c02305267ec5f128e509ae41b826a8e5b0b64ac9426b82d64abc41f8c27107e4abc1358cfd0fe21fa40b5970302ba4c949da863733fe1cb49d483d116be0afc796983f275e30745418c0301da01a46bd53a982ba4ed40a286370c8e0f54286809d014609c49d48385166a5b0ccc153a986f256ec20b9399a7ee46c29c9d16f13894c86615930515053d26cbb8f43063a3b6270dc2af172d09ae67e92af0fe205ac70d83d104ee09ac1388f4906f23d4c7e78b349e9310645658f6d1e923c927e7cd831e56079476b4f53858a2cd27a4c76f1ed5386e67e92af107e1fc40b5863733fe1cb45af82bf1c3618dccff872d02ba2d7c2f7813507060b740cf8f49307e26ac052809f13ea418a7a4cb3521d6376c0f28fce9c375f2cc1f8ae711e22a0a67ec83f02d64abc67e8277107e05ac9578f490c6e67fc67e826b1ea2361c7908765018e3d4c98d8e1aa26f53f4a5e4cfd99fa2d7a478d3af0abe300c4788c149e934abc0b5883f1e9230acc89992333062f045cb8ab30e6644da982cbdb16ba2f0267ec2d926092b2e5658cfd178533ee67d8c2a9e933d2499092af107e67a29b4cae707fa2f029b3c3f7324d4c867a492af02d64c8299cc58130994c861e8930516bd3d26957816b18563d2467dd86b15cd2b2e67d8acaa60b0afc790526f928a560a565d60f159547461bd93a8a3730f6c5634607b3f2364a155c6370abe67fa10cc26b04e208641a48e9e82d705accc48637331a17c441f8607020e4ed4a3993cb28f6688c07980ef0fe2686c98d82ab18de28f45ab95a105864f5c9298f2e8557663431b93cb34364ed40839a2328f617c4a3991c7055610841639253082e595c1e898631e5e19643998b1485574ed407780f3020e688ca3d93cb0be251cc5198b532b420aac62e925317621cec797460782d620fc8e39989331a0f0442891b915fe2f541f1835f23a20f440cc82bd085a231c46488e5057a0f8c29998a9110231842fe86070abe5ee462951d1b31a471c5ea835f15fe040c1f1936717f146e68e383c123720f440cc8ab711d749bcb9e82bd11d610c496388c691d70af48e8982711d549be15e998924de2b341f2842d118e2324968943511ca4b3c57985fb0c0a157cbdc8aeea4df0af41f5842d118e232447292c723a3662429993e91792158c2af8bc52dce2f1c5e6871524dd46e68e3998d0be210848f78419329639568dc8e5506be4e645dd51b995b62b34b3988af07062ac272ac42f118e5ae49638bba90a3663457d8c6f17a6040c3e398e282d764f441f816b10a22d6441b883f0bde0db431b99ff0a660f440cc82bd258a0f0421a88cb119a21c449a8e5517aa04049a48c41275e5acc62993d72fdd395646392d1084218dc1e88199057a4b1432383c1045e0b646548d832f365c7c66495b70f8e0f94c0a956d174d08beb598759045d2d661e8883718de4b145e983e50332108415d8ab5187e4ebc16c991890a305acc9e8851106e18dccff85330bde0b1c5ac80ad18c25accc0a8c4118a601a46c18e551b261c541c8c26b033102b61b680ac845f4f5c16c8f2e815b0f041638435119623344388865015a4ebc620958f16d24d22056c3c1058e10d44658871118e23b445e88b117f2108431b99ff0a66314c8a180ad17aa044c8fa9551176902b608083d905c246e419683910b5616c4a06885d2fc64c84056822ea28708fc1ea4b5987820db431b8a35186e5acc163843511962334438886516b22f8c034934901ae2da607e8b6896b30b1c21a88c725a20f7c4039433258216d45ac8b9a986f2fa44038b63174d28d64c38c37118e60941eb83df146930de968943527260f5c51ad983177521460b5993d0c6e20fc1e08bf5106e31bccff88070a661b3e31b985317a6044c8fa8bb10156045c9ac8c5d119a5acc432982f187d05ae41b993d0d9e21440b58aff06da5f020b5c3d1033220fc31b83c133fe05ac51a8af30abe5acc3948aef15da1c540348d9282d7066415e842101fe0fac9f4816b304a17f430388c911ca5ee461b82d9267130de61b855f2d6630ca61bcc47275e30da51ac11715892146c9e9777327a1b3c31b83c106da0b1c21a8a31118e4da41ef8807286a4b0457985b52d662142518c2c7086a231c61a8adb01fe)))) (q (q (ReplayFast.packedGroup 6 0x204409e4b658b721a8a5afc3131d291cfe3b0873e92b310244ac4b59a36a691a572c4dd2f6d2b663e695d695970fecb1446358b9218d255bc1c5248514461e18510946b1b2cbce4a318eee1b2cb49822292f74dacbf64957acae06ec088941692871bc4a1848f194ce525455048eba8822432417c3eb105d23a60138f6c8fb30fac3ec487980ce2cd2437c5451809219e31e850d281d21461ef9366907f1514d12482f88621f664638879186a4b442fe85fb2d6d1cb60c794f512851c362c085e92d51190641a95d92a790d4e31e83528c67104c9e546018aae15445fd4273882609ca2edc1e9039e3bf22d0c0271f2515b637d8602822f045c240455fa9464a7c3fc4513839a36ea1eac80717ed01de03b92b485bb0db41f5965c85575054431829f80d25f520b5c7cf02160dec1ab4117a52210aa061c1432f4502c68f78aca815b0f7cab74077906e02c408b977b022e66242f880b1015a18dc42180c30c8e0f0403b883f02d615cc14f86411da10a7e2b98145289e14342ed416b907e01dc08b99890be202c405686371086030c323807b2d6612f425486331856302c5ed8c27183a30540b58ae680ef030c08b9989016233ac29985f1015a210c1e8883f00ee158c6138b5f307e1ca460e8c0318160afc31884611c9e4374a5286cb05ba08440ae87b5291e1ff203bc0ad10860f445af80b1107e60fc3948117331218dc06186470ae601ec03b99dd05ba698468d815d28520e8c4e440b1906e0a7c41f80ad1086045ccc485690abe309c1558c2b17b6300c60a8ae5100e050c05887310a2616d4a7842ab908602b441f829f022e309c06183d116be30accc4855f0a66019460a82bf2a7d045e4218117015a2a0a14fc843015a030c08b82ab053e2b9a155c3d51481045e42180ad022e302c41f8c27023218dc06180650aa620dc2f78c2b33fe15b460e923905562b9c07f86012d661684601807f01ce4cd467e886d0f9e4b1c5e0460195ce30ac60a86010e622b942ff83d131ed0aae42180ad106e30ac2a986370186191c43382ab2d6612c425485fb182a269439887db335e390c49981131b624c841e88b5e8adb02b44218119107e045c41b8c2b1816309c31b80c300ca177431880ed05562b9c07f811f10da21bc61a88ed0daa373ca9a8c152d66300a155c843015a30ac31b80c310ce5acc60a82ab16be0f445ed9321100e044ccc191f5172e0f5c05587d88557132c39888e8822f030c08c83d5107e02b431b884300ca2b9c07f93af180620dc2f78c2b33fe605415588f1182a21b423f8957268a1f3c073811718390aae0568843184e30d44768dcf05563052135cd051b8209aa1ead3af10cd08beb7e962b318102b641b80ac822f48e49448cfd00fd02b641f81171766210c1ea856d045e02b42f881170c6e030c32383c10e1a190457f8bf918522f52386c3c115fe2fe44178c608bb74f2c2ed9887082d18cea3d8051020e4f2c20b837b156d176e083857311aa52a495d43d5907e0f441ea8843022e15b416387290332314c38a97ca8adb20fc08b8c6e87ab0f040618117015a6624299883f045e0f4415583d5058e019457f8c610162601c2b643d580ca2dbc57e8c5f057661d42b6422f907e02b4cc48533022e030c03283c1279651ec1eb8bb3045d0a7ea3d80c305566592117c0ab0ad902b641f8117045e02b4bbb829e815b08bc41f81170c6e030c43396b318de0a7c0568c60845f045c31b80c300ca0f4455085db0331049e0549429011a171c8fa411782ba08bc08b870d0c8e030c4218637102a17c409396b30c826054319841907aa056c40a91ef0a1a00c4138809d0e5a5bfc09b948f33b2041407080250cea1a1c4bd472d80621f841c198a326ae324c694830519d119063e7810b310e4a741bd88eb2f4a0564b20935710a1049e4218815107e045c11799890be2030c32383c1146215cc03d8071097a12a43208a35025a049c55b84190e592ade3e787fd0baa53ccc3c8d72946b19041179989018620fc51885730962414425484bd00ee03144218815022e17c4323929d23de106451a8137291e1ff4c7e8a590c6e4cea51ac12b0fc21fa42ea8d4126ae324c1848d288c83057441f822f331228c42b983d109222d9408b83c1253a1902396d3010e5928c638680a710860f52475c0551ae66762428c6290f625e12396c81523de3954428470d87a208bc41f81170782066432086cf82ba4a72320cab711d6214226ac10b06ee04da08bc4d5045e51ec05588150c6e4f2cd0d83d7331214cc0618065078220fc320947b020e2fd4519880731aa2f4c94e803301de568408b4641858e15b6b378430822f317408b8bb089ab08bccc493cb28f64c6c0618051028a210c1e88399073a673c3238199199215b426a97c5195108be4218815107e1b3c11780c300ca0f0414f870d102a19041b68a308c83201c1ef86408e1b2b6457d8bf502865ce2367c6370186219c2f6865f0a6620549d696b3045e0f0414f86cf146a30da367cbf5100e1b3a320c36d0e5908be1e88637018601940cc822f0bb767fc299836d0576176c887422f87a2066441f85ef045e030c03283c1153e292438683eb0c822a42117c0c30c6e219c9d683d110862d642488b65057a20541174b5996b22a7a6bdc3eb2da133f6029805723f5219e43380193459219ed1694fb0012) (q (ReplayFast.packedGroup 6 0x116c22e80c5225e5db244fc8fb266921d64fe984b10f51f0e1b087c283df019c1b7950121660c5c0f7485da02645140f08e06903f0fec399897a8d4723c454f4451a9fe51da1f9ced134110fbe0eb8ef086d318bc3168c48859f03b496c423186fe0f4c1f782cf07e6567405392e304620d741c092af108211441eb80e906d22c9c5ab8b1f168a29745a787c7162d0da61b485b797e22f3c6368b5d15350da6350836914e62f1c03382ad0b6e15445e48d8326be3ca21b4cb69100e0da43e381ab2ae60ab419688b7116a228c4a68acb103e2a5439786a3010a2a2442e806b0c762d346e6485d952e2a440429491151201ac43a43f3a55e0dfc1c083f30462029c5a28a5d164e2ac45a7893f162911f6337819d1c9d0fce1ae823106ea0e0495783f314922bdc5668667014e2bba1f9d83d10ba050c1f9889f00ce4e8c43e8871116a048c2d585e108fa2f3a44fc85d07e629cc533946f035655cc72d485d94f22fc45dd885d17111a8e37595488d432444550443f81ea4a2c5b843ef87a608c41ba838106fe4abc21f83ef014e2d3c52e8b1f164e2d7455286a116ad0fbe21f8231255e0dfc1c0837506ba2d3c52e8b1f164e2ac4080814307de4c64a3797a301ce21f461a8b4b10e224249a491ab167a4a245a2443f887e029c957838106ea0f4c11886a317e22a6c6358bcf189a2d742a986a118d91a8e21f80a7255e0e041ba83d304620d745b483f10d462f1c44f89568d470d7411883d306ea0e04957843f014e2da41f88b5d1222102c41c95ab0d464af45d846a38ab61a821f8ca7315222774ab9862f0d422a843e3939507e21a8a5b4cbbb1b9e29e245cc8392895227e5b488b88d47561c4a685ad26591a86205883902f656acb4384510eb63e94b78443fa55e0e041ba8231087e2f4c57d8c6b17ea2a7c1f798b5113d10fe1c092af06fe0dd4118835d0d4210fc21e8fcf0d462f3c56693b516f11a8e08086a310b22eb27e7ca730d46299a350d2af07020dd4118835d0d423f3c05391c9178e2f3c5dd8bd52d062b328e4d1c915ee2fc49f38c6ca393040442c4fcf953629e4524936515411a861ba83d3107220b4228880904ce1a82351c2af0d45391e5e38be516ba314a42cc5e100ce21648d64b71a49605225a6d3012ab60bb2586cf5d0ee63d7a54ed4c516e10e6e40387c70735296e89d95fe9427284c88d46a383561a8a4ccc1c51e663c1486381d130963662489c0ab1ca921d62308dd48d4740c4489965f2cae419487b82931c8d0fe67e793af1afa07ac77243cd9cce074c73c4231a55e08c214cc1bd2cea5e0c33687cd0d4508c6118887506fe2c344cc887506fe0f341ae95a9044a4a8c1ba838105322d3c4248af6853329c452d8a65148e2a743e381ab07f24db415680af14de0a624ccc87506fe2664586c40508020e045a78af710922a6a4ccc37513312a9e0de81bb0cf249324ccc999023221d40a5837f079a556405192a31af2515412b825d08a221043f087f30fe22c345888aa7169a3c92586d3d50cb22c34d2c91e700f921265d68bcf109231b24ccc37510ea052c1bf83cd2ab2515412b825d08a20e0452d8a65148e29c46bc82ad07f206ac3f993d52055255e72a8bd292232f543338c5290eb21d4118c40306fe4b8c4ab95832af2052c1e6899904623e741728255168666d4c30423192221704abc84032d76052c1e687e904624b343098e3f10a61164ad9423192224b8c20183cd0d0a028c118487586ea0dfc1ae91c910ea2b3458f80ff014e2f1c45cc62f280521d68e4837f2546503c5628ab115fe0da61b488b910ea227aa07c0a7281d5046b848d62a81f178493791c30c5e314a8e4d1c9070229ca8e4d2a323920e0452451c986fe0d741c08a6714ba472455050bbae0e42eaa01c5512d612d0e1e68b432ab147260d5950e90bb178424091c910b94f56b279698a76b02bc72a5369803e4da29d9c1d31afd4da6009800b00364da29d7cfcf03be07746c846a19ece4ebc77691a50d414ebe7b397211cfd4ea68978e3ca73f36d40db951aa73b0bacbbe539785e21be29b5d76b33594da6c289732a653178407f93292b214d9e322850687e70fcc1f78b78a68b2f1c6289525173d4b86495921525c204e2990d70717114c6e76c82fb1db51d4e37d8752a5c30054a1c529fb0b2195294dc74d15e54a461e697eaa4df19544848c3524de5394c4b526fad9e2f528eec56523b9490e00f9696a3bb2104a6d86eb23b9324e6499132a4730c4c7325213881a61428dec67b0d021d546ab51a38e66549a4bdc97b25c925d60598974a1cb1ed40739411027143762ab989c85530aa458350a58a8a304a768c7df27653aaeaed8f449d2b3d5c7a283271e0939663b090e49cab019c1628b5a846361440a8810d27ee08c44cc4b6ba37a2daa4bac5450e7625d253dc7e932b10fb61fd83ed14f52db65b6899885130a240684e4f8e425aaa6e7c66717c916de39d85b6932326449378e589b831d9cc404db183a2484a027c1d3009d119e10084669a8309048d14d2987ca4e725b2c5c516c91cfe35a873e9a0b0e0c8524669839619a267ec30b1d551c2641a8708857308fc15c4ce98d1a58ba0dac115036908ce4088232992710ecb664c5f8c2e5e5a61bc37b2d5d2c4e3e48b12985301dc9704bfb8a064f525d9c5c528052dbe36c9600827b) (ReplayFast.packedGroup 6 0x3da24dcf2103d6361a226c64b2672611c313856d0e4d1026b3f857e87db249c8eb40f781ee5fea1e9c0e726510abe15795b886fb1ee43d942eb9d5233f418682f71d090b2e057968e853b2c14c4f42318bf660ea112cc31089907bec1a98a681d34abc07441b78be223c495d40e9844a03a4971897d13022bdc1e9823107da2bfc14e8a490bc206dc3af95032fd62bb41eb84010aae01a4c748adb158a2424486880725a2238c40d88190e721cdc2da85b10f823e7c24e849b06de25ba0dbc0e925c6089457b92e315f60a7452491ad121a21c41e983ed15fe260c56294cd15b606dc1658ab12a02039c07680a706fa2bd20dbd2e315f60a7452491ad121e24d42ad82b507a60fb457f8733299a2b6c0a58401122a21a4486887111321f3c4c1897f0462029c577862f03de2ac4518819d07fa66b40db82eb2a350a769718983046264dc94e80a715ea039c57793f9053a2bb219ac5b5259107be16281ef2bde06a4987429da53a621c14e422587a608c4b69833501d22eb41e983ed18da029c626860b187a15341ff80af18d615e415a82250ca630f462683d3046264dc2d684092c9a5244d018c628c170cd45d683d301d20fb463683ff015e28a4516950318d608943058653b14e2a6a305c0e904624a7414ed981013a4aea112c88312a621fc451943325d60a745f88803044a1004725444d985e30ec2a68c4a87fb028cbdd437d8bd218ec11884011cbe052c1e983fd2d3e485c9ce86ad01460274a8d8db50cee4daa19ac0e9066a1784305844d014e2054329837d26ca5ae4317890918a263a4a818c3287ef0fdcb8c444d81d210041189291014e199c317844c8ccf31445cf8e8f2359182e19a8acb0c162fe41e98231176a530461a96d31212606a305ca3f01d21f3c07f83d304621004053929118a631bc31791ab0aa257bc484891516ae30d4476886905962ed46ef94d117e631840328c410be649a424186f1341e518c40083fd1ae90cd607483350c16029c33392a50ca5199e3178369326e2a42329cbe521762e22305c0e9014e16b453390bb152116b620082310b590cd607483d30c160fb45509937014e31a42ec83348c1703a4118840125462a842d6d9a905960fc2226c40107a608c4c198b43162e039c033932888131f3c2fb810b253a03bca17950487fb17a431d8e5f02965a7c90b995308da028c04e87b9273d0fc63e785f7021664dc8e3835915b259421f6c231081220e422682cb12b10df632a8909066a4a94990433598a62ed49ff8bf881d34abc07442e587f625ca074c0e9179e03a41e9823105ca5b4c5e98acb17aa2de41be8a73066a53345dd437d87a608c4b698bd316f21ccc0538bc713a2274c05196bb28f6041c9568bab01de194cad08bc8866b100cac18913162d0b960748acb179e2b340538bc70f9a2f52074cacb07a608c40748c6d0f8e0b94b698bad18d60fec399833515360df44528bf086fb0f4c20186a32b050cd607482e5175a2b2c63683d304625b4c6358733014e31342a98a2d1452028cb5d947b255a2fc498080ef05c2570435042e581d22bdc1728a9b07a60d8c0748acb18da0ff4a9b81030f8e08c45d6884909022d3c43e82cb10e222d49a48331066630f418081a90de261cc08e42e581d20f4c11896d318d6028c5658c6d15ee0ff43e38a2d14522eb415a8733066a2ca40538c63189a154c1be82e5169e1f0c2bc93e3340630f21bec0af333e29bccf6433591762c5a074c3d304620df4b6980a7066a2b2c1f683f101d2199c5cf43f18f8e17841fd94e3162e100c4a3862f1c8d0fb61188bb5122231bc1b189fc86fb0cd43058acb06c608c41e9837d2fd60f5c57f81010bc22b14a718ab1014e2bbc2a8862f235619444848065116222ccb21437d95fe2bec8d6975512110cd6565837d014e0f4c11896d30da62da43e3814517562a7c533896312ca2a444ee8a792ae64b941f6862f07e2201cac3894d06c244f42d685d9116a29741728a89066a2a5c37881a90c764a2c110809d02ca01cc9914bab87a608c4b698145014e028c9e4902728f664cc95683d706d203bc4a385a90bb2287c50e8c6718925704a2d8c54928f2dc45fa894718a12dc62ad91a296d35aec2019583153e299c351c6a3162d1b4e1e9823106fa5b4c0538acb154228fc51e8c5318de028cb5d947b255a15445fc930101de0b84ae093d70d431d642ba911c86fb182c56583d304622bfc524897f1306028c2fb96d315f6156c350927712a24c0ca6b837d15e91a863e39961014e2bd41b48ac50bb21a82351c0ab103d199e3338b168d431ccc1fd9526887f10fc965437da59603d41be843f293d182e3058acb281d182e0b38acb07a61a845b486a1159608c405386d31522258c52e896514ce2a842a8862f24b20b2c30586a30bbe2a548ee8a888da7029ccb08369014e0f4c11899612da60b9458b86d30f8630c42bc8657121230d424098f117422e745728baa8f871bc493c8d0500f651f4ac046a187a608c40e28aa31596029c5b886a114ce1f1c3e14b71814e2b2c1e9823132c25b4c1b4934524de15442ec98f118d12da620f8b1784623972565c23107a620e49519799154527f615a82e51e411f3685d8b7886fb029c1be46df8cf21b7c3e699a090ef21dc11e497b8eda43124abc6f9260208b247dd5410ffd23c6037957a916f))) (q (ReplayFast.packedGroup 6 0x8c074801f002222dcb4280db03321a04342867303461c9c16b81ff0a1a4b8c20582f51351143645b865c83471e6c71a417b916e036c07481a30a1a1f2c41c88b92ace05ec3ff8e3506fe0b5a286c1a3028a03a400888b7018a192400f850d0c7a02a20d1c019004603a400f8011116e5a1406d80c50c92116434086850ce6197440981a31586110c22396a30b4d197607481990032008c00f80112d0a009c34086731072519c3938f92834703a40cc80110d0219cc43081a3298e197439548b781d20044339922501d2036ccaa863d0d0219cc45b87270296441c1e78199003e23bca9994c691df036c07499550c7a0b5c45bc0c508b2116c8e787813129036e0748011003e02a406d80e90332031432480110046007c00c863d116e20e447796850a1a056c329c65330c923be56c83cf029603a4011801f159622dc41c865c916f22dc9518f9d0cb922de00c863d08b2036c00f80c5239e19a401180e900225a1407488ef033105ee0628649028a14340bd840b0a425a1a06dc0e9018a1924340845b003e19cc00c872b0e4e18f4a6a884101b602ec0a28f9d0a19218616893a8906f10640588f388f07211c2d0457b857e27c20b8c96f02e2419412590f48a9313ecb068f3689f713ec7a383031ea913ee17b82fd1ec911761b4865681b7031471e85612dd5034e00c80c50c925a74008845d0b06116c00f867301a6036c2bd883729aa20e4acb80bb1ae214c48e9854909f6209c4108629014e359c0ad8199244a0b645ba908a8cf7097413883b48af7034c22c80db08b617dc06286490b06197408385d50fb61f7c93687e10d0a0314324969d00460bc40088673014e2354912815d0df1036e06980c50c920044340858308b6007c33d86730af619743c180db0eaa622cc4a80a7036223540cc922502ba15fa06dc0d3018a158487e80c501a615846ab8d6d0af619742fb86492d3a116434286730e46036caa1905111aa1ef447d812d17491e0e340965b08b60314069857b0cba004433d86730f061d54c4a80a72796066416c92250872249a3c1c0c50ac2355c3c090fc8cbb03149d485611ae115ee32e80d308b60314a6a857b0cd3270c4da80e9054e066232ec0d3018a116ca6a84590d0a19cc82880a729de0b622bdc0d32b2e35c40628019003e02ec8e9845b29aa17dc32e854908ba14c422d80c529aa1a14324969d00460bc40088583003e19ec33980a703620664912857f02b605741a98e9f07024bf2069c685018a1924b4e802305e219ec00c81c3138611640088681003e19cc05480e920a2034ccc696dd2b2e519c05d8d71136a15e459b982d05b615ec3de80e90bee57449c484bd02523ac41e8827724fe674c5ba89c91b5a415c8158fc70cd239122bdc01f004600640088b37305a5b7434280c50c925a7417886730f7a3f0409587f12d7d034e2bd80d3116e4ea2069c57b08b2004400f9051015203a434280c50c925a7401182f1138617dc2c1845b003251ec08393cb015617541eb84170f7e1f7c3f087db07a251dc95086f900ca039c0af8267305a64ecb6588030f06197c8fb8533136a034c0088023003e006442f886125a21b5440c8a11140e54d451047838022008c00f801913f21e0c158853301a6217c96888191422281c51093f9145d1e0e15890ab145a1544507457b803e004405485f7018a1924b4e84590b06008c22d801917165b1c4b5982d010215ec3c18d7092d717dc22c801f002202a45c590510ce60e0c37688fa8af703142fb8459003e00440548b8b2d8e3404074867b00321924b4e81c30b06008c22d982d010215ec3c1c107174a17543ee94768af7006400880810a66031422e845b003e02ec298872f0f161e0c32c8995133625ac4d0857b132d2e96342802305e2041c09a815d2a412e2e680845920a203a434280c50c925a7401182f10022007c3398019237a4ea42bc93cb166e105cc1683d10f7a45ca5bdc0271ec23c34a5f8f2295bb134c918850695732b7455c8b8b07d62dea56ecadd07ce2e9256ecadd07d22b4245ec3dd23710e561ec82e1085e231c46788bd26060e5432a4c31818e03346734c2f906a3d9a600c90d10e22fce08094ec97571f641f5842e96d3656c776436386c636da5a1c5d90c5a195448a88d1058e288c594d3fd08652c5e1b680ed2ad52c162ec862d0caa243443893c095b30dd49a04acb88062db2537d48b1ecd28c61af998a87e3201c1e198d486e7042c1b987cf238e0fc403d9714872b17f42fd839493fb62b48e0991a93bb15142f09939266517e62a283e912ea17ec2fc93fb0b62506a475c06931d2155c4754991a40a13e46814983882226424c0c8c7119e23b4981961e92fb0dfc8ed46d385421b4c39c496f82e2090c12890a092b3129425a85d4928f251c5d8874d1c71251e0578afb01664a6a493d3d3124e40641258fbe924f091c12990a0922703d4aba491180c20d1a459c5470a823002452ce070396413a43eccf91aaa079463f4849b28e43dc8ce8773232d1f3613094e88f671ecc87090eb0ec643b23d9c7b30eda1d9c87847b39cb2438a39cd18d0ed61dc48cc46d38ed21dcc8c846a39bfe363a29ad0dd0a691a861258e2c8ccf48e4737465391de090c933460b860e3b6a2d6ceed32de090478e456d8ada09341298f2c8adb3b5c1288ee6893b0afc5aa40f78bd6) (q (ReplayFast.packedGroup 6 0x621c01089e1029610e2010c387078610648848ff314160c1c3f49150803b1444010800f0a1a2c8400e802d031a0644902879d13a2044c3e782db06f20d5a00ec021001e14345908511240a1e7403b863712260514016832b003a1fa43ed87e500ee0a8c1af87c706460a84341818b0302003c0c6867d0322005c20b82db0eaa0b64a8f821f1fbe08fc401807f09524b3c8fd894d12a603f445a88d1066210b417f82e31fd63fa44aa8924803b00840078b21240a1e7431b835f0f8e01dc150818b0cea064437c93a50fc213e498f801d2d661284401962323f64b3c07e894d12a622d44688331085a0c0c17f901b279a28ca288c021001e143459081450c6e01dc0c5819114b238fc37c998927961e741c1925288734b2c52c952087eb28a403b802d031e06441eb83b507ea27ec4f2851107ba2754cc1898487eb063c0c88a2900ee0f5c1da802d087227641fa89b28873063c0c8807707ae0ed41f483df136110062008a28886f285c4f34405b2b21fa47584401831e062c03b8279065718dc03b86870cea0c942f885e50f7a0caa00ec6370c8e1a0c00e8675229e5da4a59432bb1222c6a192c6830cea197c192866085d7062c0c882eb1d110c9627e924e84f309e42bf81988547063c0c883b5115e2782016c683005a19d40748405064a00b4222844701d206640c7818b032206e67498fad02ba0bec740402d805a0dfc016832b03720c941e7818b031a086c03b80e903321a1c0c7800f0cea06440b1815d0a7e64ac37686f127de13e42818eb91f5a0b84334402d865603a40cc818b031a064401682a3032a2eda151c02d065606e4192898920420b841e7898e805b0cac0dc832501d2066421b802d13120a9c1928437037203a40c890b0805b1a0c0c7818b031a19d40c8819506c233547498fd71f86338439582e1054600b44d8432b864a0cac21b818b03220dd60ae8e90865727441ba8e5e8373004419286870d060084007801d0cea10e422181b913a20c94221818d03223a52192c0e90332063c0c88401076a19cc341818b0cea1974192857b0b0652247ec8249115641b2192c011031e06441da86870d06062c010800f003a063433a85a713621a042248a0b0372271c192832a8d03063c0c6948c8cbb03a40cc818f031619747d54673878e278232ec18f031603a40cc857f0cea1a0c202c8410e4d100607481990d06063c0c58675080215fc393884101d2066433a86830d0e19f400b865d078e278420197892d2225fc05782a71c2d100633980e903321a1c0c586750322110421e865d0df20f1c3de8a2913c265847a084050802258c4bf8a3d23862742339c687031619d40c88673087a1be43de84412b9d19ce07481990d06063c0c586750afe1c9ccce872a8cd3276c2ad89de8cbb03a40cc818f031606447ff9115210a3eac17c8241087a324a2d3c18f03220ed40c6910920d236bc81945838af603a40cc83c7031e06441da818b071e282c22491528af703a40cc83c7031e062c0c890691f620be483884492911027604e81988a1b18dc03b957485cb1f1c172445b919621c446392d1186a4e8ca15938688b319b4ada440b815635921e8c6132b0905ee85e9079048a4522069c87b30961ff2062c3d10331007e1f2958c80333a047d683091f79004606280110032034c00f817b081615ec03f845908b628044f780690a1a158487e8d5713861e04d1b450d88b2116c504845b0816116400f817b0af628040698011003201fcbc889ef00d21534286879d346e270a286cd571c061e244e182b11bad116e816817a88b311640698011003205ec2bd807f081628fc50288352f2111660698011003205ec2bd807f018a11642b08a051b36355c87e85571129116622d840b08b214342f49067141e52b4b5189d301ce0d8a286c50d081617841b48655121a21c40bd857b0b0627fc58b8c488b07287c20580d3002200640bd857b00fe11642c180693495160e0bd8a050af7031422c96bc8a1b007c4fc445b8816007c4fc85e107d662dc66e895110361cbc6ab93d90a6602ac76182e6886b176431683c3333505ee0bd840b81a625920bdc17b0c6e642c0bd86370bde007c9d494ad0cbe14cc4e186691c7a02ac4fc80d510ca233447f89d283ff124c6fb41a381da1d1a0bdca3702f6007c05389b5145a07fc2ee989f122a21a42ad80d9145a156c0ff85dd0c5a102c397929f0d96068c22c806500d2518c502440b945a068c22c8d5727b215e40558b5b1caa0194a3186f1133d07fe516817b014e283c2f0989f121a21c40d1801f08b227e450f96a306da039c6b18db720ce52b44e941a3946e17cc50285f301a6004400c807f02f601a42ac80a732a2363a0bdc01f13f2068c03b83c102f6007c0cc857b01a60314324858308b607fc4af8a192daa03b41b69669086a4e344e788cb01fa1f3c43885d5023a17cc0348a0083ff05ec06981a30782007c0cc857b081625840ff8a1a8817034c4b281a3078246b448a88d12a2907fe31685dd06da4de432a41a38d0219cc3939955003e066492181a31ace27e4c3283c513c5068e4d58783033105ee22c80110ce65a8c912815d0d0219cc39381992486531a06dc2531fa9008e20195a8803f03a445b80db255e1a04342817b003e204c011879b05ae4ea4378993b0c7a15e2011cd570f0a46f200fc17b0032) (ReplayFast.packedGroup 6 0x4600881b6887f004421f43fd80220ff2502c0112b811cb6008872c845f00441174a018022509a4ffc01126a520a6008882893f7004493849f980224c324fac0112b9127c600891e893df0044c6649e7802239320bfc01102fd2796008912893c70044b8249df80225d6a4edc0112ba927660088bb293ab0044ad0471b80221c6a38fc0110e3d274e008932693a30044a5a47d580221f524e7c01126f5237600888dc9393004488849c38022429a4dac011321d26ce00893f693630044d0f49ad80224c4a4d5c0112b5d2686008933a933f0044cc8499b802266f2429c01110a5265e008976e932b0044cb546db80221b6a4c7c01131052616008933e8e9700443a5497f802259124b7c01120c51c4e008871292d700446da46e980221ba20a9c01102a5132600884c892cf0044a43474f80221d3a4b2c011278d258600892ba929300444a44937802224da4afc01126290526008814892ab00448f5468980221a22012c011004923eeb3e92308aff091447d97d30afd254e33a984292a336747cd81d51f5d072e12981cb1bca07246dc41cb83c2072c81d485d90ba25440f181e51bcd25469c18ff09227244c7fb91672189244e489824d04a643aa489d01104a23f3247dc251048a408a477c0e929d12356413916e881303a420481989173469475f48b7916e47547fa48b786160c3c8064361949a0d841b5836f14d522be07494c7033122ae00885cd0b8e01640a991ff0049199e42897b515d1162e33388ab0622162a455cf55063a3b6a454c8ab11524c6a455ce6d1cde0be473246678cce39f244ac6a731a5204e4098ce11a6e0c1c69348139026337c679481385f20c4c69846878bee1ff231cc6452a8618e40748687280a05744094861813e02943a3481381d206644098ed71e422d7c1888ea4902703a40cc8813048221845af907690c309041888b5f1d35204e07481991db6399418a8fca8f0734449d88c8e8d0f1bf43379543034e140c27a85050c7203a474c8199079e0574c95967d034e1a1c29f4639aa8603a474c8639318e111c7e98ebf079e5e123a3c011273118e60d3850302ba18e2343c63d26ae2f62342c445070916b61eb80e9033216b4275ceed048e3c720dcc3091ea9069e0dc80e9079e069c0748199004e13ac7c980e90372694434246818cfe5a8c3de46738ce61a048808309228d1a1622284eb1ea205742759763062a39ea340c673062a0bec89146739d9a3abc17e8eba8cd302a42bc80931a96352232ec0e9079e10e20dcc3cf037115fe5e98715178d06e62bf815d037203a4a7084470886485475f457f81d206642bf84eb24bd169e2528e428b070c547de4375a1022f920dcc4eb0afe160c0dc844706e906e607481b90331160e07481990886497a2bfc0e92cfd10e6906809102b6058c75044018872100429d8545189510e62a385530ab6310a200cc570aa231121eacb5924f50b8e2d0819885b33a5c1248e8a80ff009c7bf402d8f961f3c20b401d805a27d403f83c10872007417189e105b2258c200857f12fe160c1ea945106be040ca85842f2526177c46787d90bfa280c9818a3d303a195c4068a0d2e3a14dc50a45838296063c0c883d707d642d451e457f88020b644b193cb080a0f5c1ea440182ba01fa16cc36d003a0b8c4f0807f078210e416c897f31722744c5e8bab14790b6617189e100fe0f0400e818d03220b64a5d89d1081a044c3e7835a85c701fc1e0801d0d0e1a0c33e8017070e0b8c4b185e1222e0db41ca897f13a219340a282a302265a9c4098a3d25be201c5fb934b25822874073862f0f7e453c5068e4309a2637a171c07f02320b8c4bf840102ba0f54202c1070c9a16042f596e520a24a8409a88d50fba2562171c3dd05c50f5603f83c1003a1a1c0c5867503221ef450e857f0a7d01fe343818b0cea06442c1807f13c20f544bf9117080a258a1eac58313c201fc07384390786169c4e894510f9e0a8c089896330b628f41b683d707a9169e1e1818b031a06441af82e1222a40cc7ec90fb106a1fc451e910d16ba07344b183831339101607a87bd2a4101fe0c58191080a01fa2c1c01d0b4e160cc2883d70d0e1a0c33e867512fe1f6432e8199079210c415296908cbb1a1c341867d0cea029c50690bb2d21169e2c1951f100661441eb86870d0619f433a921313a25a441af92cf12a623449a64583830228f22bfc35d25bd14460538198887310e400e802d13c214444bf8a330c9e1a1c341867d0cea0644b48857f078206044238a3d0eaa418439982f7224915fe0a5818f032251c451e90b5081e27442bdc35f101d1446519864f0d0e1a0c0c7818b0cfa19d40c8965905b2211cb48875507d21ccc892901d22f60bfc20695b713a110e600e86870d0619f433a8a332d220f0c1ed843928da258a21cd45107b60f0c1af82e12a5910061eb83d907b60f7c20093cb12cd100615189ac85c70b8ca2843f59dda3d141838f98865751d4c4f42eb844e0f1484242e3820628c216cc18f0322596451e401d803a28a2151c7d7031a0644209811306b50606406951e80ff062c0c8807e803b663c00e802080ff0bac7544021805a27d200ec40114520fd451e801d12fe28f41fa8a2900ee1004150802106da062c0c8843308b6039c7588a7b1d5100862008a2907ea28f400e8077005a062c0c889631a02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x617c4679303119621c41e088810bfa059c51181171ae22a7c064c5e127a20324a064d7188422ba4b8e8e389adb17a44a492169acf1f2ca4d4d63906a20b26abc077175a0a941e081169a971ab4afa94f312b11b7e33686de9a9320d43a692f082d320d49788169234e51143a691cc81cb03940124d3781f2160438989e700ba27ba016c5d3005a46c24e1c7d70c96042c00e99090bee0dec4e18835290a1d14a8692d5266e4b84b564d318d1a1adc0ec86d09a4f1c1c11d4a118d5619a20aac1551422434c1219086942309445084155a29a41ec12290be827b04f40aa47b38d5624a23bcc779204a0b9a39cc9b302ed1b4e3d986d30ede1ce2690c9d31c85347637687a29a1311c42834d058d22124c35a989299fb01dc6114cf3814e2a7a673c50d022647d407880f9011a47ec02e802499c3319c54f8cdf81ea4a7250cc08d12c1250e980892b2a19157603d86f1337e250c3fc855d236d08fe11f8a18941308fc5044439847e10e266ec23f1e11049e11f8126930708fc4c14929847e24a24a9c23f308119ee11f8952833319ec0cc43d5847e0f521fec3fd0331296e52d8198889b08fc22643ed847e0fb223ec47d033133569b48198992708fcc2440e981d20662647c23f2899190611f864096db08fc5b64c57847e44da625c23f3089311611f9210987708fc68e4c2d847e4d525f3c23f2ad12f6611f8e98836308fc0d849f1847e27c2119c23303312ede11f96e2824b08fc0924bb3ac0606625d2d59903312e2e11f911882ab08fc0aa4b87847e48ea5afc23f1d452d7611f930696b708fcb3f4b59847e677a5a6c23f2ee12cde11f920a939f273c0cc4b29847e618a590c23f34ad2c6e11f927a88af08fc22b44e989d2066258cc23f2d492c5e11f9236960308fca5e482b847e20aa57ed7e103312ba611f92fc95b308fcce74acb847e44c2561c23f323929ee11f94c294d708fcaa64a59847e5012527c23f3149293611f9200947f08fcb9a4a39847e59aa519c23f243d251611f8944946308fc9044a2f847e567a510c23f2a9d268611f93ce89ff08fc27f497d847e49924abc23f250d22be11f920e90cf08fc9064845847e481a409c23f23e11cae11f91a884eb09d40cc419b83360662394c23f244909de13b819884e309c40cc425d84ba0662130c2610331099e133819884df09bc0cc426384c60662051c0a30331097e12f819884b7096c0cc425584aa066212bc257033102860508198834308fc0d042d3847e0b4a16ac23f05a90b5e11f82d6846b08fc11a471d8e3a0662166c2cd03311c8e39181988e4f08fc395423b847e08ea0cec19d03311c8639081988cd308fc39343b7847e0eda053c0a71a0115fe1b38101215d10ee1af92c726dd10ae1f2957c883f0f24215411787c2045a204c2b116526882054c0a9184d029e054801d12ee309c4c880a717a6471c03299890a66663463790391761029ecc6863707c60d7c20483c3079231bc6338bf50332029cbf08c5101ce4b1c46388f9318610cca9a8b5305421f0cbe1440986be040ca098c6e81530e0441c80e90152584ca4781330212007420483cf32c2052caac89f90c2600c43949735077a22bcb3588450d0d102600e9613021204142e68381026600c40a4840910ce184c0d3816488130e0409996130062523c2fb89a102c603a489b8b1886eb0f1c5fa4373a4c20bc433886790f921bcc34340a99072210c054801d01ea03cc1c080e90bee05740ab815f06e6112c5e982d711e225840489455169a0dd4c7e9787244a255a1bac0e911e227e43948199134225f42bc822522160dd433440a9803a0e0441c884301d206642fb897702ce10ec22080a9083e59fc3e791c7226e102466c8a1d0e5247e44fc40a982be055c00e80f501e60e0407481990bee66a4054809f13f226d403798490afe191474c9053234a631c616457f81d206644578cf111de67349e7866f29e6204a054c38101d206642fb87291a3a02a4b9a88af0126578489b954d0f86174c2e285cb0af20894ad299ef2dae42ac128857e92ef2beca3d801d13aa4ab44bb80f301de2814cb249d593aa309a4fcc0a513f127564ea8afb08421f2c2fb864b274e4ae49e58823003a51ec0838a2f254204d41c1803132ca341c5104a2fa8f6023400e8107028a0574980815f12c218d402885d5344651cc16d8b010fd228c24eaca2f08422bf451c810728f6211c28680f301de2754cb291c7146528f600e8960932301dcb72905101ea10fc4c89952946f2454ccd88d1165128be57d8815084228bc519c01d28f6041c32688470bee01dc28680f301de0234502802532ca51ccd1187e90fc20b6c580989b318a28c66868d0906063482517d98708422054a3d93cb0c9a007442380770a1a66242f880f301de02345598a05004a659402e947306ee0d0c16d8b0113f6347c68683c3170e1cec5f3453b8a7625cc2d893fa945b041c32680512dbe05dc7f0802d3141053e0a7802494434ee4c514a1f93a61ff250ecca5143a090c1208ce4943b34341238cda943715b47918ed724fa091c7834a198072055c92d9428942f293c0358a749423092c82b4a0f9422283c8754a118486094484c4a0f84964172505c58b242a22a2171c0e905c524164488904941302440d88d1c940f057cbbc456d8ada3d8476e824f1e4506de3e7896b06b1) (q (ReplayFast.packedGroup 6 0x93c6864c0199ae329469e824919c92f2e53d8a31325d2e865e58c011742367a600c24f04a2368a5e5cddb1b5209346f74ba184a637425a6cb4d04bd2e76046805b0049054e0a983bc96ef5a8cc6d4b5f98ee31d43144b239a2e34643144b058f52317c3d046878416698a1cac3c3072914663e78686874b146426d413d874a04f257ccb0515f23bac582c31305f23d0a57cc2fd1db10e9e8a183a7139916a661a890910fe23ccae285a927c92b1e930952f32e125e66518cb305f232ba146c979051a0a5c78c4aa79d563d5a53bcbdd197529c61c1868694d3044c0704a278ff263443fb49df906a3bb24e1c1db1bb121462fb80fa87b703141ed4667818a106a1edcab90cce21441ed8007158d252657a80071839251e3f488f692370ce455348f79e923fb473e48c99a6633dc1838d5c91830db4af648ad8bee4a82217d0b7085e07947e1460b9eaa182c79a488181e62584cec89b4909f30049e8484d9ab61da46aa451d8c9214723e6c90511091f0669a8cf9060e357a1d0c3a12abd1d463d6992a8e6f18b4a0845a3867e0e1221bcab1000e2cd21cdc4371fc60e6c893445b81621064218d17d20060c1c88d442f83d642da210d17d20060c74763441fa2963bb21acc359201a3f6c1848e8a86b30d6488f83051d950e6e18e8eb286b30c1c18e8eac863f0d5c18f8c2086af15442a98c6a863f0d5c18f988b0ab6302218fc31f21490d5e6358c0731160c7e2ad85471821065e2a28c5c832b001c57d40c98192110c1c88027032e0b7c0cf8195073e0c7a0cac19f032a10e49ab8355993e32241828cac832b328c65d819516450b7e1c882df004e0d4e1e78b5a85bf0e4401380c9040a0de416f9143063f0c7c1d3819702b6058c00e83912cb629ec33786770cfe453c4ef87bd193e322418e8ccc863f328c6458305195d0b7e1cf8b5e81930e4401380c907220b76580866f0f99065e1cc925681930e4401388a9073e2d6a003c31f032e0f0400383dd05be18b42ec999b05ba03241c389c32f890c7e00383c1222e050c9848a6685bf001c88b80c902860f0418f82df19be299a18fd30917510b7616e8bb505bf001c0a183c126110b76003838702ce108420d80c9032e0f043ec88c1222e0b7ca8b8c3714cd0326003819701920b745e9814307ba0f0454c42dd82ce10840038387082a065c1ee80c905ba20d4cbf872f0e9a3a1c5e442dd81920f045bc990d17a90af618a942c854b0cdc4d64197800e050c1e0930900ee2eb20c4c15d026505060ae858a808f63241ab4007808e1b3c003413f806a53f439441178f9e042c1bd835502960314325880d081e5fe41ac86c530ba32a41a98cc8808f0324226813f008e03241e0814117a62de4c078116828320344b8971d0e5e23dc5e4413f808e031406483c117aa0fac3ec8431054a2de2023c0c91776011c20f80070782270c5c48bf507ce045e98485fd1445011e5fc83c1083e1f649ac8b88800f22040038047027e0e6c1f38117175104fe54b8117808e03141e085d90c5a5b645828a66808f032403b83c1008e29c45e595df16ee03fc07685dd018a0a949c6404780ee011c63580c5022e0db4beb88cb10e24f04631411780ee2a6a023d8bd008e059c03b8af9153601dc1e0836d085e116c075c0ed18c5011e03b8c6c800f220403b8117057a1d4400398bd2f55001e4408751057a045c0038077022e2a6a003c3c106da10bc4638c35314e232c43888c9115a5ce409f814101fe032403b85e9317a28ac5138c6d018a18ec16e958908b616ac3e287c101ce03ac09185a3008e1ed4003884d109e062418f819712361cdc5d64751822e0324226c077179d0af608b80c900ee2f3c03b81171536031403b811718d60db415e8421018a18ec2f483ed029601dc2c085430ea2211c3f4864b2ff2103c2268f21263a4784b2d475180ee3d5c7768379032a2d3a2a1c5e902ba485a08bc3c1022e0db45d580ff07360f5c1f38bb5101a358c6b380c502962ec431d864b06da178400e83c1057a5f5c9c688cf01ce4c0c6b682e70a861d445d341178c7603144a38aa1019229cc207864b0b0210842f48117089a299cbcd83e711d1251e1e083eb0fb210c4c1880c4922f48c43548726822f18ec0a580c5106a62f408b488194f2107c1cd83e717110e6e1e085e101fe0db4a8440c982ce10841e0832307c60d7c06480c50736220448b8947129262e496f8a77106a00743e597f70c2651a4afd4949922e0f0444080c9018a0d7c1f1950b25be177c5f683e302064a4c2fe842f119e4c0c32b8be3303a15445f24947922e220406480c506be040c1f183c1252617f41e08a2317e9245e1af810307c6662a440c35f02060f8ccc580c9018a107e03b8bf087370324062835f00ee0f0420f839b17562fc220fc0c9018a0d7c08183e333162fe208bc5e9003a192c5749481317e1d244a440c98842059c1e08d5705760f8c20f88c7186a617c0648ae9110217f45118117128e34fa08bc3c11aae0aec1f188810bfa288c08b8bb0819303246ab83e30576107c4638c3530be02ac4679303078222042fe87d90646059c511811731d6245c6308c6f08422e74ae3856523a60b4c20e8ba10aa2433a064cd5707c60aec20f88c7186a617c4679303119621c41e088810bfa1f646b88117019229a26b8cd5707c60aec20f88c7186a) (ReplayFast.packedGroup 6 0x69c2239543088a107a223c1a701d20dfc71b8fb8834f19140d3803faa8600fa0d3c6452a86069c2234479973a0882223c5ad089d069e0d3815b02ba058c22391b516361a9c340923128ae172ca6d4447aa860502220d7371a110b5e0f6862a85971dcc3b3895d2192091c7e8403f804600fc074823f9ae22dea01fc03f088a072e4208638807f008c92f80e8804700fc2208449088e03a442182cb004623a40e5883d047e648c8d885c10ba20b5c5ca8321191e089401897d0864346c42e881450c7a13449f6882113d90b5eb9f867b10c108fe32482d7298e5cfc33d863d09a20294c14852b1042170c245823f12cd0b5e16b8649011a5e24b959519303e016461d848b043e18f426893ed30fe209460084790a0d072e4748023059600fc224844701d2072c19082d10b9e0234bc4972b303e24a4245821f27da4624a6345cfa98e5cfc26898290df61cd2190c023007e111c07485cf05ad072e3748023059600fc2208449088e03a4c9193cb25c602dc3aa82d7175e63d43c9895103960c823aac44123621744c9188e905960b44494886127da19f4341875492530b444748023108600fc22380e9191e5cfc018803d255608945ca48e98f3a008c01f844701d223a427e94c691d35cfca634839811a027cb8846e980460b2c421803f0882112422380e930a256a41da8e4b2ece55643d88623102200e44bf80df0dd21cd43ce88392e225c9c422c09f004920e63ce916f1252531a39ac52b0a5a12243c487548dd30234b95981f0dd21e243ce992e8dd30b5c374821e8047111c0748b5b004603a404888130596192453d8b5b0296111c3229885108600fc5e5879d0e6a5e242df8a088e6b57dcb8845cf8f26531a165c83910820b2c421803f088e03a42e78575080236722e7c63d013e531cb1f83b70b7f331c64f825319690b2e421803f0882111c07487930c8a5cfc27e85bf059631ac0cb8dac8597648c3ac80e9108a1cd47b185cf05962b040598af0908b03a42ad8dac8b9f38cc1238e408b7f0304cf38860899355dc50284c889ff66044b042f38b7e173c4788c870a6100fe0748daf1b6a081c1799905088e11242208daf1b6a00fc17984ff03e603a442289a904964c7477f80e9049613746db88e905163e8c1879a53230936de23880e893530bcc07484471b5e6192422cdaf05e6499c07444ff841203a493380e930ca03a41258f8686a338146f6824b1b8d00fe01f82f380765cdc074403f9b6a07cc6d78441088e03a401f82f32e8e21144d442f381d2006c0748db503e611242208351007e36bc223974705e619c4580403f9b6a07cc1038441089203a4510803f09fe0d4490d80df31ba11c4ad980fa89ff36bc220844701d236dc27f83b49b6f11046d780e91b6a07cc98089a89b6b1a540744daf9b5e03a24ebd1bb13ae26ca4ecd1c513b21ff26d7d65b0cde2c02297c533080214bc1124aa5954a31ac2a98b409b5b3c4c7ae82471dc536a6142807c9b3b3b8c7bf82531eb92b2e56586289adb66044fc4c37897a1f7cc5149519ada635a350ce311c5e094c35041cb986e40dc0e58d9d12a207541258fa6972b2e546d4824b04a63ed26d4d095048e402a16cc2d91d9136766ce824b1b511a863508e309b4b009c7c34d05805e078c6824d9f9e36091c7754d9ba13a45b412390148b532d6c0a585a8958725fc28643ad96b6249a11aca7b075a026653d8ac3013208d26bac7011a69006e00d800d250135c63298d71049a090caa18ed49ae33c1c12395431dad100e2018faa9adb35b41258247200135b67d98253210d358e0188039026513fe27f867123491d4635385030ea1286ea638a1b0f262db62758f6693bb1cec4ee485392d64e3c0124403aa8605c2011d57925c6051407488530806008c4eb8b6c99ef079467b4d5f87ca10cc46388cf25a24c0caa292ce9abb0aecc154d5b9ece3e4c1298eec9a1f024411c4c098f765b92500c3eb258e231cc6145b384f233c42d9409b8136568c13c48e786ce4d42414d53511ce4b4a2d9c645012208e41db866f18122c0466d45a982ca00e451f4537ae3a188c41a874d2f6214a4c80882882df132c29b83e7016a16a40b797750b665cb23e9c4112b051b6e72485810bce4794bbf87d314021b6c6874d578c5e6692396da1108650ee6089840d26c60eec1dc805105d21cb240cc0ff07d610cc9ae88c71196182496888713462206269ec1d330cd0a360d4828c9a0b1d9c682413f8d0e04fa0dbce5f036d287e00e8a1e887310e413046818cde1a0223ec2cd08f92fce01d91548abb44ec13c4329870615720ebc1d706510f561ea82768e3f17745f942a385461c7a5c3c687170d30863d88c20973b06345ce42338e3a08ca66eccdd04b52c6e58d82769a6b08e40744d33867a54c268dc1910f5a1a22155c54d05553466122950699f3074cc344b6f803a2dba4fac2172ac920a641489f493b3172c4ec49fd816a1cec4fe4cef85765eba672c3df100e0db407683c317ed335e20e9454997700740a299e12a96279a644c0e70a1931de6528c770486092c68d4c779a1a091469e4c5f98be38e2630c6ef040e63b42614c5fa1125a2a0aac0b102a9317624984991b86091c6d24c37a25a30dc7d7825320e930de123824b1fd530861d98e829823302466d8cef04a23392604cc09049a094c68d4c099a7a))) (q (ReplayFast.packedGroup 6 0x450c1cf925e845f0d7cb3d41f1841a28ca0ccc6b503310766c4d94a68333125c34899bb1ff905ae4b5835a825f0074928812e827b0e641cf813c82ab00743dc87bb1a421234344413b87ae180c5ba40d38316063c13c40a789fa61da008c1550c6e47dc6809989331a007405381d902d6004409d8009002a01bc038805523fa3d4c06987cf0fbe43cc59a8373156e21ec34a924122de43440cc8b7481a7663431b91f7003a029c0b58011027601bc7a98d01331247f402a807100ae0764b9581550be2191c142861d190a2b84298916f247a034c59a413b803a05546b1813b02922584614416b803a055468085f10c8e16a409992f902762202008c01d03b2055431b91f7331a01dc008814b0836108c16d806f00ea0522008c077003a07640aa8d01331217c4cc68647185204ec4b0801100aa47f4211841d21e608bc0b588810a2213f44d08c76827700740ec809d013e08bc09d41d982aa17c4cc681450a1a4f24a3999e1145a28620aac2f3331a0e0c1bd8d010fd218dc8fb80a702aa60e41ae99890a660a6c16a81d905522f540d583e106ca231c46588b111320cb418382e103e2113c366983702750aa6adb873307d24e6c21685b1118e233447692d1126a56b4157979483b318dc8fb838306f634043f4801d331a5b94053815530720a6c16a82f30fc20adc3f885f100ee191c4de8ba9176a27045bc87b70f8e0f941b288c705b64b446e88d0d218a35bc40e911303b21a54aa18925205d0a6e179998d07060dec680863723ee00740aa87e1056e1fc4cc485f100ee191c1e483c3013a113c14d82a91711113e31b8077013a0bcccc6838306f634048fb801d0fc20adc3f899890be2191c5fc82a98296144457e82db014604a44b083f9055209742ea878319ad0a6e31b807702aa0f2404e83c305e666341c1837b1a0247dc00e80a730721f8415b87f106ba66242f886470e660fa414d8bbb0a222bf416d80a3025225841fc82a9248217548b78d1e85371ccc97281ab103e22ec4a6894f015622d4451947b065a0a6c20e9671089d0bcecc6838306f634043f496e50c6e47dc0538155163e2d5c5a58b150f8e0f9497295b712960f241e186d5164e144457e8b4501ce25cca9a8b472d662cf216ac07705b6432a0aac63723ee029c1c18b351c3634043f0801d02aa0ade2f8863700ee191c0968031135205920aacd0133120e0c8fe87f107f21a5404e801d007617c44b2896f0c6e47dc68087e10706662432398b3055205542ea42a9802a122c928857282ab1ba4a958c74827718dc8fb80a71a0201dcc3b82f30b5204ec1c187f105aa1a544898ba10b6607ac15b82a8827700742f8998d00ee191ca39813302764be407981091102052404881548b531f84a3b42f38c6e47dcc3b801d132266242f8998d00ee61742d4803b0d0e1a54394813f0f8601bc8b785d3291e15cc0a4896129520554bd282f28b5318dc03b85a904f108be31b91f70be201dc8e387cf2e5608bc04e809130ee04fcc2e8278845f18dc00e91c7253a03bc1bd87cf021636dc4c891f71a0266242f8864712c20044440822f09fe015cb29861d0ae614c446a923d31a64a620aac41d30ba335c0aa49fd8ba247d2129cf591eda094c76f48b39166304c2ac8bfc81f318ec00480f91b350ffe1ff89fc887f5b94828843f32a536de079929c9b5f22ac06e93469b57058c0519931228522ae4068411268e22acc914d9b82ca566c0a44d71806a5bca6acc83532fd321e01d8c8e9677366c643824b04a63eea59ccb3b0aa22ce26a2c5f71652698c09a4d3d887a4e5a697c4f9007a5d12696c3c9313134262ec8d5e992f07647694c959fea1e747ff4c87a106366a63cc79b0f3a1fe2487c55101b2219448794f8859f18b41674c3b9dce05740644c1ba0263ea40ec8daa98031fdcc5787f897973fe45984b7b803a274c1bd8a26969303b4a804b2580462b62061cc1d17b6030c57344eb840a13aa50dd4ff080e1ffa50bca1b142d2be66018af187862f8a568c3c314f123ce560855c8a2b23cc28a4ac18e0e1bec13c4a1bafce2c92227d9e515a1112e2278023089528262f4802d1a6d27b6028802493531884142814892bb042c36d909e8b1f1f3c1bd810b0bee18b42ec91b312161b542c790e50b2124a649482670b8a16e462b4951b4a6099a494c267040a183c0cf86211652059247dc27b009634f2474c68d0d6e3462422c47104e11ba637484710dd21604288947c90870274012483d907a0b041628c1a907b2cbc1638b488f07188430f85850b0e0eec1de840d05e11d5664b8d59061234ba39acd45192a0c2469646e98b8616e439a86e91c76099c81a84c48e6b00ec2c085870b86171c2dc80fb0e6a01ec8ed820d09891cd62c08587007603ec0c585c30b721a54ca4809d00e22582374c6e90e6a09c4310860f02c91cd6c008cc88dd3062c2c385b90a2200ec34a8b010d4a5d5c422460b98f209143c144eb84121ffa224c0231ecd10f611680df0df1069e57c860a807f10f40d3803f088611247b380392e8a550c27580e8888f369c1238dc6887b069c01f8443087a1914ba381a7007e110c07498770c8a0a84aa18a1a807f111c322803e888f111c0ae954329be03a2223c645088d18ae2a88b4e8b9f0ce4b3345adafea2f3a223c0e9088e550c7dc815b02c646d447d8b1a888f) (q (ReplayFast.packedGroup 6 0x18ec03b8bad027a0a3c78543f1878252ec1f88bcd2a4659ec5dd82bb01890fc61e094bb0bd25ad496d92dd0a8a155c5e38bc928ca2f121c7c145003a01dc1e08a9b14e60f9423292bf07e24b7c46785fb14f22a5c98186570a8a154454a874b152108be00f822f118211fa117d983081a450c138822e86df689c5ed435981662772190d4f915210c7e1b58a5c845f660c206831f008a450c166822e863f660c206914302260c7c2c38d7301462e748fa431f8f9e044c326801f05aa47d418f9857045d0c7e2f999fd294108be00f836f14ba0db459a422589e2245a0d5c835008905ce2e885c72f6614c2022c077108e01143e99143003a045e8fa80a3013a26ca04bce231c4e1d847124045808a01dc423809715d20074051822e812f045c022817502e6044c2e885c700ee211c3e5864d003a0b5441981ab018a29a4112864d0a4215dcab8863d302218a404b84ed0e8e00cc4b64225844a08be04689b2844b01dc42387cb106603143ad80a50a4a273411283590fd23ae2112c01f05aa35c40cd80351b1e0d843428a1721fe44d41c7907283571f2c419801d128a08940d584c8844b450c5b59658835702946d54117808a05d408685d10b8201dc42387cb003e00740d58833022e1004117863d2286029445541178a66007416a80770642132411281172b4d08be2e3864d087106ae2998077108e188c4108ae90a521444200411780f262aa022c117008a01dc423801f2362104c4138cfd063e30741548bc0822f01dc42381450f96193431d8e432362208c31a404580ee211c00f83c1008a2a6c1b693c500ee2a6c63185dd01da232c438953b25721132022c077108e4d1c0a2801f0782246408b836d0bc20cac0224117953e299c54b8a73056608ba022c36d17ea16cc5e9401f8356001c16a80770b26011400f884713aa12a457b85d9000e01dc57b83c1058e045c19544a981ce001c03b8af7095262ec2d444a9800e01dc57b85d907822b341af832a803f001c2c9804505aa20d425480e7000e01dc00f85a90f6a24c457b44a9a53a007a196c91511a24d64562401f800e2bfc003807707822bdc00f8acc808b01140ae88350bee51ec08393cb115a4a741964045803a041c9e582d500ee211c4ea9347104e450c13b804509520e4436944a9820e15dc2bc944f29522584c084045820e01dc4239347228609dc9e58827104618cc3e5801d0bee51ec32682d524f20b6cb2b86d309fe49d40228135302226e425485750baa161c4ed4045892209dc00e947b020e0514326811902c203bc079812d0c6a2814ca485d50cb202346a780bf1aa2011466d8c7519da345a27fc01d28f61fa4456808d09fd164e00382d500ee164c42389d50c064f2c0839347104e450c13b86390fd2057445646398f9649d453892531389180e003859313aa01dc42383c115ea2bdc07a9051058e045c19599070bbe18bc576846915dd045e003807715ee0f041b5835f15622b34bf98117158a2bb456d898d2a2d164e00388350b262bd457f80f50c064a745664603800e01dc57b83c106be0f9423292dd119e2bbc981981d31d22bb22c9d3cb020e0abc3678bcd0b260d7c06283970732009c15d86031ea21e4c790460385760e0c3f48d4505a65d322c9d3cb106a105a170cc490aa208c20d5c077184606ac573815d05c230ac2c98c030c064a745e04603a9ce08c460e8551303a302a2c9cc2b00ee308c2ab95f130462422170c835015201dc611855b03560574573929d17820b8460e96e520a21fa4563884511510b864a08b9683570abc60e81ab253a18cc1708c2a83570abc60e85f728f6041c9e58bc1035630ac17092ed065b04d41c1801d082e0e5c4cb42e1a8f602ac03b8c23003a03bc0798a05172e20fc60a41ab855e30749e583d70bee041c03b8c2305aa20d43e593a7104e2e5c5ed831f05c2535c484890b11621b540d587fd0b264bb20d5c35d07060cb40d58b3482430db409045f19bc6582c6d045b38bc20e522d4c37b0a31160e39582388ae72e145c98c2517ad0c266578c8b0612333a0dccf35037239ba29fc0152b2a0532271c39f19b90c16271853f22460c14766453f863a0c1c75744e3a02e3a341848fdc857b0af47c8446587824a5a118d8f10bfa08c221cc15b02c6027421c43a1818a03a416a801d05de0bb407083a10ce219e433f87b1002a2654232959502ed119617787af2fed10e6288980c85ab1f9416a4365940a279a16ac7f105a90c4e0ae88f685ab0c4c16a8271034d0c4e3f2845502ba0b543f8853e85e7052c31e89e285ab1f941b28445079e4d5c16a8cdd02ba0c4c21c42d586ca0b54011844501d21f9422a82f2889f4b7496f8c48885b2a040038a46828309c40a0440580ba1afc28f848e86cb1fc41b2815d0fca162a09bc137021603821b2c36504e10dbe1b7836b15050d961b287f10fbe1fbc3f29143073e0e5c6b3987f080a1f943f88b190281101662b82f286270c4c69c8cf506223262189c40506260c746484405991a0c54671437380260054c88823a86cb1fc43f2814104e21a9403b966d03410bce0ae8e930b063a0216ac4450f1a18e2036c52702f900ae346876f0d6e012c01584971a62247448f89211122235c42d963508c61194036810109c64a9a15bd98f2c450abe07a8404855318b42ec884f150506de1bd81b68537) (ReplayFast.packedGroup 6 0x1c10581f502ba071416a801934a60b74238942d004e3694c828eff1f223ddc35b868e80330114003801f03ea096c105801905aa0de40628b75082a3dac7928f0f1df23db447d8d8a80ef1924a6e406184f6384a00fc15d00c203140758277000e006400f87e906f201dc5ba8e73063a3dc203bc04500320b5420c8827024d007e0308277008a058c28880070146031403b93570032007c16a821b0446162c50594610f5a65143ed810f33fa0cbc53b89590d0251acbac8821024f20d44e2812681d70184062806104c201dc16a8ee500c209dc773868d008a3b5c3b78007003e028c76a851102c6056c37b80eb0282162c3d6832f1dbe109c13e8b968283327c651833904020bb417780e11afa1f843f9867f0f62031c2ea946b0a463842075cee51dae071410e8ed30d6e33e442584912876384203bc94711510186022815d00c2251c022815d00c203ac64f8ca300ee450c0a58019072e0e7c14d83a31dbe3b5492d816304fa0f5448b973b323e08e2030d1431152162c0b1806081d705744a38077048205748a1839f0fd203aa03bc15d008a3b5c7358311063a3c843f48f30800f006421b8077000e011416a887500ee001c02282d5324248d4c27972f16ee0024ba4407780ee001c0a04077800e01148a1815d02c61a542c588a900c30e7c14d967d0ea20f52003c045003e1fa434287e1000e450c0a5869500ee06a4030925f2cfa0c4c1d1966124b63322030d14302960e7c1cc8a7b00c223dc1ad85cd074d01de02280070d2a01dc7788ed3049e090477f86451ddd01de00391430296007c3f485a3123601840cc8ccf061232bc59483071945018630f8ccd195a0efc1838c45193d001e03080770432211c325801f06ba011400c822f000e16040cc8ef0800f0f041368195052a001c541429595ce59ec522426d80ee0f044a4826d15ce59ec57b426d81da001c39b8cfc84732afc0038b90845f006411782190032049a030c21900320184093822f886e0b0c70d4061843201dc423864b04ee007c3f987e10d0a1fa402282d51e563cb435b868d04e23cc465483232e9a3b5c19d925d063a360c735828500c10866022801905aa20d410c83db0cce3dac77c8f2503a610da10cc01f0fe61f8434287e90032168c1a2891b043206642e486190c364fd46678caf17ba0c1c1df825b194508661ed8cb883331fcc889419580ee10b20bccf4d1dc60c4473b4127832a309a075cf1b063a39a2064c1cd293901161c8804505a501860b082192bce169c2cf4045b0ba1e4c02280610fd2057416f8c3b1cf60c747c8406182ba0b7c61d8f51062239ea022d85d0f3a1e243c98045003e0b54238903503e60814630815d01923e3c7b68ec11dfe5d4414a8a62808b450c1cb815d008a018406495fd0fd20c12030c69534a6081416f8672808b1e4c1364019803e011403080eb070a1fa41c7914302f20e5c00c8793040a057416f830480330e3c8a18179073a0e641cb8061003e03ac1c281c50fd21fcc3f08045106a0514326801d05aa05740b193dd045e006401d8687160211c4093866d0cde027c4c280251366279c3ae805d0f4617542778ca50c161d5439a82451646347c0cc8b5e845f550c47b4179871e051400e817932461744088823915b20b64430822e85b329ec5c594b0845f05140bc85d105aa018400f80eb070a08e410887f3071e2b642638205008a1e4c150822f0fd20d7403b83c12922057416f82d906663b0461e42d985b2402c18e919287db299c5cd8b79172e2ad45da4239b246007411c808d0e8d08e60a2817902221744c91838f008a002c05f83ed284a08e40528cc887db011403080eb324605140bc8111001602fc1c787e90a3615840ae957707da058c9b043edb246321c47b438f81d6011441a80c50146105c00e809d0e8d08be03087e90a8506ae2f0932a81d7007c0228061258a06ac3f4883506ba01dc2a1838f0ae62a6c1178cfd00ce0b04075872c871f4b148a18511003e01840d58113028a0d741c783d702f10e3e1e0844f1506307443c82ce86671544300967b189108be03b8b4e83570de4030413d81e24a52056c6f719f1018616a801f008a01dc117813d066602b40308113028a0f040bc83d715362a0c96f8a9680c3450c3e781130c9a17a472192990f7201840d5959523e906ae3e7974b0226007428886db02ba515cb5140ad827a044c0d587cf066619340568e4305aa17a494c87b9008a450c13b863b028a47d431a97590e060e3c28f83910f450e3e030959486df63ec6034061802a0184b7c40ad866606ac056807719fa318c03b8c6d19ca2fc2056c333228609dc0d5813d022608bc0a282d5078205e41eb8f4f1ea20dbc60e8c6917522fb496d838f25ba0ac40568557038a50821b7cf4f1ea246cc95492df12121edc4fb8c2b13e64b44492836e871f640c96f85fb18d229545a54333a58a04f60d5813d1856007c022822f027a2a0c19993050c7617a42c0864d018a0fb4bcd8edb263a3c2c3c982411e410cce03b8c23178253ac60e413d845e06ac022801f05aa04f4550807718da2f5419994eb18d10cce03b8c6d0b662fe406281010bc20f0488782bb1f3e233cb348c412606039c8d59724827b0e3c326807707820fc42db8bcf018a04041f287c7221e4afc46388cb100622c496888710666207438f8c630b02)))) (q (q (ReplayFast.packedGroup 6 0xc070879d02f6006c3fb85c50b96024c31e809f076e249a049c0030fee1f243e78bf32e8a249a00dc17b01c21e74998878b0bde17cc00d809f011a024cc67401b8b7616e400d80030c2a0edca63401b800617cc2f785bb0b72038463c817b0f3a5b04998878b044a586c940801b0ae200e4758823b2cb60564b2a994e8477000c4934225800603843ce8813124d05ee00180c50fe21bb45198d5a82bb000ca634159866e0ea417a867f04750386001856c818b000c376801d146608b421e80c50fbe1fbc3cc8cf104f2304407080030122055c0af88811c7d038600186d90dc202444f886ed146608b401c801d087a009437586f906e60ec48a793a509e6061a062c0030dda28cc062928d16261f3c69e40c580061bb4519822d00720314001843d045a34f4aa380fa818b000c1168039087a543407d40618a7a213a026ce1700c23852024c42f0be1000e001815d0099000e0ae8002801b137423b400382f609c40014007892e426a001c17b0722001c776800d02b2001c0018f1c801b001c7994003844a05ec0708277018a00340038d9916d2602402499451ee60c8c19c827d1e0a3e4c34c94c9110a226c0019664844b03148a1800704e257e20bdd143018b05740038e7f04b60314d29822504b627a4073814b000e05ec44a98c7236a2c6c64d87ab24b5096e073800702f6550c20f422581ce0314003863b044a1694238841e844b039c12d83cf018a2c84b51863b0b02052c003817b19a608920bdc17b0189096e00380c534a62da20bdc00702b21682026c0e902b2001c2d0954304b657e2006c15d000e013400695f8809b00340ac800704e266dcaa1817b04e2550ccdb9a5304ca0c5414a826d336e013214ac2712a8666dcd298265062a001c0ae8ece84db09c4aa199b734a6099418a8159000e09140ae8e9c84cb056400390a32342091487c400db0260034074825b8886056400382419e3a0904776400d800e003412d826519a2334c018826d067a0de43f68da884db001cc09800d04b6099477681591e3a0e14ca28211018a09061208f3284cb001cc09815d16d10986018808d13d9096e003815d3026107a11cd2e924e507c60f8919d23361d94877415984c20d4c0ac8239228505660ae9a5306a6450c1cf8158847308e41cf831284730b7406241ffaf7a1d3c8f941f1a33e43d43b0876f21ed076686192ef2191068633a86830e4a034a0cfc3c9184d0626957801082c70f2460e4161813a1c4c6cd4133804600fc27e866281631c04334404787ae2dd440694ae805740146c7400d8056001c00699f102160dec9c887cf016204cc2fb91c720a212dc01b92e12e26011a006c0b1026600acca283cf018a0b4c930800d2e5e0e7ca97801b02c61d4492f41298c261eaca03402b816204cc0b081290fd60decb9780090d5e068413b984b309e099491a835d16ee19e40e087b5000e3e4c7c68f7b13323ccc6cc802b1e0905860ae8159800e2da2094c189016204ccc258007154d02c605880e90266001c1c087f9146664b43e4950d117203a400387f914663f4a058c0072a1a04cc05880c501c22ca411c868703e2524c51340e182ba001c20f40b1800e543409985f72286067c094815905de52e49ab80e105da19c433c867f0f9200345bd8161329602c432689f482c304cc2fb864b0742175425586f282b304a40cf8007073504a60cf800712863f4c0038943033e54340998129144e1f2ccc2883682531f8c09480071286067ca8685f711921f0435e85f70252001c4a1819f0f82543446485d501e603bc0ac8161003a096ca3d9985140a18d40ff81d884b7001c20a8b750861067e099819e8473001cc9684510ff102c6003950d083202c422d8943084104de20285d4826717dc003838302ba04cc3fc93770272083c75f413382ba0e0c0998007026e2e1c0ae83830bee13545638e90826f0574a3f801d00ea052409b9701108504de062815d070617dc09b422fa32a463c3b790e8842b20b430987cb0faa51a4cbf9a15042a23cc3c293bb0d661444a484215905a2024cc7818b0faa24dc35793bb0a22099caf541ff931e5742036c06d0ba9072e0e58d8f22ea125c8bc41cb839637d424c9176839712540ff414195062b9c5e08c23238630aa00cc00700320244616863d02ca186c31081b0803330b426e80910046001c0ab814105a628c41038211042a072c117879318f6140c27e80191996330c6588cbd193e341465f4019a4fa13f431e8023000e0064a5b99ff108d08be0488007004605041698207185a58fc2df81b08433219c56541cb85a6084410381fd185a18f492b83a9075e1914b2385bf1499050600386452d2a19146168007028206e604881b0833333c460881b0828305046544195a0b6092c861415b84863722093c0eb141e0944125876d20b503ae075877112f503ae8ae876f2185008e0938091004603a40038d750ada00ec0758d348283331c1288cb4824f008c0748007047d03ae3378728808b18f49b340278f1a1df4bd6871a803349f41d9925a800f057400384450396001c222802301d200642c588a924be59e43d699b30b0e197200cda530032138c01380ea803f1ee494a4007803e0574003804534a6006427180272a8603ae15e931c808b09c400f40198372006473e82fb1e85006617e83151cd9001e00f9543003e) (q (ReplayFast.packedGroup 6 0x30e00e899b0be616f441a87cb331e1fe406182150e421c8cbc9877f0e3a1f544af89ff0c4609b4bdf90ad062908562f98835331e1444af540c3804600744cd88350ff20d742fb85e90f961e541668215144e0f5c20980c289df17a43f687bd08fa19a2265c0230be617a4a488835075e460457c83b108c2302a1d8c02318390dfe0118bc086c3008c1b0430987d61f6421942e380460e12168c0232cc50a5630c86d90a161bca127c023175a004453340c381862a0a11fc0230829076626595d281d31b5c18d93f881b71f2c325830913c900fe17e80da8047008c074803f018a03a401f864506e5036e0ec80db049e13ba06dc0db2ee507661cd80db21e900fe01f8db4826738dc0bd403f81d20a540ec803f026624a407486470c6e08d401182e2807f03a401f823f0e5623ba11fc03f02be0b4401180e9047e052c4948cd30b421aac5db403f804603a411f814b0076059431e803f147e16820ecc37f0761000e00181d88ea3000c6f4421580060852093c003024d1d2e0018b0c81d7000c0754199800606620cac0030329068600181a082c3000c0b040f9800603e239bc00330dd034e00180d28597000c165443d800610f239ac00311e5163e001858e8e53000c64a472580062b0221fc003087d1c7e0018d9a8e37000c91343b980060ee2384c0031b391c0e0018d6c8b7f000c2df46f9800631da1a8c00306a11bce0018b3a8137000c04d46db80062cca36cc0031729054e00181528dab000c4fc46d180062e8a367c0031c950606001818085d7000c175454980061522366c00314dd13ee00184fa8d93000c45b46b38006296a350c0032ecd11f6001847c8d23000cc79468f80063352344c0031add09fe001827e8d0f000c728468580064d3a341c00331111636001858c8cfb000c5d9467380063b12335c003160519a60018aa28ccf000c4d746638006256a32ec003114d195e0018d7889d3000c274465380065f7a31cc0031d6918d6001951e8c37000c52744238006108a30cc0030d4118560018e3e8c17000cb6b4603800655d2300c0032c9117c600196768b9b000c7db455d800615722e5c0032b51171600195568b77000c4b345b980064b2a2dbc00312a9169e0018fa08b4b000c82045a380063fda2cfc00322c5164e001915a8ae7000c860456d80063d6a2b0c0032079150e00191588a7b000c8b0452980064322292c0031be1148e00191688a43000c8b844ff80063d8a278c003208513be0018ffe89db000c7d844e380063b7226ac0031b4513260018fe484f3000c13c44b7800639c2255c0031e6d12a60018d3a891b000c7ac4465800632d222dc003196d059600181648777000c1dd445380064572228c0031bd9113e00190c4889b000c7b2444b800640a2224c0031f89111600190c28887000c81f443980063fd221bc0031bd510c60018db2885f000c791442d80063622213c003225510860018f46880b000c6e843bd80060ef21dac0030769100e001907c8803000c78643f18006408a1edc00320fd0f560019084879f000c82a43c7800636fa1e0c0031c390efe00190b2876f000c6f043b18006112a1d7c00322c90eb6001916a874f000c82243a3800644ca1d0c0031be50e7e0019114873b000c729439b800643321ccc00322a508fe00180e9047e0e5c1cc839b00463ffc7d590cd24fa093e1278270873703a41cc82958d2a0dfc14a4399800608fc0748449072f0f1c5f843818006100a1bac003075908fe01180031ece0e64001803f01d20dd493e823e86eb0f1c93e83970a8a156c2ab84f517d22f8c1c0837487330e640018d5b01d10e6601d801d01d21ca453581b30cde19c44e843978006550c27e8dac8723156cb46415b8722056c6ed4391849609446de438f91a646aa049c61b0125036e12880da87031e04335437380062db21a9c00322ba424c12390088677000c7ae4333800636b2197c00309fa09e218ac0032a410c4e001823e8623103ca2e4309891a175402f86c8860f1e24cbe430586ce4bca17ec00329bd0bee17d82fd092a372c1218ddc85fb437c121909085f743a4121909685eb20243e842ef800630ba176c0031ff645848b4958b1be10b7e0018ef685bb000c13c8709000609e4069874d11e60304aca84110012275a16cc0031ecd0b564b097008587000c4c142bd80a265d405f429b828e0092000c69100010a56001802308a509f6519825c84e3000c7b040278006009c510864530ee296466c8a1d09ea1bf450340278006009c51094de804f000c51086a70c8a336450e82950e4e09f433c867d0fb61f9c013809f04e1009e33e86792f02009a14ac6fd0dfe281a13ec0031442191450e8cd90d4e1c9c27a8a070f5609de00e868884e31c4cc63426d8efe572c2b842658006403c8b28247212d096eb088b390aae2d02129c0031ebd000635b80010da108b6001803b0e5219bc687823e844b000c7b28f9104a23cc20bdc0030ca505c60018fb882b3000c0b840c58006356a00dc0030ada000c00d822d018a007401c815d01222d6cb2d8a7b10265d140a5866f02be276200dc01b10820b4c1bc883500060564a908003298e3d9476e965b063a19fc8d28e7082b3000c1e48d2d17822e5c61583fb04a6531c1d495208037000c00d817b0f3e6214493409987020e0c16940938c2a18840a580988037) (ReplayFast.packedGroup 6 0x2e6a008c023054a00445448083102a4b145e282f507d9020e01182a517c60f7c403808300222a241848af1222e2fdc6448aec8107008c57c8023010620540ba408381060a841529453187a0dbc31d8af1105e2f8c5768145055e059454480e702410dbe5f182a528a630f404182a107be10d461c408380460a94578801d102a0dbc041838d070a30e431d848d0832544c0b28a09013a0244189438d854a0f941ef8bb881070dbc1529453187a2bc41c6835d1756020c61c838507ae0f7ccc18ad28107008c1529453187a0d745d583790cae00742f480f905b210bc22d87e90fe2020c94a95b304a610b491a81eb062a2aac19b897e871b0dbc1528af108420db45444385854a514c61e8af10c5a0a94c818a8886df008c1528af1003a20542fb836f253a0dec3e7810b293236dc07a80ef0c02119433485d5050a1bb436f8519091e48544ed964086df0a9440a8355279647bc24643558046105a184c36d05490bd6972928f11fd0bae076836d0e590a960118c02854730f41518bc5054a4b1457642a5987e2e6ca65947112120f246ab82ea85470a941518aec854b0d7c1528a890bc25f146af42ef987a2f141af82a315da0a9454485e11abe0ac45cd42a5855e0a92136c62d04d90a8e1af8167258e2eac1518909079246cc28896e718710af661e82bd330e2bb45cd990d21760f24175c51118650af661e8a89258a0db42f08aed07d603fc091c309316a30c409142a5987218b41368b9a85472bb48e18a8884db0fa42ec91b3056228da12fd47b289e180c05b8960847b532cbe741c18146210a0bfc02330b905d642382d882df0514326943d2dc209ca0b4c14b2f1504be11b82788253346c2db4117867249340e040e5a09e125c82340db80462cd204ccf911e363cc478180ad1f1501b60118c0080c305140bf404782920392013c83500da1d340138d6b09dd009e011806d0e9a20d403087cb004e1bb4a1f801d0c96011c23e87d516ca105408b81750baa52842934047808e20d404c406d80c220d43e580270dda1fdc023801d12e234fc7a587a1101257ccc6380db00da0266320838080db184c0b040278046011c00e8061106a663c04c8027070a01b40b481291ab234fc3d087a71012441428889cf090a12242b841298046018441a87cb003a0264013838500da1fdc94180470e8a04bcaf98023008e02640138385106a4a0c03087cb003a01b43fb8745025e05a43a687490faa5ef468d82a3194e1ee4094825f047a552c5b441298fee04a41cd83ad07aa0e9c13d81d3162905a64158380825f1cd458b86b280db20d43f586e1054a2722013c099008e018441a87cb003a009c4d887f7135a1d34370877b00da2722013c099008e20d43f580271a7e1e8431388090b72631a013c16901321fac0238061106a663c00e816f01de03cc01382790122255c288812f2bd5009e3e588350fd6457c3a687490c9657cc013877f25fe257c391873d100262c4a1180132b46281a0b7c7450e9205a404c87eb008e018441a87cb331e05bcaf98d1b16d105be3a6864b003a1ea439a8279286e052c04889570a220ea4b80857101460d549289741004905a604c87eb00c220d43e5803b19390266023801d00c220d43e5864b290a1fec49b899b133e1dec2c2867f0f561eb429b97a911521cd413c814b02be255c288982080db2dbc1d482790d2a19f2023c835008e4a0c03084df0f9600744d587f700da0262094c0c118be386418082ff1c1e613c708406d906a137c3e587ff06f61fdc32581130826469c9788d49054609cc30f806d0f161ab415e84c2813320d416c84ef2e3a184c313880902520594bc2898a808f20d416c801d00c2011c13688350f9626ac3ff838301320bac0b4851102dd0bae011883500c21f2c00e89ab0ffe011c1c187f731da613c357825514365a8c5bb98d326fe19e417a8299829616da136c0230f965c7429b874d0c3e20346ac841533a601dca3d416f80462cd4cc783c3168a2d3c58a8b47164e05bc6b58ab08327008c1b7855110dd05a600e8061106a1f2c4d587f70ffe011c32583830532030c4ef82ff062e0734af2952f1cf1030e76982ff062e3bcca978e66808f008c41a80610f9600744d587ff331e0e1416682d9079262646b5880d322a308c57380472e3a1cbc7438c1480c3018413682eb018617cc2fb85e9331e05a43978c4d187a2a6c631819318b105a60618061106a663c4b8816885d7030c0308835331e5c744068169b0320b62061c0610be617a42de883501865c74a6a880d0a69030e41a8169105a0f5ca40872f0a16469c6b580610be617dc2f480c304db157c17740c386d209b40619903071a31220b4c50b1ad601842f985e9106a14d440588351ad601842f48511046e05a45f682eb175105a641a80611ad614441e485f7101608dc1c082a12cf60d741b6835f02d229ca2afc3c90a2114d616c826d878609b45f6438d950e0e34549450b906a13be06084cb98be38aa136c02315f20f0c0748be4818718b4c8192df06ba0d7c2af8a6d0b2501862f985f70bd2175ccc780c3317a2034b8e802300c2300a10ac023184501860118a831846307460a8bc10c5a0182061c0230186626417740c38a22008c00e80c30a6e17cccc785350995030e00e899b106a030c3f6826d042a1e2c69f880909dd09b6390877f1a99))) (q (ReplayFast.packedGroup 6 0x1f7c2c6801d010e175406e81c0810b1e443fd931080331ffc217845b08ca00c400c80850782032c61b833a810b1e3401883f32ea5006600c84d5002202143f9818909fa472a00cc4d50ada38dc27182530d261ffc21787f9092200642888f890306223c480963109fe1bec3be86890e0a1632344c77d08b611940ab815f0a524354bb084ef2d6647b2294c33b28922a9200cc7ff003204ca26ac253006238dc27187ff085e140c5fd924731ce1244258840106761d2c6a080cb05be0f040c6843f2ea504ce0998170899317044b586c6876f0edc3b887630a510ede1db8444877f1a5c27088d91d790ede3b2853c83bb38dc34487f103ba0edc20281e108910ede0f381db09a907761db84c903ba0efa0a7c013011a053a404c16512c2024404e82d304f10fce34f96f50bea58cc1f9801d020a09823ffc2d304dd1fee27e97608ff3138c0ef82528fe70cec2b6849304a515ce222844f092615ca303c2510c0d150e2928543092e148a2b0c4310ac2125c2d2475189861d44008414f829a053a3eac2d304cd1a3e24b80108c2705143ea8176827353fca00813880e701cc00842c38b0e27ba090c14502ca184c208818105861a3c09047e789de0b623f1c7e925291f560a2863b0bd205940468d368fa74d449f94483890600423e8c1630e4517b6cfe8010866317b400843018202242448688b110e20cc418088e08b670d9c2d9439586be0e523e1c0352e624bea3e0d3ad00211ef61c3855c8047008cb1c47b980462e62154c02305511ede0118a76833f008c0cf47b1804634b20a0c02302811ebe0118f528f5b008c41e413b804604ea3d5c02311651e0e0118bca8ef7008c504402d804600b23aac02316b11d360118ab88e93008c67d447f804611fa15cc02305711d16011983e8e7b008cc0b472b80464df2381c02316e91b8601189228dbf008c87945f1804617c2359c02316611abe011899285a7008c16942db80460b6a33fc023178519e60118c0c8c83008c595460580463012301c02315bd18060118c068bf7008c4f545d78046303a2dfc023182d16f60118b8e8b63008c59645ab8046307a2c9c02314fd15ee0118bbe8aef008c60c455f804630522aac023184d14de0118c0a8a6b008c554452f80462cba293c02314f914760118a828a33008c540451580462a12285c02314a113be011884689bf008c615441b8046106a25bc023172d123e0118b8c8913008c583447d80462e4222bc02314c111360118ae2886b008c55d441d80462b9a20cc02314811056011841c87ff008c20c43b380462f6a1c9d5e903ca325a17ec78d05f90a662ce8164846f1604374922082c711c40b1823707da0e4c400856b053108de23883ff08e2105c0b183150cd60c740ab82370766105220bcca308b60c64667441582c611c418e815708ad08de011804101be11c4bc2995f26ae19fc3d8823702ba140c53b97fc87ff160423d85be87670ecc0ae8503122d0a660b1847105320fb60b285c5028e052c90a42998d5a058c238801d100201042ce82990fd21c0ca7987bd31a64efc3d589790292115a14cc2d9004600744f487bd31a634b433c82990122596c51743d98c7605821ddc63b02be550c2e28895063b0eec22684e3063a12da1ddc3bb1dd60c6c73243bb86320c5c73e4163804618f431d86370c220e341dd83d90e1e61dc3c087950f2614b416c83c902c6308c605951d18290f661c6863b07b227a4d29965b02b90f660af865307760e341ec815d310a0fb400d870902ba621431e86370a5d0fb631e86370c22006caa943d9840a1a521ddc63d190e008c1dd838d0c7a0574ba2815f12fa00f4c2e868100350eee011838d0c7a18ecc3b89532a8609643c998c705b2057c23d81631b3e0c64c8f438d870a08b611680e0870b1914189436f952e299c54d826d15410bd6035801085df115413c425580460b4c12a42a589860042151cf8d1f0a124c7bd407b80f600420b6c81d103616acaa240b587fe182405a83ff02da534c302887f0b62145211ed289002106de2688095a92e004604a8c3f004e004204ac095173504860518746812b0a940db8121187a178404a97e916cd06de0db8011047a10449e58a88836f0bbc0db8a430a2206dc152809500222af41f0998d187a5b9c5a18aea847b004411e82a305ea29d41528095235a24544688b6716f90c26055806085eb06dc1518ad305de0044152998d055e51ec61e8b7d17c202ac28882b30bb22f7c2a795e32b850bbe17a82ef00220a8c9e5841117c50bd6152809506be0bbc00882a305ea0b0c53a42f5854a0044cc78c3d07920a942f0832a85df06dc57642a380220a8c11e42bd91ce4fca151c2a5012a0f6415183c314450a8e152875f2f8602542fe85fb270106de00881b7047b663c61e41b7812a15ec1524095812a2f120bac3e72e2d0486cc78010812b0254008c01118810256cc78095054a30f495c8aed235a2454468855517350256544998d012a4ae457680af1735025604a8a891902042c3eb864b187a1d7c1c88a030bee38841bd92ed2d3615dc28b88810a3a20e204acc3d012a24548d98a8919be30e204ac2a52572220c5448aed31de2f8c406814b081e0eec04a98ff2a3206da041c3c30675004604182a50022514c15e82ee80230a9404182a3054a18dccff8533187e5f0c0088aed047a) (q (ReplayFast.packedGroup 6 0x33bc5008197072214441948aa4824715541f58c6b01fe0db42f081228053071416c8421041607d410680288897112c70144d5983622940f28512821f043c82444c98de200420eec56f002102d639d80b4833f15a400840a9815231ac0cf897706be2f4c66f8bb107ce0ac463385d90c5a4ff4ccd419f92ee007426485110daa067c0ee806f003513266288c6b29f224544689805176103ae0758270898b3c7c21784c386063cc2254c33d2fb9129e51c85c30dd23294683852b0022129c15d82430f5612a2253c6210c3e3444689849316450bee17d801a8933371424984991b85128e849908f092a371a0ebc4c30022128c25381d71bad129e24984991ba9128e261801121c2376424a90da849b093477044519dca0934795444f9dc6093479443538cc61734249857320b23f22123c4f730f501160b18a7b008900ae00d8353098600446e282470055112e8c7849723010e761ce801a889313e491f4447a336382424b9186888b424c8c5824b08a5110e2e396c887330f24300435180360d441cc8495200e091c8474399888e006a1a8cc5d00350c9e00d832706a20e6424a824b211d11061e4801a8873130c3474195832a182a21bc563002110c62f1889f0b2110b643894412886047209dc13b0501101662485ab0aee15ec2eb8b6108f90fc606f83f10ffa4a64a9844039dae35f40638e1087e7365caaa8f3087e317a442843db863643e21eac5f500210f3e1009202878f147410a93bd06fd0eb6a888d9885af3ccc7c287731f19012602482d7216e270c6d343a79efe3e043b28f28873f343c13c434982960ef20dec1bd067e0d240d3439d9b8a092c700917e8733381424a9182864f12642498dfb0496370a0e5c1cb05490a063a48d7b117a1d32124c96d002108161e18bf481cb03946dd41d7a1b2125c87041858bd224bc38940a7885e10b40f582528037029c0bf80a700360614169401b814e0c9c1248751040a19140bf965b164a006c0eb8a3f00721a02124c0a7050205fa102c249040a05fc0534293852e0a4c1f8424989c6029c138824907aa2c941388249014e0c9c1ea87510f3205fa102c327014e1e543c78750830b07140f98205041200a40c24327814e058c0bf4185830a0e8a16ec4c50021029e193822d09fa0b74053822c85bb1e4416e4327867610b4066842e85eb185c22042ed8ad6004216ec39b074200fc0638c870739075e2b586d1002102f641084ee815b0b1c3d7402983ae1e443c3879d015a038427182df085a199c1298029017902b60eb80ad326a15bc008922304b502b60eb80ad09f215ac008825b885a094c24b856c815b075c3ce879104e21e1c3af980104b6124405682df0cce395c1294255848a0952056c405086211441e3868d048a02b212dc011244615c42b085430a121bd4341825b080a0f1c14397e5118a0914cb9425b8e825b1414783ce84ab1a3467c41d783ae1d4436d803d011a09540c5825b244651f4ad885e7329a5e3a12dc7512a8609c43af84dd02c6097412d82dd089e112c222941f079d0b76066844308a623a4201425b880a10c422888e9078d09560eb86db011a514c3af821d00321e8c13c82dd04aa28c42884255843a006413c87070db609c43a8803d191e095421b92b304b5095612a80cd0886114c21c86b72d110956227844b088a562c22441d78f121e4c0eb82d304e20e64248832703ae0b4c138825505be0bd413382ec85eb0bd43ea85a30052289412b8885120a0f6a17ad58b05e90956169875f088614f4229868d19d215f448f8403110e09544e587288733075c1698511073e075c3a88475074e477c1cc43a78ea20e7c23a81d727c60b4c3c48257240a096c21b869116110e7e01e87508733096c1d741d78ea2058c166418586ba0a040eb8751030a0b4c238821e830b0a04a2981d705b21e4c13887890ebe0b340c2833b0922144412d4185830a0c9e21884510a4a33a448e890504ae0f1a0c2c18509e21694674891f110e099c4e585a6830b094c698891d123e2244443818513960bd4348825508710bd6346826704ae0bb46e084ec83af0a043af85330f3a1e543c583ad07420e9c138852100961adc34682f5059a0fcc674857d123a0f54448963503ae0c9c1cc89a1073d0fce0b186d085eb1adc1d0875f05a6099cb44872885031e6416c41d5804e2fe2061c0c31da60c647814187885a36141818d9682c31d3c29840dda9b213ba05ec04b0d6e0734abf408788ca1fc43f2865300321fbc3f887e50fbe037400e842103ba0274288845b04e200e40ab815f1b5210b40b096f7010e15b432f80bd00220bd40348a52817b663c21681dd08b61b74bed86bf23da26cc26480bd09fe0b7c34383c10dea1ae40ea9745109610020b0c1dd0a22116cad98161246a0a440c384a300be18e429440878fbe00643f787f10fca037422d80391b52077428896f705b610b43f781dd0a2210bc34387ad0d0a15e4253808683bb0b4c3aa842e81bb007422d865302ae057c4408013013a324c4044085adf611ea00cc7ff1c6e10bc27180190d0e07742168685005213f43c8875504c6100404282530d264f84442888f1122237c4808bff05be4c5c27f8769050258c4c4791be810b1ffc2178019085a1a143c88755014613f40ee86871c6e138c9e1856d010a124425c84a71f12021e22d84650fca) (ReplayFast.packedGroup 6 0x1e60b781d9004e2f940ec81630c7a081437683790f9e08341c882ed0a564a6425f809f054a17442e185c9090a121c03c96fd02922b7410c97590f6204fc05f875d24b6186414a8d1d0de62e040fe8292841b08140ec863f00ea2fc42d383b283b3081403a80a9057e07645f891ad122a21a41fb820d09de50fcc1584c8841b01d405481d917e21274106820487ef01d405481d917e246b448a8869057e60ac1c8420d971202ac057827315b507661d9816f0b662f943d881d9015217bcc1288c7286a60545f441d993c20f5c1fb8ac315b505be1d9842d0722132427d8bf10aa208141bc943f041a0e4494c87b501522fc427787cf00ea1784b85890911da30d42a8839109ba2e249ef817503b22fb456d8be902de044c241945e841b01d401396a717120db41064205840a2eea27dc42d09920e44102998f09f6271c5de94530152154c5b98355158615c456444fb8c7e02a42a9842d09921f3ccc783910b6627845c487330b46511c9f5850d1566023421b8039199614fc27d45a38152663c1c88adb0ae315c4d1484370906168a216c075076610b4438890d265e2fc4439886528a602a4163829e8baf039cb51442d876601d403481a3085a16cc2a6807500d20ecc1028bbb13c22fb43e78ce7171240e456d442d8766153403a80690bc62fc4b85890d0bae11845f6863b0bd20db421645d780ea0ecc1b688ea8b67663c5fc4205876616cca2982048b670ecc102998f015201d41638bf927d6261c55a843717d10c26051809d0612681a2d3d8e9122a21a46ae85108b4b48d4b50984f2b65168e03280108b231f5c325885285670acc39983e910364dd440294830eee1dd43e2868d0e224bd22c6c4d1024501d653c807503122fc22b9d93501510f8e03d822082db156ca7b8733126624e4968930302d901d62b98a7907c600741bd807528f622b42bfc0ef04c101d653c83e300ea0dec334457d803a1b5203ac01d00ca01bc03d807531d2155c0a4891510d215f42bf83b315aa533c5bf457f80de1b522bed8e9122a21a448688e30aae127c1d985b915ae533c5c1449f8bbe1b5c23087b5093e1b2c2d444a5850a175404084a48af71e7416d45738c9e15cc1d943e394f2193c1f183b28ad7039c2b54579815214942954577b31e0a022b9c205177515c6054828108361d647b78beb0e621ccc5c0456b8bee47422aac72301510f8e10291c7177508161f187b1040a15ac157855515b515ae2b58511040a4f2c1eb8bf1020e0f8c5f68be5236603a448a88d131862c9c2b7c07b344515ae1f199e50aab040c1af97c6840b2fc453c8205060207521f1c55507c60abc53c8bf1040a009c5f894bb17f11236288847687c72fc41f18ada87ff009c05443e387c60ffc01380a9144617f454c43ff86460ffc246455586be2fb45f893ab25bd14ae2a18483097d0f7e16680a88747121425f42058152156c1639929057906162c08184832f13240b3c39109060042054c52b17a6065c0b384ef0aaa02a46378205153e0db41d18bf5081a5f145d883e921ae44e41bc82da874715541028a9f06da059c637852b17a6065c27783c3100e0f7c52a83a306f22d4a102c52b17a6065c0b384ef0aaa02a4cc3820505b114ae0b38555032e31ac054835f18de0c0454f82af18ce5f14684430187ca1f1c1af85e1297634a4180954482cf155405481670ad625dc16c852b082208122b5c0a90a56104c5e984110ad62fd22b4d44f147914ae05492b90a562fd42aa80a927962a7c5e981970ad115ae0cb8a9f0aaa15a62d98c6a89830044b7b84c08a57060405493cb153e065c6358121257221840738bd306c63142106c2b10fa5065e67992b5032e02a42868637028a083408c86570c2a4efcaa5810d0a1a00e465d85ef27d601de03b80be89f71934012892f13cd065e054850d0c6e08342e991b107ae02a40a280e70aaa04640cb861501be1f6c18a82670fc21522106c01d01521794286855515860f5c0738197013a34dc3df877b258a1f6c3f08bb117a613ec2bf419786da0aec1e4801b00ca1cb2054c0a90aa9048e241852a815302a45fa8afb28b22ec2054c123041a2bec2b48bd3250602a40cb456995f6040cc7c8bb083330cc40cf865e82e719240b94125824a06622b2cdaf0241158e3128b0488a31144129444f889e0cea1dcc1f70f8509563b78254872701941c942d5828e0b52061c0c305bd049e387812685eb18ec38f414f8c1a0bd2005c00b029d056e0ad801a83ff063c0ff415182a20ee22b0c18f13ad131e6168256889300f4224449183ea246a011c0230f6d03e600780f8810312440404473892211ca23ac49108e900462638010897f12fc00844c189820042237c46f0021150e2b28010895f12bc00844b189620042234c4690021129625280108943128400845298dde0042292c6eb002101e603c801088db11b4008446b88d60042290c6dd0021144e3738010897312e400844bd897a0042256c4ad002112ee25d8010896b12d4008407180e20042276c5e70021121e2438010890b121400843918be60042194c01d13690836cc781238aaa2bec0918189032f2a7c1b680ff26b62ec2091c4ef18d62bec2aa8c6f07d61f640918a9f032e162431685d929ca2f4ca8699f10f6a24c4be280e70ce610ca0cbc123153e31ac2aa87d907d633845e9835f0462))))) (q (q (q (ReplayFast.packedGroup 6 0x20c58585511621020e041807483930ac45858b110aa20cec77184251ed20ea417f8f3a830f000405380d3006a0134051809d0a2204c435986410f0653e47718f7f122a1a644348187070e12240e480d1015602bc4f38534839300d409885110f060cec0d9d6091116230c1e54187806a04c43598001009a144432094f9122a21a44848c350f0602b4053827901a6028c04e8075030e3884068875b05023e04cbd8db11df5061e05589e70a6a530424440a7806a0134288800102621c3c13180a701520b1c15a86b30c821e0c6ab862f1dc63c4c48588e509d2139c26684cf24c6060a053c03503b20134051809d0a22000439080a708f62a3c0c38075034b0f0c06d418789da16040a58afd0b720074389859d082e0c54243866b09520b8a053c0a7030d06363158b44830f3b8c7c28f750f1a1df40c1869d1efa589c7c040a782621e0c15897ff0aa22c2a026c001006a04c40b880e1057e113c15d818f24fa02a43c186b30296058c2828545130a16c2000c0351c6e000402682711efe3d4421480a702621e0c15c8510814f38dc7bf80a70a22153432040a79c6e28cc4578ec0809b00040c58035009a029c19d8f4d04a210a428881338c822b94297843f0a1648ac99e40a78ee215342ab85410152026415d85111682159c59f40998c8264d4359404d800200d402680990a22029c09881a51e9e3df42148782826318dc198865e814f0694129409994660944129404d809a00d471b86cb0502000404c813304a2251419d80cb07810266288825d08023c2c7898429019a032c3c18d81014e3852026c0351c6e1b2c1408001048a04b4288804d01323bd477d8429019a032c3c18d7f1c26029e0c48bae813358543628130809b0cec16f80cb2c2a0f02000ce3700765cbc000891b034a48d40d9924131660974338868b009a0264053825305be1fcc200812d8dee0952053c0351ba6029c0b28637025902667c58f791f061dbc2498098825b0c6c5a28b4f0aa239da053c035234a07a419b81cb084a036a026c2711f223b0418d82a503d239ea000c03b2e5e38dc00082711f220c0c79f400180765cbc000804d1f060c0c79d404d84a202740c580cd0196061c0538e19060638a2000c1a5006a38dc01d818b08b6119412980eb067648d40d987f30ea215b404e825d025a138406580a71c26013400040a784c22ebc02882d4806b00d40e2818d0266029c33e41bf874e407c79787711f1d029e0e28e37014e00d43f881c8814f06fc05381cf1de9073620d8218838f5fe403a418d831a00d40e381cd0fe2073e0df93851db507360c681c9814e431a0e3c18d014e431c01a818d037e029c3f88ef4837f029c0df8ef103b63b4a0dfc1cf03923b5a0c6c035038a09f2053c1c5006a069401a86c1038a029c76b818d1e420784b288d82831b029c6548cab006a1b040e29675037e1fd44884131aca2358208bc2fd16b9029e16082ad096d00d60e28035039a029c1fc81171cea04c41e781df03ce00c402a818d04f202440128587040a58ec0f641318c8a071a096c03100aa06340e0814900fa04b4b80813102560ce4bd341c7814e0fe40e681171cea00d41e780a7039a045c73a81e70431045e0e981c71dc9029e14581d1022e00d4053825d079e0862053c117039a029c0e2803b2e5e061c0f5832b1f150a2e0e2869483a300d40e6811703a2101c149828b052a0cae1818f3c852b074c1818ef2822f073401a81c512360744203811705273c0c0e98f8a822f071401a9235039a00ec920866d0526045c0e8c1d103d64eca08bc6710cda045a0e8cefd03a23642149c7b5039a00d40e281e90b9e0f3418d828b85be074c12941e981be4e9465041cd806a3cac0f4964b1de2073476b8407098a0714b408f07026601941498511052a0cdc9628f250d420a2c5da8ac507d612da14ac1c505c65bb40c4890f0b590a4e2178075153a0e2c19b8f2483d332a46558035038a079c0f4833f04325a041fc80552c7619140f6c467050107a60f38f1f085e0714b2781bb07f20024b9784c283cf00d40e283390922593c1fc403583d200d47958f2103da079c6c14035b242071471b803483d307a42ed8f4f03a63bd20f4cf2b07de3c820f3c3b9324100d6c9081c503ce07a424d803503a63bd402a8cb1196601f404083d5052607140f381e903a63bd4b28849a83cf64847a781e7039e364477e8055037e00d4362828100aa330c662807d010212ec149c93d0216593a140c6d30f4602a210cc65d041b0ed403a41df9ed63b7c0ef8f24840b17c422d8caf071201d20ecc01905b107561c883d8836b1f3c49781b482df149405440798a420e8a03ac07502de01e40338b2682df05bc03c8b2682df0ecc160807503b20dc40ea881917e2081416787cf15b62fb4326816f01fa044c721854509062fa20eacbf1041a0754054420d80ea17841d983710ab60cac42c80fd01fe67920ecc07507660b041b882810866232c43881a30432039c00e820d0bde663c31b807903b216941f69324850301d41d98371058200741068576843301d41d9837105820074106998f05021cb2106c50d1586039cbec41d980ea2fbc40c8ad681fb1784160837127e61f4c486891507ae21c443497291aca03f44dd416f85820dc42ab98e91f3e1f4c48a80fd07ae21a4205817c80f301e40b7851117c9) (q (ReplayFast.packedGroup 6 0x28c002801500e611e46b04005800a5864288804703aa51f2023c00504ea04c4288800d054a01ec02380a906ae156c835860106da2a32023c0052c3207042c380a3029209d4140825d033a04c404e8511000200341c8852b097e0f640c984db0ba217242428423104e01344f48d1b0252011cbac8a06809b194c06f8548800b58640988511001a088c03981c1000a138c7728ed71db61dcc21480a9032610f401783910a5500be28884b507b25d0a002c0a32c32088c03981490382086c288843d000a098c140873527b600bc1748801014e26da017d70f021e1cd2002c279077600140b2842101be0be425540058776059418582ff01be3cd2000c00d0cca0b640028f33009a00040668d99006214440178f8d05ae0264054826304ea2e9478e8eed01123504782820100fd00be79980cd1b3200d4107821721523bb439b8f7b03061a74017888d11b60284231852906ad02862a685570c0101fe1858f56800b01fc1378f9300fe028416c800d04ce144412b8eed1e3a1bdc0028d99077e0c647bd8f9910020322002c07f04ce3bb404e80a101520b3416c80051c565cac5d799650ad2032618b8e7e800b3e4c03f82571e3a1bdc1338eed0d32144405080a9001a03247cb879f24e642a44508f7b10aa001407140c98f0a58f47c680c91e090286006875f0ab202847c9876d1f1a132416d40a184de01fe3328cd319a20b6400682d3038a028405483570ab2156c1cb814b022e18f40998c4b24b62cdc281880d1f1a01fc3b392851f2d04ce4d198850b41045ec3b8be71f250286169866505b2003408b80a10a9a155c1cc40a185a604cc08b80a102c6131c15241338b42550c1b941178142071426e804502c60a8c03f40e38d32138434d40a1809a1e3c1698209018901360268f32811311dc151407f9ef60a941038eed06e61c62006cf85001a3b8c19d831906163e0c3f48f4c80971a8403a403b801a3b8c01d833b06323e0c3f28f84807700ec006804b04f2140c044404b9efa012c054807f007600341998cbf198200f41378f7f0ec23e047c2808901421404279819909de0e444108827104a18a410c80e303220094045c487050a0042044c00d1dc60cec18c83171f06200473b407f801a3b8c19d803d00fe11dc356813280ff00ec00683330a21012e01d800d06660b343af8f7d1e2600f41378f7f0dee012c03f808100a201547108efb28f2527203fc75f0076003419982cd04de3dfc0258f7d1dc632fc66084b500fe0224a3c81e303762c741a28f4c811300ec00683331f0a1e244838f8080ff00347718f7d0d2600ec789805100aa388477d94790425012e01d8f130dee00f40068ee31efa0ccc19d8d8f03ca222418c84dd1f065d0c400859b0d5a16540b28477133a05242438010801b00ec006808900fe09a471d804b0a0635a4ba7408984ce0032025cf7d1b1e10e47ba400d80763c4c01a8f29000201340ce819b0112363c13a8f7f0dee012c95881f51efa045c77d868d19f21adc24b8d19001a3dd2025cf29009a022413a8f7f1b1e00040cd803500763c4c19d8f4d011607e477d827b00960c3c18682f71f0639dc79d892b2a5e0e1c19181ac81173d346b08f2900020cec1108b9d061a0bdc9f88e7681133ca40268001033600d40c5803b1e260cec0fb820f04163bec7be8f4d04f61adc187830d05ee3e0c73b8f3b01be24aca978387064608ac044808b004a0144710413386323e0a01dc03b1e520134051803b1e5201341318f7f04ba3b8c34c8035026602440c7833b02e206cc7b48425030d06ce01d8f29009a0974771833b06320bfc18b830b1f063cec73b8f4d066e54ba0c3c3d70e8e5cac05d8d8f00b6582477d888705060b220b8c03b1e5201341318f7f04ba3b8c34c803502660cec3af81bf022e1d6c35d8f85070e209cc2a8561084a5cac0d98d8e807704cc0488cbf1982095c12c8709007606c494041339c42061c0998170830f02440c78cbf067633047948d61009a00c412e8ee306320bfc18b830b1f063cec73b8f4d01be34cc0128ca10b320a120b8c25702e24874322870882e362147c082571df619147bf87091c765e7c7be8d8f0ec208a405481631ee904ce3228257310a1c247c0921d052e3bea08bc7712ac5029e026826305021c941c88079097e120c36180270ead026616b87a9015101361c2804d000205ec0488a31037e0a04041c52901510136000804d010602640b880e10e0261dc39386e502650266116804d0106581c355803b08ee026412180a681333c4424984951e2a28e46c040838676113c12882431efe581c789404d809a0cec12882431efe1914789404d809a020c0bd80910132058c0548a31037d026604c8251014f1fcc51c801a81333b047bb8a39092a364a041c04d01061aac05480b10f661dac27f82431e31020e026850301061fcc12180990c8a3c4204cc4930c8a3c52041ca390f1a366424a8f7a809b05c407087010a06045c0534001806a0004026808302e2038422787010aae061c058872709ba0aec04c41878002020c22780e1009a1a7c099c6a9014f11443f984930499020e02680350a22020c2ab80a705621abc09940a7961626245728b0f087e48ac99e8a4a8107020c15897ff161648145728b0e81071acc320920515ca14ba026c001006a04c40268511014e09e40c382b10392) (ReplayFast.packedGroup 6 0xa6450f401f8c921604312814b028e055c0a2814900ea2e7490c801f036a49840b0823f09de5772053c4490cea029c082867103ce01b425784b1095a010c2d48135234a0c52053c04303ce00f405340fb8a861e1c06081e2814f0c7405380fa83cf1ab4224411b8236100a0f2c1e7043e0d3c1a681e483cf0cf41a181e5839e4f720d3c6750b0e1874502844311aa14c202cc21507620aa41bf401980da01642a1864909ee1aa401e8449151e160400c815724650696343831907e500660d386a9007a2a3c137806d09ee012425784b100862bf490c80750fd2088c0d2801883c31f8410f41a7834e11ea0efc6fb329d069e137806d08de160402c85430152192427b86a9009212bc258804304c618ecbae81a703be2e740a3923283bf0874056906521de37747ea903121ee1f34a55405980da12c425086a909ee15d43ca8791007a091cbae80c10c9a1c7404680bf002e016469041bd9e4a362c0638e1e836711ec13c41a7aae23e943bf8278830b1aa4985404980da12bc2588043038a06cc03684af094212c42568043034e010c03684ad096212842578185008601b425884af18e601240e284a1095a02a416281bd01f106160e281850f3a012463980f918e206f668b8cdb03ca31d20c2c1c5030906ce32c857b09a9069e0e282db0f3a061642e887d01f2354c67b8c7c825b57a41c98d4281f30d1cbc1406d81f2010c096851130da01b40e5863b037a052c04e81cd0ce219d439086ad02ca18ec13c8291007a1604324859701e21c4c1b2848b034e50641fa976d036606120d3c6230ac620d40c881a70e360d0420a41bd80da04b402181cd0cde1c842ae406d8396077c096806d00ea1e740de8d2f039a57743389785252901b6096879d037a1e6c1668d2f039607342e586ad2dca2bf42cb806c837b04b43c5879d0f3603e4288986d037a188c28d84d903c21b8401e81cd0cea279a0f0c0f9025a1444c36878b0f3a1e6c0de86230c6a136428b851b03c20b340218d2f039607341de866d0ce21ab493596e524560d2c20f80630e2506f60f082cd0c92010c0e581cd229e19b435681bd2dca48ac26a81e707560fd20f3c075034a0b620f0c62702960514370412d81f2144491640f9825a1aa427b847708e6179407c412d825a077e35681cd807a1232096c12d039700f42888474825b144400e998f0bca485c02084770ce204b40e5988d278603c42c086471a5e02740e095cf06ca122c0c881cd09160d241da862311aa14c436f892e832306441f841cb8f3a573a096c6370c8e010c27c8279007a11dc23a866f0d5a16042f2921702ae573c0968567107660846108314825b13e401e84750bca11dc35692172b9e055c2c082910c6e02a40f384f9007a11dc14893930151000e0e580030ee61dac291408b909202a2021d23500861ac4288847704ea0974133808b0ebe14a40ef87a92c0a0334bae8fef03c23c747c98f8d025a3c120f0d0f521de41946ee90311a621a3437b891f12061c5a0efd2350d62010c2888477011614a404e8275038a062c0ef87c103c2150c3c389e703c7317c7118e27120e38920f0c267008d077e91a86b10086144423b808b0a520274133947d09da08dc0c581df2c0a12842a183d900b608843f089ef0181077e29484ed03160f6424380730021022e0ef81e109de1f2c32581e30a2251f4358804308ee13b411b818b03d2022c1ec41e983be078427787cb0c96078c054826704ea1444a3e86b1008611dc2768a8f246a08dc0c59605094217541ec805f04421fa4b86815703cf43544e241e183be078c054826704ea14440f881e12ae2079a0f0c1e1045d079e0ef81e3015209d428881e703d607a40f09605232907ae3b78771231e3984b0280c71c0d079e0ef80a904ce14440f090e92c0a56fc6ee41df83c602a413382750d62010c2888477331e4fac21b81e703bd07a673180c71c11079e35880430a2211dc05481e327d610dc1338275056e27120f1c6b10086144423b84af04ce00120f0c5530ab631320efc75903e1076e2a180a883b3104403a41d5881e01d20e9c79d0151074615284990945073e00e897e837706ec10641cb8006114c3b4853c83671f6c0d941c98a4a150c0b341bf89920b7209bc7ef0fbe1af409b4117822e0a920ddca1307160e2483741b38fc2069a0d6c059017506761618024832312a4178418f876e09c20c3c0333479060e3af82da8213197c006855906610416084810482e348b42ba8391090627ba082c105038104ce193839d088904ae0189a3d00264a02015c02b06a20a92094c75f02fd045e2ac844a821f0f242af40e395a21472066c1f10f4202a204cc95702f502263c587890001011e00680050a22155c2a68c4c800b144400280470132007402380050112070410580010fd2029a064c5c10ba212fa053c31d01be0c52044c511000a011c04c809d1ac2029c2948089090602fa044c2a5011228ec0fa82810e6a4f6c96280ba814f144409880050002003405483570ab6151c3008c43058e120c3f882a51e5628ec3b68f2c8133000424380731ac2016c3f8808980220a9410e84ed28f901fe24180a30a220e441ec84c100fa04ac8f14005800a132400281310a2200d4006807f1682156c0b7407f801a14941ab4005800a011e2888131008d01361c884be808f003401a818c800b))) (q (ReplayFast.packedGroup 6 0x9e40a7808f2c2e06940c2408f8a0200f423580070b1a120c046808b24aa478405e89d3066227ea043c007057e000c01f812720be03ac1e28227096d0136003803f000603ac15f8087032a151c0268483021d021e0018007007e255c14040038c8a001c15f803f0a06075c018850503d2079c001824106a659f4b3086630b9a0b2c0268487090603ec410808f0536496a026c03f000e0132001c007057e00fc28181d7006213d428281e103d2079c106820f1c6e1aac0a7824d15ba000c0fb823f028e0f141308f01096d00fe01f87f1010d00fe049803f0306024c01f84c91c76029a01fc03f010f001c000403f812600fc31e8007021100fe04d80930a2202c4003803f2a86198a01fc0930a2200fc2ad85590486132404340a78ab2098a04dc511012600fc003809f02f607e4114818e812700fc003863d0136029c049851102c6141c2698455025d029e04d80a70136001c123818b0aaa027c10b8a3905f6020c71b40a7800e029c288895702b1026e04d81351c7608bc288403f8a2218f40cc815d000e058c01f80930a0e134c22a839e807f115401f419982ba001c04d81351c761444022823a831708ac2aa415d8a22062c2ac8547000e057405881290332255c0c74199800e06644a2858d021d066600381b7021d05760cc82ef05a608240ae41998ab2151c2ad80070a0a61fc0db819918b1062e0038511057e04a468a8d130362198c0ca818b0d4a07840f3823e81631a7c05841b18122144415f80070252344c68a81b084c7001c13183af084e1f943644263800e098c8a08fe706321f9489f4263800e0c2c36487e5201d001e003851084bb132412cc48705b903ee3af8752817b1d7c05e40a981f602a20d3c75f034d038e1c380e282e31d7c0b842558ebe48b2128c75f311909363af84a683930724054424b8ebe15d2123c7d10151011602280a8805300a40544089811202a2122c52b0151021e3af808684870e1c1cb4075a74e01d2090c12100e908fe1798074846f1d7c3f3412f870e04ba0b1c163015108ce1888074845f0e1c1ba422d870e21da115c2fd0151008e1c3802281631d7c0584229870e1ec20d0c75f034108861c38734843f159403a421d92ba02a210cc75f2ac105460a88074842f0e1c5a64213a8a602a20a9c15300e9083e3af87b2841b1d7c508420b8d9e01d2102c38716b507e61c38d2683eb0df403a402d870e00b20f8c75f30ed07b657e807483d702a411980748303060403a41e98ebe19ea0f3c75f189507963af8cfe83c737e405441e18ebe2f620eec75f0e89070e3af873c837b5d2c05441bb8ebe5bea0dcc0751ad602a20dac8dd015106ce3af8ab2835b1d7ccfb41a58ebe65f20cfd98700e90646054898500e9061630d807482ff5db40544173870e1c2a0b5c75f2e7d05a68e780a882af4d8c03a414b8b6e01d209ec835015104ee3cd80a8826b1e6405441258f2e02a208dc793015104563c880a881f31e1c05440dd8f0202a2066c77d0151030e37680a8814f1e94054409b8f1e02a2049c78d0151022e0a58074810b1d7c2774079870e0d52036c40d00e9005e32596da801f005c0079a3c800f01b40bf87950f3a0314036817f02c60bb43cd879d0f2a24a481a801b088e092c0038079010a125c6a381b8810b31fc0dc40799aaa06e2003d091000e372a036c4fd0c7a01b40b2809302f501b604f806d0b0613f40bd406d824a0cba02fc39100f1016e1429a3c80931e9c0454041959e1ee2013c02700da12b400c8637013a077421b819f0c8e1284258804300825d7c13781b30b025bec313818503420f6402d81450276012202dc1152b990126060823f037901060a58084804f01b425680190c6e198404e81dd015210dc0cf8647095e010c013809b138a1cd43ac8459029620848a78448804f009c32b806d0032077416d84ad013a02a421b819f095e128425880430082012462f80c1012d012631b8661013a191cab087592b7a0e941839885104a20842ea862907fa05a410c40418a1a010431b8661003a279c4f7915703c1009e0c48018803f4b1403a4019814e01b4234801d087e0064053806d08d2160425084ad003e02a42ba82db015a1924013804906c23c82024c01d07fa5732013c01d05c603e425483410f9e0ff41ad401f8032012400e80a700da11bc2c084a1095a150c00f82e30f9e009c07c84a9068202740b540278c9a2ab40608c82803f010c33580a70c76010c2ce83ec8033007c03680a708d211b41bc80190296055c0a2823f0e0648643f48f728033029c00e801f06f2010c03684ad096212842578049003211b423784690c76160402d80270a1219242a1892d015234841ec816500be200410e96c104ae13bc86a81730c46037440a80c3012e0a340668ee91f2a0c6436640cdac5a1ae44498897113a231493987430dea3c5a013c575059a009c13c821d2c3a03343f481a50235016e04e805b0aea02fc16697f080b7027400e813506f218ec2c086490a3618a402d821d04ae390c69087cb0fc21f743e4881105b2485c09e819106aa06ea09ac9b30359016e02d8b9d2812043405d401f813a029c31d806d08d211bc2368581003212bc25084b1095a010c10f822311ea095c16685750c92007c09a8677125a478402d8b9d09ae02ec0e1810d03ca517a09ac0a70c7601b423684af095a) (q (ReplayFast.packedGroup 6 0x72405f8081890e097400c8010800b030c00d803b008247d4055856f00160f7c03f8065000a14cc41880e08017000c00e8041010200c4005928080770074020810d0222041c0e08081006217442e9801d0082044408681c1007626cc048816306260dcc0e980c88103110428e403b872211c409f82dc8037010400e801b28f6041c1c19a230afe4bb200dc003003a038c03f85570082084c28e80dd0c76566c01d87bb08ee5a8c0788081001a006cc36809d06c900ee10993a502c6006401d40e38bee17a428e80dd8426034c40a836e81a7034c1ff84de81a701fc06983ff008a53e448a88d100824f2c1eb82af18d210245da40d381a6000c03f8a9114ce53e448a88d101c6545a069c04103722a8203fc07f04262a6a003c4830722072401f8037000d032e3e781130c2502061ef80a7088101fe0208213055e318c03f821301020e0c5a74081808201fc040801d0bee084ca3d94732542039c07980ef140a00ac1278b4f18b207ec03d4081800600742fb83ff28f602ac15781070426313c6328b51070623c4d1192a112c2019403d80b70a1e316a03fc3ff042631b4020801d04264f2c1eb947b00fe00ac1278bcf253a067c6db80ef100e281429d8c5880ff084c0158003038a010400e85f704260abca3d864d049e0b9462c825f289e02dc307896126fe4a840f1802f00624a02017c0030146020401f807f28fa00bc20f40c780062e7a022c00318a5010606e80450006031c1ff804101d62bbc57f832d29f1031e1ff804101d60f2457f8ac5000603ac0208aef29f224544688551056209b41f4843315ea0d7407a4041800603ac00e821307fe031c1e480cb0082414460481cd0032041406996e901d2043c62340e98aa242ec11880f506f62de2069c00318a62ed415880af1a55032e00188cf0fb24c0ca7c8c52808303ac06383ff019601040748bcd01a64ff4c0140e982060d7c9ad8bb50006539c17040d380060ffc5e68bd5163e2f1cb7480e9179201ec0e440cb80060ffc06596e901a63124084d0bb1751034e001826d173e2e9c07480d2819731a45da93fd3009031e00183ff01d601340638c6918a617648d9950b122a2f5446881090b1e63943da846116ae24c403d856a818f000c075804d2dd21f645d5882f26b20d7c5d491b3121224342d788e30196031c5cf8ba716f2127c069410f8c92120c0da8e4281f71544006404581ba01143da80fb0213042c2fb85a906f6030c09c866a81f703ac07d821307fe31b45e787c7235e040c1af842b060621aa07dc21315ed0136001801d087d01161098af70006037407d83ff042603ac0848c4d021e0f0c1e4824f008a5c1c06981eb11f242e40268c62821f084c075990d175904261ff821318d903ee1ff821301d62bdc63683ff04262f445e793e701f6022c2dc40fb8006084c500835f258e10ec6268b4f18c6543c47c82a101860e0c85c81a907c503ae07580f784260852075c0eb096d03d6109905101ea0064021817881d71074075808729f242ec4848c3509020ffc33f40eb8006107400e810b01d618ec07d83ff06f619e407b80b5043a181207dc003083a03ac828845f0bd618ec00e862f29f242ec48588e52b36476410e83ff0b7d03ae1ff80eb2176137a075c003189246cc1ff89092e0e19e2069c5f703b6034a041c08305b90396001862f0a6d0376001821307fe037428c84190a2a149c85d845681bb084c06e8a9a81c3000c190401b85763ccc0538125022a006c07086b134b503760728a4901ba299a072c0030aa22a4206fc1d302760f7c013922b075903761f380af1a161b8a069c10b090619240b7803f02ce1f3c1bd92991c86352a066c065039102f6c36800c8177000c01e847508ee1ab499240b18446086c02a9a3c814f000c09540a5b24a109412d409f88be1b2c24b83ad01f2365204dcd99024a364200dc01b0c0e6492047c03501b5021e001853680df4fe4076851c80bf17a42d2404d86f6042c2fb87cf0b0207d40de977f04ed011662c8c6d016a2eb201fc3910af100ae0018c4c804b147449f841c800f067405d40038a22000c01f80070252058c01287f3000604a401282d3000e058c01f8751040e07f401f84dd09c6094c16f922f0ad90096001812905a6001c022802b0422081c0268073003a001c02280a502c6027c01281490b76037c21e822900be054c0a586a707a10136003800302520114169802b040e021c026800f00dd021e132811b0db101be31e81630ae6155c2a082430116064462c402b809a000c094857302c60b4c01f8007054a00ac0e8813303e6037408d844b01ca42342ab828f2f222992026c003025215cc0b182d3007e001c022804d0056074415281f30266037408d844b01ca42342ab828f1759013600182d300de15f2001c0030ae6013404382bb042a15142ab808f0abd021e0018573010e0854049c3c9085d023e003863d0006058c0474087800e000c0b1804d0c7a155c043808f89a206dc2418b8b02d203341c04087809a155c2a28087000e000c0b1803f03ae01942af8a9506da443c16788cb18aa21c49d0823c810f000c0b1804d003a001c01f81d70daa3cac793849300e10136003800c800700fc00382bf00060a04026855912ae0652026c007007e000c1408957000e00fc0018281009a00f428086f9057e049c87a808701a6) (ReplayFast.packedGroup 6 0xc41389a3d0172015c14f80d102ae05f40bf804f07ae05cc278958704fe1cfa01fc003000a00a40038023001e00dc0348213014203946c78019024a00fc009825a807f0014a948006801f001c0148037000a01a401180e50232003c9158e0d0742004e0098004806f0014034802300670e3c15384b6801f00140038069004603940078e0d0742004e187831b25b1003e1ef800f0006001400380690426008c05085e101ca1954486887111c604641fa841f01ce073c019811f066e28d4058400f800a0464003800f006e066c0099a3c8077001408c803e806f000c002800700d2084c01180a1023261b4701803b006e413401fc05503ee0804d1e80330b1500ee001800500d2084c01180a11c06046405340378006084c003986d038a00a41918023014200142f080e50caa2434471890911da0f7c87480372816011a01bc00500d2008c2de81af0d6e4e2a014c023010d001e00387cb027a0e440b787f6800f001c02980290c2e18740018023000a14dc25b90bb06b20e440b792990f9e10742af824506f2044c0e48037094900a6001800500460464109853706fe15441c883632f920162003c007007600a409180030c1200142f0802301ca19544848c350156602c40181190426072401f8065006e014c4038537083a15440a8805d88fe0f1a014c03b0046039407d80288077076c0298023000a12dc1ac855e800f001c01180e503b600a429980050bc21954484803b00a7008c26f4007800600142f0802301ca195448492d101f617ec33c848f00525c1c09180950c0602dc05c872f102e1efc00340478046157a01dc2d1335e157a014c003004619e43028975091d008e0148023007618ec1e183c903d901060ec83088053008c01d800506da0b643f184208047008c01482bb05a6024a014c00506da039c0118041039e0f5c9db802900ce1cb2014c003004600141098028808300141b680e70046010401a8003000a084c558818d169e03fc0d54041807603c400e81c1000a0db407382a10112095c02083c3008e00349b881d303b601742654047800600141b680e70046084c299818d00ce5404396887307ae219410580cf0c4602ac2968c5e808302242c0845b05b2108427f8401026a074c129800d0bd21f8411c892f078100a65a7818d0fa5008e001801d00820f7c01d863b0426027401181ed0e26011c013802900e6014cc36864903d605549d24029800a0db401d863b0082007401181ed01ce0f7c109809d0e26011c04580a301e2009c014805d038a5d7408a81250152649405280690562047456298b5175901762998005015603040ed8069245100a600182130e720d94130805d30da13b404140238c760274002836d07be1604109802307860b6421780290562017c0a2822d04f20454023405f800a445c5624041857600141b683c908821084108842e8077017c1ff803b008201ac634810915e901ae001805f008200ec1ff80050bc20da432a8909186a01ac0ba8bb500da16bc03e8c5e80d7017c020803b07fe001457f8ac500da0d6403e8af28083000c01d800500be17841b48655121230d45778175173d00ee00183ff00760114624806b00bd00ee00183ff000a017c2f083690caa2454468804118d22ea41b6803a8083001402f855101fa0ffc0208b5704da2c52020c041000a017c061837900da0e4496b92988083000c1ff805f00822f1c5e68bd500da01f45e485f916f101f600180050bc20da432a890d10e2072403281a280db22fc002405f87fe00141098c6d175a269c1098041179e017c5a78379000a318c5d683e915ee0db467280ed00da073c75b405f842600146318bad07d20ac403382ea80830014109804118c617741ff8c6d175a000c1f28213189a0014080836705ca0ac462c8ab5019a297a020c003000a17841b48655121a21c41ff953b0602632a01dc2b126e500be04e89ef002b161c0e04005800a00ec017922b0082007402f803f006e01f4009c013002a0d9202fc0c9005f000c040803b008251ec02880ab00fe00741578065000a1934109805f0a661e0c0c9803504be006c169860f005e22b2040c003008251ec055807f055e00ec03280d300be1544624806b84da2e7a02fc0031062117201dc00501a601fc020803b00be51ec15785f726fe471c055801b00d600d458a85f9168d01ae00180d3102a01fc1098193080a535c16898d90abd017e002803b006a297201dc003000a01fc020864d054200ec2ab80dd017a0b8c08987cf01c2149c285806f00d6164c6c7870d0276017c04040e181c2299a05ec00300fe00ec2ab8213008217dc9bf801b01790376020896900760a8400280dd0a3a038603f8557000a034c1f4831f30e10376525845700d60dac6c3403b80820e440e4803b28e603265338a9501a601fc2fc851c8077072400280d300fe00ec064850b149617e452b40c9800601fc00281c9007603241ae804128f60abc9e580ab06d20f5c5a382a101a601fc4ba898108661222064c0032c4100ee0b78391000a010401d947b26fe471cb2b812d02de0e4491a984f054a0b740e99330807707240b7800505a601fc171803b04ce0014020808112360cfc0e785c4810313540e986a28077000c2a885451515006e08394a90ad1002e1c880730101001610980c3003600ec020856f001602741c891f5000a)))) (q (q (ReplayFast.packedGroup 6 0x1f8423f8d86807f00c4000863733fe05142e0865b007e05da016c001006214340e788150c6e67fc03c9447007e196c0168046807f006440a80310c6e67fc000808d007e03242868119256e573c198811f00d202e40c38e0b1bfa01f4230847c8097006402788150236038c0419196806308542f0803106fe03d425b40318002007c06f84b68003000420e855f016a12da000c41d102a03fc018805f006e000429983910096019425e8019006e046410a81410c5e19443e792f6809700dc6cc80670002012c01584c901b500c60188044809703e40728f92808b006402a800d82460032018c01901fe192408c88150c6e67fc034803100b6039c99a886d10e65ae4432808b053e0a840408109013a009c02585810bca573c022871301c21f6c3f282851b2201bc6c9404b80320154025405b8032015408c88150176340c0254031803201a431b80ff0232162431884610c8610c407680e7197a3dec0b2865b011600c4aae805a80bf10dc09840198032021a009c0650056004a025c5ab0b26113423e806901850126018805a808f062432b850d003a339c08994472a964efc03b4045ab66269409184ec807b011c04f87e90fd6011c0228049007a4ad44a880a1018a017a01ec01d0fd61fa43f687bb2d4618ec01e812505ea059416c8487011608a401380108093011c10880e8808b1fa402387ed0fba0114025804880bf00ac08a404b81f20312024c7e9008e02143f580e90422045495a802a808f1fac3f4804701f21a9c04a8049004e012c353806d0dfe1bf4a798a070d01012e07e8d24808f1fa43f58f931e6601bc7c6402b824600aa022c4eb309d00fe013803d023900ce61a81748057046c01384830491009606a80ab0e710066015801900fe003c012803f057a0f84063402580560064022805f055e00cc0124045805617640238045005600641af8395019e01d401240478056006403f800f04620f9401282bd007e0abc023403386be033a015c02b331e011400c8189007e043406340298236003200cc029003200fc0c4802b0066067c012804b006e01149c883eb0d96049c063404b833e00941bd87cf031200ac08581c703aa08cc02597a103fe031c60483e7008f03dc02f4033831200ac1e18033004a18cc087403382860f740664029804600a400c802b0bc2003c173891511a2243443887cf008e048c08d84830c920db488780270066017c1fe8e4280670e440d18b4900ca06fc0354029803200cc0144005834e0012094c2b30009049e0b68004800700140018170824b000c23b412380060954002411f800a000c128411d80064a0208dc0050006092a08bc1290009045608b8004821f08dc002410d860a001204bc097000904260028003034102b60568004820720a400241018432001207ec84d000903ee3bc800481f3000c0f8800481ef2d0c00240f5853a0012079cb71000903be135800481db000c67540eb83ca0012074c18300090396002800303b9038e0e1800481c3001400181ba81bf533400240dda7ae0012069d365000903465aa8004819f203c00240cd95320012065d3e9000903260d98004818768a400240bd800606b400240b7a9060012058cd77000902a6bb28004814f215c00240a5a5860012050c0032e85027e001816b0009026eb1b8004812b00140019624812753dc0024089a8660012042c0031001020eb0b800481030afc002407f858e001203ec733000901ce38a800480df1dbc002406d80064914002406b80062d1202fc0031891015e29c800480ab152c00240538a9e0012027c5530009011e0018a0c807f000c548403b856a001201bc085000900ce0028003331e314c4038b9f07862d8a014c003173e269c00f802580062bba011c00f001900660018bc6802701940348196801f001400185530ab615642998131189900160148005001e008c1ff841d09be42ec25b4007804a12da002c003000a003c2f080070f6a008c08c821301ca195448588e500264aa429b847f07620dfc2a883c70c760d8c032806901ce0724b4f84e50abd004e002800f000e1ed4954802307620074065400f804603da003c0230426085400285e10046039432a8007001e01a44868871281a0dfa007c005000e01a401180290066001c0028119001e004c01d922a8027000c1098023000e02840028119001a006406f80690bc2039432a891510d2026c6c18d8d096e0a2404f400f8006001408c82130046001c050800d01be01a42f080e50caa2454434800f1afe026c0278d82801f000c1098023000e02840028119001e003406f803700d2039401f801305b100fe0018213004602840028119001a61b403480f9006268f402b805102fe3c043088625086a0f4c0b240378006084c01180070142001408c800d064601a47cc8d9703a603e40928115245600ec01a8f311f2a3e2c1128f030d6a0a1c0d7400f800600a4003800500460464109806f007e48ac007986d006268f405c82730e560ec2007c003000e00a4007803f000a0464915803b008e00dc1ef80690426008c05085e101ca195448a8869121a21c4471859f21ce412c964979d009f013c0684047800600140348213004602842f080e50caa243443888e32686004c2da979d001a000c01b8005023248ac1ef81c5022601a41098023014217840728655122a21a4c3680f9022a) (q (ReplayFast.packedGroup 5 0x18c0238203009200b401f40498002120c01184bd002602e40888063021201fc21b86490d4a03ac2c2861d1a46058401b403f8212004c0308279249222a201ac001004612f401a8441014500d60098109004614cc24184370d9612e425e803f006a02ac4f340478072279a01fc01b26fd00d6000801900fe0354695886510d22eb454d88cd1276024c47f80b118da2f3c0518590805b077c05e4013899203a400984c9006a2ac2009c4c9004610dc0098001003201fc69580af006a2c52009c035169d001e000801900fe243c57b400180260004003810728f603a4d118051008e5652003c0190002062401684b7042a012c20e4001800200fc003404180821432003c02300320854317801301d2045c027800100b601940fe821109be001c881805c8027000426f998f00260852023c5f70706010e00d92a080270064026805f00a6663c04780430e1e12dc01d8047014e14742af85e101f6243c365801280870064026805f331e0424047802d096e00ec0248413008e147406880ab0166010c487855f0f7a08840348483329d010e00c851d06fe014c02183630bae0162023c0a3021202744d982af0ade011c1d8405f803200b407c8205014a12da026c02d009a03e4072822904e1016e09184c900550136047800700320e0c2fb809d014612dc01d832900ca243a025d4c125ce53e2003c019000e00b2024c01900a618bc18440478032118400c8055039600ec09190d880830064073810300bd00b60168001042a00fecc784de805b000426f8019007e048402994f9122a21a4016841d2e3612da01fc0190302014c01c815f043e53e448a8869083a02a425b4031899203a2016c019030253e448a886900a618bc25b80a90076010420e401f87aa01ec00840018002147402683b10312085400c804f003e034ca6b890925a202240c4803f005a10d400d929c8043048c2f6811a803f00040238019006201540458815006e00840168123003e0ebc1bb91410b7267c48904031806200fe000803f008f062428e403f902a00dc0254031902a017c01b8021005a042c9c8950d0f9e144ca7985ec805b008410a80190c5e12dc1bf90bb0f8e0fec20e80f3055e17641d840218002147200fc0e9015a43a2008c011004e0b72000c815000219340a280310c6e67fc2868039007e4adc010801f00be038c041802d013a009c39c89b332ca02fc12e825901d202b468f8136805b03e40728081022e43c200fc001006200b4010803f0a1a073c31b864d023201a400f91f5029a171c2e981110092070407c8117046a056a00fc63733fe4adc00f850d003a047c05c81870072023408e851f005e) (ReplayFast.packedGroup 4 0x8c04180dd0012005c198800702623cbc01380e909920974008959513f9008ecc78008802700240c4800314922a54016998f1541000601180008013000c0048028800f005407c800704e10026004801318b10006bc68000806b05d400040339032000200cc2ab003100c69ac8000805f4dc4000402d81960002015c0b70001008ec078000804354d400c401f8136006200dc4610031005e03f8000802b01cc00c401380ae0062005c055003100260298018800f0f24000400586da0002001c009004610dc299800b0212004c0018005006e1f2c0158065000e0414038801500410016000807f1e65000e0008013013a002c08480a313660024011807f086e0e440158065000a00dc1cd8d2300061f3c00b801b00863a9c01e83da802f0064000807f121e2a6c5d68bcf021a31b2002c001072201fc24180170b0a18746918d07000a0582009c38d0017045c011800b001210dc241853301d2007c00380650055001e00c800100fe001c48780d915362eb4019885e801700640008009004601fc21b84830a660e4408b80a30056099c12b806501d201ec00581fd0966243c06c8a2914562a6c5d6885f10ca21a401792d1119a24ec3e5812918d9002601880130906002404e8aaf01f20262004c1090026008c25e8483006a002408880b900c2))) (q (ReplayFast.packedGroup 3 0x8400a801911fa02744b18865004900260228000800f000400581890019000e000804500760004005800700d20364000800700d2000a003c189007600040058a49015e663c55097072f99000e00085e310be218c4328c3525a221c44668035331e2bfc015833500610006001800f002e00440328001000e317c00980d710be30d44768035003e2bca003c001002200241988637000e000c011813132ca0c940808a15097a02cc04b4001802201940048017001e06240038003137e299c5d3802318be2b142ff81ef01de1cbc06e81c70001008e286809d32ca011a008c0030046037404180110182317c71340118006) (q (ReplayFast.packedGroup 2 0x1434073802e800b000400481890006299c0348017331e2ed400280328007000c004850d007218dc0a2864d000267fc08f80070bca03c4070801d06ca024404e811702f5001e00680030002002428680e7000e00ec005802f152d00360018001001218dccff811f0a1a00e40738007028a00ec00580410036) (ReplayFast.packedGroup 0 0x2e00240c480030002002c5338005158a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37418 : (runProg 6 (evenMask 217) (s37418,get4 s37418 0) p37418).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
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
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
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
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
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
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h64 h70 h78 h80 h87 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37418 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3104 124),Z7464,(R u1 Z3 1)⟩,⟨Z1023,Z4604,Z1023,Z1023⟩,⟨Z1599,Z5757,Z1599,Z1599⟩,⟨(R u45 Z2307 45),Z6870,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R Z190 u72 72),Z3465,Z7601,(R Z190 u72 72)⟩,⟨Z1152,Z5016,Z1152,Z1152⟩,⟨Z1807,(R (R Z6106 u16 16) u80 80),Z1807,Z1807⟩,⟨(R u113 Z2516 113),Z7189,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3719,Z7693,(R u43 Z522 43)⟩,⟨(R u26 Z1313 26),(R (R Z5325 u62 62) u126 126),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u70 Z1987 70),Z6404,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u113 Z2714 113),(R (R Z7317 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z830,(R (R Z4247 u62 62) u126 126),(R Z7822 u64 64),Z830⟩,⟨(R u124 Z1458 124),(R Z5535 u87 87),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6766 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2870,(R (R Z7385 u16 16) u80 80),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3239,Z7490,(R u65 Z31 65)⟩,⟨Z1040,Z4690,Z1040,Z1040⟩,⟨Z1625,Z5779,Z1625,Z1625⟩,⟨(R u109 Z2324 109),(R (R Z7062 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u70 Z283 70),Z3525,(R Z7629 u64 64),(R u70 Z283 70)⟩,⟨Z1201,(R (R Z5056 u62 62) u126 126),Z1201,Z1201⟩,⟨Z1864,(R (R Z6235 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u113 Z2550 113),Z7228,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z588 u16 16),Z3799,(R Z7722 u64 64),(R Z588 u16 16)⟩,⟨(R u26 Z1330 26),Z5362,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2032,Z6486,Z2032,Z2032⟩,⟨Z2773,(R (R Z7333 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R Z931 u90 90),Z4312,(R Z7851 u64 64),(R Z931 u90 90)⟩,⟨Z1498,(R Z5565 u87 87),Z1498,Z1498⟩,⟨Z2203,Z6783,Z2203,Z2203⟩,⟨Z2888,Z7402,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u124 Z3308 124),Z7534,(R u65 Z70 65)⟩,⟨Z1096,Z4927,Z1096,Z1096⟩,⟨Z1660,(R (R Z5816 u62 62) u126 126),Z1660,Z1660⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7104,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3595,Z7653,(R (R Z350 u72 72) u87 87)⟩,⟨(R u8 Z1218 8),(R Z5230 u87 87),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1885,(R (R Z6272 u16 16) u80 80),Z1885,Z1885⟩,⟨(R u113 Z2605 113),Z7257,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u45 Z633 45),Z3866,(R Z7758 u64 64),(R u45 Z633 45)⟩,⟨Z1392,Z5392,Z1392,Z1392⟩,⟨(R u8 Z2056 8),Z6622,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2810,(R (R Z7350 u16 16) u80 80),Z2810,Z2810⟩⟩,⟨⟨Z986,(R (R (R Z4415 u62 62) u87 87) u126 126),Z986,Z986⟩,⟨Z1519,(R (R Z5670 u62 62) u126 126),Z1519,Z1519⟩,⟨(R u107 Z2230 107),Z6810,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3011 43),Z7423,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3393,Z7575,(R u65 Z130 65)⟩,⟨(R u70 Z1129 70),(R Z4969 u87 87),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1742,(R (R Z5852 u62 62) u126 126),Z1742,Z1742⟩,⟨(R Z2484 u80 80),(R Z7166 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z446 65),Z3652,Z7673,(R u65 Z446 65)⟩,⟨(R u26 Z1255 26),Z5270,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z1955,Z6310,Z1955,Z1955⟩,⟨(R u124 Z2665 124),(R (R Z7300 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u78 Z716 78),Z4108,Z7784,(R u78 Z716 78)⟩,⟨(R u26 Z1415 26),(R (R Z5479 u62 62) u126 126),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2078,(R (R Z6732 u16 16) u80 80),Z2078,Z2078⟩,⟨Z2841,(R (R Z7366 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z1003,(R (R Z4546 u62 62) u126 126),Z1003,Z1003⟩,⟨Z1577,Z5719,Z1577,Z1577⟩,⟨(R u43 Z2249 43),Z6839,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z3085 124),Z7442,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3143 109),Z7474,(R u65 Z19 65)⟩,⟨Z1028,Z4632,Z1028,Z1028⟩,⟨Z1605,Z5764,Z1605,Z1605⟩,⟨(R u45 Z2311 45),(R Z6880 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z194,Z3491,Z7609,Z194⟩,⟨Z1158,(R (R Z5027 u62 62) u126 126),Z1158,Z1158⟩,⟨(R u107 Z1827 107),(R (R Z6170 u16 16) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2521 113),Z7193,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3758,Z7697,(R u107 Z547 107)⟩,⟨(R u26 Z1317 26),(R Z5331 u87 87),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z1996,Z6450,Z1996,Z1996⟩,⟨(R u113 Z2725 113),(R (R Z7321 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4258 u87 87),(R Z7831 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1467,(R (R (R Z5540 u62 62) u87 87) u126 126),Z1467,Z1467⟩,⟨Z2155,(R (R Z6770 u16 16) u80 80),Z2155,Z2155⟩,⟨Z2875,(R (R Z7389 u16 16) u80 80),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3255,Z7503,(R u1 Z38 1)⟩,⟨Z1045,(R (R Z4702 u62 62) u126 126),Z1045,Z1045⟩,⟨Z1636,Z5785,Z1636,Z1636⟩,⟨(R u109 Z2328 109),(R (R Z7066 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3546,Z7635,(R (R u70 Z296 70) u72 72)⟩,⟨Z1205,Z5198,Z1205,Z1205⟩,⟨Z1870,(R (R Z6246 u16 16) u80 80),Z1870,Z1870⟩,⟨(R u113 Z2554 113),Z7238,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z594,Z3813,Z7733,Z594⟩,⟨Z1365,Z5372,Z1365,Z1365⟩,⟨Z2043,Z6502,Z2043,Z2043⟩,⟨(R Z2784 u126 126),(R (R Z7337 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z936,(R (R Z4364 u62 62) u126 126),Z936,Z936⟩,⟨Z1503,(R (R (R Z5575 u62 62) u87 87) u126 126),Z1503,Z1503⟩,⟨(R u43 Z2212 43),Z6789,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2892,(R Z7410 u64 64),Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3317,Z7552,(R u1 Z90 1)⟩,⟨Z1102,(R (R Z4935 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1669,(R (R Z5826 u62 62) u126 126),Z1669,Z1669⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7120,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u8 Z360 8),Z3615,Z7657,(R u8 Z360 8)⟩,⟨Z1223,Z5247,Z1223,Z1223⟩,⟨Z1889,(R (R Z6280 u16 16) u80 80),Z1889,Z1889⟩,⟨Z2626,Z7279,Z2626,Z2626⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3881,(R Z7765 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1397,Z5404,Z1397,Z1397⟩,⟨Z2060,Z6658,Z2060,Z2060⟩,⟨Z2818,(R (R Z7354 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨Z991,Z4476,Z991,Z991⟩,⟨(R u26 Z1530 26),(R (R Z5691 u62 62) u126 126),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u107 Z2235 107),Z6814,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7427,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3399,Z7579,(R u8 Z159 8)⟩,⟨Z1134,(R Z4978 u87 87),Z1134,Z1134⟩,⟨Z1768,(R (R Z5862 u62 62) u126 126),Z1768,Z1768⟩,⟨(R u49 Z2495 49),(R (R Z7175 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z463,Z3677,(R Z7677 u64 64),Z463⟩,⟨Z1292,Z5276,Z1292,Z1292⟩,⟨(R Z1967 u6 6),Z6318,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u124 Z2669 124),(R (R Z7304 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4120,Z7788,(R Z746 u16 16)⟩,⟨Z1421,(R (R Z5497 u62 62) u126 126),Z1421,Z1421⟩,⟨Z2086,Z6736,Z2086,Z2086⟩,⟨Z2847,(R (R Z7371 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z1007,Z4556,Z1007,Z1007⟩,⟨Z1581,(R (R Z5736 u62 62) u126 126),Z1581,Z1581⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6849,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3091 124),Z7448,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u109 Z3151 109),Z7479,(R u65 Z23 65)⟩,⟨Z1032,Z4648,Z1032,Z1032⟩,⟨Z1614,Z5769,Z1614,Z1614⟩,⟨(R u109 Z2315 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3498,(R Z7617 u64 64),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1162,(R (R Z5034 u62 62) u126 126),Z1162,Z1162⟩,⟨Z1837,Z6196,Z1837,Z1837⟩,⟨(R u49 Z2525 49),(R Z7201 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3762,Z7702,(R u107 Z556 107)⟩,⟨(R u26 Z1321 26),(R Z5335 u87 87),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2020,Z6466,Z2020,Z2020⟩,⟨Z2737,(R (R Z7325 u16 16) u80 80),Z2737,Z2737⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4272,Z7837,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1487,(R Z5545 u87 87),Z1487,Z1487⟩,⟨Z2177,(R (R Z6774 u16 16) u80 80),Z2177,Z2177⟩,⟨Z2880,(R (R Z7393 u16 16) u80 80),Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3262,(R Z7511 u64 64),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1076,(R (R Z4713 u62 62) u126 126),Z1076,Z1076⟩,⟨(R (R Z1649 u16 16) u64 64),Z5792,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 Z2334 45),Z7078,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u8 Z309 8),Z3572,(R Z7642 u64 64),(R u8 Z309 8)⟩,⟨(R u8 Z1209 8),(R (R Z5206 u62 62) u126 126),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1876,(R (R Z6254 u16 16) u80 80),Z1876,Z1876⟩,⟨(R u113 Z2558 113),Z7246,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z611,Z3825,Z7739,Z611⟩,⟨Z1383,Z5377,Z1383,Z1383⟩,⟨Z2048,Z6526,Z2048,Z2048⟩,⟨Z2795,(R (R Z7341 u16 16) u80 80),Z2795,Z2795⟩⟩,⟨⟨Z959,(R Z4378 u87 87),Z959,Z959⟩,⟨Z1509,(R (R (R Z5582 u62 62) u87 87) u126 126),Z1509,Z1509⟩,⟨(R u43 Z2222 43),Z6796,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2937 113),Z7414,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3325,Z7567,(R u65 Z115 65)⟩,⟨Z1110,Z4942,Z1110,Z1110⟩,⟨(R Z1675 u80 80),(R (R Z5833 u62 62) u126 126),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R Z2456 u64 64),Z7142,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z3619,Z7662,(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨Z1245,Z5258,Z1245,Z1245⟩,⟨(R u109 Z1918 109),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2651,(R Z7292 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u109 Z660 109),Z3885,Z7774,(R u109 Z660 109)⟩,⟨Z1407,Z5411,Z1407,Z1407⟩,⟨(R u8 Z2064 8),Z6678,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2830,(R (R Z7358 u16 16) u80 80),Z2830,Z2830⟩⟩,⟨⟨Z995,(R (R Z4506 u62 62) u126 126),Z995,Z995⟩,⟨(R u78 Z1553 78),Z5701,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2239 107),Z6820,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3037 107),Z7431,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z176,Z3434,Z7588,Z176⟩,⟨(R u70 Z1138 70),Z4997,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1774,Z5970,Z1774,Z1774⟩,⟨(R u113 Z2508 113),(R (R Z7179 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3683,Z7682,(R u78 Z492 78)⟩,⟨(R Z1304 u90 90),Z5293,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z1975,Z6336,Z1975,Z1975⟩,⟨(R u124 Z2674 124),(R (R Z7308 u16 16) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z750,Z4206,(R Z7795 u64 64),Z750⟩,⟨Z1430,(R (R Z5508 u62 62) u126 126),Z1430,Z1430⟩,⟨(R Z2097 u72 72),Z6740,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2856,(R (R Z7375 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨Z1011,Z4576,Z1011,Z1011⟩,⟨Z1585,(R (R Z5745 u62 62) u126 126),Z1585,Z1585⟩,⟨(R u107 Z2275 107),Z6853,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 Z3096 124),(R Z7452 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3234 u64 64),(R Z7485 u64 64),(R u65 Z27 65)⟩,⟨Z1036,Z4676,Z1036,Z1036⟩,⟨Z1621,Z5774,Z1621,Z1621⟩,⟨(R u109 Z2320 109),(R (R Z7057 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3510,Z7623,(R u65 Z237 65)⟩,⟨Z1169,Z5047,Z1169,Z1169⟩,⟨Z1856,Z6228,Z1856,Z1856⟩,⟨(R u49 Z2529 49),Z7223,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z565,Z3767,Z7709,Z565⟩,⟨(R u26 Z1325 26),Z5352,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2025,Z6476,Z2025,Z2025⟩,⟨Z2757,(R (R Z7329 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z906,Z4284,Z7843,Z906⟩,⟨Z1494,(R Z5550 u87 87),Z1494,Z1494⟩,⟨Z2197,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2197,Z2197⟩,⟨Z2884,(R (R (R Z7397 u16 16) u64 64) u80 80),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u124 Z3297 124),Z7526,(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1091 u87 87),Z4718,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1653,(R (R Z5805 u62 62) u126 126),Z1653,Z1653⟩,⟨(R u109 Z2360 109),Z7098,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z344,Z3578,Z7648,Z344⟩,⟨(R u8 Z1213 8),(R Z5224 u87 87),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1880,(R (R Z6262 u16 16) u80 80),Z1880,Z1880⟩,⟨(R u49 Z2588 49),Z7251,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z615,Z3831,(R Z7747 u64 64),Z615⟩,⟨Z1388,Z5382,Z1388,Z1388⟩,⟨Z2052,Z6564,Z2052,Z2052⟩,⟨Z2805,(R (R Z7345 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨Z982,(R Z4404 u87 87),Z982,Z982⟩,⟨Z1515,Z5654,Z1515,Z1515⟩,⟨(R u107 Z2226 107),Z6802,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z2975 124),Z7419,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3339,Z7571,(R u65 Z125 65)⟩,⟨Z1125,Z4946,Z1125,Z1125⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5845 u62 62) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7155,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z3635,Z7667,(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5264,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u109 Z1931 109),Z6300,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2659 124),(R (R Z7296 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u78 Z703 78),Z4060,Z7779,(R u78 Z703 78)⟩,⟨Z1411,(R (R (R Z5429 u62 62) u87 87) u126 126),Z1411,Z1411⟩,⟨(R u8 Z2068 8),Z6694,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2837 u87 87),(R (R Z7362 u16 16) u80 80),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z999,Z4514,Z999,Z999⟩,⟨Z1573,Z5713,Z1573,Z1573⟩,⟨(R u43 Z2243 43),Z6824,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3045 107),Z7435,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z183,Z3460,(R Z7596 u64 64),Z183⟩,⟨Z1143,(R (R Z5010 u62 62) u126 126),Z1143,Z1143⟩,⟨Z1781,Z6010,Z1781,Z1781⟩,⟨(R u113 Z2512 113),(R (R Z7183 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3707,(R Z7687 u64 64),(R u78 Z503 78)⟩,⟨(R u26 Z1309 26),Z5306,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u70 Z1982 70),(R Z6348 u64 64),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u49 Z2694 49),(R (R Z7312 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z773 u80 80),Z4236,Z7803,(R Z773 u80 80)⟩,⟨(R u124 Z1448 124),(R (R (R Z5530 u62 62) u87 87) u126 126),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R Z2101 u72 72),(R (R Z6748 u16 16) u80 80),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R Z2866 u64 64),(R (R Z7381 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z1019,(R (R Z4584 u62 62) u126 126),Z1019,Z1019⟩,⟨Z1589,(R (R Z5752 u62 62) u126 126),Z1589,Z1589⟩,⟨(R u45 Z2299 45),(R Z6862 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3100 124),Z7457,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3105,(R Z7467 u64 64),(R u1 Z4 1)⟩,⟨Z1024,(R (R Z4614 u62 62) u126 126),Z1024,Z1024⟩,⟨Z1601,(R (R Z5759 u62 62) u126 126),Z1601,Z1601⟩,⟨(R u45 Z2308 45),(R Z6873 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z191,Z3467,Z7602,Z191⟩,⟨Z1153,(R (R Z5019 u62 62) u126 126),Z1153,Z1153⟩,⟨(R u107 Z1815 107),(R (R Z6108 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2517 113),Z7190,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3721,Z7694,(R u43 Z531 43)⟩,⟨(R u26 Z1314 26),(R Z5328 u87 87),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u70 Z1988 70),Z6416,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u113 Z2718 113),(R (R Z7318 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4248 u62 62) u126 126),Z7823,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u124 Z1459 124),(R Z5536 u87 87),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6767 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2872,(R (R Z7386 u16 16) u80 80),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3241,Z7492,(R u65 Z32 65)⟩,⟨Z1041,Z4692,Z1041,Z1041⟩,⟨Z1626,(R (R Z5781 u62 62) u126 126),Z1626,Z1626⟩,⟨(R u109 Z2325 109),(R (R Z7063 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3540,(R Z7632 u64 64),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1202,(R Z5194 u87 87),Z1202,Z1202⟩,⟨Z1866,(R (R Z6236 u16 16) u80 80),Z1866,Z1866⟩,⟨(R u113 Z2551 113),Z7234,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z590 u16 16),Z3800,Z7728,(R Z590 u16 16)⟩,⟨Z1360,Z5363,Z1360,Z1360⟩,⟨Z2035,(R Z6490 u64 64),Z2035,Z2035⟩,⟨Z2776,(R (R Z7334 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨Z932,Z4344,Z932,Z932⟩,⟨Z1499,(R Z5567 u87 87),Z1499,Z1499⟩,⟨Z2204,Z6784,Z2204,Z2204⟩,⟨Z2889,Z7405,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u124 Z3309 124),Z7536,(R u65 Z71 65)⟩,⟨Z1097,Z4928,Z1097,Z1097⟩,⟨Z1662,Z5818,Z1662,Z1662⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7109,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3602,Z7654,(R (R Z351 u72 72) u87 87)⟩,⟨Z1219,(R Z5231 u87 87),Z1219,Z1219⟩,⟨Z1886,(R (R Z6274 u16 16) u80 80),Z1886,Z1886⟩,⟨(R u113 Z2613 113),Z7263,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u45 Z634 45),Z3868,Z7759,(R u45 Z634 45)⟩,⟨Z1393,Z5393,Z1393,Z1393⟩,⟨Z2057,Z6638,Z2057,Z2057⟩,⟨Z2813,(R (R Z7351 u16 16) u80 80),Z2813,Z2813⟩⟩,⟨⟨(R Z988 u87 87),(R (R (R Z4416 u62 62) u87 87) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u26 Z1520 26),Z5671,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2232 107),Z6811,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3015 43),Z7424,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨Z139,Z3394,Z7576,Z139⟩,⟨(R u70 Z1131 70),(R Z4970 u87 87),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1754,(R (R Z5855 u62 62) u126 126),Z1754,Z1754⟩,⟨(R Z2485 u80 80),(R Z7169 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z449 65),Z3654,Z7674,(R u65 Z449 65)⟩,⟨(R u26 Z1258 26),Z5271,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z1960,Z6312,Z1960,Z1960⟩,⟨Z2666,(R (R Z7301 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (R Z4114 u62 62) u126 126),Z7785,(R u78 (R u70 Z717 70) 78)⟩,⟨(R u26 Z1416 26),(R (R Z5486 u62 62) u126 126),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2080,Z6733,Z2080,Z2080⟩,⟨Z2843,(R (R Z7367 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z1004,(R (R Z4548 u62 62) u126 126),Z1004,Z1004⟩,⟨Z1578,(R (R Z5723 u62 62) u126 126),Z1578,Z1578⟩,⟨(R u43 Z2251 43),Z6843,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3087 124),(R Z7443 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3145 109),Z7475,(R u65 Z20 65)⟩,⟨Z1029,Z4636,Z1029,Z1029⟩,⟨Z1608,(R (R Z5766 u62 62) u126 126),Z1608,Z1608⟩,⟨(R u45 Z2312 45),(R Z6882 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3493,(R Z7611 u64 64),(R u1 Z206 1)⟩,⟨Z1159,Z5029,Z1159,Z1159⟩,⟨(R u107 Z1828 107),(R (R Z6172 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2522,Z7196,Z2522,Z2522⟩⟩,⟨⟨(R u107 Z548 107),Z3759,Z7699,(R u107 Z548 107)⟩,⟨(R u26 Z1318 26),(R Z5332 u87 87),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2006,Z6456,Z2006,Z2006⟩,⟨(R u113 Z2726 113),(R (R Z7322 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4266,Z7833,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1468,(R Z5541 u87 87),Z1468,Z1468⟩,⟨Z2170,(R (R Z6771 u16 16) u80 80),Z2170,Z2170⟩,⟨Z2876,(R (R Z7390 u16 16) u80 80),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3258,Z7504,(R u1 Z39 1)⟩,⟨Z1063,(R (R Z4703 u62 62) u126 126),Z1063,Z1063⟩,⟨(R Z1646 u16 16),(R (R Z5788 u62 62) u126 126),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2329,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z300,Z3559,Z7637,Z300⟩,⟨Z1206,Z5199,Z1206,Z1206⟩,⟨Z1873,(R (R Z6248 u16 16) u80 80),Z1873,Z1873⟩,⟨(R u113 Z2555 113),Z7239,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z599,Z3817,Z7735,Z599⟩,⟨Z1371,Z5374,Z1371,Z1371⟩,⟨Z2044,Z6504,Z2044,Z2044⟩,⟨(R Z2785 u126 126),(R (R Z7338 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z941,Z4368,Z941,Z941⟩,⟨Z1505,(R Z5576 u87 87),Z1505,Z1505⟩,⟨(R u43 Z2213 43),(R Z6792 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2924 113),Z7411,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3322,Z7555,(R u1 Z91 1)⟩,⟨Z1104,(R Z4938 u87 87),Z1104,Z1104⟩,⟨(R Z1672 u80 80),Z5828,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7129,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u8 Z363 8),Z3616,Z7658,(R u8 Z363 8)⟩,⟨Z1238,Z5248,Z1238,Z1238⟩,⟨(R u45 Z1892 45),(R (R Z6282 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2628,Z7281,Z2628,Z2628⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3882,(R Z7768 u64 64),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1398,(R (R Z5406 u62 62) u126 126),Z1398,Z1398⟩,⟨Z2061,Z6660,Z2061,Z2061⟩,⟨Z2819,(R (R Z7355 u16 16) u80 80),Z2819,Z2819⟩⟩,⟨⟨Z992,Z4480,Z992,Z992⟩,⟨(R (R Z1543 u14 14) u62 62),Z5693,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u107 Z2236 107),(R Z6817 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7428,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3401,Z7580,(R u8 Z160 8)⟩,⟨(R u70 Z1135 70),Z4992,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1769,(R (R Z5864 u62 62) u126 126),Z1769,Z1769⟩,⟨(R u49 Z2505 49),(R (R Z7176 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u26 Z473 26),Z3679,Z7678,(R u26 Z473 26)⟩,⟨Z1293,Z5279,Z1293,Z1293⟩,⟨(R Z1969 u6 6),Z6330,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u124 Z2671 124),(R (R Z7305 u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4192,(R Z7790 u64 64),(R Z747 u16 16)⟩,⟨(R u26 Z1424 26),(R (R Z5501 u62 62) u126 126),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2087,Z6737,Z2087,Z2087⟩,⟨Z2850,(R (R Z7372 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z1008,Z4558,Z1008,Z1008⟩,⟨Z1582,Z5737,Z1582,Z1582⟩,⟨(R u107 Z2272 107),Z6850,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z3093 124),Z7449,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3153 u126 126),(R Z7482 u64 64),(R u65 Z24 65)⟩,⟨Z1033,Z4656,Z1033,Z1033⟩,⟨Z1617,Z5770,Z1617,Z1617⟩,⟨(R u109 Z2316 109),(R (R Z7054 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3500,Z7618,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1164,Z5036,Z1164,Z1164⟩,⟨Z1849,Z6202,Z1849,Z1849⟩,⟨(R u49 Z2526 49),Z7215,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3763,Z7703,(R u107 Z557 107)⟩,⟨(R u26 Z1322 26),(R Z5336 u87 87),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2021,Z6470,Z2021,Z2021⟩,⟨Z2746,(R (R Z7326 u16 16) u80 80),Z2746,Z2746⟩⟩,⟨⟨Z883,Z4274,Z7838,Z883⟩,⟨Z1488,(R Z5546 u87 87),Z1488,Z1488⟩,⟨Z2178,(R (R Z6775 u16 16) u80 80),Z2178,Z2178⟩,⟨Z2881,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3263,Z7513,(R u65 Z63 65)⟩,⟨Z1077,(R (R Z4714 u62 62) u126 126),Z1077,Z1077⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5794 u62 62) u126 126),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2356 109),Z7079,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u8 Z310 8),Z3574,Z7643,(R u8 Z310 8)⟩,⟨Z1210,Z5207,Z1210,Z1210⟩,⟨Z1877,(R (R Z6256 u16 16) u80 80),Z1877,Z1877⟩,⟨Z2574,(R Z7247 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R Z612 u80 80),Z3826,(R Z7740 u64 64),(R Z612 u80 80)⟩,⟨Z1385,Z5378,Z1385,Z1385⟩,⟨Z2049,(R Z6530 u64 64),Z2049,Z2049⟩,⟨Z2796,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z960,(R Z4382 u87 87),Z960,Z960⟩,⟨Z1510,(R Z5583 u87 87),Z1510,Z1510⟩,⟨(R u43 Z2223 43),Z6797,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2942,Z7415,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3327,Z7568,(R u65 Z116 65)⟩,⟨Z1113,Z4943,Z1113,Z1113⟩,⟨(R Z1677 u80 80),(R (R Z5837 u62 62) u126 126),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R Z2457 u16 16),(R Z7144 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z3620,Z7663,(R u8 (R Z376 u6 6) 8)⟩,⟨(R (R Z1248 u72 72) u87 87),Z5259,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u109 Z1924 109),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2652 u60 60),(R (R Z7293 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u109 Z663 109),Z3886,(R Z7775 u64 64),(R u109 Z663 109)⟩,⟨Z1408,(R (R Z5413 u62 62) u126 126),Z1408,Z1408⟩,⟨(R u8 Z2065 8),(R Z6686 u64 64),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2834,(R (R Z7359 u16 16) u80 80),Z2834,Z2834⟩⟩,⟨⟨Z996,(R (R Z4508 u62 62) u126 126),Z996,Z996⟩,⟨(R u78 Z1559 78),(R (R Z5703 u62 62) u126 126),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2240 107),Z6821,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3041 107),Z7432,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z177,Z3436,Z7591,Z177⟩,⟨Z1139,(R (R Z5000 u62 62) u126 126),Z1139,Z1139⟩,⟨Z1778,Z5972,Z1778,Z1778⟩,⟨(R u113 Z2509 113),(R (R Z7180 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3684,Z7683,(R u78 Z496 78)⟩,⟨(R Z1305 u90 90),(R (R Z5296 u62 62) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u70 Z1976 70),Z6342,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2677,(R (R Z7309 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z761,Z4208,(R Z7796 u64 64),Z761⟩,⟨Z1445,(R Z5521 u87 87),Z1445,Z1445⟩,⟨(R Z2098 u72 72),Z6742,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2859,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z1016,(R (R Z4581 u62 62) u126 126),Z1016,Z1016⟩,⟨Z1586,Z5746,Z1586,Z1586⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6855 u64 64),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3097 124),Z7453,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3235 u64 64),Z7486,(R u65 Z28 65)⟩,⟨Z1037,Z4680,Z1037,Z1037⟩,⟨(R Z1622 u87 87),Z5775,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2321 109),(R (R Z7058 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3517,(R Z7626 u64 64),(R u65 Z239 65)⟩,⟨Z1170,(R (R Z5049 u62 62) u126 126),Z1170,Z1170⟩,⟨Z1859,(R Z6232 u64 64),Z1859,Z1859⟩,⟨(R u49 Z2530 49),Z7225,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z579,Z3774,(R Z7711 u64 64),Z579⟩,⟨(R u26 Z1326 26),Z5353,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2026,Z6478,Z2026,Z2026⟩,⟨Z2763,(R (R Z7330 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨Z921,Z4296,(R Z7845 u64 64),Z921⟩,⟨Z1495,(R (R (R Z5557 u62 62) u87 87) u126 126),Z1495,Z1495⟩,⟨Z2198,Z6779,Z2198,Z2198⟩,⟨Z2885,Z7398,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3298,Z7527,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1093,Z4720,Z1093,Z1093⟩,⟨Z1655,Z5807,Z1655,Z1655⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7099,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3579,Z7650,(R (R Z347 u72 72) u87 87)⟩,⟨(R u8 Z1215 8),(R Z5225 u87 87),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1881,(R (R Z6264 u16 16) u80 80),Z1881,Z1881⟩,⟨(R u113 Z2602 113),Z7253,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z616 u80 80),Z3832,Z7754,(R Z616 u80 80)⟩,⟨Z1389,Z5385,Z1389,Z1389⟩,⟨(R u8 Z2053 8),Z6578,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2807,(R (R Z7347 u16 16) u80 80),Z2807,Z2807⟩⟩,⟨⟨(R Z983 u87 87),(R Z4408 u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1516,(R (R Z5661 u62 62) u126 126),Z1516,Z1516⟩,⟨(R u107 Z2227 107),(R Z6805 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z2986 124),Z7420,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3357,Z7572,(R u65 Z126 65)⟩,⟨Z1126,Z4947,Z1126,Z1126⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5846,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2478,Z7158,Z2478,Z2478⟩⟩,⟨⟨Z429,Z3639,Z7668,Z429⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z5266 u62 62) u126 126),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z1939,Z6302,Z1939,Z1939⟩,⟨Z2660,(R (R Z7297 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R Z4068 u87 87),(R Z7781 u64 64),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1412,(R (R Z5452 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u8 Z2069 8),(R Z6708 u64 64),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2838 u87 87),(R (R Z7363 u16 16) u80 80),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z1000,Z4534,Z1000,Z1000⟩,⟨Z1574,(R (R Z5715 u62 62) u126 126),Z1574,Z1574⟩,⟨(R u43 Z2244 43),Z6825,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3079 124),Z7438,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨Z187,Z3462,Z7597,Z187⟩,⟨Z1149,Z5011,Z1149,Z1149⟩,⟨Z1782,Z6012,Z1782,Z1782⟩,⟨(R u113 Z2513 113),(R (R Z7184 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z509 u90 90),Z3708,Z7688,(R Z509 u90 90)⟩,⟨(R u26 Z1310 26),(R (R Z5308 u62 62) u126 126),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u70 Z1984 70),Z6356,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u113 Z2708 113),(R (R Z7314 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z774 u80 80),Z4240,(R Z7816 u64 64),(R Z774 u80 80)⟩,⟨(R u124 Z1449 124),(R Z5532 u87 87),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6752,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2867,(R (R (R Z7382 u16 16) u64 64) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z1020,Z4586,Z1020,Z1020⟩,⟨Z1590,Z5753,Z1590,Z1590⟩,⟨(R u45 Z2300 45),Z6865,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3101 124),Z7458,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u45 Z3117 45),Z7468,(R u1 Z8 1)⟩,⟨Z1026,(R (R Z4616 u62 62) u126 126),Z1026,Z1026⟩,⟨Z1602,Z5761,Z1602,Z1602⟩,⟨(R u45 Z2309 45),Z6874,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R Z192 u72 72),Z3488,(R Z7604 u64 64),(R Z192 u72 72)⟩,⟨Z1154,Z5020,Z1154,Z1154⟩,⟨(R u107 Z1818 107),Z6122,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2518 113),Z7191,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3735,Z7695,(R u107 Z542 107)⟩,⟨(R u26 Z1315 26),(R Z5329 u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u70 Z1989 70),Z6428,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u113 Z2719 113),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4250,Z7828,(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1460 u90 90),(R Z5537 u87 87),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6768 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2873,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3242,Z7501,(R u65 Z34 65)⟩,⟨Z1042,Z4696,Z1042,Z1042⟩,⟨Z1627,Z5782,Z1627,Z1627⟩,⟨(R u109 Z2326 109),(R (R Z7064 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3543,Z7633,(R u78 (R u70 Z291 70) 78)⟩,⟨Z1203,Z5196,Z1203,Z1203⟩,⟨Z1867,(R (R Z6242 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u113 Z2552 113),Z7236,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z591 u16 16),Z3810,(R Z7731 u64 64),(R Z591 u16 16)⟩,⟨Z1361,Z5364,Z1361,Z1361⟩,⟨Z2038,(R Z6492 u64 64),Z2038,Z2038⟩,⟨(R Z2781 u126 126),(R (R Z7335 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z933 u90 90),Z4356,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1500,(R Z5568 u87 87),Z1500,Z1500⟩,⟨Z2206,Z6786,Z2206,Z2206⟩,⟨Z2890,Z7406,Z2890,Z2890⟩⟩⟩,⟨⟨⟨Z88,Z3310,(R Z7538 u64 64),Z88⟩,⟨Z1099,Z4931,Z1099,Z1099⟩,⟨Z1664,Z5819,Z1664,Z1664⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7110,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z352 u87 87),Z3613,Z7655,(R Z352 u87 87)⟩,⟨(R u8 Z1220 8),(R (R (R Z5233 u62 62) u87 87) u126 126),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z1887,(R (R Z6276 u16 16) u80 80),Z1887,Z1887⟩,⟨(R u113 Z2614 113),(R Z7264 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3875,(R Z7762 u64 64),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1394,(R (R Z5395 u62 62) u126 126),Z1394,Z1394⟩,⟨(R u8 Z2058 8),Z6646,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2815,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2815,Z2815⟩⟩,⟨⟨Z989,(R Z4420 u87 87),Z989,Z989⟩,⟨Z1521,(R (R Z5678 u62 62) u126 126),Z1521,Z1521⟩,⟨(R u107 Z2233 107),Z6812,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3016 43),Z7425,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨Z141,Z3395,(R Z7577 u64 64),Z141⟩,⟨Z1132,(R Z4974 u87 87),Z1132,Z1132⟩,⟨Z1755,Z5856,Z1755,Z1755⟩,⟨(R Z2486 u80 80),(R (R Z7173 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z455,Z3672,Z7675,Z455⟩,⟨Z1270,Z5273,Z1270,Z1270⟩,⟨(R Z1965 u6 6),Z6314,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2667,(R (R Z7302 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z4116 u62 62) u126 126),(R Z7786 u64 64),(R (R u78 Z720 78) u80 80)⟩,⟨Z1418,Z5490,Z1418,Z1418⟩,⟨Z2081,Z6734,Z2081,Z2081⟩,⟨Z2844,(R (R Z7368 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z1005,Z4550,Z1005,Z1005⟩,⟨Z1579,(R (R Z5730 u62 62) u126 126),Z1579,Z1579⟩,⟨(R u107 Z2269 107),Z6844,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z3089 124),Z7444,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z3147 109),Z7477,(R u65 Z21 65)⟩,⟨Z1030,(R (R Z4642 u62 62) u126 126),Z1030,Z1030⟩,⟨Z1610,Z5767,Z1610,Z1610⟩,⟨(R u109 Z2313 109),(R Z6883 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3495,Z7612,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1160,Z5031,Z1160,Z1160⟩,⟨(R u107 Z1830 107),Z6176,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2523 49),Z7198,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3760,Z7700,(R u107 Z551 107)⟩,⟨(R u26 Z1319 26),(R Z5333 u87 87),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2017,Z6458,Z2017,Z2017⟩,⟨Z2731,(R (R Z7323 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4268,Z7834,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1471,(R Z5543 u87 87),Z1471,Z1471⟩,⟨Z2175,(R (R Z6772 u16 16) u80 80),Z2175,Z2175⟩,⟨Z2877,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3260,Z7507,(R u1 Z44 1)⟩,⟨Z1064,(R (R Z4704 u62 62) u126 126),Z1064,Z1064⟩,⟨(R Z1647 u64 64),Z5789,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u45 Z2330 45),Z7069,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u8 Z304 8),Z3564,Z7639,(R u8 Z304 8)⟩,⟨(R u8 Z1207 8),Z5201,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1874,(R (R Z6250 u16 16) u80 80),Z1874,Z1874⟩,⟨(R u113 Z2556 113),Z7242,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z605,Z3818,Z7737,Z605⟩,⟨Z1381,Z5375,Z1381,Z1381⟩,⟨Z2046,Z6506,Z2046,Z2046⟩,⟨(R Z2786 u126 126),(R (R Z7339 u16 16) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z957,(R Z4374 u87 87),Z957,Z957⟩,⟨Z1506,(R (R (R Z5579 u62 62) u87 87) u126 126),Z1506,Z1506⟩,⟨(R u43 Z2214 43),Z6793,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2928 113),Z7412,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3323,(R Z7556 u64 64),(R u1 Z92 1)⟩,⟨Z1106,Z4940,Z1106,Z1106⟩,⟨Z1673,(R (R Z5830 u62 62) u126 126),Z1673,Z1673⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7139,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u8 Z372 8),Z3617,(R Z7659 u64 64),(R u8 Z372 8)⟩,⟨Z1240,(R (R Z5256 u62 62) u126 126),Z1240,Z1240⟩,⟨(R u45 Z1898 45),(R (R Z6286 u16 16) u80 80),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2647,Z7288,Z2647,Z2647⟩⟩,⟨⟨(R u109 Z657 109),Z3883,Z7772,(R u109 Z657 109)⟩,⟨Z1401,Z5408,Z1401,Z1401⟩,⟨(R u8 Z2062 8),Z6664,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2821,(R (R Z7356 u16 16) u80 80),Z2821,Z2821⟩⟩,⟨⟨Z993,Z4484,Z993,Z993⟩,⟨Z1547,(R (R Z5696 u62 62) u126 126),Z1547,Z1547⟩,⟨(R u107 Z2237 107),Z6818,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7429,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨Z165,Z3432,Z7584,Z165⟩,⟨Z1136,Z4993,Z1136,Z1136⟩,⟨Z1771,(R (R Z5868 u62 62) u126 126),Z1771,Z1771⟩,⟨(R u113 Z2506 113),(R (R Z7177 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u26 Z475 26),Z3680,Z7679,(R u26 Z475 26)⟩,⟨(R Z1301 u90 90),(R (R Z5283 u62 62) u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z1970,Z6332,Z1970,Z1970⟩,⟨(R u124 Z2672 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4196,Z7791,(R Z748 u16 16)⟩,⟨(R u26 Z1425 26),(R (R Z5504 u62 62) u126 126),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨Z2089,Z6738,Z2089,Z2089⟩,⟨Z2852,(R (R Z7373 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z1009,Z4568,Z1009,Z1009⟩,⟨Z1583,(R (R Z5741 u62 62) u126 126),Z1583,Z1583⟩,⟨(R u107 Z2273 107),Z6851,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z3094 124),Z7450,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3211,Z7483,(R u65 Z25 65)⟩,⟨Z1034,(R (R Z4666 u62 62) u126 126),Z1034,Z1034⟩,⟨(R Z1619 u87 87),(R (R Z5772 u62 62) u126 126),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2317 109),(R (R Z7055 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3501,Z7619,(R u65 Z232 65)⟩,⟨Z1166,(R (R Z5040 u62 62) u126 126),Z1166,Z1166⟩,⟨Z1850,Z6206,Z1850,Z1850⟩,⟨(R u49 Z2527 49),Z7217,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u107 Z558 107),Z3764,(R Z7704 u64 64),(R u107 Z558 107)⟩,⟨(R u26 Z1323 26),(R (R (R Z5338 u62 62) u87 87) u126 126),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2022,Z6472,Z2022,Z2022⟩,⟨Z2750,(R (R Z7327 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R u26 Z894 26),Z4276,(R Z7839 u64 64),(R u26 Z894 26)⟩,⟨Z1489,(R Z5547 u87 87),Z1489,Z1489⟩,⟨Z2195,(R (R Z6776 u16 16) u80 80),Z2195,Z2195⟩,⟨Z2882,(R (R Z7395 u16 16) u80 80),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3295 124),Z7514,(R u65 Z64 65)⟩,⟨(R Z1089 u87 87),(R (R Z4715 u62 62) u126 126),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5798,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 Z2357 109),Z7087,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z320,Z3575,Z7646,Z320⟩,⟨(R u8 Z1211 8),(R (R Z5220 u62 62) u126 126),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1878,(R (R Z6258 u16 16) u80 80),Z1878,Z1878⟩,⟨(R u49 Z2576 49),Z7248,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z613 u80 80),Z3829,Z7742,(R Z613 u80 80)⟩,⟨Z1386,(R (R Z5380 u62 62) u126 126),Z1386,Z1386⟩,⟨Z2050,(R Z6532 u64 64),Z2050,Z2050⟩,⟨Z2797,(R (R Z7343 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨Z970,(R Z4384 u87 87),Z970,Z970⟩,⟨Z1513,(R (R (R Z5586 u62 62) u87 87) u126 126),Z1513,Z1513⟩,⟨(R u43 Z2224 43),Z6798,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2946,Z7417,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3328,Z7569,(R u65 Z117 65)⟩,⟨Z1122,Z4944,Z1122,Z1122⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5841 u62 62) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7149,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z3632,Z7664,(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨(R Z1249 u87 87),Z5260,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u109 Z1925 109),Z6296,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2653 u60 60),(R (R Z7294 u16 16) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z3967 u62 62) u126 126),Z7776,(R u109 Z664 109)⟩,⟨Z1409,Z5414,Z1409,Z1409⟩,⟨Z2066,(R Z6688 u64 64),Z2066,Z2066⟩,⟨(R Z2835 u87 87),(R (R Z7360 u16 16) u80 80),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z997,Z4510,Z997,Z997⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z5707 u62 62) u126 126),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u107 Z2241 107),Z6822,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3042 107),(R Z7433 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨Z181,Z3437,Z7593,Z181⟩,⟨(R u70 Z1140 70),Z5003,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1779,Z5982,Z1779,Z1779⟩,⟨(R u113 Z2510 113),(R (R Z7181 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3686,(R Z7684 u64 64),(R u78 Z498 78)⟩,⟨Z1306,(R (R Z5301 u62 62) u126 126),Z1306,Z1306⟩,⟨(R u70 Z1979 70),Z6344,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u49 Z2682 49),(R (R Z7310 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z767,Z4216,Z7797,Z767⟩,⟨(R u124 Z1446 124),(R Z5522 u87 87),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2099 u72 72),Z6745,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R Z2864 u64 64),(R (R Z7377 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z1017,(R (R Z4582 u62 62) u126 126),Z1017,Z1017⟩,⟨Z1587,(R (R Z5748 u62 62) u126 126),Z1587,Z1587⟩,⟨(R u107 Z2277 107),Z6856,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z3098 124),Z7455,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3236 u64 64),(R Z7487 u64 64),(R u65 Z29 65)⟩,⟨Z1038,(R (R Z4686 u62 62) u126 126),Z1038,Z1038⟩,⟨(R Z1623 u87 87),(R (R Z5777 u62 62) u126 126),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2322 109),(R (R Z7059 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3519,Z7627,(R u78 (R u70 Z281 70) 78)⟩,⟨Z1172,Z5050,Z1172,Z1172⟩,⟨Z1862,(R (R Z6233 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u49 Z2532 49),(R Z7226 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z586 u16 16),Z3793,Z7720,(R Z586 u16 16)⟩,⟨(R u26 Z1327 26),Z5358,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2028,Z6480,Z2028,Z2028⟩,⟨Z2764,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z922,(R (R Z4306 u62 62) u126 126),(R Z7847 u64 64),Z922⟩,⟨Z1496,(R Z5558 u87 87),Z1496,Z1496⟩,⟨Z2201,Z6780,Z2201,Z2201⟩,⟨Z2886,Z7399,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3299,Z7532,(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1094 u87 87),(R (R Z4730 u62 62) u126 126),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1656,(R (R Z5809 u62 62) u126 126),Z1656,Z1656⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7101,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R Z348 u72 72),Z3589,(R Z7651 u64 64),(R Z348 u72 72)⟩,⟨Z1216,(R Z5226 u87 87),Z1216,Z1216⟩,⟨Z1882,(R (R Z6266 u16 16) u80 80),Z1882,Z1882⟩,⟨(R u113 Z2603 113),Z7255,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z617 u80 80),Z3854,Z7755,(R Z617 u80 80)⟩,⟨Z1390,(R (R Z5388 u62 62) u126 126),Z1390,Z1390⟩,⟨Z2054,Z6586,Z2054,Z2054⟩,⟨Z2808,(R (R Z7348 u16 16) u80 80),Z2808,Z2808⟩⟩,⟨⟨(R Z984 u87 87),(R (R (R Z4413 u62 62) u87 87) u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1517,Z5662,Z1517,Z1517⟩,⟨(R u107 Z2228 107),Z6806,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7421,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3359,Z7573,(R u65 Z127 65)⟩,⟨(R u70 Z1127 70),(R (R Z4950 u62 62) u126 126),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5848 u62 62) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2482,Z7160,Z2482,Z2482⟩⟩,⟨⟨(R u65 Z434 65),Z3641,Z7669,(R u65 Z434 65)⟩,⟨(R Z1253 u72 72),Z5267,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z1943,Z6304,Z1943,Z1943⟩,⟨(R u124 Z2662 124),(R (R Z7298 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z4088,Z7782,(R u78 (R u70 Z714 70) 78)⟩,⟨Z1413,(R (R Z5462 u62 62) u126 126),Z1413,Z1413⟩,⟨Z2076,(R Z6710 u64 64),Z2076,Z2076⟩,⟨(R Z2839 u87 87),(R (R Z7364 u16 16) u80 80),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z1001,Z4536,Z1001,Z1001⟩,⟨Z1575,Z5716,Z1575,Z1575⟩,⟨(R u43 Z2246 43),(R Z6828 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z3082 124),Z7440,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3463,Z7599,(R Z188 u72 72)⟩,⟨Z1150,Z5013,Z1150,Z1150⟩,⟨Z1784,(R Z6026 u64 64),Z1784,Z1784⟩,⟨(R u113 Z2514 113),(R (R Z7186 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z512,Z3712,Z7689,Z512⟩,⟨(R u26 Z1311 26),Z5309,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u70 Z1985 70),Z6364,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u113 Z2712 113),(R (R Z7315 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4245 u62 62) u126 126),(R Z7817 u64 64),(R Z775 u80 80)⟩,⟨Z1456,(R Z5533 u87 87),Z1456,Z1456⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6764 u16 16) u80 80),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2868,(R (R Z7383 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z1021,Z4588,Z1021,Z1021⟩,⟨Z1591,Z5754,Z1591,Z1591⟩,⟨(R u45 Z2301 45),(R Z6868 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3102 124),Z7459,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u45 Z3121 45),Z7469,(R u1 Z18 1)⟩,⟨Z1027,Z4620,Z1027,Z1027⟩,⟨Z1604,Z5763,Z1604,Z1604⟩,⟨(R u45 Z2310 45),(R Z6877 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R Z193 u72 72),Z3489,Z7608,(R Z193 u72 72)⟩,⟨Z1155,Z5023,Z1155,Z1155⟩,⟨(R u107 Z1819 107),Z6148,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2519 113),Z7192,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3756,(R Z7696 u64 64),(R u107 Z545 107)⟩,⟨(R u26 Z1316 26),(R Z5330 u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z1990,Z6434,Z1990,Z1990⟩,⟨(R u113 Z2720 113),(R (R Z7320 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4252,(R Z7829 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1466,(R Z5538 u87 87),Z1466,Z1466⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6769 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2874,(R (R Z7388 u16 16) u80 80),Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3246,Z7502,(R u1 Z37 1)⟩,⟨Z1044,(R (R Z4701 u62 62) u126 126),Z1044,Z1044⟩,⟨Z1630,(R (R Z5784 u62 62) u126 126),Z1630,Z1630⟩,⟨(R u109 Z2327 109),(R (R Z7065 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3545,Z7634,(R u78 (R u70 Z293 70) 78)⟩,⟨(R u8 Z1204 8),Z5197,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1869,(R (R Z6244 u16 16) u80 80),Z1869,Z1869⟩,⟨(R u113 Z2553 113),(R Z7237 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z593,Z3811,(R Z7732 u64 64),Z593⟩,⟨Z1362,(R (R Z5371 u62 62) u126 126),Z1362,Z1362⟩,⟨Z2041,Z6494,Z2041,Z2041⟩,⟨(R Z2782 u126 126),(R (R Z7336 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4362 u62 62) u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1501,(R (R (R Z5570 u62 62) u87 87) u126 126),Z1501,Z1501⟩,⟨(R u43 Z2210 43),Z6788,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2891,Z7407,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3314 u126 126),(R Z7551 u64 64),(R u1 Z89 1)⟩,⟨Z1100,Z4932,Z1100,Z1100⟩,⟨Z1666,(R (R Z5821 u62 62) u126 126),Z1666,Z1666⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7117 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u8 Z359 8),Z3614,Z7656,(R u8 Z359 8)⟩,⟨(R u8 Z1221 8),(R Z5234 u87 87),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1888,(R (R Z6278 u16 16) u80 80),Z1888,Z1888⟩,⟨(R u113 Z2617 113),(R Z7271 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3880,Z7764,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1395,(R (R Z5401 u62 62) u126 126),Z1395,Z1395⟩,⟨(R u8 Z2059 8),(R Z6652 u64 64),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2816,(R (R Z7353 u16 16) u80 80),Z2816,Z2816⟩⟩,⟨⟨Z990,Z4470,Z990,Z990⟩,⟨(R u26 Z1524 26),(R (R Z5685 u62 62) u126 126),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2234 107),Z6813,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3018 43),Z7426,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3397,Z7578,(R u8 Z158 8)⟩,⟨(R u70 Z1133 70),(R (R (R Z4977 u62 62) u87 87) u126 126),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1756,(R (R Z5858 u62 62) u126 126),Z1756,Z1756⟩,⟨(R u49 Z2490 49),(R (R Z7174 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z459,Z3675,Z7676,Z459⟩,⟨Z1280,(R (R Z5275 u62 62) u126 126),Z1280,Z1280⟩,⟨(R Z1966 u6 6),Z6316,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u124 Z2668 124),(R (R Z7303 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z724,Z4118,Z7787,Z724⟩,⟨Z1419,(R (R Z5492 u62 62) u126 126),Z1419,Z1419⟩,⟨Z2083,Z6735,Z2083,Z2083⟩,⟨Z2846,(R (R (R Z7369 u16 16) u64 64) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z1006,Z4552,Z1006,Z1006⟩,⟨Z1580,Z5734,Z1580,Z1580⟩,⟨(R u107 Z2270 107),(R Z6847 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3090 124),Z7447,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u109 Z3150 109),(R Z7478 u64 64),(R u65 Z22 65)⟩,⟨Z1031,(R (R Z4644 u62 62) u126 126),Z1031,Z1031⟩,⟨Z1611,Z5768,Z1611,Z1611⟩,⟨(R u109 Z2314 109),(R (R Z7037 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3496,Z7613,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1161,Z5032,Z1161,Z1161⟩,⟨Z1833,Z6186,Z1833,Z1833⟩,⟨(R u49 Z2524 49),Z7200,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3761,Z7701,(R u107 Z554 107)⟩,⟨(R u26 Z1320 26),(R Z5334 u87 87),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2018,Z6460,Z2018,Z2018⟩,⟨Z2734,(R (R Z7324 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4270,(R Z7836 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1477,(R Z5544 u87 87),Z1477,Z1477⟩,⟨Z2176,(R (R Z6773 u16 16) u80 80),Z2176,Z2176⟩,⟨Z2879,(R (R Z7392 u16 16) u80 80),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3261,Z7508,(R u1 Z45 1)⟩,⟨Z1065,Z4708,Z1065,Z1065⟩,⟨(R (R Z1648 u16 16) u64 64),Z5791,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 Z2331 45),Z7073,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u8 Z308 8),Z3569,Z7641,(R u8 Z308 8)⟩,⟨Z1208,Z5203,Z1208,Z1208⟩,⟨Z1875,(R (R Z6252 u16 16) u80 80),Z1875,Z1875⟩,⟨(R u113 Z2557 113),Z7244,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z607,Z3823,Z7738,Z607⟩,⟨Z1382,Z5376,Z1382,Z1382⟩,⟨Z2047,Z6518,Z2047,Z2047⟩,⟨Z2787,(R (R Z7340 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z958,(R Z4376 u87 87),Z958,Z958⟩,⟨Z1507,(R Z5580 u87 87),Z1507,Z1507⟩,⟨(R u43 Z2221 43),Z6794,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2934 113),Z7413,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3324,(R Z7560 u64 64),(R u1 Z100 1)⟩,⟨Z1108,Z4941,Z1108,Z1108⟩,⟨(R Z1674 u80 80),Z5831,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨Z2435,Z7141,Z2435,Z2435⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),Z3618,Z7661,(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨Z1242,Z5257,Z1242,Z1242⟩,⟨(R u45 Z1899 45),(R (R Z6288 u16 16) u80 80),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2650 u60 60),(R Z7289 u64 64),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u109 Z659 109),Z3884,Z7773,(R u109 Z659 109)⟩,⟨Z1404,(R (R Z5410 u62 62) u126 126),Z1404,Z1404⟩,⟨Z2063,Z6674,Z2063,Z2063⟩,⟨Z2827,(R (R Z7357 u16 16) u80 80),Z2827,Z2827⟩⟩,⟨⟨Z994,Z4496,Z994,Z994⟩,⟨(R u78 Z1548 78),(R (R Z5700 u62 62) u126 126),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2238 107),Z6819,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7430,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨Z175,Z3433,(R Z7587 u64 64),Z175⟩,⟨(R u70 Z1137 70),Z4994,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1772,(R (R Z5871 u62 62) u126 126),Z1772,Z1772⟩,⟨(R u113 Z2507 113),(R (R Z7178 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3682,(R Z7681 u64 64),(R u78 Z486 78)⟩,⟨(R Z1302 u90 90),(R (R Z5290 u62 62) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u70 Z1973 70),Z6334,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2673,(R (R Z7307 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R Z749 u16 16),(R Z4200 u87 87),(R Z7793 u64 64),(R Z749 u16 16)⟩,⟨(R u26 Z1427 26),Z5505,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨Z2092,Z6739,Z2092,Z2092⟩,⟨Z2853,(R (R Z7374 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z1010,Z4572,Z1010,Z1010⟩,⟨Z1584,Z5742,Z1584,Z1584⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6852,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z3095 124),Z7451,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3232 u64 64),Z7484,(R u65 Z26 65)⟩,⟨Z1035,(R (R Z4668 u62 62) u126 126),Z1035,Z1035⟩,⟨(R Z1620 u87 87),Z5773,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2319 109),(R (R Z7056 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3506,(R Z7622 u64 64),(R u65 Z233 65)⟩,⟨Z1167,(R (R Z5045 u62 62) u126 126),Z1167,Z1167⟩,⟨Z1853,Z6218,Z1853,Z1853⟩,⟨(R u49 Z2528 49),Z7221,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z559,Z3765,Z7708,Z559⟩,⟨(R u26 Z1324 26),(R Z5339 u87 87),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2023,Z6474,Z2023,Z2023⟩,⟨(R Z2756 u62 62),(R (R Z7328 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u26 Z901 26),Z4280,(R Z7841 u64 64),(R u26 Z901 26)⟩,⟨Z1493,(R (R (R Z5549 u62 62) u87 87) u126 126),Z1493,Z1493⟩,⟨Z2196,(R (R Z6777 u16 16) u80 80),Z2196,Z2196⟩,⟨Z2883,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 Z3296 124),Z7522,(R u65 Z65 65)⟩,⟨(R Z1090 u87 87),(R (R Z4716 u62 62) u126 126),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1652,(R (R Z5800 u62 62) u126 126),Z1652,Z1652⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7089,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z341,Z3577,Z7647,Z341⟩,⟨Z1212,(R Z5223 u87 87),Z1212,Z1212⟩,⟨Z1879,(R (R Z6260 u16 16) u80 80),Z1879,Z1879⟩,⟨(R u49 Z2579 49),Z7249,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z614 u80 80),Z3830,Z7745,(R Z614 u80 80)⟩,⟨Z1387,Z5381,Z1387,Z1387⟩,⟨Z2051,Z6562,Z2051,Z2051⟩,⟨Z2802,(R (R Z7344 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z971,(R Z4388 u87 87),Z971,Z971⟩,⟨Z1514,Z5653,Z1514,Z1514⟩,⟨(R u43 Z2225 43),Z6801,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u26 Z2956 26),Z7418,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3337,Z7570,(R u65 Z118 65)⟩,⟨(R u70 Z1124 70),Z4945,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5843,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7152,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3633,(R Z7666 u64 64),(R (R u8 Z378 8) u16 16)⟩,⟨(R (R Z1250 u72 72) u87 87),Z5262,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u109 Z1930 109),Z6298,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2654 u60 60),(R (R Z7295 u16 16) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4056,Z7777,(R u78 (R u70 Z702 70) 78)⟩,⟨Z1410,(R (R Z5417 u62 62) u126 126),Z1410,Z1410⟩,⟨(R u8 Z2067 8),Z6690,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2836 u87 87),(R (R (R Z7361 u16 16) u64 64) u80 80),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z998,Z4512,Z998,Z998⟩,⟨Z1572,Z5712,Z1572,Z1572⟩,⟨Z2242,Z6823,Z2242,Z2242⟩,⟨(R u107 Z3044 107),Z7434,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z182,Z3439,Z7595,Z182⟩,⟨(R u70 Z1141 70),Z5006,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1780,Z5984,Z1780,Z1780⟩,⟨(R u113 Z2511 113),(R (R Z7182 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z500,Z3688,(R Z7686 u64 64),Z500⟩,⟨(R u26 Z1308 26),(R (R Z5305 u62 62) u126 126),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z1981,(R Z6346 u64 64),Z1981,Z1981⟩,⟨(R u49 Z2688 49),(R (R Z7311 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z772 u80 80),Z4220,Z7798,(R Z772 u80 80)⟩,⟨Z1447,(R Z5527 u87 87),Z1447,Z1447⟩,⟨(R Z2100 u72 72),Z6746,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2865 u64 64),(R (R Z7379 u16 16) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z1018,(R (R Z4583 u62 62) u126 126),Z1018,Z1018⟩,⟨Z1588,Z5749,Z1588,Z1588⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6858,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 Z3099 124),Z7456,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3237,(R Z7488 u64 64),(R u65 Z30 65)⟩,⟨Z1039,(R (R Z4688 u62 62) u126 126),Z1039,Z1039⟩,⟨(R Z1624 u87 87),Z5778,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 Z2323 109),(R (R Z7060 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3521,Z7628,(R u78 (R u70 Z282 70) 78)⟩,⟨Z1173,(R (R Z5052 u62 62) u126 126),Z1173,Z1173⟩,⟨Z1863,(R (R Z6234 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u113 Z2549 113),Z7227,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3794,Z7721,(R Z587 u16 16)⟩,⟨(R u26 Z1329 26),(R (R Z5361 u62 62) u126 126),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2029,Z6482,Z2029,Z2029⟩,⟨Z2772,(R (R Z7332 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4308 u62 62) u126 126),(R Z7850 u64 64),(R Z930 u90 90)⟩,⟨Z1497,(R (R (R Z5564 u62 62) u87 87) u126 126),Z1497,Z1497⟩,⟨Z2202,Z6781,Z2202,Z2202⟩,⟨Z2887,Z7401,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z3307 124),Z7533,(R u65 Z69 65)⟩,⟨Z1095,(R (R Z4732 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1658,(R (R Z5812 u62 62) u126 126),Z1658,Z1658⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7103,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3591,Z7652,(R (R Z349 u72 72) u87 87)⟩,⟨(R u8 Z1217 8),(R Z5229 u87 87),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1884,(R (R Z6270 u16 16) u80 80),Z1884,Z1884⟩,⟨(R u113 Z2604 113),(R Z7256 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u45 Z631 45),Z3861,Z7757,(R u45 Z631 45)⟩,⟨Z1391,Z5390,Z1391,Z1391⟩,⟨Z2055,Z6588,Z2055,Z2055⟩,⟨Z2809,(R (R Z7349 u16 16) u80 80),Z2809,Z2809⟩⟩,⟨⟨(R Z985 u87 87),(R (R (R Z4414 u62 62) u87 87) u126 126),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1518,Z5666,Z1518,Z1518⟩,⟨(R u107 Z2229 107),Z6809,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2999,(R Z7422 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3392,Z7574,(R u65 Z128 65)⟩,⟨Z1128,(R (R Z4964 u62 62) u126 126),Z1128,Z1128⟩,⟨Z1731,Z5849,Z1731,Z1731⟩,⟨(R Z2483 u80 80),Z7164,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z440 65),Z3649,(R Z7672 u64 64),(R u65 Z440 65)⟩,⟨Z1254,Z5269,Z1254,Z1254⟩,⟨Z1949,Z6306,Z1949,Z1949⟩,⟨(R u124 Z2663 124),(R (R Z7299 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4104,Z7783,(R u78 (R u70 Z715 70) 78)⟩,⟨(R u26 Z1414 26),(R (R Z5471 u62 62) u126 126),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2077,(R Z6712 u64 64),Z2077,Z2077⟩,⟨Z2840,(R (R Z7365 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z1002,Z4538,Z1002,Z1002⟩,⟨Z1576,Z5717,Z1576,Z1576⟩,⟨(R u43 Z2247 43),(R Z6838 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3083 124),Z7441,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3464,Z7600,(R Z189 u72 72)⟩,⟨Z1151,Z5015,Z1151,Z1151⟩,⟨(R u43 Z1789 43),(R Z6028 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2515 113),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3716,Z7691,(R u43 Z519 43)⟩,⟨(R u26 Z1312 26),(R (R Z5312 u62 62) u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z1986,Z6384,Z1986,Z1986⟩,⟨(R u113 Z2713 113),(R (R Z7316 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z776,(R (R Z4246 u62 62) u126 126),Z7819,Z776⟩,⟨(R u124 Z1457 124),(R Z5534 u87 87),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6765 u16 16) u80 80),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2869,(R (R Z7384 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨Z1022,Z4592,Z1022,Z1022⟩,⟨Z1592,Z5756,Z1592,Z1592⟩,⟨(R u45 Z2305 45),Z6869,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3103 124),(R Z7460 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37418 ok37418)
