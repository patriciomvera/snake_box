import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s37814 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112434528969722038816768052) (lf 8781587004781436207116) (lf 57349)) (node (lf 10478164998020038557708) (lf 86871082516496) (lf 792726996664057898) (lf 10478164998020038557708)) (node (lf 34638441930803) (lf 7379535394676855488558) (lf 34638441930803) (lf 34638441930803)) (node (lf 1008921229322158224) (lf 950362886608748582) (lf 1008921229322158224) (lf 1008921229322158224))) (node (node (lf 79791760605869320014209028) (lf 3293449) (lf 6567806583544469602324) (lf 79791760605869320014209028)) (node (lf 127005875298439) (lf 10200776728) (lf 9003074054247129382960) (lf 127005875298439)) (node (lf 33539064504349) (lf 9371954895824997842998) (lf 33539064504349) (lf 33539064504349)) (node (lf 680011) (lf 1044957721713770556) (lf 680011) (lf 680011))) (node (node (lf 96217938911371) (lf 3244351) (lf 882798996190953514) (lf 96217938911371)) (node (lf 4094042149) (lf 819754091852234780) (lf 4094042149) (lf 4094042149)) (node (lf 125907571875973) (lf 14228062292) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990851) (lf 8560036922513145774088) (lf 1990851) (lf 1990851))) (node (node (lf 46732801187861) (lf 3219847) (lf 765702100364902436) (lf 46732801187861)) (node (lf 97318524493969) (lf 105563719991326) (lf 97318524493969) (lf 97318524493969)) (node (lf 112713566560397) (lf 122605076463630) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 87970325970956) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 1335443) (lf 16577781943) (lf 6936714440123032567822) (lf 1335443)) (node (lf 123705863954585) (lf 9371729694952907980816) (lf 7231970447087142141994) (lf 123705863954585)) (node (lf 66524279136309) (lf 123156980039726) (lf 66524279136309) (lf 66524279136309)) (node (lf 8117540287063797563540) (lf 122606955511850) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 7379382255801213173892) (lf 3473689) (lf 7674647256766074994708) (lf 7379382255801213173892)) (node (lf 57727112241161) (lf 95667712540696) (lf 103358254252088) (lf 57727112241161)) (node (lf 69823350956091) (lf 116560715481146) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728667) (lf 1071972723750453328) (lf 1728667) (lf 1728667))) (node (node (lf 44531361898505) (lf 3539273) (lf 97867272749106) (lf 44531361898505)) (node (lf 26941189316623) (lf 12885426204) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893165191) (lf 950356287525617672) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 936823494652919816) (lf 15638241477) (lf 15638241477))) (node (node (lf 1237015) (lf 13087522846) (lf 801730897383931940) (lf 1237015)) (node (lf 100617462112403) (lf 139648580960286) (lf 100617462112403) (lf 100617462112403)) (node (lf 1695823) (lf 116009483894820) (lf 1695823) (lf 1695823)) (node (lf 69826438094895) (lf 8707601870102859120652) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 11074084997) (lf 1144052310303654074) (lf 8707709957593427836942) (lf 11074084997)) (node (lf 352291) (lf 9371783738148436525072) (lf 9003074050948594499626) (lf 352291)) (node (lf 66524279021593) (lf 109963242962996) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023635) (lf 116010288398384) (lf 2023635) (lf 2023635))) (node (node (lf 11476885643) (lf 3260709) (lf 8707908119275567382548) (lf 11476885643)) (node (lf 128104447402121) (lf 837753101628162072) (lf 1062952873400713276) (lf 128104447402121)) (node (lf 69823216607263) (lf 9371954901322555981888) (lf 69823216607263) (lf 69823216607263)) (node (lf 794719) (lf 8707493781512778776584) (lf 794719) (lf 794719))) (node (node (lf 114908697059465) (lf 3359063) (lf 103364830937148) (lf 114908697059465)) (node (lf 131403519221931) (lf 7379454321087469649950) (lf 131403519221931) (lf 131403519221931)) (node (lf 128106595131529) (lf 950349690724188172) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 9002947931467330224136) (lf 15638257831) (lf 15638257831))) (node (node (lf 10330428896601853558792) (lf 13087801408) (lf 846766894060372004) (lf 10330428896601853558792)) (node (lf 64325524299827) (lf 9371783751342576058408) (lf 64325524299827) (lf 64325524299827)) (node (lf 8781650092566125265038) (lf 127557510103144) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449976913) (lf 8781415867995595816972) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 10134610055) (lf 991297) (lf 1044923084413141012) (lf 10134610055)) (node (lf 8412526037914533249156) (lf 8265069165716397735952) (lf 7231970450385677025328) (lf 8412526037914533249156)) (node (lf 138001394393267) (lf 9371783759039157452854) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510288921) (lf 122608163455032) (lf 6510288921) (lf 6510288921))) (node (node (lf 112159850864772) (lf 3195187) (lf 1098968479770247204) (lf 112159850864772)) (node (lf 129205167055019) (lf 9371900836136794882072) (lf 1062977062656868414) (lf 129205167055019)) (node (lf 106115489988768) (lf 927853681478058060) (lf 106115489988768) (lf 106115489988768)) (node (lf 843877) (lf 936836692550746120) (lf 843877) (lf 843877))) (node (node (lf 7674638247921714299016) (lf 3178857) (lf 1044949473497514064) (lf 7674638247921714299016)) (node (lf 3288719377) (lf 7600869293167915466782) (lf 3288719377) (lf 3288719377)) (node (lf 13893197963) (lf 1062965519932293132) (lf 13893197963) (lf 13893197963)) (node (lf 1049465172316979368) (lf 6272559594774731063308) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2080612379) (lf 684626310076760080) (lf 8707628905994274553894) (lf 2080612379)) (node (lf 103915996995733) (lf 954855488033030184) (lf 103915996995733) (lf 103915996995733)) (node (lf 6510223433) (lf 1004406082002976804) (lf 6510223433) (lf 6510223433)) (node (lf 7047094321) (lf 882782497342423052) (lf 7047094321) (lf 7047094321))))) (node (node (node (node (lf 1106053) (lf 134706416615636) (lf 8781713105571002810380) (lf 1106053)) (node (lf 10551960982613777399822) (lf 7600815242275805528080) (lf 8560081977201117233194) (lf 10551960982613777399822)) (node (lf 34638307680295) (lf 102266258800686) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728707) (lf 1044951123167608870) (lf 1728707) (lf 1728707))) (node (node (lf 110511187370119) (lf 3375377) (lf 8707628896098669903892) (lf 110511187370119)) (node (lf 8486322021408760414342) (lf 711652312061558808) (lf 1071954575231483954) (lf 8486322021408760414342)) (node (lf 4362575901) (lf 7600923351756606799930) (lf 4362575901) (lf 4362575901)) (node (lf 104576584825608356753915930) (lf 1071979319478042684) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 113811198828687) (lf 3473729) (lf 1071950180540858410) (lf 113811198828687)) (node (lf 7315365937) (lf 900819985864507420) (lf 7315365937) (lf 7315365937)) (node (lf 7822338331541218279556) (lf 139653010145376) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 7674611221371986198536) (lf 7315726437) (lf 7315726437))) (node (node (lf 117108257235091) (lf 13087408144) (lf 8560054952304818077732) (lf 117108257235091)) (node (lf 97318457376912) (lf 9371846796239801221150) (lf 97318457376912) (lf 97318457376912)) (node (lf 130306960662733) (lf 1062972117136277518) (lf 130306960662733) (lf 130306960662733)) (node (lf 893029) (lf 1062937482385784844) (lf 893029) (lf 893029)))) (node (node (node (lf 872488965) (lf 8121131113) (lf 765690005736996878) (lf 872488965)) (node (lf 106113677861009) (lf 7084369458605781860368) (lf 8781496949281563050026) (lf 106113677861009)) (node (lf 31339772715033) (lf 6863008549512073887796) (lf 31339772715033) (lf 31339772715033)) (node (lf 729159) (lf 1044951123436044330) (lf 729159) (lf 729159))) (node (node (lf 7379454317793767399556) (lf 3440925) (lf 81368021663764) (lf 7379454317793767399556)) (node (lf 31338833158153) (lf 7600869289869380583448) (lf 1071960072789655608) (lf 31338833158153)) (node (lf 35738356146207) (lf 12483231802) (lf 35738356146207) (lf 35738356146207)) (node (lf 9224371956932425629850) (lf 1099005866588143720) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 44533509398541) (lf 3490125) (lf 936846589766008882) (lf 44533509398541)) (node (lf 25841409253391) (lf 13690830876) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535120437257) (lf 950362884595482632) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 1098953083654176776) (lf 15906676901) (lf 15906676901))) (node (node (lf 10268893331) (lf 12080930868) (lf 7674647265562168016932) (lf 10268893331)) (node (lf 6863008549520194945170) (lf 7379508369780556333096) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 100949364644900102929465358) (lf 116009886548010) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773452495) (lf 6936723446222775697420) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 13221601413) (lf 1148555360443678942) (lf 9002947934765865107470) (lf 13221601413)) (node (lf 1400995) (lf 9371810759746200797200) (lf 8707664940288851722288) (lf 1400995)) (node (lf 94300641405253634983526424) (lf 954862085102796852) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1826967) (lf 1062965522348212272) (lf 1826967) (lf 1826967))) (node (node (lf 42332338626571) (lf 3211559) (lf 747687708834709540) (lf 42332338626571)) (node (lf 128104984289417) (lf 105563317338136) (lf 8707746011679214305340) (lf 128104984289417)) (node (lf 35738356260913) (lf 8265060189303468556360) (lf 35738356260913) (lf 35738356260913)) (node (lf 1827023) (lf 7231763262812585050120) (lf 1827023) (lf 1827023))) (node (node (lf 88520417976457) (lf 3359067) (lf 1062952876890751036) (lf 88520417976457)) (node (lf 96218744414351) (lf 9371702681051725103134) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443769540) (lf 950352989259120652) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781927) (lf 6124958620587021942796) (lf 16577781927) (lf 16577781927))) (node (node (lf 10330573028832560971784) (lf 954875284275494988) (lf 8707709969688055742500) (lf 10330573028832560971784)) (node (lf 33538930286629) (lf 7527172394363048755240) (lf 33538930286629) (lf 33538930286629)) (node (lf 53331750412365) (lf 130856850292846) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449944113) (lf 6936768482219049484300) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 6272631656766815633428) (lf 13356032135)) (node (lf 88858040197222780681601030) (lf 116557896908816) (lf 8781496952580097933360) (lf 88858040197222780681601030)) (node (lf 138001260109995) (lf 105565330604086) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272277) (lf 127557509644344) (lf 15101272277) (lf 15101272277))) (node (node (lf 43433863553039) (lf 3506485) (lf 91270202982438) (lf 43433863553039)) (node (lf 1053944578863022218) (lf 1143997876692516888) (lf 8707800059272789360708) (lf 1053944578863022218)) (node (lf 1614019) (lf 123158993305676) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 6272631650169745866760) (lf 1892581) (lf 1892581))) (node (node (lf 10134659219) (lf 3342697) (lf 1099005863165591656) (lf 10134659219)) (node (lf 35737416622097) (lf 7600878300367170224158) (lf 35737416622097) (lf 35737416622097)) (node (lf 42336231399437) (lf 116009215311886) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 6936642381429482881036) (lf 1925227) (lf 1925227))) (node (node (lf 10671579275) (lf 7600743184681767469072) (lf 846767993437749286) (lf 10671579275)) (node (lf 134702322573461) (lf 11275272232) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912858317001) (lf 1044957720103157796) (lf 114912858317001) (lf 114912858317001)) (node (lf 16846332147) (lf 1098955282677432332) (lf 16846332147) (lf 16846332147))))) (node (node (node (node (lf 1597573) (lf 1103514964915290292) (lf 738678309348737038) (lf 1597573)) (node (lf 88521357582479) (lf 6715398548333900709904) (lf 8707664936990316838954) (lf 88521357582479)) (node (lf 135252212596902) (lf 9371810776238875213870) (lf 135252212596902) (lf 135252212596902)) (node (lf 64327135043605) (lf 1098994318696153126) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 110510650499205) (lf 3522833) (lf 792714902036152340) (lf 110510650499205)) (node (lf 31338833174565) (lf 7084306412609045069848) (lf 8707709977384637136946) (lf 31338833174565)) (node (lf 105565801365684) (lf 109963645616186) (lf 105565801365684) (lf 105565801365684)) (node (lf 2056413) (lf 127558314950718) (lf 2056413) (lf 2056413))) (node (node (lf 7600842271574581174410) (lf 3195205) (lf 846773497706807344) (lf 7600842271574581174410)) (node (lf 7315169293) (lf 918836583665713180) (lf 7315169293) (lf 7315169293)) (node (lf 1630279) (lf 1004380791356112904) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 6936768480020026228744) (lf 7852630117) (lf 7852630117))) (node (node (lf 117110136316053) (lf 10939990040) (lf 6567833613938326896676) (lf 117110136316053)) (node (lf 1466419) (lf 927828392710619166) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 950352989795991572) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307833233612) (lf 6272631652368769122316) (lf 130307833233612) (lf 130307833233612)))) (node (node (node (lf 1409392645) (lf 113643491687329514818043960) (lf 846754799298215950) (lf 1409392645)) (node (lf 864779649745617040) (lf 100065222246416) (lf 1071950177185021994) (lf 864779649745617040)) (node (lf 35737953542169) (lf 819754096281436212) (lf 35737953542169) (lf 35737953542169)) (node (lf 581655) (lf 1071972721200316458) (lf 581655) (lf 581655))) (node (node (lf 2885804043) (lf 3359007) (lf 846758097967349780) (lf 2885804043)) (node (lf 57728186064937) (lf 7084369463003828371480) (lf 1062957271447273528) (lf 57728186064937)) (node (lf 34638576148511) (lf 109964048269376) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321693) (lf 5460866824533992112136) (lf 6510321693) (lf 6510321693))) (node (node (lf 10035389090457605750792) (lf 3457359) (lf 103364830920760) (lf 10035389090457605750792)) (node (lf 61026049810447) (lf 15033171996) (lf 61026049810447) (lf 61026049810447)) (node (lf 99135164195684672269221896) (lf 1004417075240370184) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9003074085041038983332) (lf 8781496930589865377800) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10671546515) (lf 13087719478) (lf 9002812838871671652388) (lf 10671546515)) (node (lf 8929061901273685835922) (lf 6863008542915004121128) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858267791) (lf 14966587448) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144045712696983758) (lf 6567806579146423091212) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 7231862348606289805445) (lf 1148555360443678942) (lf 738678309751390228) (lf 7231862348606289805445)) (node (lf 88255274414891845003001860) (lf 900799098364952592) (lf 96761184452656) (lf 88255274414891845003001860)) (node (lf 34638710399027) (lf 9371954894725486215220) (lf 34638710399027) (lf 34638710399027)) (node (lf 9076798002143725928598) (lf 950362887414054962) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 5167620109) (lf 3326247) (lf 90170691354660) (lf 5167620109)) (node (lf 1044931881915957384) (lf 109961363914776) (lf 8781587031169715273788) (lf 1044931881915957384)) (node (lf 35738222010417) (lf 113263120072776) (lf 35738222010417) (lf 35738222010417)) (node (lf 12986944728738600517712) (lf 9002650693891923230728) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 114909770817677) (lf 3408225) (lf 114359947362366) (lf 114909770817677)) (node (lf 792729753094504590) (lf 7084333437505344225310) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8560262142083443769480) (lf 122604942196748) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8121032745) (lf 6936615359831718608908) (lf 8121032745) (lf 8121032745))) (node (node (lf 88520954912905) (lf 13826023502) (lf 8707800041680603316260) (lf 88520954912905)) (node (lf 64325255864357) (lf 109962437656616) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535523123217) (lf 1004396186398179364) (lf 44535523123217) (lf 44535523123217)) (node (lf 893033) (lf 8707655913298387664908) (lf 893033) (lf 893033)))) (node (node (node (lf 40133852274697) (lf 3285391) (lf 6936714443421567451156) (lf 40133852274697)) (node (lf 88859811120685952352403462) (lf 1143993478646005776) (lf 8560226095687728234544) (lf 88859811120685952352403462)) (node (lf 1126003273486385306) (lf 9371846809433940754486) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15101272217) (lf 130856849883192) (lf 15101272217) (lf 15101272217))) (node (node (lf 96216999387275) (lf 3178809) (lf 1044926383753330726) (lf 96216999387275)) (node (lf 3288686605) (lf 86869471903772) (lf 8781695128555888640080) (lf 3288686605)) (node (lf 46734412161093) (lf 954876378753957966) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 7674584199774221926408) (lf 1876131) (lf 1876131))) (node (node (lf 7748434236364146507923) (lf 3195253) (lf 6494001601647080685604) (lf 7748434236364146507923)) (node (lf 401449) (lf 9371765731446508404766) (lf 401449) (lf 401449)) (node (lf 100344827939109294114947140) (lf 1004393985898496014) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 9002677717688710758412) (lf 16040960235) (lf 16040960235))) (node (node (lf 837756402512576650) (lf 864770297587531792) (lf 7674692302657953431590) (lf 837756402512576650)) (node (lf 134702322458773) (lf 810743598491795502) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912858284177) (lf 1071979317867429924) (lf 114912858284177) (lf 114912858284177)) (node (lf 16846315699) (lf 8560136003903971360780) (lf 16846315699) (lf 16846315699))))) (node (node (node (node (lf 1597575) (lf 17114783987) (lf 846764700405825550) (lf 1597575)) (node (lf 999887088878010510) (lf 7527055287578597376016) (lf 1044928579018096682) (lf 999887088878010510)) (node (lf 1107986125593821334) (lf 927837188803641390) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 134705007206597) (lf 122606955462698) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 110511187435657) (lf 3326229) (lf 8781442893991406600212) (lf 110511187435657)) (node (lf 26940786663433) (lf 92369177608216) (lf 8707908135768241799218) (lf 26940786663433)) (node (lf 12886450356) (lf 927843785873408058) (lf 12886450356) (lf 12886450356)) (node (lf 2056415) (lf 1062965523690389572) (lf 2056415) (lf 2056415))) (node (node (lf 9346855575561) (lf 3375433) (lf 1044931881311469616) (lf 9346855575561)) (node (lf 34637904994347) (lf 918839882200645660) (lf 34637904994347) (lf 34637904994347)) (node (lf 13893181639) (lf 1004392885984198664) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 8781442887394336833544) (lf 7852564517) (lf 7852564517))) (node (node (lf 954862087250813074) (lf 1597468) (lf 7231916400593078714404) (lf 954862087250813074)) (node (lf 92484965266054652776169490) (lf 116558836432926) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8707800064226900869260) (lf 950367283447365652) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 6936714439023520940044) (lf 1957999) (lf 1957999)))) (node (node (node (lf 4630683653) (lf 17114816747) (lf 846754799432466446) (lf 4630683653)) (node (lf 8265006124671624741008) (lf 7527109330774125920272) (lf 8707908131370195288106) (lf 8265006124671624741008)) (node (lf 66524279119897) (lf 7379562419573154644020) (lf 66524279119897) (lf 66524279119897)) (node (lf 1777863) (lf 1004400585250062384) (lf 1777863) (lf 1777863))) (node (node (lf 13624254603) (lf 3490079) (lf 9002857866071852417044) (lf 13624254603)) (node (lf 92919941079177) (lf 819738703118647320) (lf 1099008059235991608) (lf 92919941079177)) (node (lf 69823216705567) (lf 113262583201856) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305045) (lf 630578718380752904) (lf 15101305045) (lf 15101305045))) (node (node (lf 97316511015053) (lf 3424597) (lf 127554087092280) (lf 97316511015053)) (node (lf 61027123585039) (lf 6420223629252828135454) (lf 61027123585039) (lf 61027123585039)) (node (lf 114912455614601) (lf 1004380791624548364) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 8707745983091911983112) (lf 7449927719) (lf 7449927719))) (node (node (lf 12282159239) (lf 13087752250) (lf 1044925280483213348) (lf 12282159239)) (node (lf 31339638579221) (lf 819747499211669544) (lf 31339638579221) (lf 31339638579221)) (node (lf 131405532684431) (lf 14966587454) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144045712428351662) (lf 7231889365801174908940) (lf 1144045712428351662) (lf 1144045712428351662)))) (node (node (node (lf 9597689991) (lf 1040481) (lf 87970862792724) (lf 9597689991)) (node (lf 125906229436549) (lf 8265060158517142978576) (lf 1062946276330897456) (lf 125906229436549)) (node (lf 94905178124558541550665754) (lf 7822257256844736544822) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901717) (lf 1062972119552196658) (lf 8120901717) (lf 8120901717))) (node (node (lf 918813498284261508) (lf 3457325) (lf 936838893184614436) (lf 918813498284261508)) (node (lf 7181033515) (lf 113259898847256) (lf 9003056046445689634876) (lf 7181033515)) (node (lf 106115557105825) (lf 13422755912) (lf 106115557105825) (lf 106115557105825)) (node (lf 8302034753247350751392) (lf 765699906710355976) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 114910844559497) (lf 3539297) (lf 936856485370658884) (lf 114910844559497)) (node (lf 1071953480082833550) (lf 9371729702649489375262) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5167996939) (lf 122604942245900) (lf 5167996939) (lf 5167996939)) (node (lf 128108608430249) (lf 8781289767206029213708) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 972865490711134356) (lf 15033983072) (lf 9003056033251550101540) (lf 972865490711134356)) (node (lf 64325524299797) (lf 9371864816135868874792) (lf 64325524299797) (lf 64325524299797)) (node (lf 5436448841) (lf 1004400584444756004) (lf 5436448841) (lf 5436448841)) (node (lf 892977) (lf 8707664920497642422284) (lf 892977) (lf 892977)))) (node (node (node (lf 79791760533807327459983364) (lf 3350935) (lf 9002749779680795328532) (lf 79791760533807327459983364)) (node (lf 100616656707719) (lf 837753097467166744) (lf 8707908134668730171440) (lf 100616656707719)) (node (lf 35738222026805) (lf 9371873831031705026614) (lf 35738222026805) (lf 35738222026805)) (node (lf 761931) (lf 950367286131720252) (lf 761931) (lf 761931))) (node (node (lf 113809185431687) (lf 3391803) (lf 801734202898137130) (lf 113809185431687)) (node (lf 7315218469) (lf 819747494782369820) (lf 9003083092232709718120) (lf 7315218469)) (node (lf 117111747322053) (lf 13825409102) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 6494001586253917896712) (lf 1892515) (lf 1892515))) (node (node (lf 29139004497941) (lf 3342709) (lf 8560036937906308562980) (lf 29139004497941)) (node (lf 35737416572945) (lf 837756400163045406) (lf 35737416572945) (lf 35737416572945)) (node (lf 100344827939109294114897932) (lf 116008006647822) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846282987) (lf 792721504743063564) (lf 16846282987) (lf 16846282987))) (node (node (lf 10478164980977407000588) (lf 6420178585559972954128) (lf 8560172046994641551398) (lf 10478164980977407000588)) (node (lf 1098977826827436180) (lf 819750797746552878) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709085556881) (lf 1004396186532397094) (lf 123709085556881) (lf 123709085556881)) (node (lf 66528306159669) (lf 1062926485121646604) (lf 66528306159669) (lf 66528306159669)))))) (node (node (node (node (node (lf 155653) (lf 13724904574675183108148) (lf 8707908114877520871436) (lf 155653)) (node (lf 1302559) (lf 9371657637358869921808) (lf 6936768498711723900970) (lf 1302559)) (node (lf 31339772796967) (lf 7600896323561772761134) (lf 31339772796967) (lf 31339772796967)) (node (lf 1008921229187940496) (lf 1004406082137194534) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 84122371432583) (lf 3326217) (lf 765693304271880212) (lf 84122371432583)) (node (lf 6715398561535624495238) (lf 1143997876691763224) (lf 846774590507515954) (lf 6715398561535624495238)) (node (lf 4094124061) (lf 12214796342) (lf 4094124061) (lf 4094124061)) (node (lf 679963) (lf 1062965523153518652) (lf 679963) (lf 679963))) (node (node (lf 113810124955787) (lf 3350935) (lf 936842191719497770) (lf 113810124955787)) (node (lf 3288637453) (lf 98964099989532) (lf 3288637453) (lf 3288637453)) (node (lf 125908377247941) (lf 139652204838996) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 8707610875103090622472) (lf 1990819) (lf 1990819))) (node (node (lf 83418980840614172431630340) (lf 3416479) (lf 6936741473815424745508) (lf 83418980840614172431630340)) (node (lf 106114751783057) (lf 9371810767442782191646) (lf 106114751783057) (lf 106114751783057)) (node (lf 130305886871693) (lf 1004417075643023374) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 882793497290637324) (lf 9224444023324234301610) (lf 9224444023324234301610)))) (node (node (node (lf 1597587) (lf 1144050111280365750) (lf 8707601871202370748430) (lf 1597587)) (node (lf 106113677910161) (lf 810727105817378832) (lf 7674692304856976687146) (lf 106113677910161)) (node (lf 35737953558569) (lf 9371954891426951331886) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002018649834406036) (lf 950367284923760682) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 7379454313395251101828) (lf 3522841) (lf 8707664924895688933396) (lf 7379454313395251101828)) (node (lf 31339370061861) (lf 6715425574329711493144) (lf 936852081955274808) (lf 31339370061861)) (node (lf 35738356211759) (lf 1008908579166224442) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056395) (lf 1071979320820219984) (lf 2056395) (lf 2056395))) (node (node (lf 44533509398543) (lf 3375437) (lf 846774597218435122) (lf 44533509398543)) (node (lf 61026184060967) (lf 1144019866924613660) (lf 61026184060967) (lf 61026184060967)) (node (lf 8486430125394151096454) (lf 950357387037261832) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241445) (lf 1044909887320424456) (lf 15638241445) (lf 15638241445))) (node (node (lf 2080579607) (lf 11275624488) (lf 6936777502612443775012) (lf 2080579607)) (node (lf 133602945179827) (lf 6715398561528040243240) (lf 133602945179827) (lf 133602945179827)) (node (lf 61028331806735) (lf 122606553661476) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773485263) (lf 8781388846397831544844) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 13221568645) (lf 2089087) (lf 8781496933888400261134) (lf 13221568645)) (node (lf 417827) (lf 7527136352371890192400) (lf 801737494453698608) (lf 417827)) (node (lf 94298575369917379513745432) (lf 918833288083767348) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1728663) (lf 950367285326413872) (lf 1728663) (lf 1728663))) (node (node (lf 13624500363) (lf 3309861) (lf 8781695095570539806740) (lf 13624500363)) (node (lf 97318121808009) (lf 102264782405656) (lf 1071960072789671996) (lf 97318121808009)) (node (lf 96114251527134608856891438) (lf 12885884992) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 778319) (lf 5460875831733246869512) (lf 778319) (lf 778319))) (node (node (lf 97317584773263) (lf 3424599) (lf 882808891795603516) (lf 97317584773263)) (node (lf 97318524477583) (lf 7600815249972386922526) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107668971721) (lf 1004392886252634124) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577847527) (lf 8707908112678497615880) (lf 16577847527) (lf 16577847527))) (node (node (lf 10330573011789929414664) (lf 918844286085726280) (lf 7231970443788607258660) (lf 10330573011789929414664)) (node (lf 29140480991253) (lf 864783495485456424) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092016033906830) (lf 129756533358700) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449976881) (lf 9002776796880513089548) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 11208351879) (lf 8120967233) (lf 1062937482922655764) (lf 11208351879)) (node (lf 1026919682161262724) (lf 927820696129224720) (lf 7674692308155511570480) (lf 1026919682161262724)) (node (lf 103916399583387) (lf 7600923349557583544374) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120901705) (lf 14160478264) (lf 8120901705) (lf 8120901705))) (node (node (lf 1171471) (lf 3277107) (lf 765703206855852070) (lf 1171471)) (node (lf 837765199679471754) (lf 1008889887468552216) (lf 1071986461069115454) (lf 837765199679471754)) (node (lf 12953452704) (lf 113263388508236) (lf 12953452704) (lf 12953452704)) (node (lf 827459) (lf 1044923083607834632) (lf 827459) (lf 827459))) (node (node (lf 7674638256168252850312) (lf 3211625) (lf 1062963872007028816) (lf 7674638256168252850312)) (node (lf 401455) (lf 98966650126366) (lf 401455) (lf 401455)) (node (lf 8634004080183119200394) (lf 1062972117002059788) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1049465172316979368) (lf 6493920523659648335884) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3959660571) (lf 6420151563962208682000) (lf 792724797640802342) (lf 3959660571)) (node (lf 134702859460787) (lf 1008898683561574440) (lf 134702859460787) (lf 134702859460787)) (node (lf 53331750363153) (lf 122606552858660) (lf 53331750363153) (lf 53331750363153)) (node (lf 663601) (lf 936825693676175372) (lf 663601) (lf 663601))))) (node (node (node (node (lf 1138821) (lf 134706416615604) (lf 9003074034455920082956) (lf 1138821)) (node (lf 10551960982613777367054) (lf 756683910288834576) (lf 8707655929791062081578) (lf 10551960982613777367054)) (node (lf 93696104730989123407855638) (lf 9371783754641110941742) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990867) (lf 1062965521677123622) (lf 1990867) (lf 1990867))) (node (node (lf 110512261111943) (lf 3408145) (lf 8781415872393642328084) (lf 110512261111943)) (node (lf 8486322024707295297670) (lf 86871619387416) (lf 1098976173398360114) (lf 8486322024707295297670)) (node (lf 4094074909) (lf 8265006138411358617658) (lf 4094074909) (lf 4094074909)) (node (lf 1827037) (lf 1098994320172548156) (lf 1827037) (lf 1827037))) (node (node (lf 6420178585566483398790) (lf 3506497) (lf 1098971778305130538) (lf 6420178585566483398790)) (node (lf 7315267597) (lf 918834384642424860) (lf 7315267597) (lf 7315267597)) (node (lf 8412634141899923931268) (lf 17046683768) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 8560054936911655288840) (lf 7852597349) (lf 7852597349))) (node (node (lf 117110136283283) (lf 878301993096364056) (lf 8707628904894762926116) (lf 117110136283283)) (node (lf 105564995960976) (lf 918821193455861790) (lf 105564995960976) (lf 105564995960976)) (node (lf 121510062301325) (lf 1071979316391034894) (lf 121510062301325) (lf 121510062301325)) (node (lf 893005) (lf 1071944681640542220) (lf 893005) (lf 893005)))) (node (node (node (lf 1409359877) (lf 8121131065) (lf 6936741461720796839950) (lf 1409359877)) (node (lf 123705863905425) (lf 7379517363785671557136) (lf 9002857878166480322602) (lf 123705863905425)) (node (lf 66524279136297) (lf 7084369478396991160372) (lf 66524279136297) (lf 66524279136297)) (node (lf 974937) (lf 1044957720505810986) (lf 974937) (lf 974937))) (node (node (lf 1138699) (lf 3473693) (lf 936830091722686484) (lf 1138699)) (node (lf 57728185999397) (lf 7822230218754297856024) (lf 1098981670956531768) (lf 57728185999397)) (node (lf 69823350956079) (lf 139650460008506) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810525) (lf 1071986467847127148) (lf 1810525) (lf 1810525))) (node (node (lf 44533509398537) (lf 3359055) (lf 1044932980823097394) (lf 44533509398537)) (node (lf 61026049810471) (lf 113257751363612) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729259970569) (lf 1004406080123928584) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 7674692286165279014920) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671562903) (lf 13087703092) (lf 8560090981101837107236) (lf 10671562903)) (node (lf 8929061901273753084066) (lf 7822230227550390878248) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 100949364644900102929432590) (lf 122606956314666) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773452463) (lf 8707610877302113878028) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 11074183301) (lf 140204511772894) (lf 8707908115977032499214) (lf 11074183301)) (node (lf 1466531) (lf 7527172381168909221904) (lf 8781451916583824146480) (lf 1466531)) (node (lf 94300641436780481776779288) (lf 116560312827956) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 2023623) (lf 1071972721602969648) (lf 2023623) (lf 2023623))) (node (node (lf 1946296333) (lf 3227943) (lf 765702107344224292) (lf 1946296333)) (node (lf 792726454291169416) (lf 7527172385566955733016) (lf 8781532987974186729532) (lf 792726454291169416)) (node (lf 35738356228145) (lf 918844283200045128) (lf 35738356228145) (lf 35738356228145)) (node (lf 2089183) (lf 7674485120582419595272) (lf 2089183) (lf 2089183))) (node (node (lf 97316510998665) (lf 3391835) (lf 1071960076145508412) (lf 97316510998665)) (node (lf 131403384971431) (lf 6641611579735509680158) (lf 131403384971431) (lf 131403384971431)) (node (lf 7969930299079227113608) (lf 950356287794053132) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15503777959) (lf 6272532573176966791180) (lf 15503777959) (lf 15503777959))) (node (node (lf 88520954929301) (lf 13691805772) (lf 8781496945983028166692) (lf 88520954929301)) (node (lf 33538930286613) (lf 7600959370658021179432) (lf 33538930286613) (lf 33538930286613)) (node (lf 5436465229) (lf 134154579869812) (lf 5436465229) (lf 5436465229)) (node (lf 909393) (lf 792710504392294412) (lf 909393) (lf 909393)))) (node (node (node (lf 7305658333200028598407) (lf 3195139) (lf 6493992585651732906004) (lf 7305658333200028598407)) (node (lf 88859811120685952419553314) (lf 123154966773776) (lf 9002857881465015205936) (lf 88859811120685952419553314)) (node (lf 846779546229620890) (lf 9371810780636921724982) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14564368585) (lf 127558314950712) (lf 14564368585) (lf 14564368585))) (node (node (lf 43433863667727) (lf 3359031) (lf 846768000148668454) (lf 43433863667727)) (node (lf 8633913991695749628042) (lf 139648178307096) (lf 8707908145663846449220) (lf 8633913991695749628042)) (node (lf 1630403) (lf 13691191372) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 6567779555349635563528) (lf 1925349) (lf 1925349))) (node (node (lf 10403094675) (lf 3285391) (lf 1071986464424575084) (lf 10403094675)) (node (lf 4362477615) (lf 8264961087021922041886) (lf 4362477615) (lf 4362477615)) (node (lf 59928820162629) (lf 122606285078542) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 7231790286609372577804) (lf 7449976939) (lf 7449976939))) (node (node (lf 12550660251) (lf 684626316250775568) (lf 1044926379994841126) (lf 12550660251)) (node (lf 103915996881045) (lf 1144006672785539112) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085573325) (lf 1062965521542905892) (lf 123709085573325) (lf 123709085573325)) (node (lf 16443662515) (lf 846753699920838668) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1138823) (lf 134705476960436) (lf 747685508603494414) (lf 1138823)) (node (lf 8191075032088930599054) (lf 6862972500923845558288) (lf 9002812842170206535722) (lf 8191075032088930599054)) (node (lf 135252212596886) (lf 7527172397661583638574) (lf 135252212596886) (lf 135252212596886)) (node (lf 102762974726248130400632900) (lf 950356289807319082) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 92919001325701) (lf 3178773) (lf 6936768486617095995412) (lf 92919001325701)) (node (lf 22542605918217) (lf 7379454317788934766616) (lf 8781496953679609561138) (lf 22542605918217)) (node (lf 105565801365684) (lf 9371846811632964010042) (lf 105565801365684) (lf 105565801365684)) (node (lf 1810587) (lf 129756532932670) (lf 1810587) (lf 1810587))) (node (node (lf 7600842271574581174406) (lf 3260741) (lf 96767761170480) (lf 7600842271574581174406)) (node (lf 7315365901) (lf 102262634922012) (lf 7315365901) (lf 7315365901)) (node (lf 5302198343) (lf 950340894362599432) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 7674638242969750470664) (lf 7315693637) (lf 7315693637))) (node (node (lf 117110136283269) (lf 13087473688) (lf 792723698129174564) (lf 117110136283269)) (node (lf 32439284441139) (lf 113260301500446) (lf 32439284441139) (lf 32439284441139)) (node (lf 130306960629901) (lf 950356288330924052) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906717900) (lf 6493992581253686394892) (lf 15906717900) (lf 15906717900)))) (node (node (node (lf 2483134469) (lf 2056315) (lf 936826793187803150) (lf 2483134469)) (node (lf 1008894837821472912) (lf 9371765723749927010320) (lf 1098971775351898154) (lf 1008894837821472912)) (node (lf 66524816023605) (lf 100067638165556) (lf 66524816023605) (lf 66524816023605)) (node (lf 103367511432038938879508502) (lf 1071979318270083114) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 9597722763) (lf 3408159) (lf 7231970434992514236436) (lf 9597722763)) (node (lf 57727649128457) (lf 7379517368183718068248) (lf 1062977062656868408) (lf 57727649128457)) (node (lf 69823216705591) (lf 918839885153534016) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241820749) (lf 720652915320127496) (lf 6241820749) (lf 6241820749))) (node (node (lf 10035389090457605734408) (lf 3539279) (lf 10737926200) (lf 10035389090457605734408)) (node (lf 34637770711055) (lf 983068) (lf 34637770711055) (lf 34637770711055)) (node (lf 99135754527527676485877768) (lf 1044951121154342920) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892455) (lf 936823494652968968) (lf 1892455) (lf 1892455))) (node (node (lf 12282159251) (lf 12482723875) (lf 846766893926121508) (lf 12282159251)) (node (lf 1482805) (lf 7084369471799921393704) (lf 1482805) (lf 1482805)) (node (lf 131405666967695) (lf 116011094507580) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144045712696983726) (lf 765688906225369100) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 1006706695) (lf 1040505) (lf 765699907515662356) (lf 1006706695)) (node (lf 99517145063557) (lf 109960827043856) (lf 882802288551723056) (lf 99517145063557)) (node (lf 34638710399019) (lf 12080578612) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777753) (lf 950367285460631602) (lf 1777753) (lf 1777753))) (node (node (lf 112709673787531) (lf 3162411) (lf 846766900637040676) (lf 112709673787531)) (node (lf 1044931881915941000) (lf 9371846792941266337816) (lf 9002947960054632546364) (lf 1044931881915941000)) (node (lf 4362575929) (lf 9371873840927309676616) (lf 4362575929) (lf 4362575929)) (node (lf 123709890896033) (lf 7674512142180183867400) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 114910844559501) (lf 3440993) (lf 127554087092286) (lf 114910844559501)) (node (lf 1071953480082866342) (lf 7600842271570151194654) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 8560262142083443753096) (lf 950362884863918092) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047028777) (lf 639588117061419020) (lf 7047028777) (lf 7047028777))) (node (node (lf 119307817394313) (lf 14228676692) (lf 9002947946860493013028) (lf 119307817394313)) (node (lf 64325255864341) (lf 9371846801737359360040) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223439) (lf 950356289404665892) (lf 6510223439) (lf 6510223439)) (node (lf 7315726417) (lf 9002803818478277361676) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 40134926016521) (lf 3293443) (lf 7674584206371291693076) (lf 40134926016521)) (node (lf 100617059377319) (lf 139647641436176) (lf 8707800048277673082928) (lf 100617059377319)) (node (lf 9224218816401005428890) (lf 112162400469046) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564270233) (lf 134154579509304) (lf 14564270233) (lf 14564270233))) (node (node (lf 113809185431691) (lf 3211577) (lf 1062940782262845478) (lf 113809185431691)) (node (lf 7315267627) (lf 10603446300) (lf 8781713142954398154832) (lf 7315267627)) (node (lf 97926681079912863791333380) (lf 116562057658446) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 8560027915313891016712) (lf 1925351) (lf 1925351))) (node (node (lf 1220629) (lf 3228021) (lf 6567788577942053109796) (lf 1220629)) (node (lf 4362477585) (lf 7084387480700872769566) (lf 4362477585) (lf 4362477585)) (node (lf 100344237589254090412032012) (lf 950352989393338382) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 738678309214519308) (lf 16846266603) (lf 16846266603))) (node (node (lf 15944730714125) (lf 79172890492944) (lf 8560136018197622521894) (lf 15944730714125)) (node (lf 846776247694688404) (lf 98967723868206) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123709085573265) (lf 1098994318561935396) (lf 123709085573265) (lf 123709085573265)) (node (lf 9224480056519836713138) (lf 8707709956493916209164) (lf 9224480056519836713138) (lf 9224480056519836713138))))) (node (node (node (node (lf 1204363) (lf 16577880247) (lf 1071944681774759950) (lf 1204363)) (node (lf 999886538786652302) (lf 8264925050528321617936) (lf 1062942977796014122) (lf 999886538786652302)) (node (lf 35737953558581) (lf 113261375242286) (lf 35737953558581) (lf 35737953558581)) (node (lf 134705007206549) (lf 950362886877184042) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 110512261177481) (lf 3375385) (lf 9002803822876323872788) (lf 110512261177481)) (node (lf 57727649128487) (lf 9371702677753190219800) (lf 8781695112063214223410) (lf 57727649128487)) (node (lf 35738356244535) (lf 113262180548666) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826971) (lf 1044949469739245648) (lf 1826971) (lf 1826971))) (node (node (lf 26939175854093) (lf 3408201) (lf 1062946279820984368) (lf 26939175854093)) (node (lf 26941189349391) (lf 927847081589604380) (lf 26941189349391) (lf 26941189349391)) (node (lf 15503794375) (lf 1004393985495842824) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 7674647250169005228040) (lf 6778560549) (lf 6778560549))) (node (node (lf 7822230218758660702340) (lf 864780749256523806) (lf 8560081973902582349860) (lf 7822230218758660702340)) (node (lf 92487031319406406334308386) (lf 123155906297886) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8707854109071898132620) (lf 1044951121959649300) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735119) (lf 738667308863750156) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 4630814725) (lf 17114816699) (lf 7231970431693979353102) (lf 4630814725)) (node (lf 1008911880453030032) (lf 8264979093723850162192) (lf 8781695107665167712298) (lf 1008911880453030032)) (node (lf 35737953443865) (lf 864790092555223092) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023641) (lf 116010288349232) (lf 2023641) (lf 2023641))) (node (node (lf 10403045515) (lf 3522847) (lf 1062930883168157716) (lf 10403045515)) (node (lf 128104447402149) (lf 100065759117336) (lf 882808885621538876) (lf 128104447402149)) (node (lf 34638307647519) (lf 9371873836529263165504) (lf 34638307647519) (lf 34638307647519)) (node (lf 15101305037) (lf 6936606350433440595976) (lf 15101305037) (lf 15101305037))) (node (node (lf 114908697059469) (lf 3473749) (lf 129753110380600) (lf 114908697059469)) (node (lf 91277957943850287122169870) (lf 6715371534432717832222) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128106595147913) (lf 950340894631034892) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 8560226073697495678984) (lf 16040927463) (lf 16040927463))) (node (node (lf 6715326495144419672198) (lf 12885426211) (lf 1062939679261130788) (lf 6715326495144419672198)) (node (lf 64325255864371) (lf 100066832859176) (lf 64325255864371) (lf 64325255864371)) (node (lf 8781650092566125297862) (lf 116011631378500) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372022478413690945710) (lf 7674611223571009454092) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 10134560903) (lf 1040449) (lf 846764700808478740) (lf 10134560903)) (node (lf 810740302977712260) (lf 918813496874467344) (lf 1071953475719856176) (lf 810740302977712260)) (node (lf 94905178124558541550600218) (lf 8264979114614571089974) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385241) (lf 1098994319501459506) (lf 5973385241) (lf 5973385241))) (node (node (lf 918813498284261508) (lf 3506477) (lf 1044925284241702948) (lf 918813498284261508)) (node (lf 3959775243) (lf 8265096191712208519192) (lf 8781713131959281877052) (lf 3959775243)) (node (lf 106115489988768) (lf 1144024264971583560) (lf 106115489988768) (lf 106115489988768)) (node (lf 1013431976714764448) (lf 792721504474628104) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 114910844690577) (lf 3162467) (lf 1044942876427747396) (lf 114910844690577)) (node (lf 1071952929991475342) (lf 6715425577628246376478) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 13893214411) (lf 950367282910494732) (lf 13893214411) (lf 13893214411)) (node (lf 128108474212521) (lf 720657313635139596) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 972861642219094152) (lf 1335416) (lf 8781713118765142343716) (lf 972861642219094152)) (node (lf 64324987297813) (lf 927833890268758056) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535388905489) (lf 116009483042852) (lf 44535388905489) (lf 44535388905489)) (node (lf 7315529777) (lf 9002812825677532119052) (lf 7315529777) (lf 7315529777)))) (node (node (node (lf 79791760605864921497911300) (lf 3547567) (lf 6494001592850987663380) (lf 79791760605864921497911300)) (node (lf 127005875314855) (lf 864774695634042904) (lf 8781695110963702595632) (lf 127005875314855)) (node (lf 4362575931) (lf 116560447045686) (lf 4362575931) (lf 4362575931)) (node (lf 1007709) (lf 950373883201585212) (lf 1007709) (lf 1007709))) (node (node (lf 96217938927759) (lf 3506491) (lf 93469226237994) (lf 96217938927759)) (node (lf 4093992973) (lf 11274616860) (lf 9003083094431732973676) (lf 4093992973)) (node (lf 125907840344261) (lf 139651802185806) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 747672308692598792) (lf 1990891) (lf 1990891))) (node (node (lf 46731190542357) (lf 3408249) (lf 8707610890496253411364) (lf 46731190542357)) (node (lf 3288670225) (lf 102265185058846) (lf 3288670225) (lf 3288670225)) (node (lf 114912724082885) (lf 122605076414478) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 801728703997820940) (lf 16040943819) (lf 16040943819))) (node (node (lf 10478164998020038606868) (lf 6715326490739862650896) (lf 8707800042780114944038) (lf 10478164998020038606868)) (node (lf 9002857884217955877012) (lf 100067235512366) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085524113) (lf 950356289538883622) (lf 123709085524113) (lf 123709085524113)) (node (lf 66528306045013) (lf 8707745985290935238668) (lf 66528306045013) (lf 66528306045013)))))) (node (node (node (node (node (lf 155655) (lf 13724918087123332661300) (lf 8781695091172493295628) (lf 155655)) (node (lf 10551960965571011592206) (lf 7084306408210998558736) (lf 792726997066711082) (lf 10551960965571011592206)) (node (lf 65424767508531) (lf 7822257252446690033710) (lf 65424767508531) (lf 65424767508531)) (node (lf 696403) (lf 122606687076390) (lf 696403) (lf 696403))) (node (node (lf 92918464454791) (lf 3211535) (lf 6936741465019331723284) (lf 92918464454791)) (node (lf 8486322024707362447522) (lf 7084261376612771282968) (lf 936846584397103154) (lf 8486322024707362447522)) (node (lf 4362575925) (lf 1144014369366933558) (lf 4362575925) (lf 4362575925)) (node (lf 1007691) (lf 1062972120223285308) (lf 1007691) (lf 1007691))) (node (node (lf 96217938911367) (lf 3375425) (lf 1044928582776586282) (lf 96217938911367)) (node (lf 7315267621) (lf 12080021532) (lf 7315267621) (lf 7315267621)) (node (lf 117111747289221) (lf 15033368672) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 765686707202113544) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 83418980840616371454885892) (lf 3383707) (lf 765702100767555620) (lf 83418980840616371454885892)) (node (lf 106114751733905) (lf 900806794946347038) (lf 106114751733905) (lf 106114751733905)) (node (lf 130306155323589) (lf 1044957718626762766) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 936836692819181580) (lf 1941613) (lf 1941613)))) (node (node (node (lf 7158066364012550996100) (lf 66528440393785) (lf 6936723447322287325198) (lf 7158066364012550996100)) (node (lf 123705863954577) (lf 98965710602256) (lf 8560136020396645777450) (lf 123705863954577)) (node (lf 35737953558553) (lf 11677925422) (lf 35737953558553) (lf 35737953558553)) (node (lf 9002984002601856041108) (lf 950373881993625642) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 7379454317793297612932) (lf 3375389) (lf 9002812830075578630164) (lf 7379454317793297612932)) (node (lf 26940786647049) (lf 7084360455804573614104) (lf 1044938474622779448) (lf 26940786647049)) (node (lf 35738356211743) (lf 123157785346106) (lf 35738356211743) (lf 35738356211743)) (node (lf 1663131) (lf 1062977069569114216) (lf 1663131) (lf 1663131))) (node (node (lf 26939175837705) (lf 3391821) (lf 97867272798258) (lf 26939175837705)) (node (lf 61026184060943) (lf 13422362652) (lf 61026184060943) (lf 61026184060943)) (node (lf 1646665) (lf 116007603994632) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 1062924286098341896) (lf 16443613413) (lf 16443613413))) (node (node (lf 3691192343) (lf 95668451344430) (lf 801730897786585124) (lf 3691192343)) (node (lf 102816485367955) (lf 6862972514117985091624) (lf 102816485367955) (lf 102816485367955)) (node (lf 100949364644900102929465414) (lf 116009618112550) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773485231) (lf 9002749775282748817420) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 10000375941) (lf 8523735103) (lf 1044913185855356942) (lf 10000375941)) (node (lf 1351843) (lf 7600923328666862616592) (lf 7674647272159237783600) (lf 1351843)) (node (lf 94300641436780481776877608) (lf 112162266251316) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1827015) (lf 950373882396278832) (lf 1827015) (lf 1827015))) (node (node (lf 7453250302387237781643) (lf 3326245) (lf 8781713109969049321492) (lf 7453250302387237781643)) (node (lf 128104984289445) (lf 7822284261949826400280) (lf 1098981670956548156) (lf 128104984289445)) (node (lf 1581121) (lf 139650862661696) (lf 1581121) (lf 1581121)) (node (lf 778271) (lf 6272532570977943535624) (lf 778271) (lf 778271))) (node (node (lf 114909770817679) (lf 3473751) (lf 936852087324147772) (lf 114909770817679)) (node (lf 131403519221927) (lf 756691606870229022) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035209) (lf 950350790235832332) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 8781713103371979554824) (lf 16040911047) (lf 16040911047))) (node (node (lf 10330573028832560988180) (lf 13423370312) (lf 7674692301558441803812) (lf 10330573028832560988180)) (node (lf 64324987412517) (lf 105564391079976) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 129757338665068) (lf 1712209) (lf 1712209)) (node (lf 909417) (lf 6567833600744187363340) (lf 909417) (lf 909417)))) (node (node (node (lf 13355835527) (lf 794689) (lf 1071944682177413140) (lf 13355835527)) (node (lf 1368103) (lf 113259361976336) (lf 8560136023695180660784) (lf 1368103)) (node (lf 138001394393259) (lf 8265006136212335362102) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973286937) (lf 14965784632) (lf 5973286937) (lf 5973286937))) (node (node (lf 25840603766799) (lf 3326259) (lf 792724804620124198) (lf 25840603766799)) (node (lf 1053944579064422562) (lf 123155503644696) (lf 1099008059235991614) (lf 1053944579064422562)) (node (lf 106115489988768) (lf 954875279242330188) (lf 106115489988768) (lf 106115489988768)) (node (lf 942183) (lf 1062937482117349384) (lf 942183) (lf 942183))) (node (node (lf 1204243) (lf 3260777) (lf 1098992669026058320) (lf 1204243)) (node (lf 35737416622121) (lf 6863008537417445982238) (lf 35737416622121) (lf 35737416622121)) (node (lf 1679437) (lf 1071979316256817164) (lf 1679437) (lf 1679437)) (node (lf 128108541313192) (lf 6567707499954620760076) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 3959676955) (lf 6641512492847125954576) (lf 6936768496512700645414) (lf 3959676955)) (node (lf 99517816152213) (lf 123156577386536) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436416017) (lf 1004417077119418404) (lf 5436416017) (lf 5436416017)) (node (lf 7852679219) (lf 1044912086343680012) (lf 7852679219) (lf 7852679219))))) (node (node (node (node (lf 1204357) (lf 134706416484532) (lf 6493920524759159963662) (lf 1204357)) (node (lf 86441664369572064459407374) (lf 92368640737296) (lf 9002803834970951778346) (lf 86441664369572064459407374)) (node (lf 100617327796375) (lf 7600923345159537033262) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728659) (lf 1062972118746890278) (lf 1728659) (lf 1728659))) (node (node (lf 84122371432581) (lf 3440913) (lf 9002776801278559600660) (lf 84122371432581)) (node (lf 1384489) (lf 6641584554839210524696) (lf 846774590641766450) (lf 1384489)) (node (lf 11658630518499585720348) (lf 105565599039546) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1810643) (lf 116012436029502) (lf 1810643) (lf 1810643))) (node (node (lf 7600770206283894702214) (lf 3547567) (lf 801737501433020464) (lf 7600770206283894702214)) (node (lf 4093943821) (lf 954863182198259740) (lf 4093943821) (lf 4093943821)) (node (lf 8412670170696942895236) (lf 950336496316022792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 8707628889501600137224) (lf 7047258181) (lf 7047258181))) (node (node (lf 99516071190661) (lf 954870333587488792) (lf 8781415881189735350308) (lf 99516071190661)) (node (lf 864788446912512144) (lf 112160789856286) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 130306155323533) (lf 116009215361044) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307833233612) (lf 1098966279404814348) (lf 130307833233612) (lf 130307833233612)))) (node (node (node (lf 2483101701) (lf 66528306077753) (lf 8560054940210190172174) (lf 2483101701)) (node (lf 123708011454617) (lf 8264961079325340647440) (lf 1044928579018145834) (lf 123708011454617)) (node (lf 66524279136281) (lf 7379517383576880857140) (lf 66524279136281) (lf 66524279136281)) (node (lf 729111) (lf 1062965521945559082) (lf 729111) (lf 729111))) (node (node (lf 1006739467) (lf 3490077) (lf 1062930883168108564) (lf 1006739467)) (node (lf 57727112224777) (lf 810731503863889944) (lf 129749620342840) (lf 57727112224777)) (node (lf 69823350956063) (lf 7527172407557188288576) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321749) (lf 1071986468652433516) (lf 6510321749) (lf 6510321749))) (node (node (lf 10035244958226898321416) (lf 3408207) (lf 1062947379332612146) (lf 10035244958226898321416)) (node (lf 34637770743823) (lf 13825064988) (lf 34637770743823) (lf 34637770743823)) (node (lf 57729796874249) (lf 122604673810440) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 8560136001704948105224) (lf 16443547813) (lf 16443547813))) (node (node (lf 10268893319) (lf 100063611740214) (lf 8707664933691781955620) (lf 10268893319)) (node (lf 8929043885775664726162) (lf 810740299956912168) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131405666967755) (lf 116010289201200) (lf 131405666967755) (lf 131405666967755)) (node (lf 131407143362735) (lf 8781397853597086302220) (lf 131407143362735) (lf 131407143362735)))) (node (node (node (lf 13221666949) (lf 140204511707358) (lf 8781695092272004923406) (lf 13221666949)) (node (lf 1351717) (lf 7600959357463881646096) (lf 9002812845468741419056) (lf 1351717)) (node (lf 94300641436780481642561560) (lf 1008905280631341108) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1630359) (lf 1098994319367241776) (lf 1630359) (lf 1630359))) (node (node (lf 42333143965709) (lf 3260711) (lf 792723705108496420) (lf 42333143965709)) (node (lf 1044931881915957412) (lf 7822320290746845429784) (lf 8560226102284798001212) (lf 1044931881915957412)) (node (lf 4362592313) (lf 112163608428616) (lf 4362592313) (lf 4362592313)) (node (lf 1826975) (lf 8707502788712033533960) (lf 1826975) (lf 1826975))) (node (node (lf 114908697043081) (lf 3318163) (lf 1098981673909780540) (lf 114908697043081)) (node (lf 131403384971407) (lf 6715398556030482104350) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560226109437932765320) (lf 950357387305697292) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 6493893502061884063756) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84122774184073) (lf 1144026468625399884) (lf 9002857874867945439268) (lf 84122774184073)) (node (lf 64325524332597) (lf 7822320299542938452008) (lf 64325524332597) (lf 64325524332597)) (node (lf 44535523155985) (lf 950350791846445092) (lf 44535523155985) (lf 44535523155985)) (node (lf 909361) (lf 7231916387398939181068) (lf 909361) (lf 909361)))) (node (node (node (lf 1122313) (lf 3219847) (lf 6567779561946705330196) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 9371954874934276915216) (lf 1062946276330946608) (lf 88859811084653856798556166)) (node (lf 1126003273486450858) (lf 7527172402059630149686) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 14564368537) (lf 129756532932664) (lf 14564368537) (lf 14564368537))) (node (node (lf 81604190059559036492267526) (lf 3408183) (lf 91270203031590) (lf 81604190059559036492267526)) (node (lf 3288686629) (lf 819741997224149020) (lf 8781713136357328388164) (lf 3288686629)) (node (lf 1663171) (lf 1144026463994839116) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 738665109437841416) (lf 1990885) (lf 1990885))) (node (node (lf 12013707411) (lf 3482023) (lf 1099008062188847212) (lf 12013707411)) (node (lf 3288719377) (lf 819742001653530654) (lf 3288719377) (lf 3288719377)) (node (lf 44535388872717) (lf 950349690858405902) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742763) (lf 8559955859918876213260) (lf 7315742763) (lf 7315742763))) (node (node (lf 12550627475) (lf 83572547584016) (lf 1062940778772758566) (lf 12550627475)) (node (lf 134702859460773) (lf 139649252048936) (lf 134702859460773) (lf 134702859460773)) (node (lf 114912858316945) (lf 1062972118612672548) (lf 114912858316945) (lf 114912858316945)) (node (lf 16846348531) (lf 7231970430594467725324) (lf 16846348531) (lf 16846348531))))) (node (node (node (node (lf 1204359) (lf 2023543) (lf 765699907113009166) (lf 1204359)) (node (lf 999887088878043286) (lf 7084333429808762830864) (lf 846770192461004842) (lf 999887088878043286)) (node (lf 1107986125593821334) (lf 109962840309806) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 102762089264516544363790356) (lf 950357389318963242) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 110511187370117) (lf 3277077) (lf 8560081965106489327636) (lf 110511187370117)) (node (lf 57727112241189) (lf 7822176175558769311768) (lf 9002857882564526833714) (lf 57727112241189)) (node (lf 12886450362) (lf 112162668904506) (lf 12886450362) (lf 12886450362)) (node (lf 1827027) (lf 129757338239038) (lf 1827027) (lf 1827027))) (node (node (lf 7600842271574514024582) (lf 3293509) (lf 882802294725836848) (lf 7600842271574514024582)) (node (lf 11068532865974057385996) (lf 12482723868) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 6912811079) (lf 116009215262728) (lf 6912811079) (lf 6912811079)) (node (lf 7315693605) (lf 8560081958509419560968) (lf 7315693605) (lf 7315693605))) (node (node (lf 810731505810817156) (lf 1144021517937393688) (lf 6936768495413189017636) (lf 810731505810817156)) (node (lf 30240126951443) (lf 9371873817837565493278) (lf 30240126951443) (lf 30240126951443)) (node (lf 8707854109071898132676) (lf 116008409301012) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307833233612) (lf 6567779557548658819084) (lf 130307833233612) (lf 130307833233612)))) (node (node (node (lf 4630618117) (lf 8523833403) (lf 1044913185855307790) (lf 4630618117)) (node (lf 1008911880453079192) (lf 7084387473004291375120) (lf 8707746001783609655338) (lf 1008911880453079192)) (node (lf 31339638497305) (lf 837768494790950964) (lf 31339638497305) (lf 31339638497305)) (node (lf 1777875) (lf 1098994318964588586) (lf 1777875) (lf 1777875))) (node (node (lf 10403029131) (lf 3440927) (lf 8707709960891962720276) (lf 10403029131)) (node (lf 57728185999369) (lf 7527091320773662916632) (lf 1071984262045827128) (lf 57728185999369)) (node (lf 34638576082975) (lf 112163071557696) (lf 34638576082975) (lf 34638576082975)) (node (lf 6241820701) (lf 6051162634893771505672) (lf 6241820701) (lf 6241820701))) (node (node (lf 79724190736521) (lf 3375445) (lf 107762877497400) (lf 79724190736521)) (node (lf 61027123585063) (lf 139646433427484) (lf 61027123585063) (lf 61027123585063)) (node (lf 99135754527527676485861384) (lf 1044957718224109576) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944167) (lf 7674728314962298044424) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671546503) (lf 12483584058) (lf 90164114685988) (lf 10671546503)) (node (lf 33538930286643) (lf 7527091329569755938856) (lf 33538930286643) (lf 33538930286643)) (node (lf 113813078204559) (lf 122608164274236) (lf 113813078204559) (lf 113813078204559)) (node (lf 1076488969238724782) (lf 6936741460621285212172) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 2617319431) (lf 8523817057) (lf 792721505279934484) (lf 2617319431)) (node (lf 125906229469349) (lf 9371846788543219826704) (lf 936845484885475376) (lf 125906229469349)) (node (lf 33539064487979) (lf 139650057355316) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288981) (lf 1044951123972915250) (lf 6510288981) (lf 6510288981))) (node (node (lf 112709673787525) (lf 3195179) (lf 90170691403812) (lf 112709673787525)) (node (lf 1400875) (lf 112160387203096) (lf 8707908141265799938108) (lf 1400875)) (node (lf 4362543153) (lf 116561655005256) (lf 4362543153) (lf 4362543153)) (node (lf 123709622460577) (lf 8707529810309797806088) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 97317584773257) (lf 3473761) (lf 129753110380606) (lf 97317584773257)) (node (lf 8781442908838841073806) (lf 783713204634501150) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1663051) (lf 1004406080392364044) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 7674485122781442850828) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 720660063086346376) (lf 123156242038880) (lf 8707908128071660404772) (lf 720660063086346376)) (node (lf 33538661720085) (lf 918826691014000680) (lf 33538661720085) (lf 33538661720085)) (node (lf 53331750412305) (lf 1004399484933111844) (lf 53331750412305) (lf 53331750412305)) (node (lf 7315726385) (lf 801717703244398604) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 8707601874500905631764) (lf 40134926082057)) (node (lf 96218610196615) (lf 810731499300290584) (lf 8781587024572645507120) (lf 96218610196615)) (node (lf 1126002723126591642) (lf 8265069186607118663734) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1008925627771322520) (lf 116011093704764) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 87420906365063) (lf 3277113) (lf 1071947981517602854) (lf 87420906365063)) (node (lf 4093992997) (lf 1144001175226662940) (lf 8781713156148537688168) (lf 4093992997)) (node (lf 97926681115941660810297348) (lf 123159127523406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 8707601867903835865096) (lf 1990887) (lf 1990887))) (node (node (lf 46731190509587) (lf 3277173) (lf 747687701855387684) (lf 46731190509587)) (node (lf 532529) (lf 7822257243650597011486) (lf 532529) (lf 532529)) (node (lf 100344827885064449117683724) (lf 1004396184921784334) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726091) (lf 747685508469276684) (lf 15906726091) (lf 15906726091))) (node (node (lf 33537050976269) (lf 9663905808) (lf 8707709970787567370278) (lf 33537050976269)) (node (lf 1098981675319574692) (lf 6863008546213539004462) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 123709085556937) (lf 1099000915631702052) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007157) (lf 8781496932788888633356) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1335435) (lf 17114783975) (lf 6272631653468280750094) (lf 1335435)) (node (lf 88521357598865) (lf 783705508053106704) (lf 1098971775351849002) (lf 88521357598865)) (node (lf 31339772813353) (lf 9371873826633658515502) (lf 31339772813353) (lf 31339772813353)) (node (lf 134704470204565) (lf 1004406082405629994) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 110512261243017) (lf 3408153) (lf 801722101290909716) (lf 110512261243017)) (node (lf 31338833174537) (lf 6715398552731947221016) (lf 8781713126461723738162) (lf 31338833174537)) (node (lf 35738356244527) (lf 9371873833230728282170) (lf 35738356244527) (lf 35738356244527)) (node (lf 1728715) (lf 1062965524495695952) (lf 1728715) (lf 1728715))) (node (node (lf 44531361898509) (lf 3424585) (lf 1071953479075741744) (lf 44531361898509)) (node (lf 61026184060971) (lf 954868679756480540) (lf 61026184060971) (lf 61026184060971)) (node (lf 13490512007) (lf 950352988990685192) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 846751500763332616) (lf 15906709733) (lf 15906709733))) (node (node (lf 954862087049461892) (lf 878307491057238046) (lf 8707655926492527198244) (lf 954862087049461892)) (node (lf 92487031301390908245950482) (lf 9371954882630858309662) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707854107422429315212) (lf 1062965520469164052) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735087) (lf 7674584201973245181964) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 9463472261) (lf 16846315707) (lf 7674692289463813898254) (lf 9463472261)) (node (lf 303139) (lf 837748703581650960) (lf 9003056036550084984874) (lf 303139)) (node (lf 66524816023593) (lf 105565196386356) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777815) (lf 122607358115888) (lf 1777815) (lf 1777815))) (node (node (lf 11476787339) (lf 3178789) (lf 8560226080294565445652) (lf 11476787339)) (node (lf 97318121824393) (lf 9371765728147973521432) (lf 936852081955291196) (lf 97318121824393)) (node (lf 69823216672815) (lf 116561118134336) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832804045) (lf 7674476113383164837896) (lf 14832804045) (lf 14832804045))) (node (node (lf 88520417992841) (lf 3490133) (lf 130852622024760) (lf 88520417992841)) (node (lf 97318524510375) (lf 6862945487022662680606) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107132035269) (lf 116009215295500) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 8707800026287440527368) (lf 16577798375) (lf 16577798375))) (node (node (lf 1253401) (lf 12886237248) (lf 1071946878650089508) (lf 1253401)) (node (lf 33538661834789) (lf 9371765736944066543656) (lf 33538661834789) (lf 33538661834789)) (node (lf 8191291231262545068174) (lf 116012436684880) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449976937) (lf 8560054939110678544396) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 11208302727) (lf 8523620417) (lf 882793497827508244) (lf 11208302727)) (node (lf 1026919682362613922) (lf 112159850332176) (lf 1098975073886732336) (lf 1026919682362613922)) (node (lf 103916399648939) (lf 837769594302578742) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510288969) (lf 1099000916571226162) (lf 6510288969) (lf 6510288969))) (node (node (lf 112159850864778) (lf 3457327) (lf 1062939682751217700) (lf 112159850864778)) (node (lf 90068884532267569981440010) (lf 954846691940007960) (lf 9003074060844199149628) (lf 90068884532267569981440010)) (node (lf 12953551024) (lf 139651399532616) (lf 12953551024) (lf 12953551024)) (node (lf 1013431976714698912) (lf 846764700003172360) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 6493974569610265067656) (lf 3309923) (lf 1062957274937262148) (lf 6493974569610265067656)) (node (lf 1450033) (lf 6862999530218191224862) (lf 1450033) (lf 1450033)) (node (lf 15772262603) (lf 1004417075508805644) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542600) (lf 6051198665889813790732) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 972865490711134344) (lf 1597560) (lf 9003074047650059616292) (lf 972865490711134344)) (node (lf 93091568025198314593337364) (lf 113260972589096) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223437) (lf 122606552809508) (lf 6510223437) (lf 6510223437)) (node (lf 860241) (lf 846753699786588172) (lf 860241) (lf 860241)))) (node (node (node (lf 79791760605869319544422404) (lf 3178761) (lf 8707610881700160389140) (lf 79791760605869319544422404)) (node (lf 100617059360903) (lf 918817891967795224) (lf 9003056039848619868208) (lf 100617059360903)) (node (lf 35738222026781) (lf 1008906380142968886) (lf 35738222026781) (lf 35738222026781)) (node (lf 761883) (lf 1004417078730031164) (lf 761883) (lf 761883))) (node (node (lf 113810124972175) (lf 3244349) (lf 846770199171924010) (lf 113810124972175)) (node (lf 7315365931) (lf 95665565057052) (lf 7315365931) (lf 7315365931)) (node (lf 125908377215173) (lf 1008922872817385556) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 6936723444023752441864) (lf 1925315) (lf 1925315))) (node (node (lf 46732801155093) (lf 3449251) (lf 6494019616045590200356) (lf 46732801155093)) (node (lf 4362477585) (lf 9371783745845017919518) (lf 4362477585) (lf 4362477585)) (node (lf 130306155323595) (lf 950362884998135822) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943787) (lf 87970325921804) (lf 16040943787) (lf 16040943787))) (node (node (lf 10478164998020038606860) (lf 7084261372214724771856) (lf 8707908129171172032550) (lf 10478164998020038606860)) (node (lf 1098981675319459988) (lf 9371765740242601426990) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 941365585509941392) (lf 950357389050527782) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 66528305913909) (lf 8560226075896518934540) (lf 66528305913909) (lf 66528305913909)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 134705544077493) (lf 9003056020057410568204) (lf 77978150488493595035746308)) (node (lf 10551960982613777399830) (lf 7379454313390888255504) (lf 7231916403891613597738) (lf 10551960982613777399830)) (node (lf 34638441930791) (lf 837765196256067630) (lf 34638441930791) (lf 34638441930791)) (node (lf 1745107) (lf 950367284655325222) (lf 1745107) (lf 1745107))) (node (node (lf 92919001325703) (lf 3293455) (lf 765693304674533396) (lf 92919001325703)) (node (lf 8486285992611741450374) (lf 7526983234382605828120) (lf 1062947375842525234) (lf 8486285992611741450374)) (node (lf 35738221977629) (lf 139650191573046) (lf 35738221977629) (lf 35738221977629)) (node (lf 614427) (lf 1071972722408276028) (lf 614427) (lf 614427))) (node (node (lf 113810124955783) (lf 3408193) (lf 1062942981286101034) (lf 113810124955783)) (node (lf 4094042125) (lf 1144013269854748700) (lf 4094042125) (lf 4094042125)) (node (lf 8412670172896167502018) (lf 1144037459111116896) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 6936741458422261956616) (lf 1876069) (lf 1876069))) (node (node (lf 99516071190675) (lf 10939924496) (lf 7674611236765148987428) (lf 99516071190675)) (node (lf 105564995961000) (lf 109961766567966) (lf 105564995961000) (lf 105564995961000)) (node (lf 114912724033677) (lf 1062965520066510862) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742797) (lf 1044923083876270092) (lf 7315742797) (lf 7315742797)))) (node (node (node (lf 1089541) (lf 66528440295481) (lf 6494019603950962294798) (lf 1089541)) (node (lf 123708011454623) (lf 9371756716550672252944) (lf 8707709972986590625834) (lf 123708011454623)) (node (lf 66524816023607) (lf 139649654702126) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002017000365523092) (lf 1004417077522071594) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 7379454317793767399558) (lf 3391773) (lf 846758097833099284) (lf 7379454317793767399558)) (node (lf 57727649128485) (lf 7379508360984463310872) (lf 1062952873400696888) (lf 57727649128485)) (node (lf 69823350956087) (lf 9371954898024021098554) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056347) (lf 1071984268823871592) (lf 2056347) (lf 2056347))) (node (node (lf 44531361882121) (lf 3457357) (lf 882803394237464626) (lf 44531361882121)) (node (lf 34637770743847) (lf 112158239719452) (lf 34637770743847) (lf 34637770743847)) (node (lf 57729796874309) (lf 122604673761288) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 1071931485487300616) (lf 15906676933) (lf 15906676933))) (node (node (lf 3691241495) (lf 13087653934) (lf 7231925407792333471780) (lf 3691241495)) (node (lf 133603213615283) (lf 9371729708147047514152) (lf 133603213615283) (lf 133603213615283)) (node (lf 100948774286038799349235726) (lf 122606687879206) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131407411798191) (lf 6567788564747913576460) (lf 131407411798191) (lf 131407411798191)))) (node (node (node (lf 11074117765) (lf 140204578889967) (lf 1071934784022233102) (lf 11074117765)) (node (lf 1368227) (lf 105562780467216) (lf 8560090987698906873904) (lf 1368227)) (node (lf 94300641436780481776877592) (lf 113261777895476) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 2023647) (lf 1044951123838697520) (lf 2023647) (lf 2023647))) (node (node (lf 1155085) (lf 3162407) (lf 9003074038853966594068) (lf 1155085)) (node (lf 128104447385737) (lf 864774699392434200) (lf 8560172059089269456956) (lf 128104447385737)) (node (lf 35738356260921) (lf 7600977402648716738632) (lf 35738356260921) (lf 35738356260921)) (node (lf 1843423) (lf 6936615357632695353352) (lf 1843423) (lf 1843423))) (node (node (lf 114910844559503) (lf 3539287) (lf 1044938478381236284) (lf 114910844559503)) (node (lf 131403519221903) (lf 92369580261406) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107668906121) (lf 1004393985764278284) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911015) (lf 6051171644292049518604) (lf 16040911015) (lf 16040911015))) (node (node (lf 10330573028832560988168) (lf 1144024269602144328) (lf 8560136017098110894116) (lf 10330573028832560988168)) (node (lf 64324987412501) (lf 9371810772940340330536) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535523156041) (lf 130856044986478) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449944145) (lf 792710503989641228) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 11208417415) (lf 3162371) (lf 1098966279941685268) (lf 11208417415)) (node (lf 30239724216359) (lf 9371873810140984098832) (lf 8707709976285125509168) (lf 30239724216359)) (node (lf 102816351084699) (lf 864791192066850870) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901657) (lf 116011630624824) (lf 8120901657) (lf 8120901657))) (node (node (lf 43432789811215) (lf 3391797) (lf 801732003874881574) (lf 43432789811215)) (node (lf 1053937981793255562) (lf 10201530392) (lf 8560226106682844512324) (lf 1053937981793255562)) (node (lf 565315) (lf 116561923440716) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 6125057697579801018376) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3422724115) (lf 3309929) (lf 1062977066146562152) (lf 3422724115)) (node (lf 3288719401) (lf 7084369466302363254814) (lf 3288719401) (lf 3288719401)) (node (lf 59928551710789) (lf 1098994316951322636) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108407095464) (lf 666609714423037964) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 10671579283) (lf 7526956208386795044880) (lf 8560081975002093977638) (lf 10671579283)) (node (lf 134702322573477) (lf 9371954888128416448552) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223377) (lf 1044951123033391140) (lf 6510223377) (lf 6510223377)) (node (lf 16577896691) (lf 1062926485121597452) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1335429) (lf 1103514964915290292) (lf 8707529813608332689422) (lf 1335429)) (node (lf 88521357615247) (lf 9371702673355143708688) (lf 801734195918815274) (lf 88521357615247)) (node (lf 100617260679318) (lf 105564793733166) (lf 100617260679318) (lf 100617260679318)) (node (lf 1744981) (lf 1071979318001647654) (lf 1744981) (lf 1744981))) (node (node (lf 92918464454789) (lf 3457297) (lf 6567833605142233874452) (lf 92918464454789)) (node (lf 26940786663461) (lf 6715371531134182948888) (lf 8560136024794692288562) (lf 26940786663461)) (node (lf 106115557187765) (lf 9371810782835944980538) (lf 106115557187765) (lf 106115557187765)) (node (lf 1810635) (lf 127550328823870) (lf 1810635) (lf 1810635))) (node (node (lf 7600842263877932630150) (lf 3178821) (lf 96767761121328) (lf 7600842263877932630150)) (node (lf 7315365925) (lf 12214255644) (lf 7315365925) (lf 7315365925)) (node (lf 8412670172895966150788) (lf 1004379691844468744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 792708304966385672) (lf 7047258149) (lf 7047258149))) (node (node (lf 117108257235077) (lf 89620399194136) (lf 9002776810074652622884) (lf 117108257235077)) (node (lf 105564995911824) (lf 8265069173412979130398) (lf 105564995911824) (lf 105564995911824)) (node (lf 121509793800333) (lf 950350790772703252) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906717924) (lf 6125057699778824273932) (lf 15906717924) (lf 15906717924)))) (node (node (node (lf 4630585349) (lf 8121032761) (lf 6936768483318561112078) (lf 4630585349)) (node (lf 123708011454609) (lf 819734305072136208) (lf 1062942977796063274) (lf 123708011454609)) (node (lf 35737953542185) (lf 7822239241346715402292) (lf 35737953542185) (lf 35737953542185)) (node (lf 680007) (lf 1062972119015325738) (lf 680007) (lf 680007))) (node (node (lf 2885787659) (lf 3522845) (lf 1098959680723943444) (lf 2885787659)) (node (lf 31339370061833) (lf 98966247473176) (lf 1044942872669356088) (lf 31339370061833)) (node (lf 34638576148527) (lf 900825486644019264) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321741) (lf 1099008065611399276) (lf 6510321741) (lf 6510321741))) (node (node (lf 10035389090457605750796) (lf 3440975) (lf 1098976176351641650) (lf 10035389090457605750796)) (node (lf 61027123585067) (lf 14227767324) (lf 61027123585067) (lf 61027123585067)) (node (lf 99135754527527676485877828) (lf 950373879711924232) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 8707709954294892953608) (lf 15369543845) (lf 15369543845))) (node (node (lf 12282175639) (lf 12215148598) (lf 8781451909986754379812) (lf 12282175639)) (node (lf 8929061900174174208146) (lf 98967321215016) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 131405666967751) (lf 14161281080) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773255855) (lf 6494019602851450667020) (lf 140203773255855) (lf 140203773255855)))) (node (node (node (lf 13221798021) (lf 140204243271902) (lf 8781713106670514438158) (lf 13221798021)) (node (lf 3557105701) (lf 8265042144118633463824) (lf 846773490995888176) (lf 3557105701)) (node (lf 1531963) (lf 123157382692916) (lf 1531963) (lf 1531963)) (node (lf 2023575) (lf 116010422566962) (lf 2023575) (lf 2023575))) (node (node (lf 5167521805) (lf 3309863) (lf 801730904363253796) (lf 5167521805)) (node (lf 1044928033423917192) (lf 900803496411463704) (lf 8707800054874742849596) (lf 1044928033423917192)) (node (lf 4362592305) (lf 8265069196502723313736) (lf 4362592305) (lf 4362592305)) (node (lf 1843297) (lf 8781289765007005958152) (lf 1843297) (lf 1843297))) (node (node (lf 97317584773261) (lf 3375457) (lf 107762877497406) (lf 97317584773261)) (node (lf 131403384938639) (lf 6862972508620426952734) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262138234951729288) (lf 116007872430092) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8121032777) (lf 6567680478356856487948) (lf 8121032777) (lf 8121032777))) (node (node (lf 88520954929289) (lf 13825761358) (lf 1062939679261179940) (lf 88520954929289)) (node (lf 31339638464533) (lf 900812292504485928) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436465225) (lf 950352990869733412) (lf 5436465225) (lf 5436465225)) (node (lf 7449747505) (lf 8560081960708442816524) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 22541666230281) (lf 3252619) (lf 738671706507608084) (lf 22541666230281)) (node (lf 88859811120682653817520134) (lf 9664659472) (lf 8707746005082144538672) (lf 88859811120682653817520134)) (node (lf 1126003273486450842) (lf 109963377180726) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101272265) (lf 129757338239032) (lf 15101272265) (lf 15101272265))) (node (node (lf 87420906365067) (lf 3506487) (lf 936839992696242214) (lf 87420906365067)) (node (lf 4094042155) (lf 864777994168942620) (lf 8707908152260916215888) (lf 4094042155)) (node (lf 1613893) (lf 139651667968076) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 6936714436824497684488) (lf 1876163) (lf 1876163))) (node (node (lf 12013756563) (lf 3178869) (lf 6272640672762163413028) (lf 12013756563)) (node (lf 3288670225) (lf 100066161770526) (lf 3288670225) (lf 3288670225)) (node (lf 59928551661581) (lf 1004392886386851854) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 8707529812508821061644) (lf 7449960491) (lf 7449960491))) (node (node (lf 12550627467) (lf 837748699420655632) (lf 846767993571999782) (lf 12550627467)) (node (lf 134702859460757) (lf 6715425586424339398702) (lf 134702859460757) (lf 134702859460757)) (node (lf 123709085573321) (lf 1071972720797663268) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577880243) (lf 7674692288364302270476) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1335431) (lf 8121147447) (lf 792721504877281294) (lf 1335431)) (node (lf 999887088878043278) (lf 7379481334988652527632) (lf 93462649569322) (lf 999887088878043278)) (node (lf 135252212498582) (lf 112161863598126) (lf 135252212498582) (lf 135252212498582)) (node (lf 102762974726248130400632852) (lf 116009885696042) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 92919001391241) (lf 3293461) (lf 8707655917696434176020) (lf 92919001391241)) (node (lf 31339370061863) (lf 756688308335345688) (lf 1062947375842574386) (lf 31339370061863)) (node (lf 12685099188) (lf 8265069188806141919290) (lf 12685099188) (lf 12685099188)) (node (lf 1827019) (lf 130856849883198) (lf 1827019) (lf 1827019))) (node (node (lf 1187857) (lf 3342661) (lf 936845490254381104) (lf 1187857)) (node (lf 1433647) (lf 900825483422728220) (lf 1433647) (lf 1433647)) (node (lf 4899528711) (lf 122606285029384) (lf 4899528711) (lf 4899528711)) (node (lf 7852564549) (lf 8707655911099364409352) (lf 7852564549) (lf 7852564549))) (node (node (lf 954846693886673028) (lf 1335324) (lf 792723698531827748) (lf 954846693886673028)) (node (lf 63225610018867) (lf 954849990474891294) (lf 63225610018867) (lf 63225610018867)) (node (lf 8117504253868195217548) (lf 950362885400789012) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906668748) (lf 738667308461096972) (lf 15906668748) (lf 15906668748)))) (node (node (node (lf 2483200005) (lf 17114816755) (lf 1062927584633225230) (lf 2483200005)) (node (lf 1008911880453079184) (lf 7379535378184181071888) (lf 8707800044979138199594) (lf 1008911880453079184)) (node (lf 66524279119913) (lf 102266661453876) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827033) (lf 950357389721616432) (lf 1827033) (lf 1827033))) (node (node (lf 11476770955) (lf 3473695) (lf 8781496937186935144468) (lf 11476770955)) (node (lf 97318121824421) (lf 7822239225953552613400) (lf 1071986461069115448) (lf 97318121824421)) (node (lf 69823216705583) (lf 927847084408291392) (lf 69823216705583) (lf 69823216705583)) (node (lf 6241755165) (lf 6493884492663606050824) (lf 6241755165) (lf 6241755165))) (node (node (lf 88520417992845) (lf 3391829) (lf 114359947362360) (lf 88520417992845)) (node (lf 61026049777679) (lf 17046683676) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035271) (lf 1062965519663857672) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 8560172030501967134728) (lf 7047274535) (lf 7047274535))) (node (node (lf 12282224791) (lf 12482797626) (lf 936838887815708708) (lf 12282224791)) (node (lf 31339638579237) (lf 7600878305864728363048) (lf 31339638579237) (lf 31339638579237)) (node (lf 131405532717199) (lf 14161281086) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144045712696787118) (lf 765688906628022284) (lf 1144045712696787118) (lf 1144045712696787118)))) (node (node (node (lf 2617368583) (lf 8523817025) (lf 801728704534691860) (lf 2617368583)) (node (lf 125905424130181) (lf 7600977371862391160848) (lf 1044931877552980016) (lf 125905424130181)) (node (lf 34638576115755) (lf 7084387493895012302902) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385289) (lf 1062965522482430002) (lf 5973385289) (lf 5973385289))) (node (node (lf 79174300680324) (lf 3375405) (lf 882795697656070180) (lf 79174300680324)) (node (lf 3959808043) (lf 7822347312344609701912) (lf 8781695117560772362300) (lf 3959808043)) (node (lf 11806208975238779568176) (lf 123158724870216) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1013431976714764496) (lf 738678308946083848) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 114909770817673) (lf 3514795) (lf 134151156957246) (lf 114909770817673)) (node (lf 1071953480082866318) (lf 95668115193886) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 5302231115) (lf 116007872479244) (lf 5302231115) (lf 5302231115)) (node (lf 108807751456828358694338600) (lf 8707502790911056789516) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7969714099905612644488) (lf 15033720928) (lf 8781695104366632828964) (lf 7969714099905612644488)) (node (lf 64325524299813) (lf 112161460944936) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436465169) (lf 950357388916310052) (lf 5436465169) (lf 5436465169)) (node (lf 893009) (lf 8560090967907697573900) (lf 893009) (lf 893009)))) (node (node (node (lf 79790579942186610048679940) (lf 3326211) (lf 8781388850795878055956) (lf 79790579942186610048679940)) (node (lf 127005338443943) (lf 819738698689249304) (lf 9002947953457562779696) (lf 127005338443943)) (node (lf 1548349) (lf 113261912113206) (lf 1548349) (lf 1548349)) (node (lf 761939) (lf 122608163471420) (lf 761939) (lf 761939))) (node (node (lf 96216999387271) (lf 3359035) (lf 792727003643379754) (lf 96216999387271)) (node (lf 2885984269) (lf 810740295393411100) (lf 9003074085033454960744) (lf 2885984269)) (node (lf 97926681115943859833552900) (lf 9371954909019137376334) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 8781388844198808289288) (lf 1892547) (lf 1892547))) (node (node (lf 46732801122323) (lf 3309941) (lf 6936723459416915230756) (lf 46732801122323)) (node (lf 401425) (lf 8264979101420431556638) (lf 401425) (lf 401425)) (node (lf 100344827939109294114947084) (lf 950356287928270862) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 765699906978791436) (lf 15906726059) (lf 15906726059))) (node (node (lf 10478020865789331144716) (lf 1143993478645252112) (lf 8781496947082539794470) (lf 10478020865789331144716)) (node (lf 1098981675319574676) (lf 7084369475098456277038) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 114912724066449) (lf 950352991003951142) (lf 114912724066449) (lf 114912724066449)) (node (lf 66528306159701) (lf 9002857861673805905932) (lf 66528306159701) (lf 66528306159701))))) (node (node (node (node (lf 1597579) (lf 17114783927) (lf 6567779558648170446862) (lf 1597579)) (node (lf 106113677910169) (lf 95667175669776) (lf 846770192595255338) (lf 106113677910169)) (node (lf 31339772813337) (lf 116559910174766) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002018649834406084) (lf 116009885745194) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 6198790635083801870468) (lf 3424537) (lf 6936777493816350752788) (lf 6198790635083801870468)) (node (lf 57728185999399) (lf 783709906099617816) (lf 9003074055346641010738) (lf 57728185999399)) (node (lf 35738356244511) (lf 8265096210403906191418) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056403) (lf 1062972121565462608) (lf 2056403) (lf 2056403))) (node (node (lf 26939175854089) (lf 3457353) (lf 1098975076840013872) (lf 26939175854089)) (node (lf 34637904994343) (lf 105561169854492) (lf 34637904994343) (lf 34637904994343)) (node (lf 15503843527) (lf 1004396184519131144) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 74770951897096) (lf 16443580645) (lf 16443580645))) (node (node (lf 954862087250813060) (lf 10940039198) (lf 9002803831672416895012) (lf 954862087250813060)) (node (lf 102816619602099) (lf 10604183582) (lf 102816619602099) (lf 102816619602099)) (node (lf 8707854109071898083468) (lf 1098994317488193556) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449731119) (lf 8560027917512914272268) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 10000343173) (lf 16846250171) (lf 8560136005003482988558) (lf 10000343173)) (node (lf 319523) (lf 102264245534736) (lf 8781713122063677227050) (lf 319523)) (node (lf 66524816023577) (lf 900818889574252596) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728711) (lf 950362887279837232) (lf 1728711) (lf 1728711))) (node (node (lf 13624270987) (lf 3195173) (lf 9002947938064399990804) (lf 13624270987)) (node (lf 128104984289447) (lf 7379535382582227583000) (lf 1044938474622795836) (lf 128104984289447)) (node (lf 69823216672799) (lf 123158187999296) (lf 69823216672799) (lf 69823216672799)) (node (lf 123160135106764) (lf 8559919828922833928200) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 97316511015049) (lf 3539285) (lf 134151156957240) (lf 97316511015049)) (node (lf 97318524510351) (lf 7084306415907579953182) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912455598217) (lf 122606285062156) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 8781587002582412951560) (lf 15638257863) (lf 15638257863))) (node (node (lf 31337759285257) (lf 12885450816) (lf 1098968476816965668) (lf 31337759285257)) (node (lf 33538661834773) (lf 102265856147496) (lf 33538661834773) (lf 33538661834773)) (node (lf 8781650092566125297806) (lf 122609506451536) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 909421) (lf 8707628891700623392780) (lf 909421) (lf 909421)))) (node (node (node (lf 13355786375) (lf 991329) (lf 936836693356052500) (lf 13355786375)) (node (lf 1026913085091496068) (lf 9371864802941729341456) (lf 846773491130138672) (lf 1026913085091496068)) (node (lf 103916399648923) (lf 102266795671606) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120967257) (lf 116011093688376) (lf 8120967257) (lf 8120967257))) (node (node (lf 112159649513604) (lf 3162419) (lf 1071946882005975076) (lf 112159649513604)) (node (lf 102816082649227) (lf 116558433779736) (lf 9003083068043453907004) (lf 102816082649227)) (node (lf 12953551008) (lf 8265069198701746569292) (lf 12953551008) (lf 12953551008)) (node (lf 1013431976446263456) (lf 882793497022201864) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 7674566190327676371080) (lf 3342691) (lf 1098986071956291652) (lf 7674566190327676371080)) (node (lf 4362477615) (lf 7527082316872943042590) (lf 4362477615) (lf 4362477615)) (node (lf 13758980235) (lf 1044951121422778380) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542568) (lf 6124985642184786214924) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 972865490711117960) (lf 17047249022) (lf 6936741474914936373286) (lf 972865490711117960)) (node (lf 103915996995749) (lf 9371873823335123632168) (lf 103915996995749) (lf 103915996995749)) (node (lf 5436448785) (lf 950362886474530852) (lf 5436448785) (lf 5436448785)) (node (lf 860209) (lf 76969975152652) (lf 860209) (lf 860209)))) (node (node (node (lf 79791760605869320014209030) (lf 3211529) (lf 6494019607249497178132) (lf 79791760605869320014209030)) (node (lf 127005875364007) (lf 83570937004056) (lf 8781713125362212110384) (lf 127005875364007)) (node (lf 4094124085) (lf 123157516910646) (lf 4094124085) (lf 4094124085)) (node (lf 778267) (lf 1044951124644003900) (lf 778267) (lf 778267))) (node (node (lf 113811198713999) (lf 3162431) (lf 93469226287146) (lf 113811198713999)) (node (lf 7315218445) (lf 11677319196) (lf 7315218445) (lf 7315218445)) (node (lf 117111478853765) (lf 123159530176596) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 7674593206973476683784) (lf 1925283) (lf 1925283))) (node (node (lf 46731190509573) (lf 3187075) (lf 6567806592340562624548) (lf 46731190509573)) (node (lf 106114751783081) (lf 7600923336363444011038) (lf 106114751783081) (lf 106114751783081)) (node (lf 114912724082829) (lf 1004406080526581774) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846250155) (lf 846764700271607820) (lf 16846250155) (lf 16846250155))) (node (node (lf 85837127663780156267462668) (lf 711647914015047696) (lf 6567833617236861780010) (lf 85837127663780156267462668)) (node (lf 1499191) (lf 7084387489496965791790) (lf 1499191) (lf 1499191)) (node (lf 1008921229322190992) (lf 116009617260582) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13724918087124272316468) (lf 8707800028486463782924) (lf 13724918087124272316468) (lf 13724918087124272316468)))))))
set_option maxRecDepth 524288 in
private def p37814 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf9c9bb4553848a3bfc79993ab1e124dc479084c7080e08fc9d68ebd0aa64e5c1a0833f1e7e3b2c39c805704e2232c4378901108a130a2a9ceff1e423ccc20384d31e821cb411f8c431da6091400580bd04be098c765828d058a0f9c02b8f3b1e36154c0b393a891c721c44715397848a0b9c3bb9396a6e30c5c19a833326e14eb677f8f211e66101c2698f410e5a08fc6218ed3048a011c05b825f04c60a3416283e71e763c6c39b81670732238443688c904d60c5c19a82e70efa3cfa9d5cf211e663bfc20384d31e821cb411f8c431da60914193845305f63af4023825f04c60a3416283e71e763c6c39b816704d64ea69c88398a74f11149d2c8df12fe23c29d1cf0927431ddc3c744d39dfe3c8426984071e654e4e274804f0e5e142a9c4c6fb0f1d2596274804f0e5e143244bc77705d1134e77f93931e36310c7698f21048a225c14682c51e761c2c41687372712183c3088f3509d2013c397850d04c614941ef875712ca21c447a84d308894e2677f8897058a3cec39b8f21105a1c2c146823f274221a4463826b0aa60c5c02b8ecb271223cc436897110094e267908445098a4e2477053a18e164e6e4b78804912f310c7698f2127063cd438b861127363cec41693a1100921d643a8896a7430a7c39b823f12de25c4434886d118e23cc1358445062e13141c3539b98863b4c9c18f350c2200e49c98f1b048a1c8c12f825d008e0f7c9cd8ebca73f4e5c75e539d92fe234a9cdcf2b0e2e139c790882b100a25d4438891309ee0c4c17d85651e7a3c249ccc7770f214e5e1898f3ca72708fc6218ed31e42059c3f28403073a237c434896f27264e0c79a87170c224e564158800a7273c84201823f0fca310c7698167073a238443688c911be21a4478828d058a3cec41687370aa6111413580571dc2131418b8ecb2713050c1c54c43848a012c6218f3d0e52097c13182c507660f941f88f3b1e363d043859388a72323249c5c98111c1310e0258f21048a310c75e938b07660fac1f283f11e563c6c7a082430fca1c449c4825f0dd61c8c79d882d0ffe25bc43488df271a0e6c22784551e1202dc174538d88023cca9c3c243053e100c9c353898fca090c9c48f20a717310c75e804b1e420914131825b0dda1c1c391872d056e3cec7a08eff27163c249c683bb079a3c6c795816d25fa06740ca81af0cda077426c8498a71b3d04416828d271a035c9c7c14f1dc14e3639b801b01663b2c9b488c710d225bc0ce860f10094e2e122804b25fe096c6218ebd016e0b9c1c0935298871e140258245018e0bfc784938b04c64dd4391872f0e5a3cd42cc856f1e823c8479d882d18854e2e1f583131e554e2614682b7058a3bfc79d8403105a1ffc4b78869118e237c9c3c553000a0e729c2c2870b3f004c17345998b3e1a3c2cc476b8fd60eba39ac04b1da6011c75e8027001a002c27382450dd61bb438387230e521cb412c8f3b1e7a3d042b7861109ee243c43488c712b61cd417f8f088e6b0b9c18b8341067e0cf479f8ecb1dfe1dac39a8057047e1b9c13887e507fe0eb478d5383848a013c397825ea7031e0406182e8a6ff1fac22e83aea6eb4dd4769937ba6f63c829bec45d1e554dee1e583b907a63cac78d8f4108ba4de639693778fd60ebc0068262a6eb012c13186ed0e5a3c847a083cd07763cac78d845d02da0eba9b9c7d51e794dc67658f3f017a4dbe3be82e6a6db0ea41d5800d0dda098a9b5c6b90cd21b623c9c7930dd61e5a9b4c24100ae0ca4136536791124d964c288b0a6c71cec3ae52fb8e421d72089c633116a25f44a141118222004c0894a4d949a17942ec9362949b4bec9b185cb14994bee2ef85d7198d2a3e21e8427087e2a3a269cf2b09a63c8297cd2f925f61efc97b52f9a5f64be279bc5d90e9e4bba75fcf371e8615bc75f536394ae173c525536180aa1cdc13652fb8fa21f1497d535f85a20b2c391875ca6bb030c354535b8fd61c7c4044f29905e20a47945359817a1ddc17547678ece2d043a88b84923f25b448f4b458d8e19bc2fd86d88ecf1d4c3a78b448ecb1d9c3748764a6af1b1c30386690ca14d5636385eb0ab616f29a9c0b701ad4d463be87b49aaf355c6ac8650a69f1dfc17347ed8ca21aa43f687051072208a9a6c473107b20fc41e8704a6974c6410d934983d200922a9c73704dd15362a986390a994d1e3bd87790d514d1633981daa68719cc0ee5341930624da99fc6b50c2a07e499ec939267725f445453398d6207e43689337914e260c4a85335890e10cc26b53338aae15ca998c66f0d8e17bc994868f0dad4cbe0c881daa65b1b2428c855b0bd216f2995c6c70bde14642e053298a321b1c2f785bca64f20ec42653258d8e17d435d86d6a64720ec3f883ae9df33be4787829f1e291ee63be82ea8f6f1ee437987b6a643071c98fc8b1130a226a98ec1e30902116298dc7810d51077e23682e908ca1aa20eac1df0c7a0752236c46301820ba2235c46d0d4e11aa98cc1b103ce086a98bc7a30f4a043a98ac34f05154c4e38f875ca6230df42ef80cd025d4c3e36281e126114c360f58214a6170e4c2055309894a4c12983c7c70f824b52563cac7260e319c20f8c3a958f2b1c55c841b15594c1e218842518614c160d38206a6073cfc79e87c31e254c0605a80b90d514bfe37f86eb0096098a97ec16d0759) (ReplayFast.packedGroup 6 0x1c7c3af4d318e3a1e42697c7250f1d21be09c80d681c3038478981851de20c044378f2a918f101c39c93ba8eeb1d049e340c181821aa2070cee10eea3af40c28ef11a5e34c40708f2b08ba118422f8f0905f23cf49d3938f01b9038677087751d7a06147788d2f1a620c3c17a8f3d1e12119c23493a7271e3b843ba8ebd1e42092c0c28ef1047a117405b8f2b01b60f24187802700923cf479a87770e360b9c19e8ecb1dfe231c14893b881bb037400580e0a6071bcc3c7459f8e8e1df42cf828a9dc3092c9818f2b278a3b829e3c06305154c0e0c293031de14f1626c8494a7131bb49c453c38e3a1d0415f875ea7831cac40553bf86861d0415f937080c3042c0308650a77b1ae431153bb847a0a4419a826a9d970614778833d1dfe3ccc1488ecaa76702f49d953b992fe22f412853b7809a06729dac4e70ade13da2c0c6a92602160406f4915929a24523bac1851de20bdc1868774a7670cfc17353b192be22f29d3c5830b261aa29d1c16d273f01140ca538d8e6e1d5a981c30d05ea0c3c75e8f091e7a225e05b88969e83139c30884f49e7f092c37986fb051600541d8486f84960614778830305da0c1475e8f091e7a02dc4374f3b8cd619424bcc04d0c3a067243cc87912f13b4e3b8878e91c307bc0f6802491971bec3d9486790ce001a435c1ed08dd1e5e11f84030735134e435800683bf1ca43c741859e42061478981df0e523cf41798f090dd609141858ebd016e0ba479988e11e36113c3968f410e463cec465828d09a620b43cb84cb08024e9a0efc1df1e56061478983091e7a0bbc9d14ecb862e08fc203826b04d21ce402b8f3f069a3b2a3cbc2430fca4e341cd41df830a3c4c9d48ed32606009c01880391d7a3cd43cb8f3d05e6077c78447978b221e5a0efc185048a34bc69880b701be16440ef5303a7523b4c0c28f13048a4e7c79e830b05e63af47848047016e098c06f83df1e360fb47a08f21016e06141228d2f1a624ec43089302a763159479e8711016e134c0c282451a5e34c443493ab26073cd40efc58f0b02077c3be9302a75b131424a539fa7523b4c2698245273e3af4023826307da0f7c7a08f1b1e424eb43cb85650b223cd438b886927554ebe4b8898112c54eb630786111e6a143e27485910a1d4eae27387170c2213da9d4c24500960fac131539f830a3c4c17893a2a737139c9cd48cb89a60614789824527063cd4273939f04be0974013804700963af476982f106160c1c7848f3d1e56232c3bb83ed1e363d04790939b8f2a1c5c308939aa73f4e0c79a84e709a6061478987070e521cb479e8f4106160bcc1848ebd1e123cac0239373016e0fac1ef8ed31e363c8406f861100724e6e2b2886909ed237e4bf88de9147071c43dc87b11454e5e351859a90eb21d44bb538589d2143a9bfc0690ca14df639d8760a6f720ac3ff53758e761d7a4bac91310e325ac4ba486982ce1f94121890f122621a443888df112a25d49ba839ca6f310b44005375900210b40c15373848a011c12d537180c60a1a9b6c283050a004c37982ea988709149bc4973848a4db24afc97f118d2406122804f0e5e098247ec6e710f2257a2dcc4eb00ca16e43a2852289a70ecc0c28f13048a134c769804b04c61c8c39493731e75238617983090eeb4df478447738ee61dd435448d5835e105a140c705004a0a0438280251042234e0dc841689a7134c784824507664dea465c0471d7a002c0c28f13048a0c1c1858f2b1e7a21be22e88968e6b091439687eb04c600341d645538fd6202a269cf2107a63d041d981851e2609143968263008e0bc475e4185848a3c846218ed3030a0ecc1dc937507a6154c78d8f091e820a3415b82c50fd609043968eff1e76098c39b800d008e1dac1d68ebd089e0ffc799890104d64dc4464848d930223520c2cf3309a61cd415b8553091a0612436c2b7048a0cf4436825f0dd21bac9c24735856e154c122824104863c2478d833d10da097c37486eb050a0e7c39a486d8012002c14386f305cd123615b8553048a113c2468f09067a1cd417186eb0016097a246c45308ae123239ac33d05c9154e9c18f35048a097439a825a830b310c76984d3056e4e0c79a85531e82184438b8f21048a061400580130156097c37487230e520a1c79d8f3d062e0cf44168f090eda0b7446988692735123678d83df1e55061662184d3056e4e0c79a85531e823c841228185008e097c3918f3b105a3b4c30887170072139c402897510e2244c27b8ee10aca053c06c418589a60adc79082451d7a06141ff84011e360f7c795939f0e52097c0048283067a0bec78441859d7a310c76984d3056e4e0c79a85531e82184438b8f21030a0f7c79584c7273e07d4394848d11fa21bc4b98805105a3cec3a0875e830b3b4c7a086110e2e00e42738f1b02ce4ddc46f88691126243c0c280d109ed154e26982b7048a1cb412f825d0016011c1f68ebd1e560c4c17d8f3d1e121ddc19e82e689a7310c7698f21048a3bfc11f84d31e821cb479984070aa63cac1f6825d04c60a34162800b001a011c79d8ebd0e6e232c480826b119221b446a88e126e23c249bb937f1e354dde0b38398a6e302bc16e87690eda1e3c79e4901864e4dc478448cb889e1dac78d84571e120ba43bb877d1e7a1ef479f45539e66134c7a0872d048a154c22784511e36)) (q (ReplayFast.packedGroup 6 0x25344434881929a220247ac96b11e922564b588948dcf25fc373486792fe219a47fc97f11fd1b9e4ad86e6928f2574373468992921a224a2c94b0d1118ce4a286329287251c3194877928618ca003c877000d532639b826f847e09baa63c1a7040f1b1410354c58cc21b4636086d08c3f19ac35e861ea98706ac10a53098d8a4c229e9c6cb27a550a63639428a7771b349dd5411849650429d5c03927551dd61238774a76709249d95371848e4dc29b7c24926dd4d6612493588ed7092c3b54c4387ce310a39ac3e70e694d3e124934ea64f1b2c993532384964c8a3dcc2490f71098e122826284c30914130450789d2141a286c4e90a1911b6124846c82e318340b8425d848a097212fc24504bd096e122825a8513091c144428b848e0a2a171c24905c51b7636386dc8db71b1c36d46d98d8e1b6236bc6c70dad0a1e1238286850b091c1424283848e0a0a313c6070c4d188630386208c4b181c312456389da158a284c4e90a11142e274850a8b7b1b242de46df8d8e1b7a291c4eb0a450bae12482ea85cb092417242e984920ba2173c24905cd16fe36485be8b771b242dd45c18d9217022e1c6c90b8521263658848909b1b2c4264ef1830a3bc278dc0e11e350ebe12583ae8763092c1d843ad84960eb21d4c24b07510eae12583aaa5fb092c97e42198d9a0862109c6cd042508563668214842f1b3410b484f8d96213aa56c66f29591fce40c87f2912f092444b53bf848e4efa9c0c24927014c963379324a6331b3498c421b8d9a086aa60c2050d0e169aa5fc55b0b3552f601e809ea977055c05354b98dea1d7a9e9c81d27a552de36485190ca152d61e983db236552ce47c88b2a96307640ee8189289d52be3088e4ca95b1b1c35d85f50db124a64ab8928a7bf4f7c49254ab8e461d82a54c1af03b525ee49b852e906325ec41854a781de03d401254a583564c32a51d40d038152862ad949f8d7617ac2ca53c58d8e08849e2549d8bf208c2a4dc6c50346081aa18c6b502f6503a9f9c245286124762f68594921b25f448e46158c0a05eca07933d0c2922e645c93f309ad22be48688aea93320d4259943a8eab01cc3aa541b8d9a14642f8941a9e6b1b3479a40d581aa0092a4bc6050c29525606681fca7bb05e435a87fd27b91d563aa8131123a25f444654938a2614caa48c92b1111518635b9460a7af1ad49eb548f848a0fd2a46c18127ad522e278852ea91306040fd548387ea520c1fb4873800e253443954878e3a1c12a42c1a303893cf63658f3ca907012c12f548181320752982c6c509764c12a3fc8a7111551f648f88a0927b255c49e4891921a2242a3dc1c1284a2232a3cc065021d51de44d892b930a24aa9f8c03d01ad072612493f08383072431681c0a8931b1c1109448a8eb181432c81810ffa1ad430b461f8c0e187aa39c0cd0b9a04ba9dcc60727711d563aa866300e6144c2e88532a8e30e7c9e7546f81f608eaa1fc65b287d3be68f382b51df123764b688dca8db05ec0fd46238c0e188a99dd40b0389227e35b80cd113e4cec0fc546b8326062c01254698d9a06dc0f5821aa8cf1d3c299546583c612040bc81faa8c719343258412a8c303340fc545f8ab61aa2a2ec1810d6a1ff49eb44118d8e3cf2207c40f0c9e1042a2dc1af28b319b40ec54578d221a4c23753eb8d9a4faaa2ac6c72891514e2d98110a7eb1a4c34593f4a8a302649a1497ba68225eaa27c08d01060092a17c1dd03b200fca17544d881623b622c88ed11f3260c47c544b8c0a13c430948eb930a23aaa24c6710db5511e3d29442a88b144c4a0c985128218caa21c819103a1c12498c96d1261510603881c6a87f05ec0e2543d819a3e22985c81708424c2a425c6cd107650ac425543b87264c72311c1910c4550e630586a8a86f1d043b0543587061372a19c071038550c6391825ca61b1b34986542f8d9a50bc02c8218a85f1b349fb93bb03ce0092a16c65d0bc61b42a15c6470c9e4c329dec607277922ee48688baa8531aec2fc86d8a84f254ca12c97d113d4fee36582150d4e212a9fcc6c103ca1b444a78985034612d49fc48b1a7f622c2a11c839106e1c12a10c045032a507e00d80de8fe7182c41b87f2a83b0cc493448518d9620ec428541b81fa16f2a0cc6070d7a188aa0bc6070c45187e27c861ea82b1c743c744d1a266134488954138c0e187aa08c16d0751503e0f1847d03f550360fd940b914e2272a04c1e103464f241035407a63e0712054c1a327cd029e05380090151501638e8760a8071e943d58704a80305ec9ebc60527ad4ffe1c9928ca7fb0e7c23753fb930a253a9fcc8b1040d4fde36693f5836e08529eec65b0c0a4f729f9c95712154fc63bb82e6a7df04640fc53ed873e104a9f5c1b726194fa628c8550a7cf1b1424f81e5040d4f961c184e2a7c701c475953e18a6a24de49b93df9306246a49cc97d12714f7630b81c527b724dc4c1889ca7b31b2c42553d78c2e4f5649c897d115207ea9e9c73b10914f464ab88b8914f260c45353cf835e4f3640f8412a797078498793c983f64f1e458898511494f160d5930ca6d71b1c9b553bb83d208529dcc6bd09f218829b7c0b706964dba3a5c74b0e9219429c7c77d0f653cf641d8f35903e212a790c6ff0de601741434f09808a037a77fc8df11793b86395861d10253b2e38e875e9d7b) (q (ReplayFast.packedGroup 6 0x51163619444ac2f2434414852eac2b19bc2fd86deaa071b0c2899502906319644188616ac270784a4d56118bf21b720e3c66700e2071a985c1a72615583e37d879091df4f44477560dab8a0832985c4b12615501e0d39407298d2b6e2898adaac1720e442448e991d20f72b04c69127b1581e31e86daac0b32ac42a8ca4abdf57bc65355ffabfe581cb029203061a3ebab03c2ed06060c047da560585ea0bdc7e455ffabfe46547c982fb22f957feaff8f91060e460ab01c2ed060a0c04913560185ea0be493355ff85e20bbc7cc55fda4d63f4c17d920cabf7012cafcc72d04c557de64295f5abea130425b8b64abeb2d3425c8bf4990b57cc25984bf169d301e6038c5d190a12dc5fc4c07abe6301c2588b54abe712ec25784bd16f957c62589124abdf12c45ce45438cbe150aaf6c1a3280e526aa97c6b30aae25ec3e894e295b701c4a974a89834e069454445438cb2199c56d45378a8614dc32855eb8cea57a639f873d0ca133f656e866119f9579e0d19406abcb214c64055e38e52098a628c85f10a63142af0c1a50389577e68584bf173d57762789496abb71ff451255d986fe4d3aaebc46f269e11aa49ec00b05cd23a649e88e8abab1ff456f55b9ab721522adfc1792b7d574e45381fc833f22b447d4199833e00340cc54cd8e820a2a9f7c1a303c2196c0bd86b5299a185c49a893f26ca22bc9f78204ab3f0dfcacf4007922e001aae8c04701ad573e05e8024ab9b0e1426e55cb86da04c2ae4c77d06960b9aae3c77703bd5716a8785aaab871a3c36b55c18fd6203aadfc41f038956f605b82e6ab770174a5e55b980864e12adbc4ed0d5156d63968808ab6703ac10255b18d5a1b42ad7c7af109d56b6327821aab57508c42455a983ca569e25a8208ab4b011c131475b8eb21d6c38255a384ea0b2aad0c7710e09567e13982d0ab3b0dfc26e559b90da11aaaccc39f2b2f20ec2375595869e1ed2aa1c0e72a8616a2ac9c0e704095646a1193d8aa670794a9947a38f521e8c382558f89e206044b8558d830225eaac5c0252b1307a40818212ab0f078410355858a461942ac1c8a526ca24acaa3d54704095606a3987c30aed55fe38f93132afb1bd4405557b8fd2202aabcc0b301ad55de39f9312aaeb14642dd55738d0a15daab8c1e103f555be1a69350aadb155c344556b80921422ab4c64f03b1559e352859aaacb0124395850caac7144ca5855618a1a1c9c2cd41058436040608081050049252e031894aaabf20b489d48b191621b42aaec09703a9556e04b81dcaab318e432681daaaaf1cbc9c25555813a4d12aa9c3f326b60ff2aa8c64f03b9553e0d581dcaa97552c30b554da92e552e9a0954992a21b42aa3c6310b4d551625881e5298d550e3438204aa8314642ff553f8ee21e429b6c66926d954f602e82ccaa77229c0fc5427a84e50b2a9cc64b0b8554de0d2842d287d54d62778572a7c313c435993e1292d54ce25c949aaa630124285552f8346039c0e1952da84a4c52a95c0b301b554a63278214aa4f144c073952726295336a668616aa4f243429955258cde1b6aa91c1b72799548627781730c41547e351859caa3b010c050551b903e2122a8cc577124e22aaa8bc059014154560509513802a0652a88c83b27b1543e49888b6aa1b163406d550b8b2a012428655098d0e15caa83c04501ad541616f8470aa0718cc48f8532aa0307ac10d54ff80360652a7ec03d0b2d53ee38f931329f31bd44045315916a24bc98a54f7807a036c00980a0a9eb4d1c2db8562a9e714642de54f18a2216aa0e3c1a5085a071aa77c5130b4d53b60218508a9d7157435454e98c9a16f2a73c0b301bd4ce60dc9338a9cb068c0f08204a9c713c4a4b8571124e24ea4bdc6b309e225eca4b53df8a5e4f7c2b854678a26519aa70c1b10049537e395850aa9bb156c2dd48138f3e16aa406c8130dda2032a6dc6870b4d24de0d881708a6324dc29854d9a68e1ed2a6bc62727260ff29fcc6b702f650fc27893f8928f21cc4a354d5903e4f62a69c66f0dad5346390850aa99f1ef42d254cda7b6070aa65c273082d234e13c88d2a98b02dc06f54c18d7219a436b54b5809e1cbc13154b18aae1692a46c3e505761052a16c6b1298950261cf840ea803013428553f9a7b6525a9dac273081d4e6e2be86a8a6ef1aec36b536d8d721b6a9b0c03f008618829a5c05f0ca14cfe0258624a67306cc012532f87764e6a98ac6c32981261633694b08eab17443aa49838d6a52324c0c6c5281125fe35a940090d30eec434497d8d9a4d2a4b8c605267d1b06360933892db19849fc43d987b252d24b5c6c1285925a6124936c92bb1c4c9da459f8492167a4adc24326ed255e1509360929b19b499742098d8a0822134c23f04d1252e1239314873b090c1ce439b84860e6a1ccc243073109b611f826c84e308fc138426b847e09aa16ec24105b913ce27384f289eb139c27a44f789ce13da2d3c6c30b4d185e30286168c271814309420d8d8a0832102c6c50409082e362820a8b571b0c2d545a58d8616922d4c6c30b51094611e8250915b255c45644d39302134a4a4c98112e124464c08910917f260445f492792da249a46cc96d11b1223e4b6888e90ef25f443b494593062512492c9831249239e4c188e68d13261434448f7930a23da481c90312d1245e4818916910f) (ReplayFast.packedGroup 6 0x35d419c8e32aeaf0cbc1968d8aa7634ec4b9557558f36174c6e4815b1d455d4e42c8cc4aea31c64ba7c7e50ffd5d36366974d16cb12b425384a116c95d3636586cd2e9a318424f8b70ae9b1b2c366849b094a2df2ba5c6c70d9a08daba4c28700321c12ba3c4bf09662dca5ffc6cb0d9a2ffc5a884b918215d1602a9724ae8712c46475741896a12dc5c1573f8e8e0a1ab9ec6c90d9a04fc088573b88ae10041cd57398d8e1b340aa8236ae6f219442d8d08ae6b1b2c36684ab095212745be573380aa09bab98c6cb0d8e5cbe42b88631a115cb602c810eae57015c19b972498f312c46054b698d921b2c3668c79172a12cc5b44c798d921b2c25c84b118f15ca625c8b3a974b1b2c3668ba5174e12e459c572782720442b92c73904d95c8e36486cb0f6d5c8636486cb0d9a2d6460e80e7144157de36586cd2bed284e36486cd169e300c0738a12ae3f02cc086571d8d921b2c3be87470f755c6e05e87b884fb09f420b55b18caa56c2b8cc0e717b95c5e48188d0ae2b1d1c9b857138ea20d9c2159256ae230f2c1e791cc869302f41a482e6ae1f01a403185bcae1b1ddc9d955958ee21d1c2d99594ae1714fc9c95709869a0b9ab83c07b213b245c44143bf877e42741ea91a0877f0efc1de906eae0b19c41159428ae0719c411681d8ac47088cb1156ff8fd60eb2942d6ff215646dc1e19284aa5700f409a952aae030f3c1dc9190adff5bfc85083cf23515bfe1db83b920e55bf6b7e83cf077246b2b7ed1bb07864a1a663c5dd198d5bee2e585cf1991331e2e985e1198d010e2a0872100861432b7cc16b01760092b7bc0632ccd5bd60db822304315bce7e491950622499ab78c7e50f2d5bbe3bb96ed8e521e42b75c04701bd5ba61a082e69de75ba48dc9179053a3bcab74d6e905220aa478056e99e460a4c8f556e7801e007406b56e58e9e2ea2b71d19f061a3f4a904d209244a471c1769264a41348241778301231148268cd82f524115b863be95bcadbf3b8c878829321b55b762de87b4adb7056c26f56d9adb2471417b8feeadb30bec17a8f9cadaf488c7dd830d230d5b561fe816d07615ab6b6a96ad1f6a0be47cc56ad85fe5ab2b6acff323920bdc91356d3ada60bec186918aada73efc17a8fa0ada30c4c17d9210ad9f0bfc96756cd8272054c2de56cb8016006c0cb56c9801200540cb420f841e02ec08556c7ad8e5b2491782fb1ff15b2617e83131f6d5b1e960921f05fe3faab62c58d0bfd5b0e0e8809ead83005c00c944292971ca44a5825ead7f0104b5ec72904bd552e32a954aad7720bc7ee56b9905e4852b5bd6b708ae114491256b7a57e115491656b5843e0852b59c34b05095ac62408982ad5f03340994b118bd61b5a51cc72d04b927be4f780d1019628e24f7c9ef019e2c42b56c3112305574eae988b295e35aac2588af1019627fab55cb13019628f25a5c4b1095e2d2ab54c7710e52252c13156a786965a5ab52d3012a0d5a8e44e88a703ed5a8699b81fcaa93229caa4569fa31e4774179919ead3b3e948ee830b233d5a6e1a09696ad334e043be846d0d515a5e3be82e4ad2b024cb49c08700495a4617c9062ad1f44cc1db90d4ad1b0b0c12d517fa2fe5a3417c82f71fb15a368d682ff1f2945fe908917f06223ec2b45c1a52677198499d5687ad0e5a2c92482ed23595a2e17982f923215a2600d819cad0f48448ff830522fd5a1698094a701ad4296b4290a523620f4c83650a587a20f3c8525685a51642741ed91a0ad035a047ca82ed1f895a0e32c945cad030bdc1789190acff3ec48ff830322fd20c63fe8830acfb1ca412e567b808a06724a5c00f0022510a33ec6b701a207fa100c747129507de0fb867d040159e62d486790da159de25790feaceb2134427881d2845040e0838103004959ce024952aace3012c313566f8096013c310566d8dee1bf43da566b8de2003c38181951016505ab34c6eb0f69599e145881d0e8e2122b32c78b1889598e235846f03de0b9ab30c8b7126222d436280e70a2621dc340c6810b4d54eea9d88b2acbf1ebc993565d8cce0712b2dc6690d72593c3f592fd2ca15966392880aacaf19a435c964da8265934a0b565586ee3de23f7c3ab0fe21fbc9ec565383d608cab28c80b0e561882b27d417282605b4b26c04d0329592e348869308e159263a5828aac8f4c64b23821b12fa1a9429085bcac8f19340da85bd0ac20092b22c6a504354ee633593b8ac873edc0fa921ea1eb0c8487a56418de61d72a53c045009218829a4d62f269118ce4988632a693529c07bd62f0432085c0da934881e3510c427408f81e203dc0124085811e0214012563f808e578ab1ec0b3021d58eea13943eac73508ca23d3d9288e2132b1bc72b0e0958d60f58216ac6718f4326854e81f3148407c85bcac630c148c2562f83ce06c410a493783ce24dab16c1b1261923a6a3a818109020e4c474562b9102259a99dc1790d624ceca3256298aae16a2b13c85f15c94c2e4298a6c91df4c2c4779544960f214c58356258d462132a71c1ed075953860da94e0a99f17642ab94cf29c5588e07d8216ac231aecb08540782f6196c0f0940691db0e4c25888ed261558862f986dc959b19643318acc9507214c5414aed834a068c576561f81f60862b0ed5290db6586e31d863d27f558664298a72aa531a4c348952927b1)))) (q (q (ReplayFast.packedGroup 6 0x33dc64080e7142735c42038d7a89670e0c36486cb0d8e1b342598b9d14da57bc67b8c8101ce30441a1833d1ae912ce36486c70d9a284c5bb8b8f09661e6c5b58c11068a0cf47194a1387061b2436384b9097e28ec64b8c5b0f36039c60883450686362a19cc1150d921a6c34c86cb0d8e0b54238833914260e0c51a8453169a2fdc6538a3b192e12fc0738c5b174a1eea5fbc69b0d320b542388a3508a61b2c5dbc85919552ec636486c72d892e961a18c10969b1b2c36386cd16fa21645bb4a35969a35fc08a8a130706398451a8b5316e71b2c5b980e714e52dce36486cb19f52d4e36586cd174128d608a869b0d320b542388339146a0d144228e8896871b24366879b168528d63668c111c06101c51a972917612d3608a869b0d320b5423883390d921b2c1a383431d1230447018e61080e28d45de879b176d28d614e8291053e34ac6f097671d01284e34d869905aa11c432386492e82105cb9b81150d361a6416a847106720d141a187bb1426114c7448a35108a2cf636486cb0d9a2e0c65d80e7149128d636486cb146a351c65d4a358d921b3425c879b16fd284e36486cb0d8e1b346478b7319163224073975514691eee6bf82f505fa0bec6b78d892d7a34e219cc6470c920dfca659740822b1b2434d86990d960ce46888471169a2ff460881150f760e1415b87b72eae2cf45098d7f05ea35ba509c6c90d961edc3668a132e42114c25c8bf71d112cf636486cb0f6e5d5c3668d751c66284cb90879b09722d4a3ddcd110d361a6419c8471169a2ff46088115048e191c324841307462cf43dd8ba517f638646e882a91c5e0aac68f8e2b1e421c74ba44bfb8d361a642388b3d065a5c8c5fd805d050e1d0460182f508a60bec509814b1a85300e7308e81055637825fdcbfb05ea34ac1548e6097f71b243658de11be2114c605879b18051eee688869b0d320ce42388b4d17fa304408a87bb2eae2fea08ac6c90d9a5cf40888385167a04549b893bf0dd2097c68c4bfd8d961b34afb8bfd2ef657cc25a8c60822b1b24366800900160452688cd111a35349e69f82fb1b69346e36486cd1b0204440a18db89a230ce46f497231a2238cc744832905f60bd417e8e0f1aca37c475682b72d792ce63a082b70e46097c00482868f771b243658747050e1eec004977086731a6469387772e460b94b3182e7074e002c00f80b71c1a0ce46f18e77061a356219ccd272e461ddc17286992cc60e9c173800b003e383405b970d1ac60ce46b7830d1a710ce669397230eee0b9c05b82e50d32598c1d3800b003e38346b18d1b06722ce268dcd65061a37c259ccd272e461ddc17286992cc60e9c173800b003e383405b80131a6a2d3c36486cb108a5c8460e95cd0b46368c59c828302aa056c6a88d1b1bc938363949779058a097a6b1d7232e1a35fc7448e0d108a1b243659721183a351e2d18db502b639f2693cd631a4e351c6bf8bfb1c1b0ce41998e892e3a380a6a3cd271ac6351c6c48bfb06720ccc756971d1c19351e6938d6306260c3c6a38bfa9a4f2d3c36486cd017a4ecc08881152e4e1bacae6800904be349a6a3cd471ade34e443696e11ae20cd46c54d4786720ccc74a96e12e3a351a74acdf110da383a5fdc6cb0d9a2fec5ab8c271a6a12e46044d639cee3a546b1830f2dc25c9c6f18e971b0221b470283371bd1358e6ac8d631ced5dee36586cd17fa57ccafb8b70aef31ddc12486450c8e21b4394874d0e09358e1898e949aa335447304d5581d22e4a693cd271aaa350c1878d62ae4f1b243669726aeef02dc0e45775867a11c2717ce2f1c3a0be47424e2f85ea0c3c7174957847e255aaddc14b2b755dcebb98e95112e388417a8de32d7b011cb5e577385fa0c3c7108de3016e0ba402397718dd6097abb7c0b705c55db63918ddd808e097a68dc2a90522346a6a8cd51061a3772bb5ce3d061639ba6d1cd3f1b460c346da57698e820a1277fceff04a1526e0f2949aaecf1c8c16397658082097ab98c2c12e61349ebb28311061a3a1268ccd191a4e3772735c8c3110201da693cd27055a39aa3c8c6f30f215d966f083131bd95d8eb7793830b2d5cde36586c72e6d5d8642a8b36aebf1b24363854502821802baec429280d5d6e3a08288ae9b039c6b557418d961b34ba697412e8e5d0eba18b82ae835d3436586cd2e6b2d9c6358c578972315ab98c74117ff01741444b4f8d961b1c5a7973110bb342c42e8d04969f1b2c3638cc5197e21546614b4d8d961b345a78bff2e822d329fec747050937a636586c71b0b309c610885518492fee36586cd184e2d5c25f8bfa9a230cc47104c798f36306a5d2c28d1af635bc15582a91b0a2e946884c118c8e192420b4c0d80c60a0a5ffcbff169f5cd45a74bff8d961b345a68b730982323a5a6c6cb0d9a30445ff8d3516992fde3cd8b52942b30340738a14969b2fdc5a884a716992fde25684bf17ed2d3e36586cd18f2302c2568b4e98f31b2c366849f09422d625fec6cb0d9a57dc5ac8c7917f934d634d869927f9346668c82b5055237a268ccd3505563462ba4c7412e915d6602e8286978301741414ba580ba2e8e3a0828696770464029807696731b345d28b3b167212fc5d14ba58d961b345a48ba709762ef259dc4c1097a2cea59ec6cb174a2cf426084b517812cf636586cd169212dc59e5757aeae) (ReplayFast.packedGroup 6 0x388622b84532521387690d882d2481386617486eb04c5383e27586090ca138361a288489bd30e946f44e05ad3e381418282ed2481381694082f92419380e93e92f705e648f26fccfd30c223d8a6f8cdf106160bc491a4df1a4de0bfc9034de9835205c26f1d26123320c3c9374de18c6a190c0ec4dd18c7655a26e4c1ad00d536e6125824708292fee0d78bfb03b936d6930926b0c22424a6d8d0b12576184496244a1893e12826d3c5510a961c849c24a618bbe17742e58a6081031814359894480ff01fc00080809b4706bcaad4d8b903e06bca654d89835a02240eb4d83842e086434996069b0303fc6bfc5f129e535ee40f8819075935d60db82189ae318e436c4d6b81fe1ebc2e04d658be61b6431c863d0b7a1a941094d638d6657726aec7510e9e2a4a250c49b09422dc2476c1e511d9356635b94949aa30694adf4d478cae4f824bdc65712f5129e25397469a7f174cb7d4d39807e5b0a69ac3bb2de11ab6356954a9a5b0f4cb884d2b85da580267ec54319f93216afa88431909349e35895708c931cac3244d1f857a56ea68dc73b1d9534663a396b296231aec5884d1783565ad2688c77d2dd133de05b96ea99770104b464acd8cce2b3264ec2232c3d257601a895c8b3f0d2c2cf4c978caa1ab4aa64c638356318a34bc6690d2d323e113961c8fe70fc4afd43a7874e1fca645d357298216c4644c7450f6931d60d7970292ff0e7c12a825312fd3196116936c98c7087c9864c5b8c0e3cea608c6a9017e53d2605c81f27d9300e1fe83f30fd62022268c0712b95132626884c70992443a5fec38509c92fee31d841497ef1e2c4e54bc781ce41225dec4e909da527a5d8c6690d72504a5d2c4e909da1aec2fc8594973b13a427586f70dde19bc2fd85490a96026c3af4b8f8d761b6a5c1c4e90e021bbc3368621282606444054b77a5de49c43e192f096e7429485783b720f12dae161825e96d358cc9a14b53adb25b5a5a6c24d2d5a0c3cb694b499686486c182920096870bb417c9258967f1b2c30484eb1483207c5204b3d9f8e3f9c1798fb296470b14a414af5858a5db2542c70514db26744ee4a41835e194251dd42d266e5192509c487142528d60db8416945b06ec3284a1383021ad49e54a099412284c8de83bd2551284e1db83b5239528268d7928907924a4a4cec85f13b1266e05b82e892ff103c13c827b11c220f4237456181e615842de47bb8a261adc33284f102f6525c4bd89351256533a34bc6b90c41192630e850c8c6f196c4bf45a38e761de4382450f817a1df4b8444b3969e045426e4339912e0d5a16fc0090026036a11cc0490e4e143a08acb4f05be08e408a837f0b46399431b83391c0a0cf42594637968612cc1a08e968b4704541bf838304720b7c2598341067e0cf474b8d811c0a168c36497190f362822259ce770d361a6471084712ee618da16fc239022a1a6c34c82df06fe12cc73b8e650c921a5c23897728d2f0e0c19f8b731b01192673b869b0d321b2c3668b4906725dccbba8e048967045416f82390966388473b863785f635622d1c3391cc912ce1bf83830d921b2c366833f067a36047028e650672283c5ef80e716910ce614f8291053a3a446f197671a590b7e11c81152e6e1b243658cbb05be0ce41a08d811d2e2cf42d183810d2e36e219cc2df2e6e1b2c3648cbb0d8e330419c84b30ba618dc0ad8e271aba0bec73e46379a4e36aa259d7370d961b2465d86cd17062924ba5974c86730b7cb9b811509662cf46ba83390f7512ce36586c919761b1c660814f02a6174c6df43398d961b2465d86c719820e045248b3d0baa35fc6c182fd1762362216fd7370472045434d86990d960cfc73b84710c6d08e608a97370d361a643658339096608e416f833f0c910b7eb9b86cb09661b2411c8cbb0d9a2e0c19c811505be2924ba58a6c85bf266c16f97370d9612cc364823919761b1c66081150702174c34b8d6a85bf5cdc08a8339096608e416f86cb0d9232ec3638cc1167a0e045e385d30d2e369c6df81591a2e0a746d846978d2e1a2c0a7815b1aba39f4189830d1d3e5d8c6f2499bae6e0ce425982390d961a6c34c864988e2387431bcc8f09062c8a16fc6cb0d9232ec1a28343067a35d47198b3d0b4636ac0ad8e2684730ce408a8a3509660454b9b86c90d361a643668a1316fe3044ba08b6708de11c41d28341067e0b7c31b8a8504720e0459f84290f3639c211cc6cd0d8e08e45164637ae6e1b344ce899b0c8a192431b818d004a01ac043944f071d18de324863703b65ce40ec4a1389660454b9b86470c92105c34d86992e8211c41a0833f0d8e12fc63286c918c61e6c2e98dc91b163a8c073815b145112ce2598859142528d61a2833d108a38ca509ca35096604541c183390d961b345098343067a38746ba8b7316fa120c57a4a1387061b2c6088b53147629042ea8a1306fe1b2c19f8e271c3237e42038bbd053a0a7c68f975f1c55290652084b1146529b6ba6833f1b5528ee36486cb16d2327251aca3516a628d408a869b0d3211c419e833f1a6a0e0c509c6cb190e2dcc5094a3590b212ca516cdb1080e369a259c11507060ce4364869b0d321b1c36684b31a6a11c41a0833f067a28d45168b8f16d61e6c70784071ce128b636486c7097e31d4516879b01ce362a51ac6c90d961b1c3668b9d14da)) (q (ReplayFast.packedGroup 6 0x563e32b958eab23207cac847bb8b961eeabd7d7af0b2d54e6a9c884e8f0715743c1580f87ce570260cc0e701ca3062c06c4a509522fe2bd9c0e72f6616a2c05cf3d18d16026218841f18d1601e39688109f330c2c7cc58058e46600e0258262af1f57e4bc78262b003282c0388bceafff183430583acaffb216462a57fb90b22baabfcc8591a154d762ad935cafef17b40b054db873e11ac207833d09b9082e495936501ce082c104863129b530ae6158aa508422ac279dc5f11e754f2e02393caafeb554c16955b78c1256dabf9c1d105a156d6ada83f2afe304647f857efa5ba48ac179926a9cfb092c73e57ed8ab616fabf5cc7b0ffa30ca6e4c2751b915fa603681daafcf10b4634545f8d92517a282c5050c415f960758a648ab315644a357e39222258abf0c0e72a87550c31885aaab4f039426848dd83ca569a19dc2090676237445b54398e0a20f4a1c57dfa93e317abeec5572a8f039caa35679916e4d94498894f2cf15f6e51f85d51935569e07295a6afb30e04047815cafaf383420b57d588ee349aaa8c63b2aa1541647095050049185e0bd8616a7bb068c21c93dcafa7120cbca57d1a82e189c3359392a70b1c9c9c257cf8dda0ebabe6c2f921f95f2e016871504a15f260b697c780960672be2c2bb21a919260268648ab33207cacc839f10a211ac0f795c9081d2c2e2788b0aaf871cbc28654df8c42537ca0b57c18096096a6f4c1871bd12d962568b64af7f0a64ba244c7898e132c88857bd89924502bddc24b049211aa07cc0f911c15ee63a7974b8aae5d2abdbc7270e4a504abdac045032d5ece49988bb040958362e7851301d65832bd8d40b29095ebe393878eaa6b155ca9a446d8eee11b2bd6c6ff0f1d583625a879f2c195eae3c28b3d05fe0c2c90048138a26204a990c1a326420812bd4c5f709f2165abd3c05900495e960d181a715755e8e19882dcaf4300b4128579f965e2c942788b28af3b29a452984f114b937a60f68de8aac355842cb579b86d60df450f57998cf207f2bcbc093031a0752ab5c5872ad55e5635b80d103f95e4e60d80e7143d25164a28208af23201cbc7c5030c4d5e362ad85ed0b355e2e06581fc8c2713c4309956289ff529c06c405189fe4d84a53966f00a1558e2e39562af13500ca8d578784e65e1640f841693c70df41b589e2af071d443a78bc89ae31aec2f58d7129b95e062818bb0aaf71a8c348861f09f255ec3928594aeff121c58a577d8f5e546a9e0c6212782505ab9bc4ef2e6d560e07385572b0607f2bbdc37d14215de62dc8650aeeb22bc4994aa3884e10cc21f8aa298af109c21f8aba887b10f42198bae979b1d3c5e6493b897e315a309c93b0c255dce448893e8c2719643598612a5cf5d8c6274507a5ce1c9c2835771835e5552bb1c7fd19fd522e2ec948aaeaf1e2c7c457278cde5c9abaac7810ac55d362e69332ae97144c9ef574980da5cf2ba3c5ef2ae95d063208848a77b19a49de573d8cde14642f7854a985710e42168c2aae732224097573782e61a5aa96c5132a5956e62f785190cde56e473257298e4e1c742a44c398e9e30e2730c273059525169b3812e8c5f1b142ab80e70b9a3984102862f128a22cab93c5ef0dad51f6a3e81c2ae431c743ae4c0387fa1c94601571d903a2122439c873119d39de2e580eb1ced5c662e580eb041a543c73b57118136154249dc93112755c262ab892b0d1218bca58557d8dd255f2b81d2ab07aa46fa1dfc3bf23664a0c1e190a6adf71bbc380880aade31d2c14456eb8dee1c044118e0eadd31bbc37b875cadcb57a43ae56d985961dd416952afa5663f942b792ae8df31bc437c875eadaf0b0cab4481b882e103c40d83aeadab013caab56c5887210b461956c38dd61bcc3af56b580960982b59c5450ec95a7e02595e2ad1b03941025663adaa0fd2b19c6eb0dda2102b14c16d075d587e9c98bb080cf0a0c14280670e95583e96e928106024772b03c669277a537c34b56018a7e4d8428555fb8f160ddc0678fd0abef030c17545798eee0ba22bac5750cf215e2afac2d305961d0498955f3a0921b6a5e6c751179957be3a896e4a9a314f4a6855dd82da11baae5c83b08e156fe31d863d0825147628e808b0a9d56ee37586fb1015169e07385a6ab374fb4b2c557391ee1162aa6d54d227555c637586fb101155a63968ddcaa9b418c0df8ee4aa97103c20b81b3075d550692c92b30f924adaa9ec37124f154ce0d19592a9eb5bf4856907529af0edc851549f903e213aa4dc7eb1d59525639287270c4d4fb6376960ea7d314742a853e18eee0b929e5c0b701b54d7629085c298b71b2428c8c5a86b302f41ac5291a5220b4a978ccdd2a663242962c4b529354aee40690aea52757545575291aa7a0282944ce1d247149860728361025d46f62a795410a99412631d95109e7714642b04f2180ba028a756c72d10153a8e2df85c30a32180a74fc6cb10764d742384e919d22505a74bc39f09ba103cacd83f29d2b10b4a424e918cd6535a73ec24507e53186072820888b70b5c22d4b7d84aa0ff25b2c4a5093e3182250cb6509422df273bc79f2c5139c6004800b0215399633785ef27d139862ab80e7040a543c2d34e338cf655ca717d19d1a56482a715cc3d0ffa32f2713cea50f923aaa710ce21245e4a5c22a92c09c43388491384512421) (q (ReplayFast.packedGroup 6 0x2292c69c7af1099634624784de98c312a463045638ef6158ac67c0fb2c6963362d987b68677039419d56f983565be2b5ac72d2d6950461f29410b197092c123840eb03b1c34c0e58c983d6572ac63c6e504dd14ee32286390c9a18fcaf482c90a761d82c62d22523e60ca481f571d850a4ff4b8e44f98d7a13e42ca58c38212212435186a70b86193410d53a587764e92c60c09d268562fe42f8cc2b17b0e7ca04846b07ea21b426d58bba7021ddc06082e8b17304640e158b78bfe187c30058b5894a127c62e58b3876e4a7ac58d8a316c562be125824908e962b630583aeb1571d9416481d4b1530db460758a7902e069c258866301ce0794b30820cb14b0dd41b88377140902fe05f810eb1472e7c3fe8b98b143245c441807894831b2c520589f85fe45f2981c6e926056276ab88d2eabb729bcaed8a689c5738ac66145398a72017c29157a18e325e8222bc457064e10245fa4c898ca24d1c644589b8b1a1e4a457c8af1285368e338822b1b454c1e79e982d2d2e21228c1d183260e4b343de92cea3074b4496b87d325b534ae8c196031a56480a8c1d19523920bcc8c156f581fa5bd2c4cc1e90425625e00683b0b12320bcc48581b85520a748bb5703a3e20a448e243d9b0360f64b8143d787ae46821e0c3c107796256c4a83bb07a2468ac4ad1b3078a4a0ac49c2c527e5624641592d8b02f207cc0b93ceb11f1b2c40f8651311b1a7c9ec54898d6a5222c45c5d72cf16226110987ca74b11249d2986ab10f00ac385852b0c2213d4bf1d7e30ead621622e83aeb107089c10b48278cc6174448694252926209ca2057f5891e5672bf6c093031a094cbfa54b3896a4b14a59845aa7f7087c0d58d1727f6086222dc1e30906116aa75d4eb0e095ef62f597ecadf3088433896f9304551e61108671036e1b1c40f93f727ea608c9dd86a10db219442d89478adf35be410a4089835a02249a154c7834a10b40e248b9883622e4a6356078c8618d40ed546f8d724d84b0344c9842a51bc10d44c7af7a1324263913092eb1c5c4ba58818e421432c3fc56b0a5213cac3ec6710dbd25d63088f4112ea2012c3dc6111e8225d44005879a022435419690cab0ef14dc3b2587582a60372c39c1670fca61ac388972f91ca21e43ff4cc1a7624504228845721f9217642e972f10be214c66053b188a2115487f50f5984a30844318c0ea0374ec41285013a026447487a901aa027404c192833721c9404e80b8323202561c67ad88031ef561be06b80b504254c2e009800b01452156985885514e55b4e009800b013d5ab6b5696d306260bf47c850b3b0de00dc01d90b2b0df41c401c91c2b0db059c0c1586b8fca0e72c34c71907b600dc12858678e1e0942c32c4033091618e1488250ace759cca95854ab0c306dca8d985f8d4e086aaf0c4252bc161761129614a9a717eca69585b84565152a20c665288107fe40a8876833f067c0ff585983ce084ab9cc0e72cf25ce2beec22d28a93596495936503c25f7243ac5f31ac9200e0b386110fca060c43a88028a37146c2a75857803e004406d58558e3e202ab36c0150036043a100c34f04021d1c088966d0f6e1ed479a86eb2845217642e8cc2b0a705ac0f8585190be2fa2c27c245048e0b2ac26c6b719d10bae05e82ea97cf2f9c5f1885917d52f9ec26885317cd613642a8bec86770784260833aa90308a4a40584b83d65444993864f0a1e086ac24c95f11be5ccc372839ca13b1c34295807f213a13cac23d13321f6115c89053fba7f618ecb7cc1dd03b2016401f96f8b08b0104c21c72304c1610605e82e2b07f557404b93a9059560f6306860703393aa6734882b1d515ad61f896b4ade7014c014811900f556b63868957252b13cc48888c8927f51d40c0893f115e07da7ccd6f31f31304660895ac86b30b941ac82e8836b599cb7b81b50435188e336862280a319ac028528b8efe0ba21dec3bd23624a541e4928a877b0ef48e683b725550ef61da83bd237d36fe6de8dbf0d5160ee20e90d0b07351c411856518cda1af4b289418b06f16ec2df8521021560d61ef845d30420ebc00d8e188643015c190826c814b017415c80a4b067464c8dc829b22e960c683783c7237d5bcec1896f306020c0c7f956f3b0623f4418696f2b0630c3c18883051f913e66c188f991f260c4cb794f9986123e62c18d19d1f420c1c8e4582fa1c2414430890d68e971d2cac24aa3898a2a8c563582d8efe0b92c15c1791301551e49593652a8d60a62ab85cd01d216a4a489472b04f05ac0ca58258c0e182c40844d18bca13426b2c0fd1aca089434786930b7a193410955818aae173407386b7019a078410297b3116622dc492888f2b01608e0d582210431032627388c9119e2444269888109e6032403d5821801a002c22e82e90df60ebac0fc0290e1215bcc0ec52b09e5606e85390af07ae41bac0cc18109163da2b58c1e32d611e063c082e6ab6b56d41fb5817a6464f62a1ec0dd287960560dc8412b02705ec4c05811903e56bab3cc92b26ca5f82314c8b72cf224c431485aaaa87039c9b2892b109e1e64aa14b65802e007408544a196ca12826b2c2251ac9358e32b8d629b1319cc6c455f78f0257daa67c513299d4cbe01a932e92ff09144bf56858c0e5a12b35c0212cd554be2e7952eacc31744b30558d8cae56329fcc65b27f1) (ReplayFast.packedGroup 6 0x62ac462c2f926863b6438a824d0f0a14942a085453222440c2b584f28fd300f405396d30a4a150406d99110aca13ca223c24d303e0c1417c90f706223ddc9a18ed90e2a1e14c8997cd088e231401b83cf0fd2440c628895b322215ac77f88c3122a13dc307880c9dff052c01e825130c60a3415590e3220a5cc402e8d1f035e028c2a381d892b70f3c01b895b1dfd4e5698080d69dff0944c3182ab21c64414b988d1f28b6010a4adc3cf029600f46d588bd11be037406b84970b1e4c04227846121fe43e4200895a98a31e14126981f322a1e1438a82f9060a43dc1888f7726863b6422387e9118a0f3c0a5803d1b56644cbe680dd01ae31442c79301092e118487f90f910561004c394c5185f20c447bb830521ee4d0c76c814b01ba00f406b855f0f0a0934c8885950c221af462547e9918a00dc0a5803d1b56644cbe6824d0fd2645406e80d70aca161c2c5801b2602644430893ab10d243e423098fa8fd3052c01e88c5079e00dc6d599132f9a037406b858b26021fa424b880b089e118438f90ff21f2642420082ab1dfe256a223c30505f243dc1888f7726863b640a5803d1b561c543c299132f9a093406e80d70aca006c0ce81950c1e1af40de9301272a161cc88803b09ee126424b8913098a5f7441d846111ea43fc87c8401076e3144223539585f20c447bb93431db200f418290f702961e1406b80dd0abe440c27c930b05924de63e99908a6870be41888f77060a43dc38a8785049a01b401693433222607c15493793232414c022991f220661fc2948915272a230c06e80d704a2006c2af83d1033a165430d910ab23f01140a980dd01ae15942c5801b033a0654307866d09ee0774a098915035e230cb7f8251076e43e29bcc24d303e0aa43c29343322200b417c83111eee0c1487b87152f9a0eccbe588bd1182230c4af88f510e22454c3f910302a65c1c279981d0a4a4414c8f9053008a0fbc1f09579322a43e480a937900a61d9415f90e3080609a42218317098a0e2ac8fc3b32756442c38f83e321f2059cc3290e3286f0afca1b57078aca03729cac1170272054c80a910300a65c1cc3f53438f0a0be4c92991f268623140df90faa6871e14be682f906223ddcc92991f009200b40368715049a649c12888bd118221c4c0f937922160fbc9a1537991be06f49bc83e121f24e54307819702ca61ac20090fea72b1f949ca5379837a06640ca860f02ca05b487c87e526f261aac8fc2f906223ddc024802d00da0c1487b87150f0a648c8299921324e09444618881323e01dac93c3b3268664541e890faa687012430e8649033a06640d49342b2470be41888f77060a43dc38a992307666462c91c049005a648c1285925855243eac91c8c31102647c03b9921822e012406e95790b0e40540909102b23f014c80a886f816621bac8cc24d3231647603e807f00a6045cabc9014b233607c0df83cf02e601b40ea8aaeb2235a4486b581fa1a20be487d562b94721fcc39695f92b4a0a34013804f00826464c7b962b31260adcc0f910720c64574c8891672a9a43cc12080af09ce1cdc02a807d10fa257c433973302ce0ffc39a912cb03f0bfc8299101220a43ec871852b303e06fc02a991b922e220c03e5919851a3d6cc7a8f891f063accc4982b70e263e1c7ba8f7d0a5601540df807d10fe24443c584f2b217642c7bf8f7705fa3e22c8bd0cb21ba0bf48695915a2160be48b659139b520be46e15691a2ba0be488048c5ad22414a38cc7190a560ab4bd088c1118a21c448187ff0dca1d5ac84d10505f2459abe6d909061e5f32c84d10705ea4522c80c60f10015c5e82990f921f6184401a886912b958ae77282ff1db12dae0208b6aaabf1bec4084a7d8eae58ac03e47078fe64ea41f587070e52557a4f3d7170ead27864f380cf01a227824f3c9e7019629f2aafd8930052012caaf825b051a0adcbf182ff22ce4574c8890f30e6e01543ab896312ce244444084f3019e01eabf1d107220a4404871981f0a561cdcbf14b27b202032c0678b26b20b6414c848a5cb223459c295915cb21303444fa59058196033c594555f80966414aaf990b0e52097c1629909321e20b488582fb2299643e88282fb228d642687d82fb2261557e9d487230e52557ac82c2ff3212442c9d487233209643641690faaabf45b4aaf9166b217642488382fb2291642618982ff21f9641ec83913f105e45a2c83c82b105244e2c82d0fb320720b4882590194b603444f958fd8f2663f2c7fc3ed101563f6c7b80dd31e963ee3f883aeb1f30fb4afc58f7b1ee0c2c17f90f6b1ef441c178911ab1eb3de47c482f31eed5e6607381e101960dcc09795479112222caa388a72f315e5e11298ecab1706acbcb98c103ba07642fe8087030e562ac79c66f0bde570caba58d1845a6342c70d8e11ac559c60279670b1e34fdc3538f34b1df4fdc353951ab1db03ec6ba58eb847608dc0d59500a80f1294212940693031ad40bd849f08fa2602c74d4e10ca105761c2809702b9639e28985d10b55639671d8e37080637ea753c7c30faa3a9ac71c17b292d2216269888501d9638649a892b2ac5185e35a8616ac4b1ebca9cd6252a7101460c98050b1bf1ad40bd81f8ae9b1adc066974cb1bb08acc3e58db8126076ac6cc46b08e207b4b7f58d782e65182ac1c1e1019a1734ac158d59aca))))) (q (q (q (ReplayFast.packedGroup 6 0x2bd477148c5aece010488c8f87227263e465d814b22d20fac1ef9061118a44aa4f3c1cd1dae07343e890db00060bcc86682ff1ee6279c2a28a938fae43624f3c2c918a125be06e80d70b16006c0ce819512b719b4a0949038c4e1af406e48c58c2200e4389889990d25c1c27b487982960372384d879089e0b72324c56530ea4362223c03d029655e206dc71300060bcc17e81cd0f0a645cc859111008e111c14682c3058a0adc8988edd228e43ac017852b00aa1cdc2a08329203202cc09c80db0aca60744878915122e257c4b388832e661d5c216807c8a8314ac017878b2b59111e3c281cd322e642c00182fd2eda1f448a34003a1f615048808713088e14940e690cb0f0a1c2443c910b0006192412d825d0096010439190531db22da488283d3056a06fc54640038f0a073486584470a4a150488087130e1221e4885990b21fa011cbb683cd04be096c88286e9105a226482983e521f21f943ff896f12ee257c46f8915270e438c46284f3000600bcc358ed907fe2ffa462c7850a824404c8590fd061243dc2b2856b30ea440a44cd76d220a00e45494879ac561cb4324825f008e642a384c5412202111c29281cd21961e14146870921fa0c2487b82c3056e3b64871802f00aa21e4b1587f307ce0ecc9a14879839a432c38490fd061243dc1629105056e438c39b854122020b0c76c828d22160f346d5882d18a51c26146854122021c4c2238525039a432c3c286490e1258acc498cbb056e442c8828ed921c620b439b97e30eae621c7bb896320a6011c43c4709839a432c2a091010e26111c29286490f0a63dc87b98f5118a5692383c0391e8119264ad83eb0072414a2a0c1cd21961cbc2a08ed92ece2dac3244541a1f60734865804f0e5e098c1d99383051a111c292854122161fccc7c83e720a643f487c802b037e0c240b390f7056e438c02a91088a83073486593830a82438c15b82bb0c93226487b45418e220734865804f0e5e098c1d99383051a111c29280550a82414c01581bf00fa21f444189030a8e43e41ef90fd061243dc1629105105a4e322a3c16730c9150638881cd21964e0c146804f0e5e098c223852527520f9487e90f90612100c87b82c5220a20b439b89e72991111e0e690cb0f0a111c76c8547202a0a3416282b7220a438c87d87090e6e1c1c880872f009e1434131860f07661924885882d0a820f9487c8403100a5ccc9bcc95f12dd1506027872f04c61924885882d0a1a4e4c35e862320a606fc567852d2206161cc8583df21f2059c2a046498766013c397850d0c1e19241f3905321f200ac0df816730da619444947078a8e07348659015058a441415b90e30e6e111c76c805521f60a34017852b0e0e0ecc6d5910b0fe60f9c9a1d05321f206fc0b3910980fa619443e4dab876614ac384882d310e1d5c829896307ca2524ba790f88e0f1e140e690cb088e151c80a828d058a441438482b721c61cdc38390fd1db214ac87d962b22160f344168c3e8e0f3b64295802f09de43ec4ad962b221636ac416804b0e0e1d5c7bb896310f3244443c495b87d60fb4829910b12b63d0280ac547088e3b640e690cb0f0a4e0c8808713005e4054882872331265db412f990b1eee012c1f6856f20a6442c4ad93aaa02b111c76c81cd21964e0c880852b21f60ad45e84eff80aa1cdc150826e9b57414c76c90fb03aa06fc1e98aa692b70fb4885861112b52a4e9c191010e26011cab4825b22160ecc3088f41122621c4c86880492b70f7c87c886921f5151e2238ed9039a432c3c298f721ee63d4184804721fa151cbb6938304b6441488083eb0a560acc82990fb03aa06fc5494547839a432c87b830921fa151c9d488c58e4622663ea910490f300bc29584f5303a183c2b2819d00363c222a3c28d039a432c3c298f731ea011c87b830921fa63e48858711088e3b64829802b0a8e44049c997c30b1e183cbc783b307be43e487d81670fca06fc0c188931132619443c90e310020aecc81454780560a340e690cb0f0a63dcc7a804721ee0c2487e98f922161c443088547122e220c87d81bf10d2647487c852b07be44143f4c7232b49151e01581cd21961e14c7b98f5008e43dc18490fd31f2442c3888f410a564414391826321f60ecc1ef81bf100643e2223c1cd21965d9c88284470faa43da223c1cd21965d9c882870900821e1465d8b6b05861cb4397910b2202111cc858f7707be0facb8b44478296256a0e6c30505f243dc1888f7726863b640a5803d0f0a073401d969101ba035c2c39103088e4de22a0c4032749111e16485412615073622383b3049a607c18282f921ee0c447bb93431db2052c01e8dab0e2a1e14c8987e920a6035c0098eff220a0b2498596d30a8e151446281cd2bd2440c48a88c330c6438c14383450f82442277fc7852f9a111c17c87e920a60fbcc8a83e121f20ecc126981f0e2a0aac4168251118221c4ba847e9888e0ecc126981f05f24d0c76c83111eee0c1487b87150f0a05cc77f88bd1186257c48a87e932120aac80a852505f24d0c76c87150f0a1e2c3e984f3220614fcb485015a02a3142b98c0a128b7004c06b5015857a438c0a5803d01ae02cc80a80572992101c87f4c51829600f44add30b01ad1fa638a82f9060a43dc1888f7726863b64126981f088e0ecc77f88c3122a052c3c282c90fd2) (ReplayFast.packedGroup 6 0x3862a47c04b04bd520ec878f86a8c317ac36e54599f8e3e5c1768fb292e3078c33284f1019a05ec4b8544d83225162a1ed48f290550ce11f873911f9507eb7e90aca8170b2ca6682d2a7ff24c4ab153f98a265632280c5010e094f461489256a74b0e4498e538d8b5e1eda9c3c00b04c54dfe0db84c90d4e53529bdc4ef2e994d0e0c88624a637123cacc5309891e536a982c347071545a6b479124a2bf248c2bb515b808a507c0cb514f891e62f2893c0710cc6068ca93882f224d14c635a86650a62638a43bc5130f36039cae295928d07598443b86832b2544d60f098d528c144ae3329432a24f039c0d185e52a5a510288fc50929da0752778c1a327f108360d180e51de2083288cc63b1091445e35d97dca22b08bc271510b8be66372884d66f2bf1440e332910180e2549a87ec6b528d943c63388b10a1df1adc06681e12ba64c223a5d37f0e95438e0bd80711ac65dccb5750df822e50f25fdc1e101ca2fea86bc1e10c6d432e19f9840840f078469393c7040d405698d8474a02343c415590c89f070fb451c4185aece06127bdd40b03853de620f968a96472c8c1fa48218dea20841d784129e8300fca8a4ef1a6ce1342474c7fd084223a2771c6b103c222c49824edf884a3aca76dd617125d3ace0d28daba862351ea05943e98a300bcc0e4c2d8452556a5fdc36d019a2512549c0710a2603a42e88131292216aa4f3d1eb054e478a4bbd81b1df925be102894f129318b43684903a3ca40bc194920291ab19442dcc5b9043514260268508919f19846a848c5850a4ff43a4884e912b4f44aa248878432085c32786a727b1200640b880090e31204a2e483180ea05ec6a347638dea1d8a400c1811001200e03794a290031ad44184713845e5882388c22327ed1c2635a98128d5f1adcac1464989364ffa315c1e12bd91606315944c85b71abc36840ed8652015c9b480ed110e233a0e6c7711a5d05962c394d0800f01242c04003839a000c17f81651ee6001c86b82f3219a01e45494183868a5cfa0b2c00700060bfc1798165030644547c19135008e63e48af8af522b620b416d915902a6192482e870907be449c0b387e507a61c44389972f07391c4e200914e8e1344d402398f922be054c324905d07a62bd48ad882d19763b7c0ea81bf1559192602398f907d625ba16dc2f3222a0bfc7c18af50fa6456a0c1c16500060bfc17981cd0e5e013c9c193a904c663e414683b307be0b6c7bc910f223e415488687110fca059c32491170fa6446416382bb1db643940df802b0a8e015443e889300fa060c292860f2f851926027872f04c60ecc9c1828d0b0e53449c995572e1663f488c85250c1e3b6c08b882d100206fc03f888112ed0b6e027872f04c60f7c9c1828d31f24ea417f8b6b058a0adc16d870900f23acc7be8f871f1a3d6c7bd86491ee91c268b0913722524594778905f21de1926201882d037e059c9d242dba7060adc162872f16d6013c13183df07660a349d487d320c244ac771913921e206fc015854700aa21f403b85e500f90596003800305e60bf43c2990b228644449c182c5228e01e43e9914481b706fc015807c80f3054c2c380dc800f231403687d101b6000c17f82f3039a200c8668f73303e436c003905103aa06fc03c90c9057e4efc808816521b2054c1c483450f7e437a0b2c053005e1c4c294987f0242628203cc07920a206fc17f8f7305e64334017871309de139c02a829d02ca4364294991b30fd059682881bf02a6059486782db21c260bc48183d315550b6e38f855282cb0a740df81670772059447882da80f341440df82ff1ee60bcc866802f0e26139c1d9807907c61c7c867816702ca23c4487987f21b2054c06e856509e61494a1b90c9053a0b6e12080550806110c262838b062e09a4464938b09a60b6c1cc416582ca40449df90c9053a619203cc2ff1ee60bcc86684ef305e1924277982f076641440df82ff1ee60bcc866802f1226245c44a88830306001456f88d51205001e3e881cd1006436cc0f800305fe3dcc17990cd118a036c38483e107de43841d982f3219a0bfc7b9804510de40440298007005e1c4c86787e500f203742b2887109e614943b2828d057e4324201832904d223244a4937a90e31f9448788df2e76435203cc045005e1c4c08b815321b214a4c3f8913122e21c4441807900f606f42209901032d1c26022886f000e1db40ce860f0c92243c9ce870891ab045c0a980790a524362384d01101621c2424b4649805e1c4cc3f864909ed059612080b100a6219a003c02f0e26139c120801b02ca035c09c8153202243640588053000e61fa401c8c5005e01b43e880db0e26000c17f82f313ce44647c39139008e63e48b4880327520fac3769373051a0adc87888d522560eec2018bfb033250840ca860f0aca059427b9849121d2fee87891392256100c8b483bb00da13bc5b48bfb185a14a48b0815301ba035c2c5801b12b6067246ac16d25fa0654aa888d49007011cc7c9169227200bc036906103aa06fc1e9880322560f7cc838aac90071c4c40149e7918a00bc06d871300060bfc17987850e464ea44f398f51efa3d6cc4981bf07660fb41ef98711f19279e39193a9005e1c4c023976d2b4a63e416283b307be443c82a911f221a06fc40148c58fa2036c00182ff05e6279c4628edb1d66)) (q (ReplayFast.packedGroup 6 0x30e06197548f03030c3c04bbd977a07ca140d8cb0501453e35994cea25b1b0cb8451018cae54ba873c6bd2f1d417640f97d69d3f07bc74f493b8d7a5ea2256c4ad12753a5e2478e96a0670fac025819489ef00ec27b4f65a78e3562458c6b111613c9e244978a9e1f00f4abc4f01837e01f20c1c05d03053be61a797149def46e441491be9d9f46e415091748a0b1af42824b8f8bfa2e3c3004c2fa3760c2c7cb4ba5a50e10249564b9d973a2e9477c82b1055e3c025d2cb9d1df6478c15991ea973b2e745d2829905363c8a5d2cb9d1e1e0a8492b4b9d852e0a7c14e8f1493cf279c5ce9833052e0a7c8cd49e7974a279c15182ab23cd2e968ba9171056245e25cec28f052a4f42586cf250f7e3c9a56dc40923412ade77a87bf1ded274e36686a90c8608524e8c6eb2abd2736124800b003e02f407b421784ba096c375800b05d107a6c2082e303d2085a4e4d1630ade4562339cf671ee20eec7b240958ce602540eb49c7878658824d8c34d2e35206e0db881a9357432487383b721d126568aa912d220e115c87949938dda52e24c6d30d0c9e214242bc0fd2c691a2e5868ab7185e06640bc8487214d16063d798c28a631ebc0849538884f067401281ad13090ea6b1783a922490fa610f88ef173507962408393096207940d3841f305618ac33d85808313062466b8673103e06bc2098d052f0a29ac1d98203293e605cc478747002a006c0b685192ab25dc467a810d0a722f9407385d7086e40ca0c4c81f035e3414bc28b3103c229ac36585250cc606249ec8f3d0d3e329424088dd28ba308467f95af0cda1d2a0c4c81f035e34145358b310e9e179433183b30d9622d49b2890d07d233fc303866d0ca21444299806d03b60624c0b43e9926a51d468241f393ba07cc43089c083e729b438086ef0a622024a3687010dde14c440584e910121a5c1f481730d16123c5c186b90cd207cc36b86fd0dee1ec421380190406007c08689dd13a2004442b85f501425864073898d0f3654cc767498d938e265433189de90af17144cc842713ba2744b0c913510a62732298c9990d16109c4e88531173a262442b8411264a26c44e581a72b0114c62748bb113a613a45d889990d1627444ee84270a62453c36186050cb2271428989b1102e069c4a0893528ea63444d54531938a13a45d88531159a004401181972dd21d3c2e78993139226340d18ba5220229a24c9c99302f6277cb0b90608a6313a45d885650022008c0cb84e913a613c42988993045e41724efc5d115b5267633882309317032c09744278d1629b44d0842710ae20ec79a4531932626244cc89d313962714a9985cd0a2613c429844279342109c647885793ba214c4ef44279382277442b84270b93193ca884427934226744ee801f0dde00642e48c8f10764c34a8095b7044a1aec0879327068e54fc5fb89c12f9a10fc213898aaf9b4ab426792588b9326842e4930d044e27024cec9a10d1626749e289d8af87345c34997dcaf63205c0d28940af33504c1f88620adf713a40088023032a5bec3125773b1d658d2ba8c1eb2a22193c26441f38dfa1bdc993846b09ba0d043da4081aac624b449286b70aae1b0c27898e1010207cc2b949b9845e5852345c68b13715d3e2449798ae9b05e4bea84dcae7f05ccbf4573b81d21342b8bc75329252e9637e86ef0f1e2e92ad9c1a303c256caaf3c79931cd25be0f598828c531ac40f085d501ce18a4b3c896ea8db08bc9b6468b8d16277259fc6b128d926763678a6c8d175c5c4e8899d0d1626642748b3f0d2e4db4a6081731326089c11785c50cce26844c481a32b022b6c4e5932513892cfe0088023032e214c38086ef1326277c40489d30cce323c0bd89a1167e08bc4c493ef214a20acaf34b3fa0ce20ac82c468b8e021bdc377822d0ce23194bee88090d761a2c4298999139626844ef8b3f1362069cac08989320e2e743ae56eb819a637a64ec1ab193954a611484e28d171a4c345952927ee5baa82ec17b20b95cbe0db9786ae2f5c2c4e056eb83565baaa20c42528815c2e43089dcae0f0894b08485790ae277a3aac37b0ea95ab634b87f3176158360f2960cad433cd40db985ead230d3c087568f83c61ac4a1680cb09065a82a99c99300e227129d8d14127624492852c1e52a652dce5b990a507760f14c18568b844663b25a6cb4d2d59556eaad9197230a0bc47cd43d7877a59bc1eb9894acdf0ef41e69894ac570a241ad48b19162561ab10c3cf224157b611095ec8c5f068c3175617845e26229ffc79927fd57b635d94548b93216c4ef42db8b920b6aae9c1e1281a5212ae2c66d0c4156de36681eb2b6d453e1168011004631d48a7819c97071ae45c153438cda4d0a5b9d0a516e60ee41e191beab330b1cc22558daf9a645a707c6cd036e383aac1c65f1dc51a6634f86990ca1556eaad830305ee4812aadcfcb05da3eda1a4c777069130760738c1caaaf3e5c7d982f91fcd54b6241978a9a0f20ac68355278622464a51dc6b114755456bd881f6a05340b44179028a207068c8814a5f81a2032c52f54db9fd220bc80354d182a2037293ed27d105220ac92b91b906063f9293ed27d29a220bc8df83031fd153468ec8303200d49f693e882f24b9341ebfc8d06a99b0d0c9b854a380960fac12d47078e1614ac38354918e5a603a70cc3df08ba) (q (ReplayFast.packedGroup 6 0x36440ed81bf167635cc1a18da909b2387c1ce83e31c6a20b4226844909462a7a1cece1f0d3e19043218e1508261004b7b8abd153a12ac55842519c5234741f783e11c6a20b41288d73068636a470a86a10d3e190432184d91c3e104c23a840118ba2fe424e8c6684a3181c30696f3167614ac0de8e23009a065a11ec0a31a3a0aa46a48033006e01fc38780011bee181c3208643057e4efc6b98053015a08f459d81bd037e36441f096c908265d6a11ec23d10fa21fc45f82512f421b8c71a886707c60fbc70a81671b21028e01b80011bee0af46d4815509b20e3a01bcda91c260a8c38780011bee181c1ce86e100ba001401e81491b2200dc18280dd1c5a15942c682391c4a388c38d82511186245427985250a4e028c1608e288dc30e7470982a30e1e1b8468e452d8a4a14ac2968e232ad63892370c02d0c0e0c1471682390dc2388c712871b0a5209444618915110213cc3cb85651ae604dc06e479780a6047c03d46e18b1a53421cec7971c250e6e2958bce80ff1c3c0008df70c0e0e746c8807f1a3a0e6c6d488c71c260a8c46f8e290dc238d44168c4902f62c0a370c39d1b220e6c6d488c71c260a8c38780011bee01fc68e88df0dc238a246fc60705822eac0bd8af6873701fc68e839d1b221c3c0008df70c16181c1cd8de1118e384c15188df0582010c5d58e230c22565c71a48df873a0e6c6f088c71c260a8c6c880370e1e38a4c3388c111ea384c714882f09aa1132463c07f1a3a00046fb815509b21c5615e838e873700046fb807f1a3a0e746c8870f0c0e2aac38a82bd151a0aac71480431c4618441cd8e348e2b1c3c0008df700fe347470982a3151a0b0471487150dc3585c3ea8e2c80ff0e746c8870f000237dc30386430c6a01b415481bf03b62a3455586e11c6a61a430888c31c46220438a82bf1c2601fc3cbc3031a9101fe3038049310205942928e25025601fa38ace351c5220b455646e18e1e18d41ce864300da076c6c881bf05522a3401b80011bee0934b0b8e2d2f96230c44086e11a921c546b9805300fa01dc090811f1c4a384c15f80791c5214ac711471580da091c304860d0c7e18d403180b3004a01247118715277e38a42a7852b154d1c5630586072b2e0b4a1cec6e5073a585c38a8e34873b0e746a447158e1e181c0cc81bd0c1a067401f8d1d05520134711871b0dca35240198251118223d424c84c510561132387c3b3079e0f446c88e350dca1b846a446e5808a60f2370d617073b0c44716439b8e3e60921ccc03f307909ae30393ab0c2215b453481571c490016303860d007e5ea2000c0010e361c543878e231c5a38a43c991790b0a38c43e58e248003000446488bf0c82190c132841704d6618c013802d006e34746c897ab1b510006320864304ca105c1358e1f080e0a44303800511be22f400094c904de38a43709863007600b471180431a390006148860700020154c3198671a3a1c6c71480431c450c7e02b833304d109ae1d983b72ffe3852002ce1f080e0a44002826b062e0c7c709839b1b5100161cc8e1b1c3e101c320864304ca105c14886a10d3e1a7434686e5118e38541ce8797000a09a418f84b7093a12d47098c6909b24f644e98b70918f1cdc71486e11c3e231c71884070c82190c13284170522182c306824b07620eb41f083e3091e364471a917930d238b446189152e6609a418b831f0666384c6b9838b022e04fc7358d1cae67181c02b80551ae6347402197a71c4635242b793aa87370e6470d84d91c3e101c14897331a3a05541c543999c3e101c320864304ca105c14886a10d3e182c3068477079211c41d88e1508a20e641cd8005318d5e9e01e86090c1a02ccbd357ab8c0e1834bd4c1d1032d5e4ebc78deb05fa373abc7c30f05ea38b2bc5c6070c1a5ed2bc2cd97037e34a2690cd93037e3482735c293005a0f3c0df8e6b30c55d562a3887cae8b0bbc7f9571b86120bcc7da93a91ec15c56b8a971b1f5e0bf47e4571b86260bfc90157159fa2482c17d9266967b5eac59e82f124355c26bd592589f433e84181830b05e2462a7d0cf911f420bb47df4f9185e60c147c856e9901a5ba4bf783070612402ab74d5db06e638aab48c303061637aab10c3d13165585e3929824a8971ba437587b29fc7006400f810a9fc3195ca254d2d90b6342a5fdcbfb0bbe17745274bfb9496179c66446c9984a16d62ef8bfa8ad71b2431f85b50d510f667f1856b1fcd0f361ec83cd1a5a41c41e890b8878332c42788cbc877b0f04c4a83bc8ad715ac7f043d787ae314aad6c0150036042a1ebc86118790f061e083d6ab2f1c7c40743cd87b234b41e483cd20f1557e195974483070af40c14fcd9fea472c18892da9bf337e47e65459a8b2557c8c982f12301557e18182f72401433686a90cd09964342aacd55924f61f4493f55598f7e1f1493c552f83d6565aa67d79301ca5f924c5c377131513d629584f4a98f02cc09d85b300c65a424bac03912e952e641d9446a8df088c9a453d1805e56b284ec02f2139080612382009d2b199c74a51018a26440259dc02916754f1e33394c693bf19944ef4dc9810e3722983c1af2f090576114815ca3d7196cc7151e78cd251ba8b8c81f260d13de38d84f69c3345c470c51798ee2505230bc65b0c2d029602080a4a2e30f7cc1051638fce61528acc6b13099) (ReplayFast.packedGroup 6 0xac71480011b9e08f41b98d91037e18d432181db055e18fc711854f213a14ac2b78aa71c5a0f4cb0b8e34873300ac7148d1d0002373c11e83731b2206fc31a864303b601f470986070c7e0fb471a882d15ba184471196d512ca1b842a88d490b0a01de1858e2c805734740008dcf047a0dcc6c881bf0c6a190c0ed807d1c260abc303802b1a9201dc15d8a9507320fb471a86112706388a1ccc00127e6373a1b9c6070c1a012c1f5819c80ef37dc02a802900fa384c09282af037e01dc43e8373073238541dc85468733182c30686410c86105c1d6437380fa384c157823d0002373c1d983df0a8e3852015c0011b9e1c8c68e807d1c260abc11e80472eda098c9d482bb07660f7c6c88df71c2a00ac0df854700aa100c43e88f100ee0dcc221423d8002373c350869f1c3608f41cc83e508e60e6a255d89b0a910e666c880011b9e0e6411e86070c8618d470b84ab07ce38d4296870f1c46184438b86e32d7a1c540ed8ade8e2b0a341cc823d076601f470980011b9e0914bd39767057235cc7148df7105a0c849bc88048dc7386c03e86e31c251c3e0008dcf073201f470986072daa08e42c38e2d0fb63892296ce351c2e0e6403e8e130002373c1228607037e34746d497a7029235cc2968e2312ca010c29f8e291c4a20b40918a6e8a5b38d470d807d1c2614b4371c3091c5914b603e8e130002373c1228399037e3474bd38d731b520524303861114d2048c71281bd047a0ecc2c6976729ee38a4292882d12e912ae34f86a108e6386c1cdce151c2e19043218e1f082610042288c5e873301f47098e1b060e352211ec69f0d4211c4305860d075e08f41cc8e171a92385470d80011b9e190432183b5082a12ac68e80410572096a1ccce151c3600046e786410c86011c2968e17082a0ed437182bb308508f6305860d075e385470d823d0c1618341d78e150732352470b852d1a3a00046e7804700fa384c157870f30860e6a387c52d0002373c37182bb1bee100c61946e39a3a00046e78e2904a23104370c6070c7e18d42a785510b0e5b52296c07d1c2600046e7963f1c5a56643ea8e288733182c30683af1c2a386c0008dcf0a5a3474020825b057237dc70b8403076a386c1cc8d9103ea2c02296c60b0c1a0ebc70a8e1b047a12ae0368e1b0002373c32186351c2e11246c881db03ea06fc53a44498c0e1834be3439b9c5201b40008dcf0c7e18d44808e230a9e14ac5d4423d876a385a03ec23d1a3a00046e786a10d3e190c31a807d0fe636441cd8f832ad228e470d8d4907ce07d470a84731c2e076c0df844914f10e6e11e8d1d0002373c03e87f31b2200ac14682b7058a37dc70b8e2900aa1cdc1cd8e230a563c0443e895f04de0ffc20187351c290e6e02a80011b9e1fcc6c8802b0c0e2594a5a852507660f9c78097551c2901f611e80011b9e181c31f86351c6a12ac1cd828d056e0b146fb8e171c521c2c416807d2daa25943978551275216142c38e1b1c5a0c4c6a4407d9c521cdc68e80550002373c31f86351c46153c017852b0eae25844b3895f110209bc03e841f080630fc1f28e14873700046e7804b1c6a347431f86352706097c7118e170e4638a42a7882d056a0e6a255ce17047a34746c8802b0002373c30386430c6a06fc0ed84ab051a0adc1628df71c52015439b870b105a621c71189650a4a29f2255c23d1a3a06fc0008dcf0d3e1a74303863f0c824e0c7118611152a0a7415a8df71c522ce49df83451c1a38c42e18ae10f362b5a11ec0011b9e091434e86070d1a0b0c70b823d2f4e35242558d9116d65d9c9c187290e5a38a4711859d1c5a38d441686110ade3392255c0011b9e08f402c82c3027e34e46d4423d9c2e00046e782c30d421a7c11e96b51c6a32ecbb394a307ca38a470d8e1508e620b4654844988a2387a11ecd911ae6385c0008dcf00820b0c12286a10d3a1824303860d0c7e190c5b5976727061cb47148e231c6a18444168be1053e37dc02e8183047a00942e18de1018a33c40a4821b14d2039c5cb43218e6e0c82191c3232f7d00de39d8036873b1c842a542518c0e14b211ec6090c1a091c02e80250d421a7468f809f027e0312051c52b27a100ce0a7823a8003385c0198e1b00020c0470940378c16182438e95a080031c3c0008df7048e182c30480371c621d1c0c18d1d01461dc4382871d0e4a1c9c7148e351c4620b438c40a380665e3c70d407f8ee21ed201bc799000237dc34e863f006e170c9df80a2806f00dc11e879900fe00046fb869f0c82212412897590e8238a4155882f17d509463cc869f0c82212403f8d1d05522f7c3cf8ba6847b00046fb82bf01471f14714407f806600046fb83451c62386c186978f1a921f2cc4d8e24806f211470f4033800237dc350869f0c0e1834320864300fe00dc01980a307de0f840228e1510de065c11e83451c1a38c470f841308ea086c20084a12e6a38d434697dd108a341a11ec0a30066011401b886f00fe0fbc71a83e10d421a7c3208643047a136424782131c3e4f64209882b180d08f601980a3008a00dc303860d032e0e2c32186350296053c0ee40a39b5200dc01980011bee1a843218635029e1364051821b04621c540ed40a3829e13641a1838a806700dc03f870f000237dc32186351a9200cc0518d1d055208f471498671182230c47a888104a2)))) (q (q (ReplayFast.packedGroup 6 0x5944a6f439b901a0f3415b839a84c3207c41b883b082e104c0318287264658a4374800d04c255f41e6434f907602b40db86a7106e086c40f834f2a950de6394872507990da6353883b098a124c190853f0c1202b41b48379036e086c40f834f082d10f6217843d17d10e6e06b95ff0e525ba4b8a4399af5e1e4a1bcc1b7106e20ec6108221154210c40bc837927990da61b480ad036e207c304853f10760c842628493106e12746528221158610c40bc841306f358a48534369815a1a9c0db821b103e36e4304853f10760c842628493106e20e434883790dc60da41cc93232c52008c858817903022b9456f82250cd24d5c31094172cda147cb1b4399aa4602b21b4c1b7103e088410e8a6b06d2104c41d8ca510660e4498e88f9120e4cd46824379815a1a9c0db821b103e182429f883b06421314249883307320e6c1108d8b194a29ac5f2842f06f2135c92f8905068623dc9d2841887371a9c0568399036e086c29f883b0642131424988370e1e58a4858817913da0df41cd925e8e1f207c20c834f869e527a371c60910760c842628493184208845508431254102b641d88370756131424980ad10760c84324886119051a2e4328c7e815b20ec30480ad0442219465240ad9076317c20d883707560c8426284930d4e02b410d92a12506128c2048c0923d20d0c267924e815b14fc41d8ac302f2317c4db89b3106e0eac30482030642131424981b10422106c95090312506429c2518395032a009c022803f1fba3c74056811900a62212304c83b0642131424986a727ee182462f841b22611826432853f03c620ec41b86a727ee0eac19084c509261a44891839318fe320c2198c8328aa4db455d868b2fd618da2a3c89511f514fe4308b328a5b21945984527836e086a221c337065640e4175921e87370d1ca4f4399836e03ec10d432188f25dfa18fc60d31590a8e2f5855b2a1652fa14cc74b082d0946115955c847b0e4c941407780ee1f0c3ed8ea080ef3aac3e78e9c805700ac17880012d2201dc38e93a080ef00ac03b83031bde1f246f34167847a3a92018cd9d1d5e184474c402b806200ac03b81671c4d08f6757882d1cd900c611e802b80560bc400083b30c16059c128983507da5d9c18586350c86076c06382b10c0e367469b8e991cae3abc73680310c2206fcc368a9511260aec2a38e0a84a3059c03b83071d061f0c743416785e200e6ae38000805700ac14b830b1cda00ac14c828f052e0a346ed96bf1a4900ae01c828d05e200043058d8f02ce0934183830b270638040158e0b1c0e60d43bb87291bfa4cbc6ff4167807237341518dfe80730bc4000825100721d04b4882490c1618240b3403984a20c7c01c8de6863f0a8c1538e6884a30a34178800104a209ac183831f00ba0a24190837386163a0a190c60b0c82190cc1a8412863f0bc4000825104d60c7c1858d36863f0bc4000825104d60abc1858e6c85631a74303868d2daa259429e859a84d7092430586090eee1ca438242518e82094415782b31cd109463a082511a660ac469242518dd20a34bb2423d80ee3a9a0b3c777290d01de12882f1000209243be823d00ee0ecc3058d951cd2398c1838e5f306a0fb4287826b1c9e39cc6bc8dff02ce102414d8321272261aa03bc2f1000209243be8251047a0c1c03b83ed0fbe39fa11ec60b0c121cec391870480ef190432182f100020944183830b00ee099420b829706ba135411e8e8b1cea1374415840718cd08f6287860b306a571c320864304ca105c11f8e931b0e36747578e57080e0c7c0568057006220ac0b389ad10e501de124860b047a60d41358e0b006e01da11ec3f71c0208f41cf859e84d71904321839882531904321812884a30bc4000877d04a209ac1b983f88733104c2cf43739a5e5a42135c45d0479094618183071bbd08f6305860d0c82190cb4b83b102530d2c20b40778fbe382201cc2b11bb500d634f97408057380470883ed1b9900060008dcf00565d9c0008dcf047a00ac1b98e3504a204a471180391a9200d4714870d1c2e01dc1cc83eb07be364470a861110d209ac6d440778002373c03e8e13007235243948076873300046e7802b0082098a1b9c60b0c0e1cb41f6880e84a300046e7860b0c0e09441b998071c690dce0948e23005636a40028d910c220944714860706e6385a128c02b047a00e46a48da9000a36440948e23006a38a438680011b9e0fb41ef8e351c2e38543088869019e4eaa01cce290252388c38680011b9e00ac020823d31f238d41cc83eb07be094470b8d911c2a045c308803911310e660008dcf0056010411e98f91c6a04a47118e290c0e1b946c88e170c220dce1e9882d189109460008dcf0056010411e98f91c6a38a40948e230e1a181c1d983eb07be385c6c88e15105a184401c87e514d261ec0a685271c4904a671480011b9e00ac020823d00fa384c12286070c82190c4b2872f0a7e389409497a72b4a097cc7c8d7307be0ae404d8e3502460942094c6070002373c4b2802b0a7e38943978e29008208f403e8e130c82190c6a48129296a097cc7c83df0572026c71a82519c2e385420a8df7105a100c517402b9c2e347411e80011b9e190c31a83731b22076c0df802b1c520e641cd8d49008e1b8412898f9154e0f4c71a439b873200046e794b500fa384c68e81250732) (q (ReplayFast.packedGroup 6 0x5304a3685f3197108360f18179108e083435b9465115250944138cf90cce10e465c9485191e2e4a413c5ef0b5e1a640d0886714de44ac66c420d99c632d452e85ef0f5e323c6668c17041a2e3238cc691014a19a40de8837086618bcbdb86e926da13e44238799010202b441986cb0b4218c477086e3100a32d4647822f0e31201633486a30d3e1a44992859d294e065400a81692b091c665c6865314b91b8e0f186b7225a2294a3246538346078cb3c97b3114a19e4a3246318dd21a7c348964d282600540b484fd2b0918be348966b2df6211c41b880b284659343a281690d3103860f28a30814b02940de8199010212040bc80ad10761b8c2d440a58d2220ec41b8081108e13e405281bd033212040bc80ad0b52323c07084cb0cb629a2070c1e3090205e43cc883301c218bc99285ef0c6233cc5cc913519cd18c635a865b28ba522467c8ceb225a2292317c1e30902335466c865b28b903860f184810cca03845cc945d173d03860f1848102f2068c4ef912b113622749b288a7258a522467987af183d02960de819902f21b5c329866f0996203485590bf0872107c1dd83d119b2320c850907300e2552c05280e089f3020424081c502f206f4056883b0d221714318862f09f2530436b81990ca616a411785d7099516a640685a889f3171441c86a30b9e172c66b8ce909f22012317c5c5038a02b441d86910dba18bc65f44f989f234bc30f4631838a02040568631197e33d43d78c21104e21c4535887310d21c62439c27310d22e6a438c5c50bca177c66b957b19d121a60bc81a3258a22d4a128d0510cf10e4b2e48278102201667f864d1a091c665cd80fd110d193632d81e310e118c62e28081090205e40de80ad10761a4436e94c10dae066440686390ca619bc2d485c503c612040bc86a3191e08bc26586310b7a038c32685e5170d19360d18205116622d4453942503ee049c0e146318bca33422d4c4931c5642e2265c1e3090229bca2e8a6884e7323c1118a6a838b020405684cb0b5219840bc8847106e20e441d864d0c62326c2e9942d12a6509446781c518be10d4aa58bbf0e8e09cc3da464d90761a9c0d081a304362dec318c719147516a635385a90342068c10d870e8b531ebc35886a70d4616a4a328a3b267622942e2843926ca16f4326851904362e7c96285e1182916a631887af0cc205e441d86a70d46323460485a904362dec0728a3f1afe32442f0942d12a2254c45394252e9a070c1c28075177d18c641d86310bc516a633081790c9a16f42e285a9285918c635386a3147618c42e294e904351a1e2f38a3e8c631ac4a3281e32676229421c9365040a2e7a304d8cb135d16a64a99425038a10e465444cb81c61e6441d86a70996182438c942d1476253c4a98c8d193628fc9b2892b284a16ac2d488cf0c621a1c62f82050e222dea38cc5d30e2b217c67c4609899620ec2f186090346192407e870f90be2e7a324c85f14dd18263589465114a4d940f180e32676081421c8b9f01fa29ba2f1c85f1951132e07185e7285a2564448898a810302b461e808116c6323c2914081815a30f4582883b186e182462085e30c922abc0d18665010230cc25886e30996313a371c22f0c5d02064198691293e1e6424e8c4f28da08bc38996110dba312c6238c450b8a0202324c5e3015a30f4114883b0c5f125c26f45e38c1231040568c3d160a20ec61b8691144a18bcbee8c4f0886178c4a793652a8a23746198bf3103e56bcaa18c468c5f2abc512860918822c1441d8c370c5e313c2f1968e8c5f18246208aaf0cca289403881a3107630dc3178c470ba2144c07390a5262a59844138c528c5f2abc5128609188220ec61b8b0503c618bc6228b110c7656bc5f9820d896a0832317ca250c1231045578071160a20ec61b88370d2225c4625862b17e656bc40f8c53086630ccb628f4109623c7a315c4b50b69182641d8c37160a078c0568c3d10661a4429193250cde534cbee8c450dae289455786b70c5e17bc6234523893a313a265c5e11161127642f8c5288871ac44b540ad815a10f626283d6886719a49e0442f8e8a148a20dc1af2c52104a20cd629279d0e6e33693c0869f06ac1108214846b534c11840ad815a08d41a7836990c22e7a1a7c49f107609ee4308ca8846b20ec4308ca90a7e13142498321015a09ec1b488370d22450411a834f07561924641434f9b1610f49504235898a2b9c11a8231086205e41a7862a86d32e7c21992a0869f1994a698cd884f709ec4308c2484f720ec056839b098a124c190834f09aa10c4219841b04f620dc41c925f06d2211c6418ae72a964f3c15b962923820f3c858439b895212745bd4369a4be4b0c22191ef056e47041e783b7216258a4946434f869e12a4950434f90762dec24e92a084f702b441d8321098a124c1a78b7b16ae2d1c24e827a869f0d3c21e849f25410d3e41d8c09177e12a413dc42f25410986194833123ed02b641d84c5092620dc41c86a70c1202b440f81b704360da4367834f05d6098411d80fd026e050c0f995ff04f6096c00683af08323be4a4f427b903e20dc41c883b1b72105c209827b2c521c141bc96c72e2a132c59e4261907620e405686a7036e086c1a782eb103e36e430484c5092620dc348821d04c2105c209827b264658a400d800d00465dc4382839b0cda) (ReplayFast.packedGroup 6 0x42ba056c0a5166607140528b0f10762c540568b210102323c4778af283f702940568b210d225f740e2cb3101c3217c59940a58d4e03840e28d17010202b441d8c8d014a527c6348393106e0eac24084931986108494141c5838a02b404080a501c207ec1cd883b191a12044198cc311da106a1cdc83b10661a44a4f97dd075107ee3488b812fba2e6a0e2c1c50e1d0796390871f2825071607080a50102527c358883b0d4620cc0e288a5114e4d944a881e50da21714427864b0b76174c20c41e58c5a197cac38ca90962320a0e2c83b0d2220cc41b81c50902178a0e2c1e11a4e52240b9839b1a0232844768c7a81c303840fd81c5014a020441d949f10be151a070c1fb010207140bc80a5107613e40708ca517360794a4f8c7e81c307ec04081c502f2029441d8833293e134411780e109022dec62f8a3f03c2068c2a38e9511364d94102959301c654e420c40e189a202940fd8081038a08bca4f8179107620cc2a386670872213c1ee81e10346521444d9365040a038ca9c84192b26038451f43dd8872199c0bc88391076267c4d08b7b16de2804a2181e307263544474889d1732229c4738d5907ba2e343fa97808a8f05e46548b9f03ca320a268c0a50d22134436d44f983f602040e280a5015a2e0441d8c8d02f2079420d41fb838a029404080ad107607ec2498c8d0902527c41d8c8d106e0eac6349809047907ee0e28c8f015a020405281fb10763294682864d19fe12044eb89d902f220e43518691293e213c0788c7f0c765edc9e3889d114e51940fb9159018e140c2ce41fb90761ac40fd88a728ca323427c8953284a233cbef44f990761a9c351942d0b8a213c327864b042a16ec11197da83f722744a888cf285a07ec20dd49f18d107ee2e286a70d46527c427864f0c9608542dd822318ee175451841c5814a02040568ac9038a2a2c6478ae50d62106c55d81fb12a2323c5728ae70cbe1a9c35186d10b8a213c327864b042a16ec1118ad90baa27b20fdc83b158607145458ae711d22b7c6478ae50d62078c24088370d22229c0fd81732782134631d884e88370294a4f41c590762b0c419949f157612c42a3943a8313217c57340a58312029457381c52c4d08362f086d0831308343538d17038a020441d883303120fa41d4841b0997217c641441b906620ec04081c5041a1a9c68b818907d20ea42f18833107602040e2820d0d4e345c0c483e9075220dc1d583932be21c3a1d4cca5173634141d48c7e87d34c1cc0b93cf09c605b4139c18303a906263538d17107608a41398ca5173634140c483e918fd09ce11486a71a2e09cc20d81810887217c680441b9076106c35884cb088632845cc84811a4d110e358883b0836132c22184d12d621a1c35644d1b1461ff469384811951132e22188a712a2179c36844438cbe1954680441b947e29a432a84ca84e7211c41b883b10661a441cd81730836072c1398a3f140229bc1d48a3084e7211c3cc883b106609cc20c87af18b61c3c2218d27090232a43438c5f2b063022221c8a5114e4d944a884431922237460a4419993633e463b8b930753120447642738d6217543148b7b173e12040f1865f2a9207ea106c1c5014a211c3cc8081015a20dc41d86a70d3e1a443658c8d197e2b2424081e30d6208345c081ab2986086c10e80e3148e330c32f945d197a19b41cd86530ca205cc65c851103f61754bba85aa841b0204056883b014a2b240e28cbf092620ec41b8c8d090208340f186911986197ca2e8cbd08320e6a0e2c0a5108e0204056883710761a440e28493191a2b2424094491702083420d839b197a06042d4420d991a0eac634839309624a320e2c691014a5f746478a8b10762b0c0f18081090220dc5738273038a2a8410689ed11ba22cc45394891ab207dc56f8ad5018e19a4a6085eb07510716348883701020294bee827315ce20ec56181e3090208340e289ec84e705cc0c0843315bd0836bee946d29a62b7c566945c838b1a44bee80a5108e56bc56c883b1586078c0408481191e2a2c3cc988b0bae229489a948903ee2b5456f80c70cd20ea2052c8470f320204056883b02f207140528c8d194a323c5bd81a3041a3024ad78c9b19524f744338ca1113651b4c458a3e841b029441d81c5194a02b46468c8f16f6020465481a303c205e49ee88671942226ca3693652d1a28fa052c1c5015a029465f84f903c602042408179108e1e643518d050cce10e4a2e8cff041a29ac1398b9b10d25214610889b113a56bc49588a719ea51940fb867922b2031c2d2893b0a26335a1d4c847106e1a8c34886cb278218bcbdb86311dc21672139ca6b10761a9cb1182730e22308463f8393095e0ea2106c0a5038a078c682866701021204a2e8cff087205e442386a710661b2c1068cf50f5e30844348b9b09a2194c0d081b710ce31fc44d8393095e55ca329c6a70d3e316c46a44d18c7a19ac10d8cd701c601c4a3d84d0841b02940e281e31a0a199c040848128ba33fc21c84f902f206f43cc86a710661b8c3298ce91736083431e866b0436335c071807131ce51dc0e0420d908e1e6441b86a30d3e1a4436593c10c5e5edc281859d018e529c0fb8195114a05a498c892b0ca2038ca7840a5837a211c04080ad106e1a4436580a50cd25304219862f0dd25edc38c8827041a2c442818804904f))) (q (ReplayFast.packedGroup 6 0x3d8c1798f6e96df569456297ce96970b9417186eb270d2cf659e970896874424a094b3ba52e4ab41dd92e4967312e4384487f90fe2ce4188989e96733e4c17c8fae957b2af48cb4b1396922c4a58ecfa505e2463a589d18105e646ea56ec9c905e641d256bcad715ba350a580c3052dfa2bdea6b941e95c30c147ec83b71fcd2b7656e83051cb20edc7374add9c7a0edc71c4ad7aed62b5c6f6830b1ba92b5e1db83111cb12a3e0bc8a8e959b2b3456b90910786490a56bc3cf076e423a566d1932e0241aa562c01b001a035a16dd795266e0b6a4dbc9b71f952af693682f924092ac60059688955b02dc7844aab8776375a553c1d1007e065254ec30b1c750dbe065836f1f252a56617919295231c8c9d44a8f886a41ba546ca8d239e0bb49174a8d85e658c253ec72d2b4929d615d93f29477010412d4a2385f2425a4e9cb4324012726844907f060a41a24e1c43902f2199ca8a49b79ff20c147cd49b38dd253e24a5d13b21a2000c18883412dc23df2150c9b322aa0a84ae382a1136645546db90ff12963e0417d91412a224c9c24796a8929720ec36580472d7a58fc2478bfd2c964e52150c9b322aa252c86a89b721fe0bb417a82f7222645047c09511264e0a84247863b103a07348bc807f070a03748999157320e626c58883d1144631342f39150936f43544d9915512965ddc7c0830d22824c9c79e848f08ba07348bc859f226645a4892990721da100c61849b39296000c4d990d506223e04b7093269367252c4d99113000626dc8a083131f02011c05b82e70dd6097c5fe95d0936f123cc4987d122a526ce001830506160c2486a8f81228202dc24782e70dd656924a5c9ad129626dc8a989b31296444c3c989c321aa571c87f82ef05e245047c0848f2c7d270e6db883b0d960c041768303228243fc7c08463274d26de88989b722aa45e4765941505c243fc1a982ed2f8926de182830b061243547c091410e46011c247826292970dfc150d511264e0a843d28341068a43fc876800322aa1e4c4a5917921aa454c17b82951f0223042c995f28543544440e864b1e7a4c9c41d971d054243fc1c4800322aa1dc403f89b7129643524dbc2f71f021e4c2c681390b0616f2150d5110c964c9c8769351136e0e246888f3b0ac21d942f98159054223024dbc65f2b8e454c4d9c7d122a926b63d5881d10a1268642f8c20933f267c80890e8933f267c89c829121b5267e14a829f21a10a86b6f829505423b5a4b5d11900cd258683190650f7a418247dc40f0e8e23ea4acc81f036e105cc778ef904312556a2593750f6e512cadc49498f3e60a249dc74f17a124760d3971892034db40ce48cb8dea232a47dc285050e207cc0a48f18e3e153a476d0d9226e0edc89445a5a76233042d2845321f1239e4298be8904358bc0db8219103620849b848df81024f6246ad85117c5231e2f38ee2918361445f240f18dd21bcc07848ad845202340ea489f8452025c1c2983f05961c8c16842519b4608ac04b8671185a0e1412881ad0352502c025936d033a0fac272489d82f6227ca1f48998ab6247244ad69503a9224e444888f26ca25544a48204910b20ec23a487f9f42467490582f71fa1121e06688ad125254246ac447990fe121c23c8b1290ff2c0c23e8c3490fb62d45b6849b16f121ce173878105ca07bc354487183c25a0a204d0c921aa102486746878d0e21c48c282ff1f3521c618882f91f6d1a1e7fc91cf05ee48ba211c687151e108a434d55705fe0c448c04827870e279c3439458887748744149218884710ec2118ab8900b190460847918f22201492683b7233d20161e883bb2321200e7e283bb1fa51e4692e9193078a490a38cd24524aa0eec93b4711976250049de46e3890e0604a4486d9a67a358a343c68715222a3c54b46878d0e2ecc2168bc28d0f10945478bb88cf3295466980e7171103ce3948b6b0b0a1a1a03ec6510cf203cc03e86508d5b212442e407d8c0e051c09f807d0d0f25949c182c50aa101f60a18da105ee0c4403e970d1b8503ce0a181470ca203cc6de456d8dd21e42079c6510cf204e40a3869d0d1a165c09f854b02861b640798d151b7614a42b68cad10ca3322079c6510cf204e40a3869d0d1a165c09f854b02861b641c28d151b7614a42b689c31792332466380f30b76344477c80031b4a370c15080371b8119e609c81431a7919ae0018f89220e0bdc86e465f8e460b143af4653984a2184607464d93923e12318c1f30f6a58e43d8462f8e524ea2316c807282d150e67e85430caa196c57144fd97625e0427e85fc8bab20dc41c940301e113e65a584f916b516ae697878f0e520ef22d4c3cd2c520ef21cec39d0ec9169666091228a8f55e4004963c89f312c425a8bee89a312c4384441b8012544a20cc179086a200a1f4c18102f22b121eec00b29fd0ea6756961e83f70fa4a4f41b3883e08f2056c7af31e502960be8b1c810302b440f88371076552c04080a503f62a045998439132e26643518691293e1d1cac883dd101a1cac38f8725036658a41d441b39666104ca31863d03664f040ca94a726c216742a78b29164a1d3c95743dd814a2ccc056881f03f62a04040869107ba104c31e81b32c9a06641c98b2e87bb029441b883b010207ec5408b330d2258a41c98b2f075310cc1cdc85f16610e4e21c817d0ffa) (q (ReplayFast.packedGroup 6 0x598a679c5cd1c19335600a81a92b09135689884d5222132863eb9262993f06048804c7b8f5e07cca014c798f46044263ac0811e6931663508212985b47cc3e891f4983f05642cc4c0586d65dea5e6c86517352dd62fc937695bf45e45e1434fa8921a4c1a74107ab12041c012412d80e204b2534c0710ba204c2340c6c30cce071c2e88513113624ac34097b0846b08d4a92494986da252247bc27311ed24a6112930d0c7a50a227dc66f0bea13ea1cec39d0ebd13ee2a8854d0c9613eca018850923b544431d937691ef32f44308d0091b739dca8795b29147199c03894668b7363c40db881f0bea1b5479a949f0d4e16e434c489398f201d4451892084e709cc5974891845a137a221d26101ca224a139c44304e63842208c1ad03b909ce56f82730822236c448883b19fe57cc34993d909c64c9c40c8dd115624bf468888849123634444848db845a2242208ce1104e6104444848ad831a22b2139cadf04e65f0c44842739bfe09ca46bc0d109061e2c16b8363062a235c46d88f7125238cc22d4273979a38941398ce70d6e2b7c48e8a69019a307c5ba8c050bbe16d407292610976222c4498c59114e327cc6b8c74983f388c673491d979a384456f82291c4a09cc673889130fa07ec2f98b99183e37b463d891d19e52f3656f827319ce2244338822d1732340c65086c52fba340434894d5109a4f64c698c7b0f32193c40a8cf3034e12c4ac08a692c2a30b466a8765179a558c33185131d1e18ca56fcb2f04e6384c56f8891044e29a47138ce69c1b033435b85571aca457a56fcadf04e6339c7098a690bbe38340668891173233540d1958119e617bc70d4e358bde1b7a718c5df1b2303946c892609c5f12ec2da4e1b84e6339c3c980dd0f163ffa706c27319ce384c5348e0d1c4e384c534807104e6339c2ed8525019a29a41398ce70f26037470d878b1ffe3b041bf94ba9c1b38345cc4e139122384c1398e11045e339ca8884e30c761b7c3c981531c5b0344bab4e2985ae3dda709c8911c2638a2713c0cd1c4d38a64488e2515be32845cc81a304e6339c7088d010cce38a453495810c5633cc60f87af293e63cca9c8c7b19aa038c2168071264138a6680827319ce08bcb0a8cd50bb21d3c7148cf30be64584a7d9165105644da714c22f173258349f28c1e9c4f1e4c06e97569c4b07840f18b749c472e643158c1e9c3f3a8c2ff4e1b8f2603743c583771fa1385e35186a508dd385604094d4810b0e84042492f83c65f4a139c443125e445c67f41fb84e607ea497cadf112224bc5cc8e13991e3842497c92f1122584453486bb0dba17ac9928cd51c2633ca299c5e50cca01c407385332205384e6db8d00925f24bc708cd031bff214c680492f912208bc5348227264a2cbc56f8b9919aa368c33285e500e2307c4978cf31bfe039c299c7c50a6524bead7863b162122462218cfe8a67179428998e7125e24cc48688910a661f7c0984e0d9b46307a704c1f71c0f51fc0994dff973233548818cf284e706bc40f8417279e527c26f84e307c209ca5e4c2d7179137f60f1952c88b712bc22d481381d6204a6fbcd110cd537be2e181f29bdb31ec25d8c1e9bcf3cf442e443182f210c485440d581a6035242bc22310ad3786c2598c8919f50944674dd7819607da6e7c37701963f1a6e6c83b100936f626c8f889b6f1744893480583d61b34a888805264d36a611093f52891368e2f280e52b4e36469b394e4927724ec5f44d7f8f162f5a6bccd791afe471c1898f9e9aff0c3c1888ff09af3400c8ea830d25a935ce3b2899e9a930a5477d4d479a86201cb0095f49a874e4cbcc4d33831e22b2410d3eb10411c4635c86692afe07943884c798cca01d4b8b479d8f3a33ec3cf8c268f3b1e7463c40c388c6030c3544d2b8f1654f2693c6692b365edc38841d78ce208840d581d68ad71aeca2f40bf80ca18fc354856b017d347e4da899708fa26f2481c6970b0e53021afc35f120530de582847d186d0fa614a91e8814b0fa40528a7a9a3b30f42458b209a0f0bfc792486990d2486caab82f7237533f667e8d0706020c0c7fb4d07adc649aa67ed1cd233e0c1c7d24cf199e23394182962099e30edc1dd969c99cb3e548c8830b23591d8e376876299a708a4aae4cc9ad0259fa58ed4590f220edc1dd8b1c9983002400980de864b48a4192902a995b3d8c75b81bf1f8d31de3478693018916ee27584ed0b7607ca62fcd2b18be31dc1778309231531de8ce82fd22f9317e6959603061e38ba62dcc5b18be3f1c1848fe698bf0c4c183925898b7493c7ee830b254d2f7e05b8bde989b3fac7e583011f35312e3598fe0989300ec61ac71b203530ce0078021032e39f2618c1e10346351cc6f4c2fabfa30bc7fb82f1245530be18382ef1f853046b8a8c11185e0bc4ba24c2f9822489c1838fbe98230c2418582f31f69302600d800d01bd2b7656e906a96270f4c87049d39626274a5fec015001206725f7d24323420c149434be3800644ea07bc10101ed2f86c6596f503e64d224e9c9d323252af6022804716e52a365468abc8aeb176427885749787000c5e48bc322352f7e01e80de9793000c8834bc385da43725dfc03d1e1e61ba43fcfa110fd2ece18591fe97570eec5cb4ba7a0fe0c2c7b04b97a41a3f0c185924096f30bcc8054b7196e20bc417f909696e3) (ReplayFast.packedGroup 6 0x4f64328d04825b144c2e3897a820f0634c6d40df86d60df450e408595ce021470a80de810b021409e8f3d01bd021632d80df010a1ad40db8091195250c430a88ab09de223c0838a6f06fa3cd434886a30d4e086c071931119d616e4992859719b2031c0964107844a63c206fcae7020e320c0a1860f03322a8c0bd9059010a089406f90a909463094537837d036a42421afc925121a14bc3e885708287050c573434d8b9e204a0a1c10701be0214262814310964c9c67f82252609085635d85eb297d06d6993834719fd050e0bd8085109608940a18c83184a5e6c21281b4828733fc993883b069a632468183e106ea320c2129090827b2e7c4c08ca8820f2e7ca038c8281bf320c21280de81df109464140df99063acc6544091836e302a042c091010a13146f38ae3179a26041af4091810a0e745719407173d021604284c501be527c04880ef04760e341a38d748123108c04284c501be527c0db881f1b720244365860f2f0e149c20988d303061d1c1d183a1042a03bc11d93f727761a8498b810f027a16cc2a684e90a02041a077c0df042a02140a198f0810b037ca4f881f0c1e021421180ef07f25a82077c1b7098a03bc209823b07be131a211cc7501bd03be0db8db904a6104c46983a1084603bc07e81f30049108e0db8db9043625f435281f31c1e506c33a4085810a037ca4f821507f33be42934085898a037c042823b31e1021606f81b7103e024410a80ef01fa07cc46f8db9082602141694215ad42037a09ec6752ef1037e26a84c5027a037a07ac6b5287e4f6c8f540df9e7a131406f975101e9037e41d884d098a0244ba880df042a143cbb94215898a0244ba880df19fe544407e881d2add06d6251925081bf07ac41d81b5109611c4681823b07be0b34413813719fd0246048808101be3cd410a40df9e7a024406f80f5898a183c0cc90f5073a2b8c1eb84a30861037e0488081109a1314048808101be0d041a380f5042a06dc82e421588f2183c0cc84c515462b8c0bd8491214d03d698c80811a065dcca3483ad0702264a06fc09101023cd4307819915462b8c0bd9091099e42a2048c4c50122037ca4f84d5131a03d40a1823a81bf037c04884c5042a13540db84230eca0e341fc80fd2c8a506a211c2bf0a4d0e764328c7c842b131409ec84b0476050c67f40df898a037c427864f073a132206fc0df132602442628d1b0e760d041a3865f26325d4409e8d7508460d7c1d89846827b131411d814f26fe1314211886881bf02442628381047608542628091070208ec1a38886812317c406f84c5012208ec09e8959098a08ec307854308460d7c345910e8be3037c2f8872326ea1d7c40e884e8be31314048823b01be1be407b800910964dfc26284232eb60d7c866910f226643a4147849b1771037e26280910476037c12282bb04a603dc293884b098a08ec307854306be12243459111221e43941f583df20aa44340bd84031571149e40f8a3481ef17c4b1781f301ed037e26280910476183c2a180df293e263429385f106be1a2c88e90f50da21dd4872832b21ee4d643df911a8da3447480b901306621d0487b828b2bee4d74751468b93c605eca1888a9284a578460245f18b02042432782188a4f1314048823b01be2634a4f852715c63b7c345452798ba2b0464c8ca3034a10942e9963a842b213c3278215073b1a9c42640df898a024411d813d01be26c456f4357a0b6450c308914c827b131411d884a81bf1314048823b110d024626280df01221c8c9ba875f293e2074211885106ad024606f8765012203f4a0d86a50a4e037c04880fd098a33fc1ce409181be024407d83f9293e037c04880fb07f204f4262839d88460d5a09ec851131a18ec325881d027a05141ce43f98e7659a49ba409181be13140489861084603d4c30835681eb1e94428409181be264c3b2860f0a86131435a873b26ea3af437587b526325d449bf83b107f205cc0cb97b5012205842e280f5281e0d7e4328ca281eb229c4a886d11a09037e1af80f501be03f4c308cff09ab0d5c345842515c50d7e43289d481eb07cc07a871d01be59d2175d02f283a480a07ac0f506be03ec06f932705d620e4426435f81be13521abc68b15c606942f840f583e6037c365860f131e095415d82532ece0d5c07a80ef29c20094306835f107220dca11875b2bd50d7e3078849269218ec325881d288605149af87831b4d0d5e262835719fe122424a84c506bd263e06f84c518be4c9c24a44d5909e2134327985e81bf183c26a87af01fa037c123800f004209244c789a5032e05ec1b58dec81bf135407e873b01be5c8438e932d2a7d037e39d84d501fa037c3d78dff19fe1ee400f800b002603f44e6897d2c8e06dc0ab828b059517c64328dab1945037e12a82532ece1d742f8932d1e76037c0b04dff89aa03f467f93ad18bd33fea8887a58c9e540226ac73b09aa091c12486ff0f6a03ec1a844d58e76135438e87710c61135639d84c509aa1e943da9351107233fc1ef8d0309292b8e4328ae29bdb403483f832920f5340e0f5847499ff1cec26a87a50f6a1bac3ae809b10723cd43078cff2ae20b2ca058f3f2d920fe267fc1eb036a0b2a3d2c4c52ea2125226ac73b098a1e949a88c5f0576122460884d5026e0d7e1af90f48f4b1cec3d286310dda1c8c38f975126fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d048f3468580e201cc54d46538b9a44d2190c321186d18561858f908b4f04dcabc44f58e1a13d22a1c5cd1ac913fe41d8d02826b04d478744d787ce526a264c6b523d5063e336818e82cb01240b244a5868e051ca294425884a562a064c0290191126e2eb88768933159486f4489af765412243c48f12fd0f5e32b914e86fb199cbd8436b8e5a63fa076c0b101d90d463a8893a847b4c0427f41b5a7720fbc30f413d83ca5b92077c5b929810216430808481bf52d4b5640a98cd22dd2042c0a9010a23da061c79f25b502a606180a9027a4db406f8221045606d4a6085c50cd2320c5378b9f21de33ac588974f19f1037e262813d06d6030c0da94c10b8a1ae433480a91952320c24d823d01de037c675837d06a1037e4ed8d2d0cd24c9458885db03e614bc08b80df098a135c484888f0ca62b9c67c973b19b10dae06181b5027a4db4a6086b90cd2181c05486c7098a32a46418a6f044a17e42fd815b15122e7c9f388b3114e08f46a18ceb0d6e503c0b98697277a537c6a38009001a1d940dd96f113ce2fa211ec4932cb62b1c11e83d686a3033435b848709ad030e69684890185051660c8b5501d22e42061c0c3028a045c09e80a906a24f1409e81170152037c6418b9f301a43bc67581e1298217143348b111832032c4a2435190764db435c84c50462132440240c3a64e1ebc0f98145022e02a409e84c501864f145cf81e1190612941be89db117252e42d385db07ad05161a8813d028a4db21a8c13d01520d44a60936d0d7213141b58dcd04622e7c2f98543261e22dc498865319f239dc675436ba6da530426285f9099208c21a8d36d098a030c0a2c22b14dd030e99387af03e620ec9b694c10d7219a430386c706d63734118823502b605140a8835129725edc24c8d4310fe030c7cc4499958e126462d436ba6da53042fc836b046117c61f083e3277913260f586b90c0e131441d945f099217c4b2d84992a5d17c636386b90c0e07ac41d86a90aba157cc5795b70cd21604a7080252a0201949ab96c10bb7201cbc0436b83d61ae441d95b7315e0daa1d2c0710ba204ca1b5d3c503d61ae433486070d8e20ec1b586a90b02157ca70810503160e922eac4670d51150e0548c82874b0e9449b436bacb620ec24c846e8153021447b813d06d6150c05445b583ca1d722c0c1930a0902a6054813d0cd2181c36384c526da2dd49928b11046234b414cc1af103e0a62054c13d06d602a42a1cd2d0cd21ae436b9797036e207c13f8f351c1e36e4040852f100e13f213fc81f0b0102a62a181b5027a0dac05484c526da08c45378d2d103e4f6413f8080890f241c48588a7090e54840fb45a794de33ac3578cf8815304f435c86690dae534cc2d85f30152150e79e8d2c815333ac57380a919f2336469688b727fe527a1b5c08511ee0dac61244a9916624b4bf0436b827a150c254813d0d7219a45cf81e10dae2dd41b58a6f126622ec63044a9984a04f42548543836e34b440f8f35293e1a9c41c8c8b043512a609e86b90cd22e7c67584a90b6a29bc36b985b0be62b9c46d8cf8815332a40548b9e81df03bc573453989d613b46f7452f8baa511a280c6b930b5063e0c7850489ab11aca718470899f31ec42844c9acda4c62263c83d29d5127e2de81f289232e948f6447da96a4cfa1a8c24704920d4223cc7730f1d07fe35a81fe810b216c0428d0a88b3176c871443d830210c63cd98e0884b025caa744238d8655b2202c0cb14dd0f7e06683de87f30c447bf43df8db207da1d1c57f01b90e76009828a86eb381c6fe42a38d760a8a1afc5eb29b908263a993f883ff4f546b141318e3a50da042c13103fe021404094d51426320a042c35f0262082423c813d0102021430784c5101a124c5cf8221229a0dd4aed837d2a3651e4888834730450dd6104813108f21314249813d010a08848a08ca90936320a1afc1ff041204f40429705045632a467581e30dc6585466c420983fe021409e93c5173e284c79e8c8283ff10f4098c08503fe04f46d4881f28e206bc35a81b506be0dd413f80df19522e7c24f81310d9233aa098c49f03c619c49bb8b110b8a306410488b3116e229c447940f2e7e04c213fc1af103e19c4365837d0826105c9ec949f04fe1a4434f8699068a1ebc36b874b0a724d141f0925f099a493a1bac08503fe06bc40f813d14de0d7e33886cb04565144c2d910b03ba1a3434880830ca210bc424421387be21fa0ffc085027a19c410981b5190620ec9e28375173e29bc98781a7116a07fc675930f116e223c0d393111c5e56040718c252c4a33e20ffc6c50c0a4c945888cd919f2195c28981ff27b1084e641839d010a04f4338835f042621f45378ca9173e0df40f1930f034e22cc45b9365114e23e449889051ab2135c675932526ee2c4466c85c519f2195c28996610b4e10143428458842702140d5822128921a4c35d821301c632a45378ceb03c63564a3f931086bf04f404297050456442cc2d98dd2c2a1a4c2e281410d6a2e7c6758cf919b24c3c2ab865709e2144c459835f1169050611586710356084c0a0954e873b04f46418085278a1ad41ba8a6f173e078498788b3114e3c9a1bac085278a08ac88596150c0a2e7c67c8cd90d8a4c3c0d385130cae22ec4a188152a210dae2f585f519f20d3466c41b588fa32a20a1c78b19d5) (ReplayFast.packedGroup 6 0x2dc2238f1f1b72053c0a583832b7a1bac6ee8e8f17cd36e613680b71e3e2f9c1369353007a02dcae88976888f09b45c8838f02a639aa136ce35071e2b1413680472ad2096cae8825f016a1bb478084472da64c1c26f81d11e3a0fda223c26d15ea3b6c460426d87120c5c6a38f3f00f23ddc01e844701ae36e4b698f3500ae38e439b8dab04da56343e888c903a2472495388bf1d3a42cc1e798669eef25dc460497b80aa101c13488cd11ea111422583b3037a06fc4bd8e9c9e7f3a9c4604f3b853e38ca79ac545261538f65e2886517c934666f7850f1c791d2675396b312ed0e763a4839d05c51ee63a38d190f720a1a5e0c183293e2f023dcc0131e7a1ee2793c1bf12613c867838f2f05fe3aea71ece3d1c193b7e76f8c2c9e3f2e446d44f1dab960ec2787d7fb15c93c0678097f91a093c06429885f1a113b8e4b58ee29d133a143df8e889df75e1472f4ee3a5aa1efc96b4da9a64e36a276fd8c50fa2489c19490409db730b475b829f1daf0a747964eb7a54e1f44952496b8f8a1f4496d477ba93e25aa3bcc77b00d31d1c77c93fd050e207c03493d90d461de4b6e4eb3829600f47904ea79d461f5c8e491f505224a9a751d70325453a863bc87b28ef71cec3db87b328961deca79937c9d3b421483882f921693a5690a92a705f246ca747d0eb1dba0a4c8694e7d94de217c5354e779342309264cc7450b79322e64c8d0510c232fa030cc8b00c12fee2f28bfa8757598c1d549779cee25dc8f44e779cee0a4cc0d91b29cef3bbc1488f1c9cdf39bc96787d1259939be3eb87dd25a939ae73592d10f7e4b3a735c7cb0fae4b6a708c55b2e1d36ae6d58e11254a0a448e34e63a3960be49144e598dd20a1a08ecf2b1d7604747634335a5b647d419a92c09c674b5491282ff1fe1386e7198e1a9c7b0ccc7034e399bda4b5271ac14f13cd38ce7199025064e40aa719c333065a477a713ceef1e5e0be47834e259c46468c1dc90709c470edc1e7909e9c3740e48f78329243d38467088daa9ac7358c9674e179c2e471c77782b52365385e70b82a905563cb270bd2a5055a3c72198d2d7244a0cc481f4e13a43e470417c92c09c230a7c14a91b29c1f3cb4bf8903e9c1b41047a883112041381e8e092c11b4f0c447f54d759aea369c18892db066e41026ffc84910a260b26f7d327305a21326cbcd9723e903c6a4f80f10511351e6a391f49bdb471c17c92249bcf533c5ab4db9a082408417c902a865f36e419791f7064e48a26dcd21f25860cac8f74daba3e645dc15591e8865f0cd419791de9b534a2c4264da7a3960cdc8104d979f520c448bb4d759fea0cdc7a84d65a59e47141888fee84c309848fb91df06624092130cd6504c20cac8214d65a4520cdc8154d63a4460be48e24d47a2ee0be48ef4d3f808e4e52696cb331a07214c59b483990723f22673d265053e493a0e9c121205d073e0e981cf0ca1333e3ec92a6994f1cec9c74a0590c234b21b3c36706da281264cc865317d3256391937499171b34c74421ba9c2086a640c17d20b531868b8859e98bb1ceca55412b82563cac0918ec698b711a43f883b092ff25fc1694c3786be18e45884c23808e013c2ce407b805201ea60ec6390c761d34ad54c1982fa09ca602c02b1aa5049659997611661046e0928ebb02363b1a42ac85514dd049608f81251ea10c967458e790c22365a18ec07119b10c6e192831d0636410a159c30525a90a9e14b91b2854b0a9477782b3238d0a9615382a51e5904ae095811f20792f363df9268974b1dc41a093e110e620eca25878e97330d045a898cd0e8654425c8c3412dc1131e38d803b0526015429492952e49083e9d986fd0df61bcc375833f308204e412480b70b160e2c26384df01ae002410742c78a8a0b1a5adc54516b5292e2f38a4a96ff1ca45b542c78e760b1ca554a4b8bba292a5adc1590c05292e2f08a4a96ab1c9ca984b518b6655ba571c66f1c69291669f8ccf0bb2337a50ac5d914b112be6538c81095e308a4fec9fd142a03940758a4493fb27f45bf80e916a12b7e5c384f117312a6e54d8cee95bb1e2c5944ac18f1633a254dcc9509722e32544c0031329290e06580d114b928ee1f683eb2fa11dfe3bf88409447021435b8cb493932b744e482ed144528d6001906294270654c1395dc93cf000c8a449e39c2e4e024eacfdd139b46cc17b921487f345241fc90d2934b3f744c7d1b306224a9a4c0c03d2e6125fe01e929092fb5edc23c497b87ba541a4a1ca3b04b6012c0ea447d947211f412d493784464faa499c66d296a44244ad40f98bda156c07c945e92631e2c56a492dabaa2b9a485c3b71f8924260b6967a920f1e2c65a4905810a032c0688a4291b7472c7fa82f72451234e7cc95ff11a35edc9cc48bb81a626140d481ad01a922e63c9878b093122d610f81ab285d157e9e494e482bf166c0af855f289d08f6303823c90fb039460e44a3885a2d6a205c817034a128c2054877a44a4afc19391f290b7063404a48399e2204648174827ad763fc2409d2530c224972402c0dd0d7a5a12309c6131db6558a3d2d41927251e6e41692168f072acc2788ab48eeb1ad435b8ce68ebf4d0427784c88a1353b428481d68ebb05ec0ff474ba86623420a0d85b31ba1a4c0a046e3844a03ec6c146d9844a212a368c19925751b26a9a86968d17)) (q (ReplayFast.packedGroup 6 0xb1c78e81cf0f963a8a153c19906ad073e38e853b054e1514baf82a5280a1cf40e742c99c02377c1488e5e851f0a3c8f242a78e3a14ec15342c7a3ee472c14892a8854f2d6c2a2857d1e7d0a962a294ba85371f9c756426d873a37fa134c269264e527c4b4426986961ee211fc74706964e3a095c31b05d500ee01d8c8a81db0a948ca8f11055a499206dc02f00523fb201dc03b09b9014e09580ed1e2100ee01d8053067a036c3a38c61271d049e3a48edc81b700ec13680da823b049c08e40db8076014c19e80db0e8e06e63dc938e83071efc79840db8076014c19e83870712137c0ad8e6a80a700ec0298b4d056e036c1a28747050e002412f8389070e512cb6d806881b73b8c0298b4d00761d0432f4053847e25ec11f803b04d206e402982a72081014e11f803b04d20d141c581b925aa0e2415b82370e8e0a2c74a882f051a13141ff81831e5e03742b28ac500a639bc03c92c918a214ac489891711ea220c222844b01b60ecc0de939f1d3909a601d826904db0afc771426980760e241a18247046e14e4078c0f11e0108fe01d826d04d21d1c1a2823f070a054c14382c7198108fe01d8269068a08fc15b829a858f1d1c14380691c221eda11fc23f0fa237b214dd5d11bba004c72c426d847e0a6c13642a7a98e39ba14dc1531cdd09b601d8269068a0e2a134cee3047f00ec11f81b9857e4efc1a2972327fa2e8c0dc877902a60b7c134881f27b21a7cc3b4269a8961edc996937c847f2bd43df8e62846f0024a2d411b823620e201dcc8b00761372107c047158a065487341d3816e5742076c1d324c500ee1078c2d041e00ec737815b1c6902ae91196cf1fdd00ee107826d007603b41bf823f1dc6143c13482c301561f447f990411e5e046411b8a1e815740fc7f88f2d023202ac50f426987463c0211fc0b726a6574401e82ce81db00ec1078e6f1dc603b45cc89b081db3b8c1a090f501da410411bc333258103b63e8903f01570ccc95f403b841e00ec0558ee3068e39dc43b96c70fa20c9c91340ab84da00ec5a682c3041e02ac1bf8e331dbe1f447f990411e5e046450f40ab84da00ec5a682c3041e0a3405592d5244e3fcc8208f2f0e6e04640768203046d02ae3e88e328077083c136803b01560dfc2a38e6f0b663b8a055c03b041e4c14771403b841e09b414680ab25aa489c820873726d2232448880dd0aca00ec16182691e5d00ee06e8565158a489c96a873720824da44648911117e0ca402b80b1047e472473780792592139c051803b09ee3cbcc3384d30c1e00f41d98177033a3a72134cc51259201e473740ab8fa2083c13682a705360b0c16380552ba202ac06e856506fe13141469225318a4a943b68e6f0f1201e4963802f143e4afc203826911922334246891111ea0b74279844f2d6e01c4947844b18866242153c20f04da0a9c3e882c3058e015406e856507160c5c02380d7016a02e40558245051a39fc7409225254a1db47378ee30f1201e42c59347258e1aa495f802f080e09a4464848d12220b74279844f2d6e1494947860116de1fc43d6825515090b1e3e88f2c854f083c14dc7d11c71083e136820f053647d41628d9717221efc8fb429b858a351a107c26d058a083c153829b07022d341648d110e764e3c9a8969b058e20ec2b083358c964f62164ce6b058f056c8a4429b84da0b141078b4d054e3fcc95382c91e5e0a6c19f850f21964c9c16380cb066a2bfa163c33514362164510429b858a2d34706811905360dfc50f8d751a32329a14dc2c5169a0e2c1a08fcd1c0e133420388451452527c524420f84da0b241538f2f058a472401692a71d063a1414682c7027221bc06e8049008a159496490b50e360f3cc3188bd1186257c48a84f30a524b3c107829b244e557c96d42c7854e0b1c4bdc14f22910b1e153904104da0b2479782c5239200b4953828d12f6489c6458329098a0dfc163497b972202dc9a992db2a0e0124b9590b5259223241e7871b117e618a3a4cf7f02324062093c1271fde046481e4127824e04847a842a784da0b141538b4d0f7e3f341a0873b271e0e8e5a68d191ced0a9e13682c50fae1efc153813901ba0e8c5c88e6b1d123a1c10743a39ac60a6c73142a784da0b1416487bf054e1e243c5828d0e922e4405b8e6b23964aa40a98165074600b4a8392cb216e0f3cbe588c3122a13cc9d5852525be1804abb85c28e9309b416282c90f7e0a9c3eb828d1d2a358c0a98c8b098a0dfc70d82c79c2626844bd42a79c4e2e44798429b82a60d1c2d98546852f016c9a5426d852e09b426e8e3c852f09b414b91e50fb247d214bc26d054e339c14d829725490a9e1538297199d0a9e1368c95054e499c3a482c717991d266509266851f0a3c8ca42a784da0a3c1539194851f0a44147924e80f7015403d426d91823b6c13681591d4e5d9c737426d9db609b43a4976707123adc7718c2d06823cea3a4c7491b553b6e4608c959eee3ebc76d87bf192a3ed21abc35704e53ed68fb92a9053a3cc27d7d1f51e5e0a749534f919f523f7414e8eba9e7f170c3004f359dba3dfc09391449e3b434c8758291226132663c087b7271e143c64c493d84ba096c375893c9dfb1a449cb4e8f8d22547a71ad1470fa24522552c0a5154914b62968b209b731a4cab344479f523bf409391f0846f08dcc85426d84da) (q (ReplayFast.packedGroup 6 0x190440a881d0d52038c36b8b510aaa171427f84ed11ee2b24302865b0a4e32bc65b8c670d86144ca7781a50c65149e5238cb919621a0463444f7a93e5a84100852689eb021429f44ed8be2596a275ca05198a28144298cc289a75474a7e44cd81ce40d202fc05f26a912b692c95271f8d129e1889196893f1e4cafd41c38cb605ec0e1448d8cb643f40bd8f7a86eb032c1ba444d83560884a2643abad8a0eaa09ec4b91f01016e9b08607014e0284948805b0279112e0cc839286af05ec1ab9062888f1e2c69592eb09e22f42206cca915ce2ce45cf43ed814e1b1c30386690bb61604050805b2dca4a441f683eb27790eae557842115750e1e6158ac686af456c7c443399b22309a198c9f314e227fc59c8a3c865f1bacb20432d8bf2291a194c153071506e60dc974318d50c6e303897c837312b40dc42df9c561b42163cac904da2e02142c50f2c6909e65d882d3059614f43a092fa84db068c0f086b502f65034a1f4269970a01c44ff41b9894e2d9a095c17b2d4650fa08ec0d10b964bcc0a9900882370f8420941158de61bd442040db8442036a078c3eb2b4651aa076c441019630c2059c0b31d71036e338954e8167341c782407380063b92034cafd166a1e84595405d80ba01bc0398ace80bb294403a89ea80a7600454b403b8d0a2f4a01ac115006a0cbc01d834300a500ee645805d022a00d41978343277e00ec77c8c0d293e0d5a01dc05d022a00d4197834300c600ec1c28f0126060a2ca4f881f0ee256540e687b50b6e4f6434883990166541c1fe808080bb045401a832f00760adca6686f303bd00d601a811500ba0cbc029c2bd17823c0201ac05d006a014c1c4806900a6017408a8e771e0209a4095406980a6017401a803b0712346c73e80ed1181014e034811500a60adc15f805d007639dc780949f264e1e4c1368331050a16341634069822a014c15f805d006a00ec3b8874700fe1ecc73b8e7d0f26318499680db00d203c43ee9223207a0cb495e40f1a07e3cb409092cc81b7014c01d81150e8e017403f8793265a156c3b8878f0e4e1bbc3d98c611a5e00d473e82b7057e0a34123811d024e383c18d89d50b5e036c0788279103e4f6435380c511be2df41fa946b07421034012988f031a19d2078c82f0f2615943c787272712322c262828b002a03c4235883b075a11c41d99653037a113447988bf1222619c62891c281e34e2469783aa80a7017401d80f12eee0ce401d80f1006a1dc473e80530b1a5bb469882d281e3046c01a84dd05bd01766458115065e0d1429c824706fe06e402e80f083730cbc1bf8115068a14e40dc82470076230478096750e52385a142c7c511b503b608d96bd01d906e60dc803b022a1d0476541b99916045415f84dc80d3163430140358076045422381b9050a052c19493c32d7a0e1c034803506af385c5f3432983720a1408a834502a6053c8a287cb22950a1601d81b9050a5ddc1948339825639da194c2850076111c0dc96bd022a1d1cbac917901da2302142c03b088e06e47808285264e0ce2142c03b2d7a45e464584e11182052407641b98372111c08a803b065e3c046458035806a1b2c1c1949f0ef60a1434886a70dd211e20dcc1150076111c0dc80698e8e1dc41a287b300fe01a42f687928373045422381b900761dc4aff872909ba0d5c225832910b9112e3a387b52eb25fda1abc1b906ae57fa0dcc747069606e2163c2c70f8a4b42223c32f070a322a222d02b05ee408218dc31b1d750cd601784f4865f137464543298e8e091c3d7863085bf291c4328a6a822b045464541358652028a08ac32f0076137419a81150ee21e3c16f83891cee1ca48bc8b91059e04d470d43ab8756598c2d58522866b13741978f01007604543b8879322f21e3c374872900fe156c73b8445066a16f4b868b530fba21da19ac03b09ba1e4c08a832f0ee21e3c374807f0ab63c0473b844507321a4419a44458d9616cc2c48e1b174a5a6c1d1c6412a210b7e01d811509ba45e41ce838505bd0e763b881de86b32b140f843578ee25bb2197cf01007604543d787ab065e13741bf917905bd0cbe3b882450e5218c2193ccc714890c6e78382f71ddd0bae7d48ff11d76028c7f641b18362616216ec4eb09da127a08ac03b022a1ddc78082dd264e0d6216ecf01007604543bb941505ba1ca4645932705ca0dfc16fcdab11810b76b868539049259d2164cddf1c7e0c0c6a942618166543208ac11505b908466028e3e830b3da47f686111fed0556178902a822b00ec0aa8729048a04540c281470b7608441c196750591084608a8185028e16ec01d81550e520914b3a885c830b04541308c8b070639da08ac15500761ca4122811519160dfc0c2832f134e59d20c2c37f0591045616f803b02aa2dfc394824504be59f41c4838f0012002c008811511820d6cb3a885509be3e447da80cb019e1f143e58b29030a0bac10892a51dae47ca108c7651d961cf42f4853704220432175ce011a520a7472f4185888e4b340c2829d25450b7e0aa804710de00ec0aa96bd04c2322c1bf8e7682ab055416ec35305b905560aa82dd865e39da164c32f1b0905560aa837f19150b1e3ee87cb25ad05560aa88c0851f471c7f882f72449073e8e0921f05ee3faa0aac155058e1f341474155839e25dc0aa8f1c839f36ac01d89770592) (ReplayFast.packedGroup 6 0x130435b8419190633e46128be90bde1a2c730440d9a5a0f7c275813d26da13641138c65022e03bc06e8477019603bc24f8ad5188a270c5c643df81de045c275813d26da037435c8a3b091e34b426c82270cd2032c0cf849f1535067eaad88d1136d04f628a84eb01de11dc599877504e60f7c338822d1a16276c67589dd30fa033409e8c53030210345cf8c63116a32a464181e3033e5262206c0cd0d5e0784ac78cf90bde336209ec0ef19d603341168117091e32a406e834f027a2e7a1efc4eb0a2a2ccc13980ef0eea11dc20682730eea2b9c6758c5302f6196c06681f707be22a466c94251272354430b9497190613bc28b98b1044e4fd4a92451782f60f7c66c86af09365d2467c440d8c0a13ac0778477091e2b9c6858ceb081a32a44978227106a078c4b888a519b2108c5718cf88a2b13ac28b8d030a2a08b407788b88a2f145468180cd11ee11dc28b893f0ab3214c62a45179a0623dc32c8515019a13ac08b80ef08ee123c06e885315d632ac0bd81e327ae1e2c41587931fcd1456077885319dd05fe0778b2882eb1d3c33180cd0d6e13c41ef948b189615d42b9817f02ea145428b87fb0fee1e1c2ac456b940a19d214cc085148d03be14c80ef222e17a2089c6c5034e205c0899544853315ac04286bb01de445cc2d8a470d8619dc2b580850d7603bc3388b11222e4c9465c80850ce21b5c2e286c701ce32c4332829918d11b0e2b5808501de1aeca24911717011a0e07381e10196551c4c546778ad603bc88b80850ceb214c66246658a26198c36281a7102e1a0c98a456b90c203bc88b8b208533207cc46829881df15ac0779611045e2a040428ac88c6714dc86b456b81de5844117856b0bd32ccc0428cc28ad703bcb08822f044a11dc2fc94c111ee0da42b590d70afb2184590456b91ee218441582c7164114e6596808519710da61b48b80894331046db8c46874b0e94573434d869a543cad4420b81ce082c29c41b9894206e229cc88914d113b66618cb91b6e2e02105d679108a082a266c66528fa524a1b6c1e101ce564c45b888f13150cc61b6879f152507ae04289f48383021459240ef8d764c9407781c10bd62c4436e94c10c7218ec113935503d61334573827308ee2ccc1988cd90ad62e7a0f5c55b2b5e39c40f544cd838203bc35d85eb0dba530499284cd074a20340cc8273044e11dc1c98b0716c614e4276856b80e2126a266cb110c724d5435d85eb0dba089c31a94c10ab630dc992848f03d6002c0068e7103e21e9c2b588412c664e2415141eb8b4e55820e0c1c115ce07ac0e089ec83d707040f580ef0d764c942be936d0cd2089c1d285e9010253549ec881d103216d421983dd083604345688ad915160eac3a784cc8bd34db411394c10b8a123c2ed81f313222b645458ac30a5e078407380cb06ee2a8425a89448afb07040f580ef04e615f42f4808103325354318c80d155e4a4c1d58181215d17a6077857d191e07ac13986b503824c9424785af95a22b645458ac30ba2629c6fe8abb114a207caa1457d83820e964298aea83830e940e08a6e87db095473041c1874a03bc0e08c8f03d615f40f9932507da276c66c8b9f02e6368c34b8c250a0614ba2bec1eb01de09cc0bd83a50382323c99283ed99b233e44ef8b9e874b03bc0e081eb0afa0e943338c8f03e64c9423b8a6514a62804361851303460fb40408a2527b205e421c8867102a574c44d867712810fb66478a01130e4c94529848f0bb628fc297960d143d0e96077857d0cd2070464781eb03e61aec99283a519a2273c5c980710e9e368c60d852f0dda176c0f28433188e3d0421c8f22874b03bc2be936d09b2070464781eb074a0204a6a96c50cd21b1c4028dce874b4db426c932508ee0fb41d281730196240c1bb8cac8afb03bc0f581c10afa09cc647932508ee18143338a6514a62804361851303c2435c13681a321fa2094457457d8b5e09cc992857d033220341c98c468afb1ad42478cd10bca15f22d7c273191e4c942d745b7872616ce5b196c504d916be0bd8477074b032c0fb88a91156243444785d71146262c0738b86838307041d28cf8893707840d1848c874b07040f580ef264a0e94537936d044e33645cf8d0b03c2068c24d43a583820e94537433184e611dc4ff833121ae123caed43a583d603bc0e0932504e605ec23b80cb03ee22ac4478cd906ee0e920e0c1eb038216ae4298cfa8afb334464d837700e20dd20e0c1c12c3114e61398477044e29cc29c848f101a0664aed839321ae2d8a29cca01167228fa0e0c0ef0a7236dc0e0827326da089c29fc853174107062e8807108ee05ec0e088a91bad14ee1138d828a734c942934537905609b2293c85319b913b611384ec838305ec333890d284a24e4a4981c1105a185a276c27309da20340cc8393188113b60bd8477091e032c0fb88a526ca4bc45c341eb95022ccc07781eb1a5a27d45968c8f1b6e2bca0f5d325164903be27580ef162218eca88849481df13d499280ef04624db447b8ac903d6291c0bd8cb91962277c5c041eb962e29ec4f88b1f163636dc57740ef89ea2b2427a8cc308ee13ac27a81eb16424c945238c8d197232c42f281e31146246c49088a710f643f40e388f701de31a20f5c4eb0d7607ac11895f283d713ac41d8f3d09ea1aec99286c72a2207ac67f93270c76)))) (q (q (ReplayFast.packedGroup 6 0x2974077817f015a03749b684d914860ddc7e7417582ea047a0ffca5b0d0633820bac0ef14ba53042e2817f01de11dc0ba412183e6527ca6a881f3196104c20786a30d4e4ce4b5382010189047e09e80ad191e05fc077847704e6047c040819929aa048411581ff31a6103431889eb157238bc54f440d8b6619da115c199101a62c454584a3173d07fe0f081ff0cfa5a0c57341ff8b6616ba090c61319d5047e056817f04e604f407784770242047c206822b03fd103607780dd0f260b7e4f6817f019a02b40778931046b36f4afd422b83c21dd42b8817b0abe43f407188a92a724cc449c87af09925e740728c14823f047c0ffc12101de05fc06e87931c5a04f40568c8f024203bc06e879309b257ec500411f824203bc0568793091e05fc09e8c8f023e07fc2be8ae683ff03bc52685fd02fe078406e80ad04e611dc136857121ae43f44548939099213bc326882b09b257ec528411f82fe078409080ef015a03743c98477023e07fc11584d90da603444988fff2bf6172c4f4422b8f2603444988f8883ff19bc3ba86d70b8a0344bca89311156249c2bb855715b1047e337817f03c203bc05680dd091e09cc3ba813d08ee09b40bd90d70936157c87e806d114a22a449c84c909de047c9ec884d0c82192c40e854b0a9e07fc36984e30cbe5a6c33541ff815a123c0bf86c72a4a5a6426c887f01a20fac32b411f82fe078436280ad04e6181407787750d2220cca9284230d1213642b385691fa2047c4158a62824302b40bf827301de1dd409e8c8f08ee2e340f08ad502f6126c2af90fd00da038c4548939099213bc090973d2a721ebc1154121815a05fc13980ef08ee04f46478b8d15aa126c3ba817b0abe07fc0908a5c845707843ba817b0abe43f4454942512721324bce81a301ca44ac60941ff94ba05d63418ce2828330e461d40ad82fe04f405680ef08ee124c0a0808503fe616c885843d31ba1ae42e288f702ea30ec6598caf193e32da0bac175196907fe36c8f3d010a0e1c1b485e91446021461e8ac90cce112a0a0c17f015a124c09e80ef08ee10640a081bd1e7a07fc042857282833cf40428387028223dc9b686b91b9a08c20a0c0850c1e10c416f40ad8bd205fc05688f726da53042e286b901de28ec0a08085046a08aca6985f302b6055c13c8ac9196214e45e2866703460b1e2208892846b05fc05688f726da1ae433494c10282080c09e80ef08ee08c40c886970c5a5804a54840d03ff07840428a4718d21abc6ac8e2f0a72229460793652cbe551464640ad83fe05fc042840d015a442c21e98dd0b8a05d632c860f0a72145465887bf0a2502b6206814102fe04f423b81e1010a26ec4df8a470d5e03346ac85df0a7222a4455890d1272223c493817524c232c40568c0e83ff05fc0a0813d01de11dc20c8203010a2b24163817b085a07fc6348235103e58220a0c17f010a050447b8b81027a17c4a9180ef0d7237349b68225089a05fc23b840d0d7202146468ac9148e31a40f18d59115222aca128927038e4f1c65881732e4e1a5c9bd8538828305fc04284ff17020504c2e887502fe03bc20c80850a722b243dd8cb089ff05fc0428b81027a03bc24a80dd0f2633fc993984b260a084c27f440d881a05fa33ec9e50d5e2aa22d9d3dd0b65128e0bd8393094642ba309c67d0c262b5233ecb5f07262a1a33bc26d0e12320c25d841f17e1195e5b88f608c274f746224393837a183c1c945af99f21abc537457d8d6e16bc4f6457386d24f1456444ed89da32c228accbd078232c465c86b32f7113b652384ed1591144e27886570a26184a0bfc17f0afa4db42b982730d6603bc56e87930a2a585409e8b33164a5e7c32c85d90e9e141cba58b2c8a0f176438985f30d22141c97493d325f51456077857d0a2a05fa283c74f0bb2141c79b457d8afa08bc2b9467591f6527a32dd6971bdd15f62b9817f01de136424f89f486cb0d9457d457596662cb44fa8b251b6e2a022b9c57d0bd115c60f0875c8a2b03743c98514893f037424f451595ba14522afc1e10abd15ae6378c1511ae324228bca2b146e235c50b45159f12033c4fa443d8bf663720ffc08506d207fc6584419810a32d2206c08501de32d20cfc5570a26171c4a089230ae104f628b85151a5a04f4a368273137210340cf841915ce442c6858cd918a610f467c4419833e145c0778d2d0a2a04f4a36877504e626e4206848f0c0a342c5738cd91952442c27881e3106a034420c8cf8833f145c28a8d2d027a51b4139822f137210340bd856b037a06646858cd9033e17cc2ec905e8ad7145c6968515027a51b413989b9081a11dc2478cd90eba078c654451781de1034675413d881a04f453743df83c60f7a28acd2d010a1034661444b82f2574a0ffc1e103fd10c6307808502f62a92206cd2d01de15ac20689b928da09cc3ba88530862637488585c50b5619646778cdd0aae13c4289874f0f164f7a218c85301de34b42b5840d28da09cc4dc8cef19ba2bac218880d08963152218c477091e32ac0f1875c8833171c21189232665103609e961887270664406839287bf05ec264933d0cf909e6afa8278833f2b9c6808c5302fa33e42188cd8827b03bc23b84eb027a31949b6822709b234b420683df29821ae4334811701ba037c593819f022e2b9c5cf8d0b19d6314caef86af03c2) (ReplayFast.packedGroup 6 0x123c23b81e10346048465489db19f214bc16d85d319d650b445889510962229c6418b3f015a09ca090c85f00db01442478ca500da308416b8363024204ac5cd98f103d259dc63f412b80a2123c6528c2105ae078c6828477034652cc96284b50cf622cc38488a704e65e540fe8ce9018e06d435e8cd70e9e583467a978d26064f84b909104824301446108ca509b2088c32d8b9b01e312d490240ef8b9e199c16340ad8d7a03ba036c05101fe33d42478ca5015a4f9402889d713b214bc1c1848f194a078c68282231736068c090806d04e502b68ac8ac119d2034449785cb0aae5462036c05113ae276429788070dd203fc67a8d05036a1af4056850319ae05cc0c583eb0326504c3a785cf099a01d4047863b00da2f949ec884f2b4603c49af86a30d4e03541a580c48243068c028847704da1234220842d00da2f941f68c7e81ff03fcb1240ef8a06201ca09862707c256fa02dc05b01de2b9a02dc0ef00b6123c0288a6f1a0a32a42ef968e81df014473e805b0aca034406e885f0aca1e4c0288ac1046902b635e979080b7016c05680ef023f014409040ef80a239f4247811f0196014423b8d0501de2e6cb0d888731e231fc0d2842d025609cc0da858119ae55e4a8b93e281df01440778d04826702dc78f40ef80a2123c65281e313b2275c1bb80cb08ee03bc13981b50d7a335c0388db70bca368c7048cf5184205ccad7852f0c7618b2077c5370c6d016e0288233015a016c09080511cfa123c08f8051091e32940f189d913ae032c9c493030f0a11dc0778dfd03ee43f4355817304e6525454287712ce903be028848f194a34141bb80cb08ee22ac07788d90bae0c5467a82d70a6239da02dc05100b604860c48ae480b7014473e848f00b6047e2f3968f0bc5016e26c80510466341402d848f194a078c1bb80cb08ee047c87e8dfd03ee09cc3558173036a335c4c080710e9e179478a8f171e2605943df86010c4e3c643d49312823f0ddc02888a9127203bc2f287d719ae49640da882b0c2e09ca077c8ab111e22a4a128377019601444c5813301c601c4b508cd718fe06d4a9b827280b7014402d8dcf085a31fa056c05119d2217c675405b891e527c27b827f2a465a5c1094051815a05fc028946d04e626e409e80ef00b605d408f819f2216637409085c518a6336467c820917d1067e08f80ad027a05fc02d808129aa0144a368273045e323c23b93e515ce10345cf411f815a01444dc813d033e04843b280ef02fe016c0ba835131ba171409e80ad0242442ca368273137203bc24b8793264e047c695879917ba144c5e8419f88ee04f40bf80ad00a2016c04094d528da20341398c8f033216dc318417599d60204a6a946d04e626e4647861302425e0c5eb8c4518e610dc4004121845e4f94128405b815a05fc028946d04e608bc09e80ef091e016c090817531ba07ec2e293e51952309446b8c8282eb1e2c3c980d106ae2b9a090c0ad00a226e423b80ef027a05fc247805b02ea08bc9f282510eca51b488f98dd0b8a07ec3c9827302420d440a9844682eb1e4c068946d04e626e4647878b02ea067c5bd8a8b15be0f7a0cfd46d137209cc0cf81ff1921067ebd281e10d8a1e2ca3682730cb218143ba89b909e21d742838ad91576205c0cf41ff95a213446374175937208bca6a84e30d220e1436e83510eca054c801405b81de33ac028805b31ba171405697dd0d2204f411781fb221651b413986590c0a26e464780ef171a33346718c730e9e205c0d3950300da55449ec405b815a05fc028946d04e604f464780ef08ee2b543198b8c80a305d402d80ad02fe014463280ef092e1e4c06e811f101a0344afd95db0f16402a0bac0ef19d6016c09e80ad00a205fc6328273191e03bc23b8b8d10e2311208fc13d015a544440c9327045a07ecbee86930d2231946e88ab125fa344423a405b815a014411686710dbe171409e81fb2fba1a440bf8c6504e603bc247811f0bde634c88f805b0f2603443c580dd1ff613c424c8516824303443c58ffb09e215aa02dc0ef14ba04f405680512fba1a4408f98d301de05fc06e8793091e08b402d838927b22134aa8969b058619aa08fc0ef02fe02b406e879300a208b433886df0b8a04f46478477023e2c9cbab81ff1715047e0568051045a03bc33886df0bfa5f74348813d27b255446e8854507de641a02dc0cb01ba5952028c13d015a323c07786c7023e181ca60936d0cd21ae426c8051010208f49ec884d0c96206421983dd00b617bc2d68d2707521aa4c29846310fd016e1ee86070bfa158c354816b2c9a2a9c4bc88f110150146056811f26da136435c8669298204f4647817f01de1b1c2478a3b0be21e4c06e817500a217bc02d827902420b7c09e80ad023e4db42f88051298213642f786b901de28ec363866900b609e41008121b02219d2028c17501de05fc05680dd0f26047c2f886b91476123c9b684d9298204f464785fd00a2048411582df893e27fc51e8a2f096203444db422b827a02b408f848f0be203bc06e86b9298217f40288121040305d40bf80d102ea047c100878b01de03743c982df1fce10b4518420181de02b49b684d9093d05d607780ad01ba1e4c08f86b914764db426c8669298204f464786c7171a05d42f7805b04f21d941008ccb17aa2c9c0a1875320050806077978301de)) (q (ReplayFast.packedGroup 6 0x285452743a1877e0e841e583b520d9123e24785028a0f2d947f18c7889a31d4c66c44bda5ce3412251c1790cce10e4251408b81164fa2208c0870821123e26889f9097a123a281ca33140612ec51044ff80a2137227ed61914dd13de5f283eb15f5138602884e489b720ec470847089a312fc24744b3976e12ca266d4451135132e2fd8d8112aa55d2260ca8314fd12ceb028ca2894f239c5f544a3a90a4c7ca72449f82da240224dc0e70cc91266a219510892f2c1c58144938dda0eb2247ca11098227ea246d5e518f9116e3878b9a889b132c63f444b8a7e2e7a223d067229a07d47c64433ac9e21acb264431abde2eb43a98c3e884f0f943d2862487fb1654bbb85968543433c1dc90d081ff09cc32a82a1030203fc1fe81e10196179c36042a1893a0fac1f180ff05420ff4993965f0f3218a438a42a187d60f8c150947101fe09cc32a83fd0d9e39dc46384ca8543109c07f82730caa0a8421885e728590a861508aae8863254ca128951114e253c9b281e102f6068ca7298b931bd109e0788b63054303fc02d86cf01e2045c11984de81ff192421383eb04e603c436783e31e7a132c38781e1086208a415084bb1cee0e0c07f84e108ee5224b4188a719f225442e995b0886309cc24586552912260c45488cf07c1109e24e86cf1cfa016c1f582730846016ca1a80f10e1e217c1f18f3d0642320c5738be9184a12ecbae44238452137a206c85917410fae1f585e287fb03c438743ed87a241421f5c6cf02c50d0e336894d020e5a4a078c08501e262fa10cc18d07d900f601e81da8403099c8fc41e7a7765cb410c40fb8496091413c40f181e203ec63185e281e303ec1f18d1703ce03c463186a727b220641d8821f0356086442689b104a216920c4c3b1035d04f600480150401046e141899e81fb1ef493a40678d9a303462c806681e303ec10f93f70d4e535407d8c63043e58bc07e83b3103606ac07893bb04321b3c5db885509c60d0c6c298410236032c71440fd81f6087c09e97fc81e3087c64e80f107f903ee07d83eb0d9e06241f18081081a39f4a6a885f0cc203f4641440d87d61272202c63b10324f020b1c25102c503f62f394271aa103ee3678c8b07d610140408223081a4f64443884b109a1fbc40e80fb01fa5bdc4d887b50ee22a22206c3eb18ea1016042975304460fac202893710ae633cbfd87b704465ff442c879d190e107c89e4405880a5fec1f597fd10b2321c7bc8caa880b0fac111968b07fb4fac12884db070a20821fdc08519790fde0428cb087eb021463443f3810a120c64643ef888210b45dd43ed84a609fa13bc277069656aa1f5c3e300b61b3c01a885f090637846544285931a0a14c6443e38d9e3c021acc5c70a2502d605a835887c3183c49641b5861606d21efc05b2cc50f5e02d8e90825b0f5c09643c980b650f2078c22301e10e1e55183868753045c5fd4261827609821d0c3c91c450e6e1a58c6086e30144448436380b630ca1abc05b2b350d4602d959c869b014426f432180b6573218ac2bd1d650b7e02d988485b7016c1fd42c780b60fda13fc05b07f909e602d83f484db016c1f9425180b6125a11ac59116a908ae02d96168427016c372420d80b632ea104c05b26e5081e02d84b28403109c0ca41ff86ba33c20fec6b91a4d07ee02d8b2283ef183466a41e9907e40520dad71b0c2906be02d95b4833f016cbf6419380b6300a0c5c05b2aa505fe2f288a282eb0c8468e40bf8c8a02fa079c0f32da9059627e98b6820304240f9810082c7120c01a415d90b2321a09ec05b09bd04ae075834c8243163c003411f8616129a08dc1ab177e541c0ea405b80b602b2078c8ad17c102b60288f00812f021426280510a59023e84b926f0c224a0202dc05b01130144645405b80b602244ed89dd011e4fec5cf408f8112023c6418b33091e32a40288d050d62016c23b9545034e12c44599365040e229c4a781731bfa29bca408cd90cba0832047c08913ba276c2478ca900a23414599805b08ee4f3c40f81af02360e840478b9f015a078c3588a6f080a179c341844319f26044612408980a202241cd408f835e087c9dd8895043e2562044c85f00a227644eb848f194a016c07888ad28de2e6c08f8c7f0962023c61082d706c602241c28be50856196c90b408980a20484669809700a2308463f81a70452123c65283eb2db2502c0ae81630026022478485ed19ae583467a4121984231fc5f2842b04ce5c4cbb491e2811f01442478ca5115a27644eb946f173612c41c1812117ca334c0c383eb011d04861b8842b24a1023e04783830452025c44f82752fb2058c01280b731362a3208fc0ad00b503c602889d913ae03c49fd8b9a81e3014453580cb091e32940f189d913ae11dc0788c7f2a8a22cc45388f903fa07dc355867b0d6a05cc22d8273184219b4316852e81e30144535848f194a4f3c1f194d5293e1a443cc862304e61ad46fe88a526ca622c46e8cf50f5e3082056c22903f5016e02d806d966601441cd405b823e016c03680f1015a123c0908ca9173e30940f498f105ae59dc641406d815a01b4358848f08ee04ac139885f195230944b685dd0bc233ac0da8cd881e301b4111870f091e02b432d84d9024232a4612836305ae03c2095c7090c6632a425a8c24815b4f9403682230e1e03fc0f9806d0cc2) (q (ReplayFast.packedGroup 6 0x7c0ca80830f26173c2ee805b00a2138c0ab820d12e60754aa68e151e1d1786aa68f0e8bbb173c00f805b010652d43c9805109c608340ea954d1e1e2a04a88863b0c4a03fc57245d388ba055a2e7c01f0106016c02893a90dda09447808e150102544499392fd0c7616bc23a84e3041a3444aa883dc8b8f2ac468884e28b5f012c34981ed0a7e06722cfc59f1679124659e8491077210d20abc1570b5e4a1c1e392b88b5f055c1e983b9253d167e24883bb2502402c1789240892349247ec82f124211036092866122b205e407895d3081911f61dc8fd8803f014400f8f00886b2dc48444157a18e428c1dd90ac803f13640ca805b010652d43c9805104a23854040810b2a224c9c0e2863b0c960a6c40c843508fa1894a0992ff15224bf434984750736612c00f97f304660f740ab809b05ce35ac19387190fb22cec248840723f510d60ca879300b6014413980ff03022b0429192e5218e4bf421a4523aec6341221ad2b908024a7a1b7d1cf136e0c0c93642bd99ca49241818fd88107020c0cac05b00a2148a0b8c78b18e5020e041879300a2065415e810b038a10740b8859f13a505c60ca82bd0216107412780830f2605c411480dd152905c61288195057a042c993805b1c2a093c041879302e10af60ca824f0106014415e9529024a03741b78854857b1e4c041819500a2049415e8f0f086a167e12791bb152a24c45568a8e832b01440ca8f00857b020c3c9887f00a2049402d94211392092e0bc8f0e832b020c128879300b6014470a9511103223040ca82bd076e0f3c125968725fa272215ec195010609443c98b49049711742d7419584a2042ca88932700b638540418793032a473c8ce91bb080e10048bd91ad073635ec6048fa0832b0944041879302e20654210841f126208a406e8b271f3621fc203840108ba167c7d3419593a62a542cf8bdf059505c65e1845d0b3e1022041c0510106230426c8051049e05c456080e1032a60ec0854195a1a210740ae4171849e13643c990dc8217016c0288e150899020e12880510f2613641c280dd0106002c7808df7264d020e008825100b6003c0288083021605c497e86ed0df6092a0b8cf3d1e01042e0418251070a1364028810b02e206541d488ec8497126478041958ba6193cc604171810609441c280dd06fe13643c9805b00a20f740ca962d2b5a19ac47687811a2216fc125410b870a03741bf84d90f26016c02885ff0c0614642e9864f285663041ee841b0cd6344408587810b85020e128838501ba0dfc26c879300b601442e38b730b9e174c31d864f0c82191c325916322d219ac3c0846508c61aa435f8619237a14742a482bd081e26ac2ee81710106387a2eec94b080e11322e9d5111e01173e30183a92509171e128838501ba13643c9845d0cd516ee4e48e0507a6274a223c44706224a04181844685ef423417b8f708b6f41a483a82ff1eb916ce2f18ca4878716cc1e183cf2dfa0be490745b395ee0be484183b7210116be2d78aad0b6616dc188890b1f8d16de92483b724b116ce1818ae08b5f2c0456644e99ba65a446a0447f8f162e32223d00b060a3f4a1e4d1a923a60eec8db42dd963a3322140cb4b06fe085a125ca610496174c2eb8a588497298452b85e719bd091e6f88fb8801f003c0f9c9bd010a265a010c3a11c49007612482452bfd003e4d482dd050207cc1228021001e0074123824b309e0f2406b889f029a065494287e315990f2612286ff04921bc43c7887e85bb182416e89a28503004438186ff0042003c00e86f1050226bc16e89a30de21bfc1c2878f049209141e496e710d10f26b738249048a092c8bf84010d0d0b7612282470496093c20e91b515b645d20f9c1f30dfe0924122800f003a1bc426f822f01ae1e3c5a641f393520924125846b006a11fc4da413d8dd259a2041c0110492573a00bc0170106008c0ea40d9861a4622011c011002604f200fc2d1300a0b2a00cc3df0792625c12f401193ba008c0f984e900221bf400f86f70dde0064536866929821ae458885f30bde16d45c1878d139626244e280d9014254cc3a78ebe80475c2c0118a6d0dfa1bbc2d74023804626242d987010dde202437e87951396615c0678bf72015008e2d989c114da014438086ef101207cc00880230be6442c389822f13320b740cb86bb29ce111a2d9c9c114da01440f980110dfa1bbc2d985f30e2608bc16e85bb0d76539c2878795321516ce4c489dd14da1bf4377878f177a2fdc4e59857019e20ac7f345af8f1e2ef22d6c58d26ed15f635286930bea165a10ec6bb28c1059610e9348817f201c0b240bb86ba15f42c04065817e02ec032810a8b4b47f41498f4281fb03f493892790f8249ea07ec0fd0fa61f1c93f40fd81fa49ca2c0cb770f9e1f6c97a457d8f921f8497945738ae63d1c18990228ae70c3c1868f568ae315c4187830d1f1115c67b9831321b90fb61f690588ad70bbc7b086111f710fae18382fb20fe184490343e3a1f6414c0df8ed881c303841f58f3d07c515a61e290d08887179c22145679f325dbc62f420f841e03722b1cf9926a6317a213c3e7084d157e9c197988aaf1c8c9b1453fa96a2d0a29bc6bd2f6d14b626b965910fd00ee01d8a0e8a2f1af44ad451383c254ecb0945038bb21d4c41844cb968a1a3c26543b58d76166a1d4c3a91496) (ReplayFast.packedGroup 6 0x1e3a07ecb9725020bfc7e9408f848e023a05dc0fd01761f542c0447b964211ec58a464d8a8633cc35780e711120c24a394649aa0e084c55886bd2601191e7f58fcb189a0c24b778ff884fb09f4244436f846e035c30080b708e1047e4db811f06dd1916c4c80248c53052c9f844b3a01620a4801405d806a12cc241812480a70174029456b9ed63d7c75880a31ed90fae314856b060e0c247fd900b0c223dba0c2cc2f07d636d40c282f1210a1844910456b811e0c4c6fc43eb87d615ac6fc463785fa0c4c2288fb08c674b8491682fd257d093e127863180064372316cbe3000643741e78a348c5336d40c2830b216a4b2430892dc8497092c09241658efa0ff2008c01102c9040e00881028933004424c434380220d0a13bc01104ed018600880608c4f004460e4625802259d207cc01101f1086e008821a8c470044b7c44fb802213ea06ac01101a918660088894820b0044082452f802214ba212c0110849185600894b88913004424444878022121a309c0112f11182600894388c07004499c45a38022168a300c01111c117fe008875a8bbb00443d1450d8022510a281c0112845136e008883c89a300443f6442380224d321fec0110e0900960088024823b08bc08e96110f2504764dc91150706108c3db838500a21d9408e85f90d76460c3ce83e925ea0c3c17e83fc87d30fa449d43fda3ae48ec9c1878107f9047669691150706108c3db822f0f3a04748b5878b10a633aa265cd5d159e1d4c54b411d99f633bc3ce878b0239108e88a838528da08bc21194ad0995108e11785f31a5a44541c2838328da09cc00b876508461e4c26d850319ba1d3c2688bd90ea21344677450397d62ba4676850319b5136e88a822f0be651b41c184230f260e143b2885317d20fa466c8ceb09a317643c592ee884735c4a258ed305450fa63a884d0802f005c1c29528802f005c00f8422802f005cb8288c087531bc4bd642a99dd245bc14e918085270c4c8dd917b053a3bd2141c30f05063c941488f0285070aa414991ec845308a41878ec105523f9a114ceb51f1e0a747cb41d5806a3c040e295110353120c2d941638c6a190c0ee415f838a058c2d9415982b2475417a923882b30c3c17e9188827f04fc15583e8827f45dc14f91b2811b02346b2411ba59a0c4c7fe40998022136a00bc017084502361d4830f06263e7200bc011045254a4146805b1286003c00f805107060b3400b814b02b20264046813f0bba36e408d815f0036261428682830dd6374478082e702da2214128415f8022023402d800f289e057c63b82510d7a0654406845d033a2dca08dc64f0505005e16682292a520a3402d8943003e01441c1955103aa005c08d81a9035a1234008805b001e1a8c3538efd1d1e051c0268025018a1194c16411b845254a41c1805b003e0a344a182cd002e0754aa881dd0cda046c2f893b71d1d17c6028848c82370a34a94822928a21d941c1805b12860754aa8801502da104c08d42839dfa123200bc01103aa5544007828d117659ec00b89090352104ca2882831ae517760a58c1e891b4f6478042b3891a471c1599264891b1234180830f24f112368ea83092335111e223969c82bb057424645cfa39a4774184919e890b121459045c7861e0c4c7cb43ed969a34447cc43db87da0f6c1e78b1287b744fc1ed90d08543171c4e382a08b8f415c82c83b720a10fb61f690668ae30b340444523897a376c73983c51c9d12f625e8aab1be512f61db83d11cb5107602d8051097910262048fe9078a3f52204c3b707a23f6a1cdce43295e364a17bc6bd2cb2189a166c251059a10242e780511e021b2c02d93892cb2065400f9511264e3cf441d81c50c76193c32087710f1e1c9c2ee92fd08be18949d3827301fe060429182f6859b0654204824f0b9e014478086cb00b64e24b2c801f0eee50541289511264e1174320839b16e6230416684d9174a1af42e344098b9e014478081950ae217c43bb941504a20144993810b08ba0e6c20e88c1059a136420445f18b9e0144780805b271259640ca82512a224c9c79e883b038a18ec32787710f1e1c9c2ee92fd0c4a09cc07f81810a4641e22eec05b08ea2dcc34981ed28260674b3d8199007e0b7426c81dc8b9f00440288f0100b64c0c00787290f1e508c3b8884c8ae315c48c985cf28b21ddca0a87df2371173e00f858d0fc646da2b8c4d921a1103615b8ddc87f346341868fc0875347441868ffe810715c41fc401f8106007c2714281878e44fa123c281172e091c3088ba685030bcc17f8df8810710342e7801f032a020c02d98930bba21b4140845d19ee103c0b883a9083e17c41c18385127917c6c838b271ef90ea604185dd00b633dc436840d312608342e7801f296a0144498990712862da444f8b270752180c7c245dd803e000c2e741b58bba179c1dc81b520fd179e5d98fb08bbb2dc417982ff07723f12206c01f0f26020c2068f831886177427145e1a1220c2c7b345dd80b60adc1bf840f16962a22206c011003e020c3f998f900163e0c02d800f001a22542e78931032a014456080e102e2107c39684770bc610322e7c011003e020c3c9805b001e01442e78f830e5a1fccc7c800b001a010444a85dd0bc2178e008800f2b7612622eec01f0106173c7c1805b0f26310c27182b706fe103c5a589948b9f))))) (q (q (q (ReplayFast.packedGroup 6 0x20a2e0c05101ba134c2e084fd1a5a157c06582271f1117061a6878100a237bc32d850f0e76544441d93510c9616fc36985bc8abf214c2af83a48b7f37bc32d93d90b02190474f455f889613f46968c2719de032c71843398b52157c116822715ba24c423f842d02e245c427e88530fae032c19c45a980a203745a6415982b238e227cc4f9200e20ac7f244f99052536a269c4f909a5128625088268b1715e43b186550e4600622bcc44109420c4c17d92888abf037402880828963324c63884b1171114b6392927c8a535ae4912450581ba354c77d89e089f335e441784f38b8e3f9c18691ba89a735e4b5d882f131d12862508fb3097b0bf47f344a189420bf44179002894320bc7de449b9f660bd47cb4441b1224a9441492aa85c70e243c9834105c6126c22092a70f7e4aa224dcd7f01ba3fcc5218afa85c71e4c06e89e112623fca060c781305a03041714493a6065c82248ca5f1fe51216114897681b303647de447d8ae6383223bc0e501d22d82236c25b04ba00342494437855645ec17e916e8843108417e82f5239d10868c2830f245d0a4e5f984f916ba12ec614422984520a0c14943f7955e28945b184a118a50f2640c92fd08090eae1d985a88743174424d436ba63660e21b2c48b09090d8e2af853e86af11dc1d0424b8fe2092a0b0c24902c10986023826084170d8c00740fb81f6003a0fdc5d10415051607d81fa81d7051453189ff01d628721a4c00106920bbc17e8e48869338fc1798e82862302142458c3c80b3156c35d805885f30fdc59242dd822e0b746f342ed9d8e0bf476242dda99e3552160c06b00490abe1f2969e81db2d8c5d78aaf144a03b4629427780a20f341de819902da595a132ce9504ca4604187921a84cb0bd417e91ba849711a43bf4235af26000474182f91bbd088e3c08581306d07fe36b899d0db906d6042836515fd063e7688ec30c223b220aec5c10b7e18e4ae140b18ede02c4bd141478c0211ca050ce570772367202fc05f0142016c53e8f8331f21fcc39684d7101a0a6cabe95bb04a205741ab818f0a0a5444adf814682bb0224020800b032a0144122849105ce4ed40da81ff044610840ae42238112051c0c78d33164d051e0ca8051028d07fe23e8f6e836b09dc125405f836a1fcc0ca98f9001638643c28f83046a63e4005805b2b760b9c70c8f8301420ba49da829b101a07fc02f8a7d032a1fcc04482650446005c0c78b271ebe0ee47d34265832a1084132405f80be06d2132c0512a2205720dac7850142016c53e81950fe61cb40da87eb0a59017e02f8265014263e40058e19081e3e0c02082d100b6458c0ff82228497007c9dc935e8447065402893d9028f051c787405f84ca63e400580891f060104168805b22c607fc9ec801700bd05966868d0f0d51028602d872d04a2178c02d8a7d01421fcc0e88165044508d615d95c90ce9088e0ca80510495086e6a78a9d1cd907462f090ac82cb016c3968089002e09442f1805f80b629f40288855024a0ddc065805e82c31cec0b240d3a4920c448c840a180b656ec697405f8fe63d8c0ca836b0fd63f141dc8fc6807f192406e40238cca008c1768b73007e0744867403f80be008c17691b12cde01448678161007e08cc0a480d2807f0ecc5b9803f304e0f740cc8aa7001e088c10d8ac52a2e028430f8b2682c30ecc21c8437075620b454c840f058246aa0a3c41f02b9008e011805f85da59bc33d8664804759bc044966f05da008c02f814716e60ecc8d88eeb07921e4455e81612d0e2ab400b81990c3e609c25e825108ca20ac09091a70a5233620b0c349055e15942c891a70e2e00bc29484f3122e220c3cb901f0b4e433a0a3c3c90f220b740b0850f0f9e46ba02fcb730766017ca8380dd15620f7405b861f0a2e08d4b43405f85da034cb374023828e0eccb3784bd16e6008c02f82ed1dd6407c05081192cde014473e4147828e056c17690ce828f0eccb3784bd16e6008c17680d38ae23392011c00f028e054401180d306935084165c0170111034e0a980d30b1615fc2c680d52d0e05ac35481ff88ca4a2a0a3d50701ba2ac41ee85870a2d017e02f8abd027655e202fc2ed1dd6051c3c882af00be02f425e966f014207fc1a4846d0af245cc16584650b1246942078407176a034457c414785da017cb37833f028e19ec1c5405f89a6051c02f8abd2af1017e02f917e8cf7136486744d385ba5a1c55e826085db0edc1e884bd2cde134c55e867b0f220c14176929f24265314236889708ca4e9a33dd66f076e0f4433284d9225d1996044966e89a70edc1e880a10622017c94f440988120f441db8e5c881337d41dd8dd881431024332405f8ae20ef202cc05909a6028202cc05900bd19de30088848ceb19d433b925924920ee484b46778cee19ec1dc90990f7a425233dd2570f7a496a33bd24b0f7a491a33ac6750f861f54861929b07724ad233ad5410cea0ee486087c9218919d694c87c9253919967ca83bb1f49018e03196488ad344fc2b491208b1316249cd44958a1a21421c0c3810006074c24a438180b60e0400195bd0dd6569424ac19500b6000c1ed82a10fd611741d784952ede0e0c5624661a4324acc17f8fe48cbb0f4c51a46579e7a2c3a32ac72331265694608459983d221ca23dc3f308f516063be82e6848f16642cb87290aba) (ReplayFast.packedGroup 6 0xac0cd805b026a108c6a5825706260004b778e48884718d431f832b0a960fec3219345026a1e4c21199050d421a7c34e868d1a9e34ec6b08f2702c9131e17e82fb1ac1108e3c9815b1b860c4c69e43fb8336190c19593450c6a18fc2a5802b00b604d471f850502b636ca195c19b07f60f9c01584c716fe38dc02d8e3f0e5a04d412286a10c7e190432197652ece0ae46fd841531ca54fc725874d04d6108c000825708aa0cacbd3835517e9131e01583fb0e5a066c02d8b6b1c7e39241a483130826352a108d53f0e9900ae0cd802b06ba04d4263841304225bbc1848d60898f066c1ae84c687f713dc1fd851d826a18fc31a8af510f2153a27bc3fb0826066c263c05b026a11263c98348882704d467b43fb87f604d43c9421180b608421fdc19b00b6086a11dcd611d0607d46ce421b84360fec192803104760c4c6b343fb8c0e2cba10dc6070ada08ec139821a84770c9401883131a7618446ad421b8c0e0fea0cdc607033608ec22484f7008257e4af1821b032a147210dc21b098e104c69d83d31acd15b66cf8d6703ea3a2a27bc6350c7e153c224823b033604d427b86350c7e153c39184490476066c09a860b0c0e095c000880f2dde14761f588f689ef19043218a75268a007c27b821b082e0e1a27bc01f00a2091434f8641006e1ab2263c21b1b3a0f4c75744138f0a0c2c10d8d9307a639321e5cd3b1ace0f1c6a6423b8c7e18d465d98930a9d066e31f863503361fa42a7419b826a18fc31a95990a92053406e4135848a181c306863f0c6a02942fb85f50796104c023963f14fa4dccad287230a9e147465d809d004a066c05b8001098e09cc11d8134898f00c4179839a88270f2c05285f50d3a18fc34686350b3a578c020854f3126104c1668c8a87971a7431f868d0c6a016c1e5859d098e153c5bf8412898f016c20982c52d86077a209c25700710f2e02d80a50bee16341e5976d058a131a1e5c0a50b1a0f2c02d85f50bee149431f86350a9e104c263c1d30691104e02d83b32dae00d420982fd0002126e0998f0088273a64757816712ea36721e5c05b014a17d42fb86a10d3e181c306863f0c82190c31a804b07ca065c1e5800108e6126c11b858d06922bd42a7809d16d61ba42098035051213dc17e85751d49126e1e5800107ca1fcc02d869d0c7e1a3431a859d04ae1ca45bf81450a9d0f2e306804b0c0e065c05285f70d3a18fc346863503a61674296826b013a1d642a743018c82190c20a8d671a9e352c6a68d451abe100c4168377145d095e12b8d5305de352a12bc2fb05e238fa052c63f0c6a152cbb38548812f181c12b804f0096094c04b8273304a1a1a04bc2530096011c0b186071a7a36bc6c680971b6607d41e58b04812f065404b80a4826b181c06e85650602011c0e984c72af2000411c87292c7e35a46dd805b1b660bbc6d68af516fe10346e08d15026a3692180c0891b4215b42b98db300020c0424d8dac8ae7187c6d9456d8d8a131e0e980031b85126e06e858d0c0e08e42b286a10d3e1a743469777016e0d0418b833d27e234546df8dbb1b42371c2638da4845718d4346989b0dae08ac1edc64103a908ae0ca822b0426022426c83da888b0364088849b088a03ac413882f1399126e088849b105e03ac2b982fb0e05126e24d82fb0ad91be63809185061a1be237bc6f705911c0e186901c8e03073c17d86f88dff421c17d90b08dfb2ccc587842d15011be60e78fb705ea3e6a37bcd4b0602350237ac341271d1bc622084f9061a3bdc415882f23b11bbe8d08dd900450fe61fc88da8dcb57fcb38804f0096061413946d1b20a3e2c3e2948287f30fe417d82f51f451b3e415923c8d9b0644ae244318d9a5ed4a5e827f0a9a10c2366c3b3077a4e8c1e646c59b8636841878db28d874c0c3b8807f0ab60e6224dc49b1fb91b0630086a88d7f473c7fc830d25810b7616e94cf14011ace1478d7905560ad475a8e1706263bd2357d2a705fe3f72017c52b18a200bcc8d46ab9e863cb417e8f0a8d1f05bc1d8468ba4661e6c9164689a00620b480546879b7636343088dca8d070464247467d89e64b5233dd0031fce0a7c7d545759cda0a7c70544378aea2bca210c2e90dd61bec00c42c1a5161aa214ec6430c7e1834160413f84ca0a74053854502b204fc14f843685531084709429d84ca25dc141866505520a7417e917a8ceb358c33a82fd061e461a33ad23705ea4742332cee905fa3bd2324cfff05f648da222c4450ae5187e17a8da08a5b1ca4a4744f389e63ef4189923889e70bf417d9002867308bc06e42e3867214b417184f300a204cc3c9826489e7047406e433985c601443c9828f89e6269206cc28f01b20bec19c456da3023ecc18692148a5b014430f852c85c70b8c2b6861fa22a03722b6c2e300a214b600e8f992bfe15b49f6877707fa1c74296429181ba1e4c02885e115ba1e2c5218bd71f5a0a447d145e3a47e4b6c17a91da8bc3402496d830d23b517467418d61061a37aa2e3c6c70c0e1ae406042e385c61706117834c85c71e4c17145ab90fa2e540748b588ae73d2c7a382f51ea10ce617a8f9e85c70ce41bf805101ba134c5a686f90eca264c1a0833f31e6137c29d822d0b8203745a682e30ae613f422580e70b551706297884d293e4c9c38f85a987be020219cc0510b52037419c85c1045a)) (q (ReplayFast.packedGroup 6 0x1a34303802b12ca00142ce809b025204ec2018145062639e42b78c72828b181c01589651ab631cc2788c6e81e700140a2820d058603cc3969764828b1a74346860700562594002859d2c0e190432184150c0e00ac4b2814500b60654c49814d1cce353c6928d951cd215bc295817d159505360a6841f02ce05946a641678772100c6c741658c0e00ac4b28e531a4639542b7852b15950536303802b12ca05340b2817d07721e0c72941658c0e00ac4b28d991b36344c2b7852b18d90536303802b12ca356c69d817d0f050516b0386410c861054350869f0d3a1a3404d81290276100c0a28efb062634ec0df8164828b181c015896514ee2ad43c180d11ab504ee6a783131cbd04a672883131a99026e70083131a89001612286a10d3e011c002809b033604a4019847310da02dc09ac86f053904a6002809b0336581c57a86070056259432086431d3239b46ce8e5700623a9469b872d0a5606fc20684150276382a04dc2130251001657a8607005625940a68001028a084c3f9813505fa397c73c8e7f1d1620b404d82d702ce0014694852b0a822f3c15b8e00800b084c0024167856a0a7c69483151c01026e0a6800105fa397c57a809b1cfd04d657a814d0002395c0b381351d0505160a6800115ea011c303802b12ca066cb0381b51d3239b46ce8e5700623a9469b98f90a5606fc0a28455157d06d601982fd0289066eb6b82c719750536023824510da02dc4cd90cb0dd62dac14e403380a2082410683812c0e1364019414595ea181c01589650c82190c72f83251cf2394473f872d2dae1034b038d291df61054700852b0277100c55941298d421a7c23740f38c0e00ac4b2821a813b131c74182ff1aa500de6b383131d5d00ae015803700ef016ca5a4043af3662a45234037806e181c015872f0c16202201bc04300ee00dc01586072daa19043219383027602741a482b7082d027601586072daa1a7434681d30b3617d41ed403780ee010c01b860700565b5431f86410c6a03cc2c28551296a4e0c0b8839f057209ac9f081290e9901de03b863f0c0e18d401580f3270605c43ac826a80ef00dc02180770056190432182b1013a5dbca659382813b00ac1588af5069101de015839f2969010e01b97ff07ca190c0158607013a010c9a2853d0c161cbc9c182bb0eb20b140a2814d02e209ac03b41718c0e00041a4823904ad05366fd8d211576101c7204145828a38ea04ec0372ffe0f9401586070c7e190c31a93832aaa027473481451c7603cc3e88e6c828b397c3038309028a08e4736413b8c7e18d42fb9710813b00ac30396d50dfa23dc04e85e901fe4c94682409d8056181cb6a8c57011603fc04e817b264a2b9204ecd9f105a366a045cc69085a2b22027c1b506ce303a01bc03706ba00ac30396d5009e04ec04583091aa6161c3ed8e7a809f00aca5a82c7270600dc1ae804f0c0e5b54306863f0c6a08e42c28257000209ac3ac8551013a065a0a2ce5f060e353a045c02b27060d7402786072daa1cbc122860b0c1a18d41a4813b1ac2161c05b8025011601de0b08076806f00ac303863f0c82190c31a8037296a4e0c0b880f3028a0adc7368e5702ce10540a68e0a82e300ac01b9383051a52d41d985250c0e393471d8e371c921f9411c8257000209ac39987591c8e20b43858757275e1ffa09ac455195100de01b8e5f1c7600ac39794b5062605145b586e11a9d00de303802b2daa1cbc31f86410c8618d4a5a9383026a05145b582b70dc2154420a85f5006e0c4c01a40379ace35346af80371a8905362018c82826b00ac9c18785009e181cb6a872f048a182c3068635069204ec6a58587016e3914012808b02c21f0472540a5978a021457d4005800a36ca04dc82d195100de201882d190500ae0cd802b07ca0fc431f8635013605142a78b7f013618d431f819b00560fc41f281450a9e0b0c02d8135014a00dc18982ff1cf23a2c72f8e7f000215bc416886d17aa0a7c7004037833600ac1f883e50136051401b805b1d060534263886d000105163918144829b066c0158e6d07ca395c70584030c82190c20a83f10c7e18d42a781671d4a0b0c2ba8bb8814b066c015805b013600dc1f281350c82190c6a98d4d1a9e3584263800110da10546a2840302e1026e01b802b0336016c04d852d0276354c6b083091a95026e3208635033600ac1f880a50c7e153c02d803704ae00041f2813504aa026c15c830102760844135413b82760dcc71f413b860e0c4c72440a58336016c01b8257000200ac1f2804b026a182c303860d0c82190cbb3872302c2097ca4681973182029411681d4814b1a7c3208c8b01b6212412b80010d421a7c23781b91c82191c1838e74806f00ac025819b00b604d4122863f0c6a00dc28e8349279602dc052813b029a0a742a782bb2ed900de015863f0c6a14b401b82c516fe153a01bc02b0a5a066c1f283f100b6091430582611cf23a2c71f8e5109ce1c5c3f2832b2ece00dc2ff82bb1a523a1c3b48e010e960c8a195c63f0c6a12aa130c02b026a18fc31a82610a9e1524002814d279663f2130c02b0a5a066c1f2805b026a0914350869f0c7e190432186352ece523401b82bb0a965bbc130800108e60d541778e371c9637ecc728d7708aa0cdc5fa402b8336016c09a863f0c6a0cac2a7802b08262bd4224402b87f6) (q (ReplayFast.packedGroup 6 0x15e2079c05101ba5b1c07d8c8f164e04a41c482c504aa152407941638b820e241a686d300a200642e080dd0cb65b1c11680fb103e20643208c8f0d960b1415b8579164e0414252812904aa14342ee93470d1e026a094c29312e6037c5738199183219ca082c625109a095404040c5aae22024172872d169900662e08051003204a4062837127b2323c27f884f0d221a8c040813f0e5a1c8c3978255020a03742bc8b2707120d140a1867b17d1041602893251d1e26040b0805307d204120b0c3e90d5504fe37586e900a209945a680dd158a4c942ed97b504fe062c39581590b2a20bc2f587b506fe0d1409f87670996282c5ed8533179d053688b80dc828b412c81f82fd20590416220810505fa1b3c21d413b8fa2410209ac0050d960374ae88ac50d760ec4980807d0101031602880c50253025c26e40c580321c943c99781264a445c38e87290e4e014406295ff241208dc562858d12fe10c2062c0190e521c7439287932f024c9435d91172a22323c028812901b203141bf83e882531e4c3658ac50b0608ac05a97b50d52064c04040c58f261aec00c86eb0dd2213c3da85eb0d85006600c80c50752014412282492dce2d32062c01728da082a04ecf4d1ea20bbc7a5401980a2006426e407dad9606ba00cc84f00fa2dac00c93250d76445c04b835d013a323c02887990aae4f643518837018a31ec2ee834d018e569411785072ba204a433494c10b0e5e62094c965101209ccb6585950b8a04a4075818f15ce09a4537973919f104a6220810505fa0b748144105820a4ae441492b2820b20bc41592f6818b0064992807d013a213c2ab82150d76445c04b9511191e014435186a7106e140c77e8e8f184631ec1a696c70e8a1d1c2fc84a512ca52d436a9357018a109c0d086030136028621b80cb14ca287c51f8a532c1a280203ec097013a014403e8b4c813b1e3c769960a80fb0064992911727b2213c1a6852f106e140c2d1822f0e8e0e244c082ce8033025c028879300322d3419c834c8033025c03e8018812f5444b4d884e80fb37741c280dc8033025c334951100fa2124a4f88371012020400c82c5056e189a03ec051012e19bc2ab8793013a15e4a888c8f01422c9c03e86d527b214bc41b80f38bba141c52680eb1ea90286028822f3215027604b86691366140c9ec40978f26544464780510d96025c11780dd27b2213c297865b169a1a4434f86a30d4e20dc04085030b460e24b638b6b0dae177428382530e8e17f464480c50a36180cb6a809d09ae641404dc09b094203aa04ec0dd169a0f5c2bc9411164e03ac04dcf4f1e92115c7a54097aa221b6c36f8691109261d403ec0512d361e4cc85405d8f8a178a010c021077d015e042836918d2303c65a8e2f148d00e64f681a3034a27ea01bc6f705920c1c1868dd280671cb42974031940e2d040738bca8057210c27e4005800a181c47b4005805600145bf805b2cfa1ca41318097005f1364044402b800a00c4015839d0f2618d42d6869f0c8200da015c02f000a181c015896500ae00cc01c40578e52182c303880880630014394860b048a00c43b8930307f900c60028031008e571c01780050e52181c01589650d421a7c305800108e600cc1f3880e80670c9417d8d5b00ae34ea018c0050e521a8434f863f0c82097c16282b70e9a09ac238402f800a2dfc303860d009600c401986412d3e0f9429682b7058a0a34317804b16fe181c01589650d421a7cbc5814f01ba06f49a9856508e60e74017847b222e00de424805c805f39e46948e7f1c0201540174031800a012c5bf8037073a00c201bc6070c1a00ce0b1819680631904002852d056e0b1431f86350c861a541228b7f009600c401b803300fa0004b4f83e5082a1fcc317817300561a7c34e86070d1a21243c995610b8a026c04e837f014204446428c07186e12bc2588ea91e5214ac64b40a18c0e183410f8196813b1a843068643071604140dc409b8c7e190432186351cea0bec6ab40338d421a740194037856e0b1431f864104d65a6c3a64031ad3e0f9431786a10d3e571c23940058c0e18340028037006100ce062829c80630014303802b12ca00cc04d83e7043600cc303802b12ca001404d83e7064a00c4122804705fa000443680b7013a2dac09a409d816e21b402382450dd64ecc314829c813700cc01880050c0e00ac4b2869f0c1618343208643063e0eb404d804714fa09f4ad283250dd60bf4ade80008137181c01589650066086ca488004806700c4002860700562594305860d0c82190c02d803305be0eb4000841705fe0adc6ad8d3b1472015e3088d6680630014303802b12ca015ca48803080af181c306803780960f940ce4005813639b472b8005032a02841dd87f31d5d001604d8e571cda181c01589651d321a7434680050b3a19043218e83013a000443684151c16100c01b823b16162c2201bc86d1c1604a473684030486181c01589651d32139c3f980370e2e1f94079844f1a6a239447188cd11fa015c3b493b31b0d04a630587390e6e3aac752872302c1015e7058057005609c41378337051a15d47558c5d1d4903ce201969b21963aac6c38739066e015c13888c9271634d42288e928137001404d82b710da000404e819529463e0c17f83ca8137181c30680f30096026c02d819c8137190432184150d3a) (ReplayFast.packedGroup 6 0x50e99294a10bd65304ab2413f8c2e4cf4c6f413b8df2073a09ac3e503b60ae45ff40b180b65eec12a83e518f602c42354129920e021456e4105a64e4f643b8850c81e71adc06686530a8605cc49186c881932414064403b807601d452a806f15a5027e2f1809f05fa0c3c8c640cf9c4e199418782f51e1901d601d868500ea27b2064c9f1019e2c62062c4f3018a17a4064831305f63872064c68905fa3f0a062c82d0bd102ce81f902505da150481d40b184920b8424a40af815e02c490d83131f6502c617d84bc815f1abc90a40a1861e028419e85a5055a0a5478140a1861e0bd41268159055a3c3204fce630bc5026e35f809b06260c3c7cd409b9b4e470203ec0030cd63714402407b80a229aa02ec29f056a3b9a02ac6610fa200a659e886924363f9c12082fb015e4a9c0ca820d00ee02cc958852b0052139c386805d25723e0c3f9828d056e42b48f6805500f62324064891102ee0cd203dc0550e6e090477f895707fe0b6439a9287072a0e5c4a3405d85f64a9c03b92b10e1a065402d87f500ba528c12e825b215a055c37486ed0012003438383af08da243c22783ff12be4e7477f91ed050e53341a2903701624ada02ec52b05f64a9c0ca84e704820a3415b91ed0e6e00e43ab87fd0ff20cd4487895f0dce0b644ab40398a56258c4b3891111023144067807a80670064028803900fa17e42c68329006637841a7961d0b721b5456296e70a5e1bac376899b0762017402886cb01020e1c402813504c901763768ac50bb65ed40d7403380a200e435d807d0b1a006419485f9071e15fc2c385eb264a00cc5c8805d107611ec04d823113cd026e423883710761eac36586711b1651540fb823701020ec421786cd035e072c34c405d8d964f64a6a863b0c9e190440c8b8f26021aa406b8231016a041c26a4033803201f41948051007217e42c685eb071e00cc02e82372e3e0d6a02ec2bf056e05643e8805c80fb00e435d801926ee1b7431d863d0ce2053c118884f27b24c14c2f4039b0ea00e431d80dd029e582436e40398dbe053c06e4033816e36a200ccc8f00a2006431d8819103a207c2e080330f2616b4992937716225c842c2803900fe4c9c9f0807d088a1c9439a87f32d5a06bc405407d806600e400c863b0f262c4440e807f264e4f8499297210b5a1704647805101f6111439486248073006440e80330f264c94b9086bb0c7616b440f88190c82014436584dd07520dfc29787250e5200e45d293270b52213201cc3e901b100ce2e08019103e323c028807d00720dc426e8033013620ecbdd93270c2a0d04c6c84712c96027a04dc07d007200cc02884dd003220741bf8ebd0b82026c5a6828f1af209249c08341067a14bc426872b0d2216743e2829080670914019409b80a213741bf85c1003218ec40f881d0c82323c365813301ba08dc05a86bb26ee2c44144857f2e3e1aa4423835a807301f42e080190c76207c40e864b0c82193c64780510d9603cc01c96e701ba08dc05a91170d764c949bb828b13024c4c2bf84d109ba1cb416783888073006440c807d01e604142e0863b103e20743278c8f00a230445a682450e5a1cd43f9850316d6076c06286b906c60b1415b884d2d8e1774283809b025204ec4f79325014200e40658aed14f104eeb638e210c6e0bfc294412995e25aac5fc84b516d90416028976f0b8e0312079c07d0b8200643258c8f00a220ec993834d09ba03cc09987810b7e143c35c94570da64d6c26b85bd09a603ac23e40f380a21374bdd8371264e20ec03e85c1003218ec40f8819191e1b2cc6c84712c96050c3528b4d027e2014404407d8b82006440f88190c820144365807d01e6041441d932706e204a45a6964b09aa5a9413f4129907601442df85810d72515c00d96cb04fe0eb2082c0f300fa170400c881f1032192c3208c8f00a21b2c1ef83ab0ace0a4c082938130820304099969b0b861aec23e82e301d5041602882a881e701f42e08019103e2064647805106e2137407983df0756020442698d32d362d3406e932507ed03ce02884dd06e203ec297807d0b82006440f8819191e20ec993834108e2592c26a809f8d4a04fa03ec0fb0b82006431d881f1032192c3208051013e445c35d932501e614bc26e86eb0e5e1c8cbc0837f014e01f49938e9f068257442bc812880fb029c028813500fa162c09440f3813e1aec36580190c8203ec07980c1191e170431d8b1102224c9440f881d00a2137432f8389056e041409e94d90d4a02d4611859d2d8e15e4131896501d6109c0a2809b02765aac22896d081e7014441d85bf0285027e07d8019103a192c028809f10764c9c1a684dd01e6050c3be93b30f0216fc36996dc8287014426e93271076170400c881f1032192c327863b191e1354b2586d7094a0e2415b82c304a601ac04c40f380a2027c26e8371264e20ec00c863b0b82037407d881f103a2064325861506820dfc32f872f0af211ac26a8b2702520f941d980a70a4a050c8058ffb12ea3dba04fc0190c76170406e80fb103e2064325805101e60dc426e852f06fe1bac3978723176201f42bc81291976096404f80152d920622094c54f00a6058203ec2e92d36085c00d807d18b62132079c05109ba0d3411680190c76170406e881f103a206432580510cb6058ca6086d72daa1a4442680f30cbe)))) (q (q (ReplayFast.packedGroup 6 0x79420d83dd2a0e34e426986b3094d06265868d2d1056055c2458c5281db006408e805109be09cc1168227101a09dcace80ed092d02ae055864906260bf47dd407b8fa21efc03d4183800e02220c0c55d1845001e00384e281e303c459041798f5a30da0b6d3810581059e935830b1fed052604e902705f640ba051d16722ba3b9405190f2825b0f94be4412380020c94177839a8243225c23493a6823f1a9c34d86a10d26119cc5d40fd81fa583a085d5df190503f62e7830f060a49aa079c3dd0a2e2ac202fc00300be2f8a036c06d01e6419c1dc912e81e70eec1e9905680733c347df9239246a4784386803880bb3bcc155805c81773ffc7fe87bd2001023e0028d3e80f7401417f923a80db4484140905880bf19748b6403f80b605b46bd93d8804715a405d90e1076e1024011402f987a2c842f4802f298232f44068e2b0302017c29c803f090232340368a470bae42fc0cc8ab117fa4f141b4810d178d01b65908c3d007e120464685e9005e530465e806d196a5c144948ac927ba0da2036cb21187a17a401794c1197a51d449a892b00be14e40c08e2b101a172c09690bf05f210f40cc403f8bd200bca608cbd00be14e45908c3d030238ac406805125a642e40cc85d7148e5c142e58cb4805f17a40408b2100a21b1c017805f0be617ac2f78cbd148e32d465887110d7219a468e80cd0e9e08f47f8402f8bd2020461e8539005e32f44068e2b00da17a45909475126a4d949a081810b8a00fc1b481e100f6291c25495930f32546c0d38c6880f717e42fd8cb5220232c201fc67128ea24d449585c500a24f14646848111d23a2c6348a412a3616e42888799296232d2017c5e90d7201eca2485e9005e323461e836911de3854634402f80f600fc017853880f7347461e8b21159205e4333843900f631d41b495d3011e288c2f58538811f10e433381792ba6128c51180e7065901ee61e8b21159205e40288c692cb606cc646952f06d2574c511949d226100be59093c506d21404523802f196a17d465883a13015017e02f84ea80db0e4c564405f8cb230f43fe8b21007e5ac4646403f987a2c842f4803f197a3cf41c98ac90ce24f14b2f8b112216015a01fcc3d16420d94a6080510be617ac2f780dd120a07f40948ff2805f17340794007800e00fc0148571005e01ec036887f06ee017a03dc1950fb253d2036c02f0ae200a401f800700da02dca83811700bd01b60ca8051023e01b454a8ce50802042c780406d86060c147f383b70579001e01f8007005215c4017808f0112016c43f806d002e2b14b7f80e106ee01ea036c25110fe007c0ca805b00a24e8c4e4806d030205e41398f0f0d7a1014a88403f811200fc0038251003e016c028880d1e021af4a888e15079100fe00380290ae200bc02d800f032a01441288acd007e011402f8117046e541c30080b701a72214780405f808a022400f8251000e00a42b8802f00b60144770957d101a56ec7808e7d0c3654449938017029222648b198270f6a0b4c442834b173a230201fc089032a01b45668251089e131402d805110fe12b456b811f08ca00fc06983b70802467427480cb1cfa005c0cc860f0c3618740b29199062e257448788ff0986210c780403f92163e4a003c089000e00a42b8802f032a1e4402f819500b6094422e846110fe274c1e883d31baa41ac01f816d002e4e7a02fc08f1c09001e0148571005e065402d805100be0224128801f000e119422e84630a4603f422380b7008a035c00b81990d7a048c2048121282641247804123a37e0c1495c40fd832a00a4128800708ba15c401780bb17de0f143ec91ba81770f441dd86ee800f017c044801f04a200a42b8802f032a016c028887f1c0a274c109804507760f442d39687121205b4230845f0d7a4e7c28b8017000e161c73e8de5024635ba02fc0290ae200bc0ca805f0b76023e22e825080bf2dcc0ca40298ae200bc0ca805b00be52d404480bb01fa059c12882730306023c014830b0ba5060e01785710112007c05d82510312059c02d94b51d1e017ca51804b152206642d7819d17fa5fcc0b68183015a11d497c8e150696599a047c195011e11740c5881303a1062e0c583d3077249320c5d09b0776423a0c4c0bb00b652d42b88089003e3a3c31d85f082cf02ec02d94b50ae2022400f8e8f00a205dc31d848c8177022400f805b296a00bc02f85712b4a094437486eb0e46059c0c185170d7a05dc10788990c760544a8887b10175060e0ca8273083a1ff407f8b3282ef1af429f416780b656949b9802f00be1c8c2b892f902ee380c0b387df250105de0e9936f02920b420b3c05f0fa2380a07ec02f00be15c40b38177172e2de407e4177832a00bc2b8805f0112059c0bb8b3d00b601441e98183086a3efc7e88ff92946600c548816d06321bb455383ad2b3e39da0c1cb3d032a0f4c3ec8f6315221f447e74177967a167c40182f31756179a0b3c02f00be15c40ca825108ba059c3398a9102ee060c1dd8fd90fa23f5a0c1cfe70fa23f920bbcfd30fb2402a0b3c1671fb60ee47f4416787a60f1c7ea4029832a0bc41858028807314ac39b80390ead00a61d9924102ce42245489239005238741dd921102da012ca5a9033033a145c1658b2682cf0f4c90d416588ba118c2cc416387f21f1406c415783063cba0a7d39f1205) (q (ReplayFast.packedGroup 6 0x3c00b982701a5003e022802300b6003c0ca8051046e1804442824f17cd00fe011805b08c24e8c48480170cda01f2014c4d90046016c007805104a200a47809511010218ec6e89551082200fc049867680530e1426c85710046016c036802907ba541c335406d8046065402d86310cd62f8c1e793a3146900a62b88023032a53d41e183810b6e21a41dc917e8047060c0ca825108ba01b40448029004501b6044825108ca11740c1805b09b202b43658097109a18ec327864106823444406829b02ca186c0ec819500b60f741504029811201b401484e280db022422e819509b201b402d8089296a5f0497f837f003e03cc173402389b2008a050c77d0931027e3519746809b425c849830f20d5010639293a08043008400c81888043013424580410042445c1718b3280430104026802126da027c0cc82772b820d5a020c04d091600849b6809f0032003cc01826304ba5694005800d008209cc09d8619098205f41f182fb1eb50136010936d013e006408e800f00a2013405080c73006098c12e989316d60024005800d06fe09cc09d8619190227b479a8127319a043c61b86d0818f00849b6880d00a2008406387930d761b742c2911726da0a9a063c0510042020c050c0a1013e56940108051077a0f34022849e814300840c7404d89c2008605080df045a089c04f8019023a0144a60814300421e4c9c48ed327424c9461b858507f257fc17b87c508360f7406c810d02620d6c3ce402181421ae406f8143298219a41168051169a03b4063800d00421a8c2bd938114261882010c0ed018e028406f80510d72050c5a6804d0c0e0064363859d0c3a0084125816f0d51053e00d878101824d3c0f686a881db028406f80510032047435c866901da027c0a1828f169a026ca60804d0c0e08b400786c7029e0dfcabe87810182066c37a84db1af21aa415f8467081e05a442285e1141259920b4cc55190e107c575414f80a20a3c5a6809b003208b408e838906820cf414887c5108a35e4152848517d9031e05080df00a2027c35c8143169a013406389790b3a154c4f140c78142037c02886b902862d34a60804d0c0e006436386970af6008412585d50ed5008605080df028608549928051009a0084abe80510032047405086b90cd2037c0768227013e066c6bc94370ec2103c1bf80c6828702841168019023a2b140a780dc81db158ca538f98809b027c0508019023a08b4b2b8ac5277a05a40b583dd08362ec402686690d72593c06f8607001e0144363831b0ac62d340b689e3051e10ccaeb81e90c12576419e95e91a7201743788be8814308b40cc80ed014204ee4068019013e0974131800b023a014426e989306fe34440e482e725f2050c35d81808143027c076825d04c60104ad2822d033209cc1138019023a0144050813b0d76062c3728c1113a2077a0c5d5a5296a091c2e2856504c6010412e819931260adc1d284fd1a5a112c0acc17b019636442b5413b851a52d43c98c110caa0adc1bf807b0abe19f401c896b0f8a0bec80440a18032027c12e95a504e604740288ed3182219541bf88cb0f6e204410a85790142314a076c22d033209cc113809f0032047402884ff101a09dc076823701ba4c944c08159160a2abc0bd818b02763b4c15180cf0f6e01c403781b282774c9400c811d00a230dcb8f819d0f961f1409d989b092642f20ced07721160bd485b418ba64a01445c893a1186e5c7c09d9077216e0c3c862413b8f7e42ec76a900f108a01c433c40ed81da3b4c3c7877707f204ec4228c5481db05645828aaf019605ec7b78f5d061e3da2063cbf30222026c23e8477091d027e04f80df018e03b4116819881db027c06f80c70096014448084e502d232ec0cc867103b9031e00c8051013e1cb43948723296a037c374811d01da09cc06e80c68287037413981430ffa02820a1c0dd2cca314cc8284b281db03b400c809f0e5a1ca439194b501be1bac37494a1222e1ec497c8273028606262ac8c5282870f840be896081db0064028809f0e5a1ca439194b501be1bac374811d044e08b4139814301ba528499287b1130203b20a1c09f01be09cc11682270032014439687290e4652d437586e9023a0fac65d80c729424c943d880eda5f2576c0c483f707c21ff418e40c7818e314cc8284f8818f0fac05087fd0af21bd497c40a1964e6064599409f813e1c943c9978101da027c39287932f021ba488b80a1033201441bc8227264a0064375811d0f6630dc1fb40a1813e1e4c392911704ee027c3c986bb0e4a1c7436e989b00a21bc4629409f813e1c8438f8bb1069a089c11680a1018e050a0acc02b144d050e1398019023a112c1d284fd1a5a4fbc618882b04ee314a050c09f0e3e1c845d8834d045a089c13980510032047413b828f08960e9424b84fd27de20ac629409f8dd6006408e81a101ba1ba40ce81430f6206bc116932513022b149cf872b00a2027c0ac818b2b79027e3ef87c50fa225acaac809f25da43148ed8f452b7a14ac05083d503670dfc5d441a18dd206820cec6e900a21cc40ce8019023a014402480dd26a6161c33a87dd02b106be3748019023a063c39881a101ba163c2c386dc834301440cecd79033701445a68f9900321bd40cbc7c50fa217820c7d36d1019062e028959d01da08b43768019023a014435c86692782) (ReplayFast.packedGroup 6 0x21b483e84072175005e00380170d6203fc01a815700ba0f9c0288b9f03c20584bfa83851cee110c5374161a70623549a1842915cd01461f3842d085613e4162938326862a6200bc03502ae0e7c02e83e7166231fc68280510856005c5f28a6b058a032c27c4007806a055c1cf815f00ba007c1f383e5048a02bc0b0800702c62cc463f8d05173607d425d84bf09f2308468487230c29058e01a839f0e1e3c04226932709760d0473b4161a15a0c4c7b3415f806a1ca41228f01020b20ec0824157803e008c0e2848b0939000e001816282ab000c0cb415180063c82059c003016505160018144815f000c057414d8006055a0a4c00307f102ae00180aa828f000c37f414380061bc20a0c00302c104ee00182ea81b3000c06c413580061782098c0030ba104b60018234819f000c0674129800611f204dc0030135049e001828e824b000c2df412380061212090c0030cf9047e0018674823b000c2bc411b800618ca087c0030309041e001836e81fb000c1f640fb8006046a04cc00301310236001808c81e7000ca1a40ed8006386a06fc0031b61034e0018d788193000c46940c780063042062c0032a5d030e00198c88163000c7cc40ad80065eea051c00316a5027600196c6812f000cb2540938006590a044c00328ad021e0018b4c8107000c73d4081800611c203ec00308dd01e600191e480ef000c931407580063caa036c00308d5019600184de8047008c627405580aa2d5c25c8c2680ab12dc25a8ba080a7000cac6405198fe2b942168d04809b5dbc1c181d2806b000c01a804d03522c52026c003006a120c0298124806f047c090402d868e6332015c003006a006408e802d005627dc01b80dd092100de001803500320474016802b00424c9488b8a55006e0d4400180a700ea3cba01bc003006a013451092d500a21edc0618a66805b000c01a80210766006408e837724ce00dc06e9325222e2604797803b051a0dfc02692d5058a0afc8e491f5005a01443db854725b641043e5901b259e1c6c03c92c880a34c9461b944b26c50136001896b0fba1edc2f592ce806f000c7f980cb000600d400c8d2c80671b5c0a886da803b000c042883b0d9601b40398c8b0066013402a8065003a01447cc80370eee21cc35d80c900863f22028c01d010a01b40398c8b0066013402a80652b8e01dca38805118d101de0018076803b000c02a804d0066322c042807d1f32007403bc0df1c5620340b392dc803b000c026803300fa3e64042806d00e6322c02a806505c2007424c8003010a0954c5280771f9101f6001808500da01cc6458033009a0154032867110761b2cae3879300824e8401b853719fa01f42338589123901f613c8e2a80cb000c00e867110763044aff872900ca26b49c4839d08e211ac424861306a607b41d6864f0269019600195ff1822019408889fd013a05540a440658f260e7435d835f00ca5ef202ac04d006601cc0368085062251c46348051010a01cc5c0806d062251c463481a7148e597c65c85d706d901460428b81148e032c607836109763f2a026c06d191619c41c7804d00a20e2c0018de910760d0419f88510c9e192c0838dc909110146042802f19150136001838f006601b4645867110761b2c02686b900a22d34bdb838b07524e2418d8d8b099e07b40f784d50c9e0d0a028c6b91266064403e404d80060e3c019806d191619c4042804d169a0014162805500a203140408e2b24564b7417f8ff68103000c1c78033009a2d34645806d0ce2001402883a700fa02c41c5407d871e0b0c33885c903b50146001824510761b2cab8880d0e5a135c3f982530a1a01440a3404db13a000c0198085009a0c447158ff700ef032c523404d871e01b46458671043201349c2858526ed01361c7806d01f608640198c8b0716000c338883b135a1e4c04c847108d606b413a80870afa076cb9082af059d00ce64580330746000c365883b00da322c03e80b701ae0124a8393f10ce2201406e86bb11ee01dcb7380850102013407e9571101a21cc0cf95111032000c404871f09f60fa4159404d800638ac0cf98a5009a18446f14081800602dca8393f10d9620ec645806d0ce2201406e86bb11ee01dcb73808527124e9cc4e87772eee119ca0a84fb077a0b6c0a083111c564b6203ec0030ce2201406e86bb11ee01dc2d68c5e80ef000cb738237011e074cae88047028e4c0409684d702e2048a039c0031bc101b603682030462322c04280770d760324039407780da322c04280770c7a19a447b829901962b2401785e91862302cbf3407780da080c11886db191501ce09480dd0f263e22036c06d00063784118406d80060a141b4405f81fe341202ec00309b9016e0018ddf1cf235f47438c491c01014e00c815e807703740a68019264a00ec42980dd222e4c940294051835a0a5c0ed403f8006020a011c48b1661007e0018034800f000c7ef92a106264ab2001c183011202b4166801f09b2001c1068023032a016c00195110c760a6caa881770332017a001c0510b66022400f8565059a1364003805b312601dc106802300a2000c5e4916717c601cc05182b5056e2302014d6d327e1003e02e8ef3001e3524776400f855a3b3a003c089000e02242b8802309b219ac01484d90ae2003c011862d0329003e12884d90046016c0288045007e))) (q (ReplayFast.packedGroup 6 0x3c04365951100e620ec03280ad012e18ec327810704665a9401e400b8016002401a8003000a0034993805d0682143c5c881291cfa39dc072845a801b0024780400b801200d4c258f008013000c0028009010e002c11680dd264a260406780190059002e001800500a60026002800901ba000c005822d007d002e00280030012037401f80030012001406e80b1044e002c1ae82d500320084363800f0262003407e823f0dea5a6c64c87450e86004c00d94090daa28b2007cadd0f161efc23f8c1714ba0cec677400d800a0374058838902aa034c15f809b044e006401086c7026204d43e58845011a1b4c0609409091e2cdc6778c27174238bc643400b800a037409380b100320cf41bf834100ca026c14881550f7e1f2c42280d300560234152822917d9002601083b30d8e000c00291170d764c9400480b700165b84bb7878105ce4d3c61b86f300ba0e241468065044e541c11b854701ae09b474b828b0092119c354805b05ba361c1878d6c8017017405b80210766000c0028b91067a0dfc19f803b014e035c0138049029a2adc18782831e723c0c7a28c351d99002600c9325222e000c00280b1042a0d74004833d06fe0cfc29d80a70252048c0188a99141a2fb45ee81fb168d002610a800500321edc0aa80d3065e001410a80b105ca4ecc4b782dd0251000e00287930012002c0109117001a000c3bb804127420b9c13f97812d95000e3c98019000a000c3b88c370f3a0522001d303282a1ecc001400d800a0024005879300ba4c0c00c9325222e0dfca02800d01b2000c3ee87710f6217ac051400da64a4c0ca0280a700820cf40a1800f094d002e0048005006a02b43c98f01038a544499381050c7645e40e685370286017a004c00b006a0024036800d0016005c0708023003d005e562938907590036032800b006a001410387930b22164c006827f03261c9430386cd2ca611e2006c00b00125b9c11b8045009a00d2005c793000a163401091172982064c56297b480131e4c00280b72a0e002436380210b5a09b431a80368013126c02e400580ca005c9c18055045a0014b5e976d03a6574406e802901721aec2ca85f500760502002c055002e4e0cb568273004a00149c180c70a5a62740874005804a019402a801727065ab41398227045a00643638039000a0e2402587930e5214b40ef839d26061aec61b825f0ee60024005800d03e2043474b962a809702bc27e8d2d08960e9435a80cb27de07840bd81a303f220ac4549425038601bc253402580ca0154113822d002e1b1c01c805d000a0e2401287230cbe5b0c3b2873d0e7e097c33786510012002c00681bb26120ba2012c01727060154b568065045a571c0128273003213f469683a5019605ec7b787d11ed9009600b938300aa5ab4032822d2b8e017443682730032089c01c824502e6012c3f983e52d965b24012840f02d6108403e8e8f09fa34b422583a50eea032c2898c3107de042a02ac055000e018401a8f01264e01441a0805c80c301b401a405583a600d411b8047048a013604c8f00807300840ab402d89fa00b403883a4805b149c66c4017802e0dfc02e4017805a005c01c8007009a0146044806d10760492026c0171e0100e60238017005a0914083883b1e01005e01686c70042006412a8253090e019402e8227000a0b1401c85a703a6574406e806d012e07bc99283e508f2240c15187b7002d00e6010805d05860b14032822704a600e40888e6500f61e4c028804d017a088a028c02100ca089c01c82530222017416282c31cca01ec3c98005005a121c00c86c7048a1b54a2985b100d24ecc05e86f30df6208c03040398042017415b82c3058a0194113822d005a121c00c80390f26159435d9325073a30dcae3806d07ca1cd49de827312ca091c02885c5091e34b42258159074900e6010805d05860b140028065044e08b4016848704a6095400c86c7048a00e436a86d300aa01b404e8735023a042a02ac781029e01549c6938f0b021df43a1801310e606ec34c405580aa170c28f852109b61b0202ac0550fa21efc16e904c80ab01543e29009209e4b8c3418f4480ab0b7482540398032013464c878102ba0ed401c404d81561f5c3ee812080735304b6a854d00321edc5269905017500b614680350d8e0084032805d04aa094c1a88005058a0b0c15b804d005a432cb4d93e10b8e030435d86d3320a5b540ae80bb0a9a2932016c04d006a0064032822700ba00e40888e6500f61e4c02a806909e600b43ee80aa80f71aec58885eb0ab619a4ab04055803200ac03487d70fa200b407d4039809a00d400c8055015e027403487b71cca08542858039005603b40a8878b0166286408c813a807313cc3e8882f00720bec2298fab1eae3b047fd83330a563002034c07b005604843e2900905f648fa02ac035003201941138793073a30dc03482dd00aa1e7458a8a3f01963d62034c2dd208e1f14822405181be014427c80eb1ea501460a382fb01261a2c0349230809b0174002803500ca089c363804d0b4e02d406e86bb00a2023a00bc0ff028a1f1400b40ff803203ac42986790b561d3c247811a80a300d435d80190d8e11e408a8ea1186e0b743ce8017828a1f448274007806a001c0398f00800f00d40ab839f089a0714003815702be017400f83e5002e0bec18981f52112) (q (ReplayFast.packedGroup 6 0xcc2ec8009008e0074331800100b600d402280110042442c024804b0f7e0d62008c085006a06f477884c90056005449a98111e7a4d9401892c5003500360038009003e0214000805b002e0074001800d006e205c023801f010a5c1401081a30cc6002c01a8605004e54dc2668048801b001c0048047003e0214000805b2e0a00840d18017003a000c5ba800b1e7a18f401a801b004e0124b0680312f0e03bc00640078002016c3378b750002016cc2e801f010a000402d801d000610f4003801f008e021401081e1001600d4618882b027d001e00f808501a200ca000c013264a007c0428033019a010c009866f002200040238007006e069c0f081172b02177c02487af0bde1464995957501c659cc2aa8205200222cc45b8925111e15dc3e1812e8027004400f8085000e00dc000804703c2007400b83a10092004c019965f003655140268f648027004400f80850002001c01b8047003a005c1d080490f5e1d3c2f286630d7605e42f594dd0c72192c28895110036044c3028e9b0b6a23da008c01f010a001c01b8001008e045c00e8011002e0e8402b80490d7617ac0164011803e001c0008117264a015a003c01f000e004c00c808500622524008401980260004023801f010a001c01880e503c2045c00180490bde0064010803929ca52b49b588b3006600d445396ea803302140189471003618ac00840138002011c00f8085000e00c400180171b460084a38801b0c5604ac01990f10091001e0008007002660440244013802e007c0428047022e00742d080e700320152003c01f010a000402381170006008c02485d7000e52b42fa803906d6362c009801a80471ebc04f977c800f007c042864d0065000600f80850006016400380370122006c3118021000214c4b978049001a175c1bd806f004a010c1ba40018012007c042800100234c940194001803e02140188003000e00dc048801b001219bc2ef8949009200a42f7869d0002610499440078012045c00f83ff000e0884a5295ed005e00440114007803e021401081a507fe007400a80090cde045c02c93250066033401d80350c0a54dc44e80f5113619fc0f184ef06fa006c288884b19fe001c6e686d32ce65ca41ec403b80124c9435c8dcd003e021401081a507fe007400a8009022e000c02c801b03c64c94019889d11ee1ae4a6097270092252401880bf0a5d00be1ff80090cde007c042800300b208840d5885b318203dc006804f00ce00ec0178030803f13d400f4011b04600fc0c6818700b20044080810301b606ac11081e68047021401182210356014c02081d71b12025400e805d2a5601440428023044206acc60800d0cde00f40668d3d2de23dd4133805f00623e1408485cd0091017e2a287511f0d01760d88644809b113c026400180023a34229808280b707ac02d402f84ce01e2005c6b929a6002a001c003005d015e0018056809f000c027405b8006291a02cc00303e5015600184ec80a7000c20c405180060fd2026c00307e5012e00185148093000c29c404780060da2022c0030781010e0018a228083000c68f403f800605d201ec003169d00ee001838c8073000c1184037800631a201ac003197900ce0018cb48063000c607402d800607fa015c003159232f43dd8cb88053207c0db94b6804f17cc35d855b043a4ddc31c85bd01c604dca7285970ebe22ca012d3250011007600185e88033362c3aa800c8013000c27a8b21000613d400280171986007452380090a620d3c29c8ac902fe2464490892b10f6071c63496a1293e038caf34009800613d400b8005003a291c2f28cc30cc61d3c00481e30086303c012822115920cc40388539004e17ac02c8018804f000c0388a23196a033422c96af197a222c44688a7121a07e4b9b8534804b000c27a8c0f002e001400e8043148e330c3a7802f03e61b2cc78936d18d223dc0128539043a32d422c83c1159219c40d594493112608c284868d084a018c006876504010096001879f01d20d643408cb52bda2b2200ec0031986089443a97070dc64db429c8cb5181e23dc3cf8358803301d479984511e3500260138025003a0064042801716621b644fa8657000602149e28a81018a0e44004889b114223ac48f802915fe14c40bf8538805310fc2054027803a218c00c402584f60076001801d148e323436c8022803b007400d4023800603c465f402180062b2200ec01d003f000c590401d8006045c00e401b8006323200cc0851665005e0e080031961002e00186690d724db411880a91a86002a00ac0030115004e0018377071e120c03b400f800613aa006c0030149002e33486b929824db4019815b019100260d29440800f4c9c05080c2800b322c001c005006a002c0068007000601741c180510011003600180f3001a5b840028035264e3c02006c0051e02001401a800b008e091404c8cc1107602043508003012e03e400a806d000a00d40019511264e35ec09e83211bb9002e0028035000601741c28383001220eca8893271e7a2314056863b0c9e192c40e800b0266052c0a98139010201ac35281ed0c025b3406a804900fe152c193811e8017000c1c18005006a002c0438081012e1e4c3b8807f0d4a17b41cc400b80060e0c68893510ac2056c2f68793007d002678080058b82000e0028003001200d40058087025a) (ReplayFast.packedGroup 1 0xf000a001c004800100b6007c0428003001a1404005400d803e02140038017001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37814 : (runProg 6 (evenMask 217) (s37814,get4 s37814 0) p37814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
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
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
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
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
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
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h22 h56 h62 h64 h78 h92 h95 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37814 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2970,Z7024,(R u1 Z3 1)⟩,⟨(R Z697 u16 16),(R (R Z4782 u62 62) u126 126),(R Z7568 u92 92),(R Z697 u16 16)⟩,⟨Z1361,Z5533,Z1361,Z1361⟩,⟨(R Z2100 u120 120),Z6366,(R Z2100 u120 120),(R Z2100 u120 120)⟩⟩,⟨⟨Z167,Z3357,Z7216,Z167⟩,⟨Z982,(R (R (R Z4919 u62 62) u78 78) u126 126),Z7683,Z982⟩,⟨Z1525,Z5701,Z1525,Z1525⟩,⟨(R u45 Z2306 45),Z6584,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z340,Z3609,(R Z7325 u16 16),Z340⟩,⟨(R u22 Z1106 22),(R Z5115 u78 78),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1773,(R (R (R Z5860 u62 62) u124 124) u126 126),Z1773,Z1773⟩,⟨(R u113 Z2518 113),Z6801,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z478,Z3868,(R Z7413 u92 92),Z478⟩,⟨Z1233,(R (R Z5275 u62 62) u126 126),Z1233,Z1233⟩,⟨Z1976,(R Z6140 u95 95),Z1976,Z1976⟩,⟨(R u113 Z2726 113),(R (R Z6924 u16 16) u95 95),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u107 Z3045 107),Z7073,(R u65 Z31 65)⟩,⟨Z810,Z4825,Z7598,Z810⟩,⟨Z1417,(R (R Z5579 u62 62) u126 126),Z1417,Z1417⟩,⟨Z2203,(R Z6420 u95 95),Z2203,Z2203⟩⟩,⟨⟨Z189,Z3436,Z7242,Z189⟩,⟨Z999,(R (R Z4977 u62 62) u126 126),(R (R Z7733 u92 92) u95 95),Z999⟩,⟨Z1576,(R (R Z5741 u62 62) u126 126),Z1576,Z1576⟩,⟨(R u109 Z2324 109),Z6662,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z360,Z3660,(R (R Z7343 u16 16) u92 92),Z360⟩,⟨Z1154,(R (R (R Z5155 u62 62) u78 78) u126 126),Z1154,Z1154⟩,⟨(R u107 Z1828 107),Z5982,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),(R Z6842 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z512,(R (R Z4248 u62 62) u126 126),(R Z7434 u92 92),Z512⟩,⟨Z1283,(R (R Z5312 u62 62) u126 126),Z1283,Z1283⟩,⟨Z1996,(R Z6234 u16 16),Z1996,Z1996⟩,⟨Z2807,Z6942,Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3153 u126 126),Z7141,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4858,Z7628,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1433,(R (R Z5623 u62 62) u126 126),Z1433,Z1433⟩,⟨(R u107 Z2233 107),(R Z6462 u95 95),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3493,Z7283,(R u65 Z237 65)⟩,⟨Z1025,(R Z5009 u124 124),(R Z7772 u95 95),Z1025⟩,⟨Z1592,Z5782,Z1592,Z1592⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6727,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z386,Z3716,(R (R Z7362 u16 16) u95 95),Z386⟩,⟨Z1178,Z5199,Z1178,Z1178⟩,⟨Z1879,Z6042,Z1879,Z1879⟩,⟨(R u113 Z2605 113),Z6872,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4584 u62 62) u126 126),(R Z7453 u95 95),(R Z586 u16 16)⟩,⟨Z1314,Z5372,Z1314,Z1314⟩,⟨Z2047,(R Z6274 u16 16),Z2047,Z2047⟩,⟨(R u56 Z2843 56),Z6968,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u64 (R u56 Z3282 56) 64),(R Z7183 u16 16),(R u65 Z125 65)⟩,⟨Z933,Z4884,Z7653,Z933⟩,⟨Z1499,Z5662,Z1499,Z1499⟩,⟨(R u43 Z2249 43),(R Z6536 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3555,(R Z7305 u16 16),(R (R Z299 u78 78) u86 86)⟩,⟨Z1083,Z5046,(R Z7808 u95 95),Z1083⟩,⟨(R (R Z1675 u95 95) u128 128),(R Z5820 u124 124),(R (R Z1675 u95 95) u128 128),(R (R Z1675 u95 95) u128 128)⟩,⟨(R u49 Z2490 49),(R Z6773 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z402,Z3793,(R Z7383 u16 16),Z402⟩,⟨(R u22 Z1204 22),Z5240,(R u22 Z1204 22),(R u22 Z1204 22)⟩,⟨(R u109 Z1931 109),Z6086,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2677 u120 120),Z6904,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4733 u78 78),Z7497,(R u45 Z622 45)⟩,⟨Z1339,(R Z5405 u124 124),Z1339,Z1339⟩,⟨(R u56 Z2066 56),Z6316,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2859 56),(R Z6994 u92 92),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z2993 u124 124) u126 126),Z7031,(R u65 Z19 65)⟩,⟨(R Z748 u16 16),Z4792,Z7573,(R Z748 u16 16)⟩,⟨Z1371,(R (R Z5540 u62 62) u126 126),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6382,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z176,Z3392,Z7223,Z176⟩,⟨Z986,(R Z4934 u124 124),(R Z7694 u92 92),Z986⟩,⟨(R u22 Z1533 22),Z5710,(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨(R u45 Z2312 45),Z6592,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z346,Z3617,(R Z7329 u16 16),Z346⟩,⟨(R u22 Z1110 22),(R Z5129 u78 78),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1779,(R (R Z5868 u62 62) u126 126),Z1779,Z1779⟩,⟨(R u49 Z2523 49),Z6812,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z489,(R (R Z4044 u62 62) u126 126),Z7418,Z489⟩,⟨(R (R Z1250 u86 86) u120 120),Z5284,(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨Z1983,Z6156,Z1983,Z1983⟩,⟨(R u56 (R u22 Z2747 22) 56),(R Z6928 u16 16),(R u56 (R u22 Z2747 22) 56),(R u56 (R u22 Z2747 22) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 Z3063 64),(R Z7097 u92 92),(R u1 Z36 1)⟩,⟨Z820,Z4839,Z7602,Z820⟩,⟨Z1421,Z5587,Z1421,Z1421⟩,⟨(R u43 Z2212 43),Z6430,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z193,Z3454,(R (R Z7249 u92 92) u95 95),Z193⟩,⟨Z1003,Z4984,(R Z7738 u92 92),Z1003⟩,⟨Z1580,(R (R (R Z5750 u62 62) u124 124) u126 126),Z1580,Z1580⟩,⟨(R u109 Z2328 109),Z6682,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z369,Z3677,(R Z7347 u16 16),Z369⟩,⟨Z1160,(R (R (R Z5170 u62 62) u78 78) u126 126),Z1160,Z1160⟩,⟨Z1850,Z5994,Z1850,Z1850⟩,⟨(R u113 Z2555 113),(R Z6846 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4462 u62 62) u126 126),Z7438,(R u107 Z542 107)⟩,⟨Z1301,Z5343,Z1301,Z1301⟩,⟨Z2020,(R Z6242 u16 16),Z2020,Z2020⟩,⟨Z2830,Z6950,Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3258 u128 128),Z7161,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4867,Z7639,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1437,(R Z5640 u124 124),Z1437,Z1437⟩,⟨(R u107 Z2237 107),Z6478,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z251,Z3500,(R Z7293 u16 16),Z251⟩,⟨Z1034,(R (R Z5019 u62 62) u126 126),Z7778,Z1034⟩,⟨Z1627,Z5791,Z1627,Z1627⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6741,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z390,Z3733,(R Z7366 u16 16),Z390⟩,⟨Z1186,Z5207,Z1186,Z1186⟩,⟨Z1884,Z6050,Z1884,Z1884⟩,⟨(R u113 Z2616 113),Z6887,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4628,Z7457,(R Z591 u16 16)⟩,⟨Z1318,Z5382,Z1318,Z1318⟩,⟨Z2051,(R Z6284 u16 16),Z2051,Z2051⟩,⟨(R u56 Z2847 56),Z6973,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3318,Z7189,(R u65 Z130 65)⟩,⟨Z957,(R (R Z4892 u62 62) u126 126),Z7657,Z957⟩,⟨Z1510,(R (R Z5670 u62 62) u126 126),Z1510,Z1510⟩,⟨(R u107 Z2269 107),(R Z6550 u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z310,Z3569,(R (R Z7310 u16 16) u92 92),Z310⟩,⟨(R Z1093 u86 86),(R Z5055 u124 124),Z7819,(R Z1093 u86 86)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5830 u62 62) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),Z6780,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3800,(R Z7390 u16 16),(R u65 Z434 65)⟩,⟨Z1209,Z5251,Z1209,Z1209⟩,⟨Z1950,(R Z6106 u16 16),Z1950,Z1950⟩,⟨Z2681,Z6908,Z2681,Z2681⟩⟩,⟨⟨(R u109 Z659 109),Z4744,(R Z7522 u92 92),(R u109 Z659 109)⟩,⟨Z1343,(R (R (R Z5415 u62 62) u124 124) u126 126),Z1343,Z1343⟩,⟨Z2076,Z6332,Z2076,Z2076⟩,⟨(R u113 Z2924 113),(R Z6999 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2997 u126 126),(R Z7053 u16 16),(R u65 Z23 65)⟩,⟨Z755,Z4814,Z7584,Z755⟩,⟨(R (R Z1408 u92 92) u95 95),Z5550,(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨Z2175,Z6394,Z2175,Z2175⟩⟩,⟨⟨Z180,Z3399,(R Z7228 u92 92),Z180⟩,⟨Z991,Z4942,Z7701,Z991⟩,⟨(R (R Z1566 u78 78) u86 86),(R (R Z5723 u62 62) u126 126),(R (R Z1566 u78 78) u86 86),(R (R Z1566 u78 78) u86 86)⟩,⟨(R u109 Z2316 109),(R Z6612 u95 95),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z350,Z3633,(R Z7334 u16 16),Z350⟩,⟨(R u22 Z1114 22),(R Z5140 u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1784,Z5960,Z1784,Z1784⟩,⟨(R u49 Z2527 49),Z6820,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z501,(R (R Z4114 u62 62) u126 126),Z7423,Z501⟩,⟨Z1254,(R Z5295 u124 124),Z1254,Z1254⟩,⟨Z1988,Z6182,Z1988,Z1988⟩,⟨(R (R Z2783 u86 86) u120 120),Z6933,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3076,(R Z7128 u92 92),(R u1 Z40 1)⟩,⟨(R Z824 u78 78),(R (R Z4847 u62 62) u126 126),(R Z7609 u95 95),(R Z824 u78 78)⟩,⟨Z1425,(R Z5595 u124 124),Z1425,Z1425⟩,⟨(R u43 Z2223 43),Z6438,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R u1 Z206 1),Z3460,(R Z7257 u95 95),(R u1 Z206 1)⟩,⟨Z1007,Z4992,(R Z7750 u92 92),Z1007⟩,⟨Z1584,(R (R Z5759 u62 62) u126 126),Z1584,Z1584⟩,⟨(R u45 Z2333 45),Z6714,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z378 u16 16),Z3684,(R (R Z7353 u16 16) u92 92),(R Z378 u16 16)⟩,⟨Z1164,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1164,Z1164⟩,⟨Z1859,Z6008,Z1859,Z1859⟩,⟨Z2574,Z6853,Z2574,Z2574⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4508 u62 62) u126 126),Z7442,(R u107 Z551 107)⟩,⟨Z1306,Z5352,Z1306,Z1306⟩,⟨Z2029,(R (R Z6256 u16 16) u92 92),Z2029,Z2029⟩,⟨(R Z2834 u120 120),Z6960,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩,⟨⟨⟨Z87,(R Z3263 u95 95),(R Z7173 u16 16),Z87⟩,⟨Z907,(R Z4873 u124 124),(R (R Z7644 u92 92) u95 95),Z907⟩,⟨Z1467,Z5646,Z1467,Z1467⟩,⟨(R u107 Z2241 107),Z6498,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u22 Z267 22),Z3506,(R (R Z7297 u16 16) u92 92),(R u22 Z267 22)⟩,⟨(R Z1040 u92 92),(R (R Z5027 u62 62) u126 126),Z7784,(R Z1040 u92 92)⟩,⟨Z1636,(R (R Z5800 u62 62) u126 126),Z1636,Z1636⟩,⟨(R Z2457 u16 16),Z6746,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z394,Z3759,(R (R Z7371 u16 16) u95 95),Z394⟩,⟨(R Z1195 u95 95),Z5225,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z1888,(R Z6064 u92 92),Z1888,Z1888⟩,⟨(R u56 Z2646 56),Z6892,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z602,(R (R Z4668 u62 62) u126 126),Z7475,Z602⟩,⟨Z1322,(R (R Z5388 u62 62) u126 126),Z1322,Z1322⟩,⟨Z2056,Z6300,Z2056,Z2056⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6978,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩⟩,⟨⟨⟨Z159,Z3324,Z7193,Z159⟩,⟨Z962,(R Z4902 u124 124),Z7673,Z962⟩,⟨(R Z1516 u95 95),Z5679,(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R u107 Z2275 107),(R Z6560 u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z329,Z3581,(R Z7315 u16 16),Z329⟩,⟨(R u22 Z1098 22),(R (R Z5070 u78 78) u124 124),Z7834,(R u22 Z1098 22)⟩,⟨Z1742,(R Z5840 u124 124),Z1742,Z1742⟩,⟨(R u113 Z2510 113),Z6787,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z455,Z3843,Z7399,Z455⟩,⟨(R u56 (R u22 Z1214 22) 56),Z5257,(R u56 (R u22 Z1214 22) 56),(R u56 (R u22 Z1214 22) 56)⟩,⟨Z1964,Z6116,Z1964,Z1964⟩,⟨(R u113 Z2708 113),Z6915,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4758 u78 78),Z7533,(R Z665 u78 78)⟩,⟨Z1353,(R Z5518 u124 124),Z1353,Z1353⟩,⟨Z2082,Z6340,Z2082,Z2082⟩,⟨(R u113 Z2937 113),Z7004,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u107 Z3037 107),(R Z7059 u16 16),(R u65 Z27 65)⟩,⟨(R Z775 u95 95),Z4818,(R Z7592 u92 92),(R Z775 u95 95)⟩,⟨(R Z1412 u95 95),(R Z5569 u124 124),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨Z2198,(R Z6412 u92 92),Z2198,Z2198⟩⟩,⟨⟨Z185,Z3420,Z7235,Z185⟩,⟨Z995,(R (R Z4950 u62 62) u126 126),Z7723,Z995⟩,⟨(R (R (R Z1571 u78 78) u86 86) u126 126),(R Z5735 u124 124),(R (R (R Z1571 u78 78) u86 86) u126 126),(R (R (R Z1571 u78 78) u86 86) u126 126)⟩,⟨(R u109 Z2320 109),Z6638,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z354,Z3652,(R Z7338 u16 16),Z354⟩,⟨Z1150,(R Z5149 u78 78),Z1150,Z1150⟩,⟨(R u107 Z1815 107),Z5972,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),Z6826,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z508 u78 78),(R (R (R Z4184 u62 62) u78 78) u126 126),Z7427,(R Z508 u78 78)⟩,⟨Z1275,(R (R Z5301 u62 62) u126 126),Z1275,Z1275⟩,⟨Z1992,Z6206,Z1992,Z1992⟩,⟨Z2787,Z6937,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u109 Z3145 109),(R Z7137 u95 95),(R u1 Z44 1)⟩,⟨Z828,Z4851,Z7623,Z828⟩,⟨Z1429,Z5608,Z1429,Z1429⟩,⟨(R u107 Z2228 107),Z6452,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u65 Z227 65),Z3465,Z7263,(R u65 Z227 65)⟩,⟨Z1018,(R Z4999 u124 124),(R Z7764 u92 92),Z1018⟩,⟨Z1588,(R (R Z5772 u62 62) u126 126),Z1588,Z1588⟩,⟨(R u109 Z2356 109),(R Z6721 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z382,Z3710,(R (R Z7357 u16 16) u92 92),Z382⟩,⟨Z1168,Z5194,Z1168,Z1168⟩,⟨Z1870,Z6032,Z1870,Z1870⟩,⟨(R u49 Z2588 49),Z6865,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4548 u62 62) u126 126),(R Z7448 u92 92),(R u107 Z558 107)⟩,⟨Z1310,(R Z5360 u124 124),Z1310,Z1310⟩,⟨Z2041,(R (R Z6264 u16 16) u95 95),Z2041,Z2041⟩,⟨(R Z2838 u120 120),Z6964,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u64 (R u56 Z3272 56) 64),(R (R Z7178 u16 16) u92 92),(R u65 Z115 65)⟩,⟨Z929,Z4878,(R Z7648 u92 92),Z929⟩,⟨Z1489,Z5657,Z1489,Z1489⟩,⟨(R u43 Z2245 43),Z6520,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨(R Z295 u78 78),Z3531,(R Z7301 u16 16),(R Z295 u78 78)⟩,⟨(R u22 Z1046 22),(R (R Z5040 u62 62) u126 126),Z7789,(R u22 Z1046 22)⟩,⟨Z1665,(R (R (R Z5814 u62 62) u124 124) u126 126),Z1665,Z1665⟩,⟨Z2483,(R Z6766 u16 16),Z2483,Z2483⟩⟩,⟨⟨Z398,Z3764,(R Z7377 u16 16),Z398⟩,⟨(R Z1199 u95 95),Z5234,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u45 Z1899 45),(R Z6072 u95 95),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2664,Z6898,Z2664,Z2664⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4704 u62 62) u126 126),Z7481,(R Z614 u92 92)⟩,⟨Z1326,Z5396,Z1326,Z1326⟩,⟨(R u56 Z2061 56),Z6308,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6988,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩⟩,⟨⟨⟨Z163,Z3328,Z7200,Z163⟩,⟨Z970,(R Z4910 u78 78),Z7678,Z970⟩,⟨Z1520,Z5692,Z1520,Z1520⟩,⟨(R u45 Z2299 45),Z6574,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z333,Z3591,(R Z7321 u16 16),Z333⟩,⟨(R u22 Z1102 22),(R Z5076 u78 78),Z7846,(R u22 Z1102 22)⟩,⟨Z1768,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1768,Z1768⟩,⟨(R u113 Z2514 113),Z6794,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z471,Z3849,Z7406,Z471⟩,⟨Z1218,(R Z5265 u124 124),Z1218,Z1218⟩,⟨Z1969,(R Z6130 u92 92),Z1969,Z1969⟩,⟨(R u113 Z2718 113),(R Z6920 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z693 u16 16),Z4770,Z7547,(R Z693 u16 16)⟩,⟨(R Z1357 u92 92),(R Z5529 u124 124),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2090,Z6352,Z2090,Z2090⟩,⟨Z2950,(R Z7012 u95 95),Z2950,Z2950⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2971 u62 62),Z7027,(R u1 Z5 1)⟩,⟨Z724,Z4783,Z7569,Z724⟩,⟨Z1362,Z5535,Z1362,Z1362⟩,⟨(R Z2101 u120 120),Z6368,(R Z2101 u120 120),(R Z2101 u120 120)⟩⟩,⟨⟨Z172,Z3359,(R Z7217 u92 92),Z172⟩,⟨Z983,(R Z4920 u78 78),(R Z7688 u92 92),Z983⟩,⟨(R u22 Z1527 22),(R (R (R Z5705 u62 62) u124 124) u126 126),(R u22 Z1527 22),(R u22 Z1527 22)⟩,⟨(R u45 Z2308 45),Z6586,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z341,Z3613,(R Z7326 u16 16),Z341⟩,⟨(R u22 Z1107 22),(R (R Z5124 u78 78) u124 124),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1774,(R (R Z5862 u62 62) u126 126),Z1774,Z1774⟩,⟨(R u113 Z2519 113),Z6802,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z483,Z3875,Z7414,Z483⟩,⟨Z1235,Z5276,Z1235,Z1235⟩,⟨Z1979,Z6148,Z1979,Z1979⟩,⟨Z2731,(R Z6925 u16 16),Z2731,Z2731⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3047 u124 124),Z7078,(R u65 Z32 65)⟩,⟨Z811,(R Z4835 u124 124),Z7599,Z811⟩,⟨Z1418,Z5580,Z1418,Z1418⟩,⟨Z2204,Z6422,Z2204,Z2204⟩⟩,⟨⟨Z190,Z3439,Z7244,Z190⟩,⟨Z1000,Z4979,(R Z7735 u92 92),Z1000⟩,⟨Z1577,(R Z5744 u124 124),Z1577,Z1577⟩,⟨(R u109 Z2325 109),Z6664,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z363,Z3671,(R Z7344 u16 16),Z363⟩,⟨Z1155,(R Z5156 u78 78),Z1155,Z1155⟩,⟨Z1833,Z5986,Z1833,Z1833⟩,⟨(R u113 Z2552 113),(R Z6843 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4306 u62 62) u126 126),Z7435,(R u43 Z519 43)⟩,⟨Z1284,Z5328,Z1284,Z1284⟩,⟨Z2006,(R Z6236 u16 16),Z2006,Z2006⟩,⟨Z2827,Z6943,Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3211,Z7142,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4860,(R Z7633 u92 92),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1434,(R Z5629 u124 124),Z1434,Z1434⟩,⟨(R u107 Z2234 107),Z6466,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3495,Z7284,(R u65 Z239 65)⟩,⟨Z1027,(R (R Z5010 u62 62) u126 126),(R Z7773 u95 95),Z1027⟩,⟨Z1594,(R (R (R Z5786 u62 62) u124 124) u126 126),Z1594,Z1594⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6731,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z387,Z3719,(R Z7363 u16 16),Z387⟩,⟨Z1180,Z5201,Z1180,Z1180⟩,⟨Z1880,Z6044,Z1880,Z1880⟩,⟨(R u113 Z2612 113),Z6874,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4590,Z7454,(R Z587 u16 16)⟩,⟨Z1315,(R Z5379 u124 124),Z1315,Z1315⟩,⟨Z2048,(R Z6278 u16 16),Z2048,Z2048⟩,⟨(R u56 Z2844 56),Z6969,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 Z3283 64),(R Z7184 u16 16),(R u65 Z126 65)⟩,⟨(R Z934 u86 86),(R Z4886 u124 124),Z7654,(R Z934 u86 86)⟩,⟨Z1500,Z5665,Z1500,Z1500⟩,⟨(R u43 Z2250 43),(R (R Z6538 u92 92) u95 95),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z300,Z3559,(R Z7307 u16 16),Z300⟩,⟨(R Z1089 u86 86),(R Z5048 u124 124),(R Z7812 u95 95),(R Z1089 u86 86)⟩,⟨(R (R (R Z1676 u92 92) u95 95) u128 128),(R (R Z5821 u62 62) u126 126),(R (R (R Z1676 u92 92) u95 95) u128 128),(R (R (R Z1676 u92 92) u95 95) u128 128)⟩,⟨(R u49 Z2493 49),(R Z6774 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z404,Z3794,(R Z7384 u16 16),Z404⟩,⟨(R u56 (R u22 Z1205 22) 56),(R (R Z5245 u62 62) u126 126),(R u56 (R u22 Z1205 22) 56),(R u56 (R u22 Z1205 22) 56)⟩,⟨Z1939,Z6088,Z1939,Z1939⟩,⟨(R Z2678 u124 124),Z6905,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u45 Z628 45),Z4737,(R Z7502 u92 92),(R u45 Z628 45)⟩,⟨Z1340,(R Z5409 u124 124),Z1340,Z1340⟩,⟨Z2067,(R Z6320 u95 95),Z2067,Z2067⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z6995 u92 92),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z2994 u124 124) u126 126),Z7032,(R u65 Z20 65)⟩,⟨(R Z749 u16 16),(R Z4796 u124 124),Z7574,(R Z749 u16 16)⟩,⟨Z1383,Z5541,Z1383,Z1383⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6386,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z177,Z3393,Z7224,Z177⟩,⟨Z988,(R (R Z4935 u62 62) u126 126),(R Z7695 u92 92),Z988⟩,⟨(R u22 Z1536 22),Z5712,(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u109 Z2313 109),Z6594,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z347,Z3618,(R Z7330 u16 16),Z347⟩,⟨(R u22 Z1111 22),(R Z5130 u78 78),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1780,(R (R (R Z5872 u62 62) u124 124) u126 126),Z1780,Z1780⟩,⟨(R u49 Z2524 49),Z6813,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z495,Z4076,Z7419,Z495⟩,⟨(R (R Z1251 u86 86) u120 120),(R Z5289 u124 124),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨Z1984,Z6160,Z1984,Z1984⟩,⟨(R u56 (R u22 Z2750 22) 56),(R Z6929 u16 16),(R u56 (R u22 Z2750 22) 56),(R u56 (R u22 Z2750 22) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 Z3065 64),Z7098,(R u1 Z37 1)⟩,⟨Z821,Z4840,Z7603,Z821⟩,⟨Z1422,Z5588,Z1422,Z1422⟩,⟨(R u43 Z2213 43),Z6432,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z194,Z3455,(R Z7251 u92 92),Z194⟩,⟨Z1004,Z4985,(R Z7739 u92 92),Z1004⟩,⟨Z1581,(R (R Z5752 u62 62) u126 126),Z1581,Z1581⟩,⟨Z2329,Z6690,Z2329,Z2329⟩⟩,⟨⟨Z372,Z3680,(R Z7348 u16 16),Z372⟩,⟨Z1161,(R (R Z5175 u78 78) u124 124),Z1161,Z1161⟩,⟨Z1853,Z5996,Z1853,Z1853⟩,⟨(R u113 Z2556 113),Z6850,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4464 u62 62) u126 126),Z7439,(R u107 Z545 107)⟩,⟨Z1302,Z5346,Z1302,Z1302⟩,⟨Z2021,(R Z6244 u16 16),Z2021,Z2021⟩,⟨Z2831,Z6955,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3260 u95 95) u128 128),Z7163,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4868,Z7640,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1438,(R (R Z5641 u62 62) u126 126),Z1438,Z1438⟩,⟨(R u107 Z2238 107),Z6482,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R u22 Z261 22),Z3501,(R Z7294 u16 16),(R u22 Z261 22)⟩,⟨(R Z1036 u92 92),Z5021,Z7779,(R Z1036 u92 92)⟩,⟨Z1630,(R Z5793 u124 124),Z1630,Z1630⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6742,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z391,Z3735,(R Z7367 u16 16),Z391⟩,⟨Z1187,Z5222,Z1187,Z1187⟩,⟨Z1885,Z6054,Z1885,Z1885⟩,⟨(R u113 Z2617 113),Z6888,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z592,(R (R Z4644 u62 62) u126 126),Z7458,Z592⟩,⟨Z1319,Z5383,Z1319,Z1319⟩,⟨(R u56 Z2052 56),(R Z6286 u16 16),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z6974 u95 95),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩⟩,⟨⟨⟨Z139,Z3319,Z7190,Z139⟩,⟨Z958,(R (R Z4896 u62 62) u126 126),Z7658,Z958⟩,⟨(R Z1513 u95 95),Z5671,(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R u107 Z2270 107),(R Z6552 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z320,Z3572,(R Z7311 u16 16),Z320⟩,⟨Z1094,(R (R Z5056 u62 62) u126 126),Z7823,Z1094⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5835 u62 62) u124 124) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),Z6782,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3823,(R Z7392 u16 16),(R u65 Z437 65)⟩,⟨(R u56 Z1210 56),Z5253,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1955,(R Z6108 u16 16),Z1955,Z1955⟩,⟨(R u49 Z2682 49),Z6910,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4748 u124 124),(R Z7526 u92 92),(R u109 Z660 109)⟩,⟨Z1350,(R Z5416 u124 124),Z1350,Z1350⟩,⟨Z2077,Z6334,Z2077,Z2077⟩,⟨(R u113 Z2928 113),(R Z7001 u95 95),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z2998 u124 124) u126 126),(R Z7054 u16 16),(R u65 Z24 65)⟩,⟨Z772,Z4815,Z7586,Z772⟩,⟨(R (R Z1409 u92 92) u95 95),Z5551,(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨Z2176,Z6402,Z2176,Z2176⟩⟩,⟨⟨Z181,Z3412,Z7229,Z181⟩,⟨Z992,Z4943,Z7702,Z992⟩,⟨(R (R Z1568 u78 78) u126 126),Z5724,(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u109 Z2317 109),(R Z6614 u95 95),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z351,Z3637,(R (R Z7335 u16 16) u95 95),Z351⟩,⟨(R u22 Z1115 22),(R (R Z5145 u78 78) u124 124),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u43 Z1789 43),Z5962,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),Z6823,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z505,(R (R Z4116 u62 62) u126 126),(R Z7424 u92 92),Z505⟩,⟨Z1255,(R (R Z5296 u62 62) u126 126),Z1255,Z1255⟩,⟨Z1989,Z6186,Z1989,Z1989⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),Z6934,(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3105,(R Z7131 u92 92),(R u1 Z41 1)⟩,⟨(R Z825 u78 78),Z4848,(R Z7610 u95 95),(R Z825 u78 78)⟩,⟨Z1426,(R (R Z5596 u62 62) u126 126),Z1426,Z1426⟩,⟨(R u43 Z2225 43),Z6440,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R u65 Z221 65),Z3462,Z7258,(R u65 Z221 65)⟩,⟨Z1008,Z4993,(R Z7759 u92 92),Z1008⟩,⟨Z1585,(R Z5765 u124 124),Z1585,Z1585⟩,⟨(R u45 Z2334 45),(R Z6715 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z379 u16 16),Z3688,(R (R (R Z7354 u16 16) u92 92) u95 95),(R Z379 u16 16)⟩,⟨Z1165,(R (R (R (R Z5190 u62 62) u78 78) u124 124) u126 126),Z1165,Z1165⟩,⟨Z1862,Z6010,Z1862,Z1862⟩,⟨Z2575,(R Z6857 u95 95),Z2575,Z2575⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4545 u62 62) u126 126),(R Z7444 u92 92),(R u107 Z554 107)⟩,⟨Z1307,Z5353,Z1307,Z1307⟩,⟨Z2032,(R Z6258 u16 16),Z2032,Z2032⟩,⟨(R Z2835 u120 120),(R Z6961 u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u64 (R u56 Z3269 56) 64),(R Z7175 u16 16),(R u1 Z89 1)⟩,⟨Z923,(R (R Z4874 u62 62) u126 126),(R Z7645 u92 92),Z923⟩,⟨Z1468,(R (R (R Z5650 u62 62) u124 124) u126 126),Z1468,Z1468⟩,⟨Z2242,Z6506,Z2242,Z2242⟩⟩,⟨⟨Z277,Z3517,(R Z7298 u16 16),Z277⟩,⟨(R Z1041 u92 92),Z5028,Z7785,(R Z1041 u92 92)⟩,⟨(R u64 Z1638 64),Z5801,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2476,Z6758,Z2476,Z2476⟩⟩,⟨⟨Z395,Z3760,(R (R Z7372 u16 16) u95 95),Z395⟩,⟨(R Z1196 u95 95),Z5228,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z1889,Z6066,Z1889,Z1889⟩,⟨(R u56 Z2647 56),(R Z6893 u95 95),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z609,(R (R Z4688 u62 62) u126 126),Z7477,Z609⟩,⟨Z1323,Z5389,Z1323,Z1323⟩,⟨(R u56 Z2057 56),Z6302,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2852 56),Z6980,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨Z160,Z3325,Z7196,Z160⟩,⟨Z967,(R (R Z4903 u62 62) u126 126),Z7674,Z967⟩,⟨Z1517,(R (R Z5685 u62 62) u126 126),Z1517,Z1517⟩,⟨(R u107 Z2277 107),(R Z6562 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z330,Z3582,(R Z7316 u16 16),Z330⟩,⟨(R u22 Z1099 22),(R (R (R Z5071 u62 62) u78 78) u126 126),Z7837,(R u22 Z1099 22)⟩,⟨Z1754,(R (R Z5841 u62 62) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2511 113),Z6788,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z459,Z3845,Z7400,Z459⟩,⟨(R u22 Z1215 22),Z5258,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z1965,Z6118,Z1965,Z1965⟩,⟨(R u113 Z2712 113),(R Z6917 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z676,(R (R Z4765 u78 78) u124 124),Z7534,Z676⟩,⟨(R Z1354 u92 92),(R (R Z5519 u62 62) u126 126),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2084,Z6342,Z2084,Z2084⟩,⟨Z2942,Z7005,Z2942,Z2942⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u107 Z3041 107),(R Z7065 u16 16),(R u65 Z28 65)⟩,⟨(R Z776 u95 95),Z4821,(R Z7593 u92 92),(R Z776 u95 95)⟩,⟨Z1414,(R (R Z5570 u62 62) u126 126),Z1414,Z1414⟩,⟨Z2200,Z6414,Z2200,Z2200⟩⟩,⟨⟨Z186,Z3432,Z7236,Z186⟩,⟨Z996,Z4951,Z7724,Z996⟩,⟨Z1573,(R (R Z5736 u62 62) u126 126),Z1573,Z1573⟩,⟨(R u109 Z2321 109),Z6653,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z356,Z3653,(R Z7339 u16 16),Z356⟩,⟨Z1151,(R Z5150 u78 78),Z1151,Z1151⟩,⟨(R u107 Z1818 107),Z5976,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),Z6833,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z509,Z4214,Z7429,Z509⟩,⟨Z1276,(R (R Z5305 u62 62) u126 126),Z1276,Z1276⟩,⟨Z1993,Z6214,Z1993,Z1993⟩,⟨(R u56 Z2795 56),(R Z6938 u95 95),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u109 Z3147 109),Z7138,(R u1 Z45 1)⟩,⟨(R Z829 u78 78),Z4854,Z7624,(R Z829 u78 78)⟩,⟨Z1430,(R Z5614 u124 124),Z1430,Z1430⟩,⟨(R u107 Z2229 107),(R Z6454 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R u65 Z231 65),Z3467,(R Z7268 u95 95),(R u65 Z231 65)⟩,⟨Z1019,(R (R Z5000 u62 62) u126 126),(R Z7769 u95 95),Z1019⟩,⟨Z1589,Z5773,Z1589,Z1589⟩,⟨(R u109 Z2357 109),Z6722,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z383,Z3712,(R (R Z7358 u16 16) u92 92),Z383⟩,⟨Z1172,Z5196,Z1172,Z1172⟩,⟨Z1873,Z6034,Z1873,Z1873⟩,⟨(R u113 Z2602 113),Z6869,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z559,(R (R Z4581 u62 62) u126 126),(R Z7449 u92 92),Z559⟩,⟨Z1311,(R (R Z5361 u62 62) u126 126),Z1311,Z1311⟩,⟨Z2043,(R Z6266 u16 16),Z2043,Z2043⟩,⟨Z2839,Z6965,Z2839,Z2839⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u64 (R u56 Z3273 56) 64),(R Z7179 u16 16),(R u65 Z116 65)⟩,⟨(R Z930 u86 86),(R Z4880 u124 124),(R Z7649 u92 92),(R Z930 u86 86)⟩,⟨Z1490,Z5658,Z1490,Z1490⟩,⟨(R u43 Z2246 43),Z6526,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R Z296 u86 86),Z3533,(R Z7302 u16 16),(R Z296 u86 86)⟩,⟨(R u22 Z1050 22),Z5042,Z7791,(R u22 Z1050 22)⟩,⟨(R (R Z1672 u92 92) u95 95),(R Z5815 u124 124),(R (R Z1672 u92 92) u95 95),(R (R Z1672 u92 92) u95 95)⟩,⟨(R Z2484 u128 128),(R Z6767 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z399,Z3765,(R Z7378 u16 16),Z399⟩,⟨(R Z1200 u95 95),Z5235,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u109 Z1918 109),Z6074,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2670,(R Z6901 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R Z615 u92 92),(R (R (R Z4722 u62 62) u124 124) u126 126),Z7483,(R Z615 u92 92)⟩,⟨Z1327,(R Z5400 u124 124),Z1327,Z1327⟩,⟨Z2062,(R Z6310 u92 92),Z2062,Z2062⟩,⟨(R u56 Z2856 56),Z6990,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨Z164,Z3339,Z7203,Z164⟩,⟨Z971,(R Z4911 u78 78),Z7679,Z971⟩,⟨(R u22 Z1521 22),(R (R Z5696 u62 62) u126 126),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u45 Z2300 45),Z6578,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z334,Z3595,(R (R Z7322 u16 16) u92 92),Z334⟩,⟨(R u22 Z1103 22),(R (R (R Z5086 u62 62) u78 78) u126 126),Z7849,(R u22 Z1103 22)⟩,⟨Z1769,(R (R Z5852 u62 62) u126 126),Z1769,Z1769⟩,⟨(R u113 Z2515 113),(R Z6796 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z472,Z3859,Z7407,Z472⟩,⟨(R u56 Z1220 56),(R (R Z5266 u62 62) u126 126),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1970,(R Z6132 u92 92),Z1970,Z1970⟩,⟨(R u113 Z2719 113),(R Z6921 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z694 u16 16),Z4772,Z7553,(R Z694 u16 16)⟩,⟨Z1358,(R (R Z5530 u62 62) u126 126),Z1358,Z1358⟩,⟨Z2093,Z6354,Z2093,Z2093⟩,⟨Z2960,Z7018,Z2960,Z2960⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2972 u62 62),Z7028,(R u1 Z9 1)⟩,⟨(R Z746 u16 16),Z4789,(R Z7570 u95 95),(R Z746 u16 16)⟩,⟨Z1364,Z5536,Z1364,Z1364⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6372 u95 95),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z173,Z3384,Z7218,Z173⟩,⟨Z984,Z4927,(R Z7691 u92 92),Z984⟩,⟨(R u22 Z1530 22),(R Z5706 u124 124),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u45 Z2309 45),Z6588,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z343,Z3614,(R Z7327 u16 16),Z343⟩,⟨(R u22 Z1108 22),(R (R (R Z5125 u62 62) u78 78) u126 126),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1775,(R (R (R Z5866 u62 62) u124 124) u126 126),Z1775,Z1775⟩,⟨(R u113 Z2521 113),(R Z6808 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z484,Z3881,(R Z7415 u95 95),Z484⟩,⟨Z1244,(R Z5282 u124 124),Z1244,Z1244⟩,⟨Z1981,Z6152,Z1981,Z1981⟩,⟨Z2734,(R Z6926 u16 16),Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3056,Z7086,(R u65 Z34 65)⟩,⟨Z812,(R (R Z4836 u62 62) u126 126),Z7600,Z812⟩,⟨Z1419,(R (R (R Z5584 u62 62) u124 124) u126 126),Z1419,Z1419⟩,⟨Z2205,Z6426,Z2205,Z2205⟩⟩,⟨⟨Z191,Z3451,Z7246,Z191⟩,⟨Z1001,Z4981,(R Z7736 u92 92),Z1001⟩,⟨Z1578,(R (R Z5745 u62 62) u126 126),Z1578,Z1578⟩,⟨(R u109 Z2326 109),Z6674,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z365,Z3672,(R (R Z7345 u16 16) u95 95),Z365⟩,⟨Z1158,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1158,Z1158⟩,⟨Z1837,(R Z5990 u92 92),Z1837,Z1837⟩,⟨(R u113 Z2553 113),(R Z6844 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4410 u124 124),(R Z7436 u95 95),(R u43 Z522 43)⟩,⟨Z1286,Z5329,Z1286,Z1286⟩,⟨Z2017,(R Z6238 u16 16),Z2017,Z2017⟩,⟨Z2828,Z6944,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u64 Z3220 64),(R Z7147 u95 95),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4861,Z7637,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1435,(R (R Z5630 u62 62) u126 126),Z1435,Z1435⟩,⟨(R u107 Z2235 107),Z6470,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z244,Z3496,Z7287,Z244⟩,⟨Z1028,Z5015,(R Z7774 u95 95),Z1028⟩,⟨Z1625,(R (R Z5788 u62 62) u126 126),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6735,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z388,Z3721,(R Z7364 u16 16),Z388⟩,⟨Z1181,(R Z5205 u124 124),Z1181,Z1181⟩,⟨Z1882,Z6046,Z1882,Z1882⟩,⟨(R u113 Z2613 113),Z6878,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4616 u62 62) u126 126),Z7455,(R Z588 u16 16)⟩,⟨Z1316,(R (R Z5380 u62 62) u126 126),Z1316,Z1316⟩,⟨Z2049,(R Z6280 u16 16),Z2049,Z2049⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6971,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u64 (R u56 Z3284 56) 64),(R Z7185 u16 16),(R u65 Z127 65)⟩,⟨Z936,(R (R Z4887 u62 62) u126 126),Z7655,Z936⟩,⟨Z1501,Z5667,Z1501,Z1501⟩,⟨(R u43 Z2251 43),(R (R Z6540 u92 92) u95 95),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z308,Z3561,(R Z7308 u16 16),Z308⟩,⟨(R Z1090 u86 86),(R (R Z5049 u62 62) u126 126),(R Z7813 u95 95),(R Z1090 u86 86)⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z5825 u124 124),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u49 Z2496 49),(R Z6775 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z406,Z3797,(R Z7386 u16 16),Z406⟩,⟨Z1206,Z5247,Z1206,Z1206⟩,⟨Z1943,Z6092,Z1943,Z1943⟩,⟨(R (R Z2679 u120 120) u124 124),Z6906,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u45 Z634 45),Z4738,Z7503,(R u45 Z634 45)⟩,⟨Z1341,(R (R Z5410 u62 62) u126 126),Z1341,Z1341⟩,⟨(R u56 Z2068 56),Z6328,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u49 Z2902 49),(R Z6996 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2995 u124 124) u126 126),Z7041,(R u65 Z21 65)⟩,⟨Z750,(R (R Z4797 u62 62) u126 126),Z7576,Z750⟩,⟨Z1400,Z5544,Z1400,Z1400⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6388,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z178,Z3394,Z7225,Z178⟩,⟨Z989,Z4939,(R Z7697 u95 95),Z989⟩,⟨(R Z1542 u62 62),(R (R Z5715 u62 62) u126 126),(R Z1542 u62 62),(R Z1542 u62 62)⟩,⟨(R u109 Z2314 109),(R Z6606 u95 95),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z348,Z3620,(R Z7332 u16 16),Z348⟩,⟨(R u22 Z1112 22),(R Z5132 u78 78),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1781,Z5954,Z1781,Z1781⟩,⟨(R u49 Z2525 49),Z6814,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z499,Z4100,Z7420,Z499⟩,⟨(R Z1252 u120 120),(R (R Z5290 u62 62) u126 126),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1985,(R Z6170 u16 16),Z1985,Z1985⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6930 u16 16),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3067,Z7102,(R u1 Z38 1)⟩,⟨Z822,Z4844,(R Z7607 u95 95),Z822⟩,⟨Z1423,Z5589,Z1423,Z1423⟩,⟨(R u43 Z2214 43),Z6434,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R u1 Z195 1),Z3456,(R Z7253 u92 92),(R u1 Z195 1)⟩,⟨Z1005,(R Z4988 u124 124),(R (R Z7744 u92 92) u95 95),Z1005⟩,⟨Z1582,Z5753,Z1582,Z1582⟩,⟨(R u45 Z2330 45),Z6692,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z374 u16 16),Z3682,(R Z7349 u16 16),(R Z374 u16 16)⟩,⟨Z1162,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1162,Z1162⟩,⟨Z1856,(R Z6000 u95 95),Z1856,Z1856⟩,⟨(R u113 Z2557 113),Z6851,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4503 u124 124),Z7440,(R u107 Z547 107)⟩,⟨Z1304,(R Z5349 u124 124),Z1304,Z1304⟩,⟨Z2025,(R Z6246 u16 16),Z2025,Z2025⟩,⟨Z2832,Z6956,Z2832,Z2832⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3261 u95 95) u128 128),Z7164,(R u65 Z70 65)⟩,⟨Z883,Z4869,Z7641,Z883⟩,⟨Z1439,(R Z5644 u124 124),Z1439,Z1439⟩,⟨(R u107 Z2239 107),Z6486,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z262,Z3503,(R Z7295 u16 16),Z262⟩,⟨(R Z1037 u92 92),Z5023,Z7782,(R Z1037 u92 92)⟩,⟨(R u64 Z1632 64),(R (R Z5794 u62 62) u126 126),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6744,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z392,Z3756,(R Z7368 u16 16),Z392⟩,⟨Z1190,Z5223,Z1190,Z1190⟩,⟨Z1886,Z6058,Z1886,Z1886⟩,⟨Z2626,Z6889,Z2626,Z2626⟩⟩,⟨⟨Z593,Z4648,Z7459,Z593⟩,⟨Z1320,Z5384,Z1320,Z1320⟩,⟨Z2053,Z6294,Z2053,Z2053⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6975,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩⟩,⟨⟨⟨Z141,Z3320,Z7191,Z141⟩,⟨Z959,Z4897,(R Z7663 u95 95),Z959⟩,⟨(R Z1514 u95 95),Z5672,(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R u107 Z2272 107),(R Z6554 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z321,Z3574,(R (R Z7312 u16 16) u95 95),Z321⟩,⟨(R u22 Z1096 22),(R Z5061 u78 78),Z7827,(R u22 Z1096 22)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5836 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2508 113),(R Z6783 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3830,(R Z7393 u16 16),(R u65 Z440 65)⟩,⟨(R u56 Z1211 56),(R Z5255 u124 124),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1956,Z6110,Z1956,Z1956⟩,⟨(R u49 Z2688 49),Z6912,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4749 u62 62) u126 126),(R Z7527 u92 92),(R u109 Z663 109)⟩,⟨Z1351,(R (R Z5417 u62 62) u126 126),Z1351,Z1351⟩,⟨Z2079,Z6336,Z2079,Z2079⟩,⟨(R u113 Z2930 113),Z7002,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2999,(R Z7055 u16 16),(R u65 Z25 65)⟩,⟨(R Z773 u95 95),Z4816,(R Z7588 u92 92),(R Z773 u95 95)⟩,⟨(R Z1410 u92 92),(R (R Z5557 u62 62) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2177,Z6406,Z2177,Z2177⟩⟩,⟨⟨Z182,Z3417,Z7233,Z182⟩,⟨Z993,Z4946,Z7703,Z993⟩,⟨(R (R (R Z1569 u78 78) u86 86) u126 126),(R (R Z5730 u62 62) u126 126),(R (R (R Z1569 u78 78) u86 86) u126 126),(R (R (R Z1569 u78 78) u86 86) u126 126)⟩,⟨(R u109 Z2318 109),(R Z6616 u95 95),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z352,Z3639,(R Z7336 u16 16),Z352⟩,⟨(R u22 Z1119 22),(R (R (R Z5146 u62 62) u78 78) u126 126),(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨(R u43 Z1792 43),(R Z5966 u16 16),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2529 49),Z6824,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z506 u78 78),Z4120,Z7425,(R Z506 u78 78)⟩,⟨Z1257,Z5297,Z1257,Z1257⟩,⟨Z1990,(R Z6194 u92 92),Z1990,Z1990⟩,⟨(R (R Z2785 u86 86) u126 126),Z6935,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u45 Z3121 45),(R Z7132 u92 92),(R u1 Z42 1)⟩,⟨(R Z826 u78 78),Z4849,Z7614,(R Z826 u78 78)⟩,⟨Z1427,(R Z5605 u124 124),Z1427,Z1427⟩,⟨(R u107 Z2226 107),Z6442,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3463,Z7261,(R u65 Z225 65)⟩,⟨Z1009,Z4994,(R Z7760 u92 92),Z1009⟩,⟨Z1586,(R (R Z5766 u62 62) u126 126),Z1586,Z1586⟩,⟨(R u45 Z2336 45),Z6716,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z380,Z3707,(R (R Z7355 u16 16) u92 92),Z380⟩,⟨Z1166,(R (R Z5191 u78 78) u124 124),Z1166,Z1166⟩,⟨Z1863,Z6012,Z1863,Z1863⟩,⟨(R u49 Z2576 49),Z6863,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4546 u62 62) u126 126),(R (R Z7445 u92 92) u95 95),(R u107 Z556 107)⟩,⟨Z1308,Z5355,Z1308,Z1308⟩,⟨Z2035,(R Z6260 u16 16),Z2035,Z2035⟩,⟨(R Z2836 u120 120),Z6962,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 Z3270 64),(R Z7176 u16 16),(R u1 Z91 1)⟩,⟨Z924,Z4875,(R Z7646 u92 92),Z924⟩,⟨Z1471,(R (R Z5652 u62 62) u126 126),Z1471,Z1471⟩,⟨(R u43 Z2243 43),Z6514,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z286,Z3519,(R (R Z7299 u16 16) u95 95),Z286⟩,⟨Z1042,(R (R Z5034 u62 62) u126 126),Z7787,Z1042⟩,⟨(R u64 Z1643 64),(R (R Z5805 u62 62) u126 126),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2479,Z6760,Z2479,Z2479⟩⟩,⟨⟨Z396,Z3761,(R (R Z7373 u16 16) u95 95),Z396⟩,⟨Z1197,(R Z5232 u124 124),Z1197,Z1197⟩,⟨Z1890,Z6068,Z1890,Z1890⟩,⟨Z2648,Z6895,Z2648,Z2648⟩⟩,⟨⟨(R Z612 u92 92),(R Z4698 u124 124),Z7479,(R Z612 u92 92)⟩,⟨Z1324,(R Z5394 u124 124),Z1324,Z1324⟩,⟨Z2058,Z6304,Z2058,Z2058⟩,⟨(R u56 Z2853 56),(R Z6982 u92 92),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨Z161,Z3326,Z7198,Z161⟩,⟨Z968,(R Z4908 u78 78),Z7675,Z968⟩,⟨(R Z1518 u95 95),Z5688,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R Z2294 u124 124),(R Z6570 u95 95),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z331,Z3585,(R Z7317 u16 16),Z331⟩,⟨(R u22 Z1100 22),(R Z5072 u78 78),Z7843,(R u22 Z1100 22)⟩,⟨Z1755,(R (R Z5845 u62 62) u126 126),Z1755,Z1755⟩,⟨(R u113 Z2512 113),Z6789,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z466,Z3847,(R Z7401 u92 92),Z466⟩,⟨(R u56 (R u22 Z1216 22) 56),Z5262,(R u56 (R u22 Z1216 22) 56),(R u56 (R u22 Z1216 22) 56)⟩,⟨Z1966,Z6120,Z1966,Z1966⟩,⟨(R u113 Z2713 113),(R Z6918 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z688,(R (R (R Z4766 u62 62) u78 78) u126 126),Z7535,Z688⟩,⟨(R Z1355 u92 92),Z5521,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2086,Z6344,Z2086,Z2086⟩,⟨Z2946,Z7006,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u107 Z3042 107),Z7069,(R u65 Z29 65)⟩,⟨Z808,(R Z4823 u124 124),(R Z7595 u92 92),Z808⟩,⟨Z1415,Z5571,Z1415,Z1415⟩,⟨Z2201,Z6416,Z2201,Z2201⟩⟩,⟨⟨Z187,Z3433,(R Z7238 u92 92),Z187⟩,⟨Z997,Z4967,Z7727,Z997⟩,⟨Z1574,Z5737,Z1574,Z1574⟩,⟨(R u109 Z2322 109),Z6658,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z357,Z3654,(R Z7340 u16 16),Z357⟩,⟨Z1152,(R Z5151 u78 78),Z1152,Z1152⟩,⟨(R u107 Z1819 107),Z5978,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),(R Z6839 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4216,Z7430,(R Z510 u78 78)⟩,⟨Z1278,Z5306,Z1278,Z1278⟩,⟨Z1994,Z6218,Z1994,Z1994⟩,⟨(R u56 Z2796 56),Z6940,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u109 Z3150 109),Z7139,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4856 u124 124),Z7625,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1431,(R (R Z5615 u62 62) u126 126),Z1431,Z1431⟩,⟨(R u107 Z2230 107),(R Z6456 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u65 Z232 65),Z3488,Z7278,(R u65 Z232 65)⟩,⟨Z1021,Z5001,(R Z7770 u95 95),Z1021⟩,⟨Z1590,(R (R Z5777 u62 62) u126 126),Z1590,Z1590⟩,⟨(R u109 Z2360 109),Z6725,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z384,Z3713,(R (R Z7359 u16 16) u92 92),Z384⟩,⟨Z1175,Z5197,Z1175,Z1175⟩,⟨Z1875,(R Z6038 u16 16),Z1875,Z1875⟩,⟨(R u113 Z2603 113),Z6870,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z565,(R (R Z4582 u62 62) u126 126),(R Z7450 u92 92),Z565⟩,⟨Z1312,Z5362,Z1312,Z1312⟩,⟨Z2044,(R Z6270 u16 16),Z2044,Z2044⟩,⟨(R u56 Z2841 56),Z6966,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u64 Z3274 64),(R Z7181 u16 16),(R u65 Z117 65)⟩,⟨(R Z931 u86 86),(R (R Z4881 u62 62) u126 126),(R Z7650 u92 92),(R Z931 u86 86)⟩,⟨Z1497,(R Z5660 u124 124),Z1497,Z1497⟩,⟨(R u43 Z2247 43),Z6528,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3540,(R Z7303 u16 16),(R (R Z297 u78 78) u86 86)⟩,⟨Z1068,(R Z5044 u124 124),Z7792,Z1068⟩,⟨(R (R (R Z1673 u92 92) u95 95) u128 128),(R (R Z5816 u62 62) u126 126),(R (R (R Z1673 u92 92) u95 95) u128 128),(R (R (R Z1673 u92 92) u95 95) u128 128)⟩,⟨(R Z2485 u128 128),(R Z6770 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z400,Z3773,(R Z7379 u16 16),Z400⟩,⟨Z1201,Z5236,Z1201,Z1201⟩,⟨(R u109 Z1924 109),Z6080,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6902,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z616 u92 92),(R (R (R Z4724 u62 62) u124 124) u126 126),Z7484,(R Z616 u92 92)⟩,⟨Z1330,(R (R Z5401 u62 62) u126 126),Z1330,Z1330⟩,⟨(R u56 Z2063 56),(R Z6312 u92 92),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z6992 u92 92),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩⟩,⟨⟨⟨Z165,Z3351,Z7211,Z165⟩,⟨Z979,(R Z4913 u78 78),Z7680,Z979⟩,⟨Z1522,(R Z5699 u124 124),Z1522,Z1522⟩,⟨(R u45 Z2301 45),Z6580,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z335,Z3601,(R Z7323 u16 16),Z335⟩,⟨(R u22 Z1104 22),(R (R Z5112 u78 78) u124 124),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1771,(R Z5854 u124 124),Z1771,Z1771⟩,⟨(R u113 Z2516 113),Z6797,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z475,Z3861,Z7411,Z475⟩,⟨(R u56 Z1221 56),Z5267,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1972,Z6134,Z1972,Z1972⟩,⟨(R u113 Z2720 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z695 u16 16),Z4774,Z7557,(R Z695 u16 16)⟩,⟨(R Z1359 u92 92),Z5531,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2098 u120 120),Z6358,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2962,Z7022,Z2962,Z2962⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z2992,Z7029,(R u1 Z18 1)⟩,⟨(R Z747 u16 16),Z4790,Z7571,(R Z747 u16 16)⟩,⟨Z1365,(R Z5539 u124 124),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6374,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z175,Z3388,(R Z7219 u95 95),Z175⟩,⟨Z985,Z4929,(R Z7693 u92 92),Z985⟩,⟨Z1531,(R (R Z5707 u62 62) u126 126),Z1531,Z1531⟩,⟨(R u45 Z2310 45),Z6590,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z344,Z3615,(R Z7328 u16 16),Z344⟩,⟨(R u22 Z1109 22),(R Z5126 u78 78),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1778,(R Z5867 u124 124),Z1778,Z1778⟩,⟨Z2522,Z6809,Z2522,Z2522⟩⟩,⟨⟨Z488,(R (R Z4042 u62 62) u126 126),Z7417,Z488⟩,⟨(R (R Z1249 u86 86) u120 120),(R (R Z5283 u62 62) u126 126),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z1982,Z6154,Z1982,Z1982⟩,⟨(R u56 Z2737 56),(R Z6927 u16 16),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩⟩,⟨⟨⟨Z35,Z3061,Z7095,Z35⟩,⟨Z813,Z4837,Z7601,Z813⟩,⟨Z1420,(R (R Z5586 u62 62) u126 126),Z1420,Z1420⟩,⟨Z2206,Z6428,Z2206,Z2206⟩⟩,⟨⟨Z192,Z3452,(R Z7248 u92 92),Z192⟩,⟨Z1002,Z4982,(R Z7737 u92 92),Z1002⟩,⟨Z1579,Z5746,Z1579,Z1579⟩,⟨(R u109 Z2327 109),Z6678,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z366,Z3675,(R Z7346 u16 16),Z366⟩,⟨Z1159,(R (R Z5169 u78 78) u124 124),Z1159,Z1159⟩,⟨Z1849,(R Z5992 u92 92),Z1849,Z1849⟩,⟨(R u113 Z2554 113),(R Z6845 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4416 u62 62) u126 126),Z7437,(R u43 Z531 43)⟩,⟨Z1287,Z5339,Z1287,Z1287⟩,⟨Z2018,(R Z6240 u16 16),Z2018,Z2018⟩,⟨Z2829,Z6948,Z2829,Z2829⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3248,(R Z7149 u95 95),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4866 u62 62) u126 126),Z7638,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1436,(R (R Z5636 u62 62) u126 126),Z1436,Z1436⟩,⟨(R u107 Z2236 107),Z6474,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z247,Z3498,Z7288,Z247⟩,⟨Z1031,(R Z5018 u124 124),Z7777,Z1031⟩,⟨Z1626,Z5789,Z1626,Z1626⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6739,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z389,Z3724,(R Z7365 u16 16),Z389⟩,⟨Z1184,(R (R Z5206 u62 62) u126 126),Z1184,Z1184⟩,⟨Z1883,Z6048,Z1883,Z1883⟩,⟨(R u113 Z2614 113),Z6886,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4620,Z7456,(R Z590 u16 16)⟩,⟨Z1317,Z5381,Z1317,Z1317⟩,⟨Z2050,(R Z6282 u16 16),Z2050,Z2050⟩,⟨(R u56 Z2846 56),(R Z6972 u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3317,(R Z7186 u16 16),(R u65 Z128 65)⟩,⟨Z941,Z4888,Z7656,Z941⟩,⟨Z1509,(R Z5669 u124 124),Z1509,Z1509⟩,⟨(R u43 Z2252 43),(R Z6542 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z309,Z3564,(R Z7309 u16 16),Z309⟩,⟨(R Z1091 u86 86),(R (R (R Z5054 u62 62) u124 124) u126 126),Z7818,(R Z1091 u86 86)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5826 u62 62) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2505 49),Z6779,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3799,(R Z7388 u16 16),(R u1 Z414 1)⟩,⟨(R u56 Z1208 56),Z5248,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1949,Z6094,Z1949,Z1949⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6907 u92 92),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u109 Z657 109),Z4743,Z7507,(R u109 Z657 109)⟩,⟨Z1342,Z5411,Z1342,Z1342⟩,⟨(R u56 Z2069 56),Z6330,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u113 Z2921 113),(R Z6997 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2996 u124 124),Z7049,(R u65 Z22 65)⟩,⟨Z752,Z4798,(R Z7578 u92 92),Z752⟩,⟨(R (R Z1407 u92 92) u95 95),(R (R Z5549 u62 62) u126 126),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨Z2155,Z6392,Z2155,Z2155⟩⟩,⟨⟨Z179,Z3395,Z7227,Z179⟩,⟨Z990,Z4940,Z7700,Z990⟩,⟨Z1546,Z5716,Z1546,Z1546⟩,⟨(R u109 Z2315 109),(R Z6609 u95 95),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z349,Z3632,(R (R Z7333 u16 16) u92 92),Z349⟩,⟨(R u22 Z1113 22),(R (R (R Z5136 u62 62) u78 78) u126 126),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1782,Z5956,Z1782,Z1782⟩,⟨(R u49 Z2526 49),(R Z6819 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z500,(R Z4110 u124 124),Z7421,Z500⟩,⟨(R (R Z1253 u86 86) u120 120),Z5293,(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨Z1987,Z6178,Z1987,Z1987⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),Z6932,(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 Z3070 64),Z7109,(R u1 Z39 1)⟩,⟨Z823,(R Z4846 u124 124),(R Z7608 u95 95),Z823⟩,⟨Z1424,Z5592,Z1424,Z1424⟩,⟨(R u43 Z2216 43),Z6436,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨(R u1 Z200 1),Z3458,(R Z7255 u92 92),(R u1 Z200 1)⟩,⟨Z1006,(R (R Z4989 u62 62) u126 126),(R Z7749 u92 92),Z1006⟩,⟨Z1583,(R Z5758 u124 124),Z1583,Z1583⟩,⟨(R u45 Z2331 45),Z6694,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z377 u16 16),Z3683,(R Z7351 u16 16),(R Z377 u16 16)⟩,⟨Z1163,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1163,Z1163⟩,⟨Z1858,Z6006,Z1858,Z1858⟩,⟨(R u113 Z2558 113),Z6852,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4506 u62 62) u126 126),Z7441,(R u107 Z548 107)⟩,⟨Z1305,(R (R Z5350 u62 62) u126 126),Z1305,Z1305⟩,⟨Z2028,(R (R Z6254 u16 16) u92 92),Z2028,Z2028⟩,⟨Z2833,Z6959,Z2833,Z2833⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3262 u95 95) u128 128),Z7167,(R u65 Z71 65)⟩,⟨(R u22 Z894 22),Z4871,(R Z7643 u92 92),(R u22 Z894 22)⟩,⟨Z1466,(R (R Z5645 u62 62) u126 126),Z1466,Z1466⟩,⟨(R u107 Z2240 107),(R Z6494 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u22 Z263 22),Z3505,(R Z7296 u16 16),(R u22 Z263 22)⟩,⟨(R Z1039 u92 92),(R Z5026 u124 124),Z7783,(R Z1039 u92 92)⟩,⟨(R u64 Z1634 64),Z5797,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2435,Z6745,Z2435,Z2435⟩⟩,⟨⟨Z393,Z3758,(R (R Z7370 u16 16) u95 95),Z393⟩,⟨Z1193,Z5224,Z1193,Z1193⟩,⟨Z1887,(R Z6062 u92 92),Z1887,Z1887⟩,⟨(R u56 Z2645 56),Z6890,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z596,(R (R Z4666 u62 62) u126 126),(R Z7464 u95 95),Z596⟩,⟨Z1321,(R Z5387 u124 124),Z1321,Z1321⟩,⟨(R u56 Z2055 56),Z6298,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2850 56),Z6977,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨Z158,Z3322,(R Z7192 u92 92),Z158⟩,⟨Z960,(R (R (R Z4901 u62 62) u124 124) u126 126),Z7669,Z960⟩,⟨(R Z1515 u95 95),(R (R Z5678 u62 62) u126 126),(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨(R u107 Z2273 107),(R Z6556 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z328,Z3578,(R Z7314 u16 16),Z328⟩,⟨(R u22 Z1097 22),(R Z5063 u78 78),Z7833,(R u22 Z1097 22)⟩,⟨Z1731,(R (R Z5837 u62 62) u126 126),Z1731,Z1731⟩,⟨(R u113 Z2509 113),Z6784,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3842,Z7398,(R u65 Z449 65)⟩,⟨(R u22 Z1213 22),(R (R Z5256 u62 62) u126 126),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z1962,Z6112,Z1962,Z1962⟩,⟨(R u49 Z2694 49),Z6913,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4757 u78 78),(R Z7531 u95 95),(R u109 Z664 109)⟩,⟨Z1352,Z5509,Z1352,Z1352⟩,⟨Z2080,Z6338,Z2080,Z2080⟩,⟨(R u113 Z2934 113),Z7003,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u43 Z3009 43),(R Z7056 u16 16),(R u65 Z26 65)⟩,⟨(R Z774 u95 95),Z4817,(R (R Z7589 u92 92) u95 95),(R Z774 u95 95)⟩,⟨(R (R Z1411 u92 92) u95 95),(R (R Z5564 u62 62) u126 126),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨Z2178,(R Z6410 u92 92),Z2178,Z2178⟩⟩,⟨⟨Z184,Z3418,Z7234,Z184⟩,⟨Z994,(R Z4949 u124 124),(R Z7708 u95 95),Z994⟩,⟨(R (R (R Z1570 u78 78) u86 86) u126 126),Z5733,(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R (R Z1570 u78 78) u86 86) u126 126)⟩,⟨(R u109 Z2319 109),(R Z6620 u95 95),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z353,Z3641,(R Z7337 u16 16),Z353⟩,⟨Z1148,(R Z5148 u78 78),Z1148,Z1148⟩,⟨(R u43 Z1793 43),(R Z5968 u16 16),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2530 49),Z6825,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4182 u62 62) u78 78) u126 126),(R Z7426 u95 95),(R Z507 u78 78)⟩,⟨Z1258,(R Z5300 u124 124),Z1258,Z1258⟩,⟨Z1991,Z6198,Z1991,Z1991⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),(R Z6936 u92 92),(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u109 Z3143 109),(R Z7133 u92 92),(R u1 Z43 1)⟩,⟨(R Z827 u78 78),Z4850,Z7619,(R Z827 u78 78)⟩,⟨Z1428,(R (R Z5606 u62 62) u126 126),Z1428,Z1428⟩,⟨(R u107 Z2227 107),Z6450,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨(R u65 Z226 65),Z3464,Z7262,(R u65 Z226 65)⟩,⟨Z1016,Z4996,(R Z7763 u92 92),Z1016⟩,⟨Z1587,(R Z5771 u124 124),Z1587,Z1587⟩,⟨(R u45 Z2338 45),Z6719,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z381,Z3708,(R (R Z7356 u16 16) u92 92),Z381⟩,⟨Z1167,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1167,Z1167⟩,⟨Z1869,Z6014,Z1869,Z1869⟩,⟨(R u49 Z2579 49),Z6864,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4547 u62 62) u126 126),(R Z7447 u92 92),(R u107 Z557 107)⟩,⟨Z1309,Z5356,Z1309,Z1309⟩,⟨Z2038,(R (R Z6262 u16 16) u95 95),Z2038,Z2038⟩,⟨(R Z2837 u120 120),(R Z6963 u95 95),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u64 Z3271 64),(R Z7177 u16 16),(R u1 Z100 1)⟩,⟨Z925,Z4876,(R Z7647 u92 92),Z925⟩,⟨Z1477,Z5653,Z1477,Z1477⟩,⟨(R u43 Z2244 43),Z6518,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3527,(R Z7300 u16 16),(R (R Z294 u78 78) u86 86)⟩,⟨(R u22 Z1044 22),Z5036,Z7788,(R u22 Z1044 22)⟩,⟨(R Z1646 u16 16),(R (R Z5809 u62 62) u126 126),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2482 u128 128),(R Z6764 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z397,Z3763,(R (R Z7375 u16 16) u95 95),Z397⟩,⟨(R Z1198 u95 95),(R (R Z5233 u62 62) u126 126),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R u45 Z1892 45),(R Z6070 u95 95),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2652,Z6897,Z2652,Z2652⟩⟩,⟨⟨Z613,(R (R Z4702 u62 62) u126 126),Z7480,Z613⟩,⟨Z1325,(R (R Z5395 u62 62) u126 126),Z1325,Z1325⟩,⟨(R u56 Z2059 56),Z6306,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6987,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩⟩,⟨⟨⟨Z162,Z3327,Z7199,Z162⟩,⟨Z969,(R Z4909 u78 78),Z7676,Z969⟩,⟨Z1519,(R (R Z5691 u62 62) u126 126),Z1519,Z1519⟩,⟨(R u45 Z2298 45),(R Z6572 u95 95),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z332,Z3589,(R Z7320 u16 16),Z332⟩,⟨(R u22 Z1101 22),(R Z5075 u78 78),Z7844,(R u22 Z1101 22)⟩,⟨Z1756,Z5846,Z1756,Z1756⟩,⟨(R u113 Z2513 113),Z6790,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z469,Z3848,Z7402,Z469⟩,⟨(R u56 (R u22 Z1217 22) 56),Z5263,(R u56 (R u22 Z1217 22) 56),(R u56 (R u22 Z1217 22) 56)⟩,⟨Z1967,Z6122,Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R Z6919 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4767 u78 78),Z7536,(R Z692 u16 16)⟩,⟨(R Z1356 u92 92),Z5522,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2088,Z6350,Z2088,Z2088⟩,⟨Z2949,Z7007,Z2949,Z2949⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u107 Z3044 107),Z7071,(R u65 Z30 65)⟩,⟨Z809,(R (R Z4824 u62 62) u126 126),(R Z7597 u95 95),Z809⟩,⟨Z1416,(R (R Z5575 u62 62) u126 126),Z1416,Z1416⟩,⟨Z2202,(R Z6418 u95 95),Z2202,Z2202⟩⟩,⟨⟨Z188,Z3434,Z7239,Z188⟩,⟨Z998,(R Z4976 u124 124),Z7728,Z998⟩,⟨Z1575,Z5738,Z1575,Z1575⟩,⟨(R u109 Z2323 109),Z6660,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z359,Z3656,(R Z7341 u16 16),Z359⟩,⟨Z1153,(R (R Z5154 u78 78) u124 124),Z1153,Z1153⟩,⟨(R u107 Z1827 107),Z5980,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),(R (R Z6840 u92 92) u95 95),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4246 u62 62) u126 126),Z7432,(R Z511 u78 78)⟩,⟨Z1281,(R (R (R Z5310 u62 62) u124 124) u126 126),Z1281,Z1281⟩,⟨Z1995,Z6226,Z1995,Z1995⟩,⟨(R u56 Z2797 56),Z6941,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u109 Z3151 109),Z7140,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4857 u62 62) u126 126),Z7627,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1432,(R Z5622 u124 124),Z1432,Z1432⟩,⟨(R u107 Z2232 107),Z6458,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u65 Z233 65),Z3489,Z7281,(R u65 Z233 65)⟩,⟨Z1022,Z5003,(R Z7771 u95 95),Z1022⟩,⟨Z1591,(R (R Z5781 u62 62) u126 126),Z1591,Z1591⟩,⟨(R (R Z2381 u78 78) u126 126),Z6726,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z385,Z3715,(R (R Z7360 u16 16) u92 92),Z385⟩,⟨Z1177,Z5198,Z1177,Z1177⟩,⟨Z1876,(R Z6040 u16 16),Z1876,Z1876⟩,⟨(R u113 Z2604 113),Z6871,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z579,(R (R Z4583 u62 62) u126 126),(R Z7451 u92 92),Z579⟩,⟨Z1313,(R (R Z5371 u62 62) u126 126),Z1313,Z1313⟩,⟨Z2046,(R Z6272 u16 16),Z2046,Z2046⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6967,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u64 (R u56 Z3281 56) 64),(R Z7182 u16 16),(R u65 Z118 65)⟩,⟨(R Z932 u86 86),Z4882,(R Z7652 u95 95),(R Z932 u86 86)⟩,⟨Z1498,(R (R Z5661 u62 62) u126 126),Z1498,Z1498⟩,⟨(R u43 Z2248 43),(R Z6534 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3553,(R Z7304 u16 16),(R (R Z298 u78 78) u86 86)⟩,⟨Z1082,(R (R Z5045 u62 62) u126 126),Z7794,Z1082⟩,⟨(R (R (R Z1674 u92 92) u95 95) u128 128),Z5818,(R (R (R Z1674 u92 92) u95 95) u128 128),(R (R (R Z1674 u92 92) u95 95) u128 128)⟩,⟨(R Z2486 u128 128),(R Z6772 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z401,Z3774,(R Z7381 u16 16),Z401⟩,⟨(R u22 Z1203 22),Z5239,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u109 Z1925 109),Z6082,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6903,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4732 u62 62) u126 126),Z7492,(R Z617 u92 92)⟩,⟨Z1338,Z5402,Z1338,Z1338⟩,⟨(R u56 Z2065 56),Z6314,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u64 (R u56 Z2858 56) 64),(R (R Z6993 u92 92) u95 95),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩⟩,⟨⟨⟨Z166,Z3352,Z7215,Z166⟩,⟨Z980,(R (R Z4918 u78 78) u124 124),Z7682,Z980⟩,⟨(R u22 Z1524 22),(R (R Z5700 u62 62) u126 126),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u45 Z2305 45),Z6582,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z336,Z3606,(R (R Z7324 u16 16) u95 95),Z336⟩,⟨(R u22 Z1105 22),(R (R (R Z5113 u62 62) u78 78) u126 126),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1772,(R (R Z5855 u62 62) u126 126),Z1772,Z1772⟩,⟨(R u113 Z2517 113),Z6800,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z477,Z3866,Z7412,Z477⟩,⟨Z1232,Z5270,Z1232,Z1232⟩,⟨Z1973,Z6136,Z1973,Z1973⟩,⟨(R u113 Z2725 113),(R Z6923 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z696,(R Z4781 u124 124),Z7567,Z696⟩,⟨Z1360,Z5532,Z1360,Z1360⟩,⟨(R Z2099 u120 120),(R Z6362 u92 92),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R Z2968 u62 62),Z7023,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37814 ok37814)
