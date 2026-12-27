import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s37542 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136905641205973) (lf 855777391849963562) (lf 57349)) (node (lf 105014031999119) (lf 3506557) (lf 105014031999119) (lf 105014031999119)) (node (lf 35737953558553) (lf 138549740404776) (lf 35737953558553) (lf 35737953558553)) (node (lf 8117540287063797563540) (lf 116011227922488) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 84122371432583) (lf 8523735103) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999399) (lf 17047249022) (lf 57728185999399) (lf 57728185999399)) (node (lf 69823350956079) (lf 9298023803242437673012) (lf 69823350956079) (lf 69823350956079)) (node (lf 14832804045) (lf 936823494652919816) (lf 14832804045) (lf 14832804045))) (node (node (lf 87420906365067) (lf 3195173) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026049810447) (lf 864774695634288664) (lf 61026049810447) (lf 61026049810447)) (node (lf 8412634141899923931268) (lf 116561923440716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500509225) (lf 765690005200125966) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 46732801187861) (lf 3391821) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538930286643) (lf 1135043453861691420) (lf 33538930286643) (lf 33538930286643)) (node (lf 13758931085) (lf 1004400584444756004) (lf 13758931085) (lf 13758931085)) (node (lf 132507192090799) (lf 90163711967268) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 873778601320824964) (lf 16712130791) (lf 104457765847088) (lf 873778601320824964)) (node (lf 1297071879068254224) (lf 13087408144) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 94300641436780481776877608) (lf 1116991671687872556) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1777815) (lf 1071972722945146948) (lf 1777815) (lf 1777815))) (node (node (lf 7379454317793297612932) (lf 8389599345) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 92919873962120) (lf 8855193839290336739344) (lf 92919873962120) (lf 92919873962120)) (node (lf 140200686117039) (lf 105565330604086) (lf 140200686117039) (lf 140200686117039)) (node (lf 106994141370981130044981282) (lf 666609714423037964) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7600842263877932630150) (lf 3506477) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403384938639) (lf 9150539907251877609496) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535120437257) (lf 138554572243056) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899561) (lf 6125057704176870785044) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 954862087049461892) (lf 3490133) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64325524299813) (lf 1080950779504181278) (lf 64325524299813) (lf 64325524299813)) (node (lf 131405532717199) (lf 950357389050527782) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372026984762365821102) (lf 7231970443788607258660) (lf 9372026984762365821102) (lf 9372026984762365821102)))) (node (node (node (lf 10000375941) (lf 136905775554793) (lf 855781789896474674) (lf 10000375941)) (node (lf 125356406513796) (lf 878307491728326696) (lf 125356406513796) (lf 125356406513796)) (node (lf 68723839311931) (lf 17046683692) (lf 68723839311931) (lf 68723839311931)) (node (lf 5973286937) (lf 6936642379230459625480) (lf 5973286937) (lf 5973286937))) (node (node (lf 13624500363) (lf 3178761) (lf 13624500363) (lf 13624500363)) (node (lf 15704899755) (lf 105562780467216) (lf 15704899755) (lf 15704899755)) (node (lf 4362592313) (lf 13825065018) (lf 4362592313) (lf 4362592313)) (node (lf 7852564549) (lf 765688906225369100) (lf 7852564549) (lf 7852564549))) (node (node (lf 3288473613) (lf 3359031) (lf 3288473613) (lf 3288473613)) (node (lf 62125695688721) (lf 100059182366748) (lf 62125695688721) (lf 62125695688721)) (node (lf 128107668906121) (lf 950340894631034892) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925323) (lf 801722100888240148) (lf 1925323) (lf 1925323))) (node (node (lf 12282159239) (lf 3228003) (lf 12282159239) (lf 12282159239)) (node (lf 1098981675319574692) (lf 1116985074618040360) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12396716465226540220432) (lf 950362886877184042) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507192074449) (lf 882796790993518630) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 13355786375) (lf 16980599019) (lf 882809985133166648) (lf 13355786375)) (node (lf 127005875364007) (lf 13423370312) (lf 127005875364007) (lf 127005875364007)) (node (lf 95509714830349899516968988) (lf 116559910174766) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1810635) (lf 6936741458422261956616) (lf 1810635) (lf 1810635))) (node (node (lf 112709673787525) (lf 3424537) (lf 112709673787525) (lf 112709673787525)) (node (lf 11068316684945203691532) (lf 86871619387416) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 565315) (lf 8855392024062220468288) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 1098955282677432332) (lf 7449927719) (lf 7449927719))) (node (node (lf 114358941221000) (lf 3244349) (lf 114358941221000) (lf 114358941221000)) (node (lf 1466419) (lf 1116992771199516700) (lf 1466419) (lf 1466419)) (node (lf 42336231399437) (lf 1071979316391034894) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957100675276) (lf 6272640672762163413028) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 1269787) (lf 3228021) (lf 1269787) (lf 1269787)) (node (lf 105015642841255) (lf 7822284270745919422504) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728595) (lf 116011630624816) (lf 1728595) (lf 1728595)) (node (lf 68727329300565) (lf 8781496947082539794470) (lf 68727329300565) (lf 68727329300565))))) (node (node (node (node (lf 548875) (lf 139104664461493) (lf 1098971775351849002) (lf 548875)) (node (lf 999903581552427150) (lf 3408255) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 66524279136281) (lf 810743593928343596) (lf 66524279136281) (lf 66524279136281)) (node (lf 729171) (lf 134154579509304) (lf 729171) (lf 729171))) (node (node (lf 84122371432581) (lf 140204310388927) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727649128485) (lf 783705503086903312) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823216705591) (lf 112162266251316) (lf 69823216705591) (lf 69823216705591)) (node (lf 778319) (lf 8560136001704948105224) (lf 778319) (lf 778319))) (node (node (lf 96216999387271) (lf 3162407) (lf 96216999387271) (lf 96216999387271)) (node (lf 91277957943850287122169894) (lf 1134990677303050264) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5302198343) (lf 139651667968076) (lf 5302198343) (lf 5302198343)) (node (lf 108807751488355205487591464) (lf 8781415869095107444750) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 83418980840616371656237060) (lf 3539277) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 33538661834789) (lf 9297915704756752678942) (lf 33538661834789) (lf 33538661834789)) (node (lf 44535523139655) (lf 1004406082002976804) (lf 44535523139655) (lf 44535523139655)) (node (lf 140203907735759) (lf 936838887815643172) (lf 140203907735759) (lf 140203907735759)))) (node (node (node (lf 2483101701) (lf 17114783975) (lf 855787287454646320) (lf 2483101701)) (node (lf 417827) (lf 107212584615960) (lf 417827) (lf 417827)) (node (lf 34638710399027) (lf 1116992771199516716) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827015) (lf 630578717843881992) (lf 1827015) (lf 1827015))) (node (node (lf 2885787659) (lf 1729450434685173824) (lf 2885787659) (lf 2885787659)) (node (lf 127554691563656) (lf 864770297587662864) (lf 127554691563656) (lf 127554691563656)) (node (lf 140200551833759) (lf 112162400469046) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876163) (lf 738667307924226060) (lf 1876163) (lf 1876163))) (node (node (lf 1187857) (lf 3178801) (lf 1187857) (lf 1187857)) (node (lf 1071952929991475342) (lf 139648178307096) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 99135164195684672269221896) (lf 139654889193596) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789159081) (lf 738671706507608084) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3691192343) (lf 3424599) (lf 3691192343) (lf 3691192343)) (node (lf 93091568025198314593222676) (lf 8855301933377975222302) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8781650092566125297806) (lf 1004406082137194534) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211049) (lf 9002857874867945439268) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 13221666949) (lf 136905708437720) (lf 1098976173398360114) (lf 13221666949)) (node (lf 56628540203047) (lf 13086703660) (lf 56628540203047) (lf 56628540203047)) (node (lf 33539064438813) (lf 100067235512366) (lf 33539064438813) (lf 33539064438813)) (node (lf 14564368537) (lf 738665109437841416) (lf 14564368537) (lf 14564368537))) (node (node (lf 42333143932939) (lf 3244301) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941055131685) (lf 113259361976336) (lf 26941055131685) (lf 26941055131685)) (node (lf 4362575929) (lf 16912449594) (lf 4362575929) (lf 4362575929)) (node (lf 16443580645) (lf 801717702841729036) (lf 16443580645) (lf 16443580645))) (node (node (lf 5435957257) (lf 3506487) (lf 5435957257) (lf 5435957257)) (node (lf 35737416605713) (lf 11677319196) (lf 35737416605713) (lf 35737416605713)) (node (lf 8560262138234951729288) (lf 950362884863918092) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943787) (lf 882786895388868628) (lf 16040943787) (lf 16040943787))) (node (node (lf 3825410069) (lf 3228009) (lf 3825410069) (lf 3825410069)) (node (lf 1499191) (lf 7084333443002902364200) (lf 1499191) (lf 1499191)) (node (lf 132505178595529) (lf 950373881993625642) (lf 132505178595529) (lf 132505178595529)) (node (lf 7852679219) (lf 801731996895559718) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 11208417415) (lf 2072701) (lf 7231979464182001549372) (lf 11208417415)) (node (lf 1035923583082487942) (lf 13826023502) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 138551351550132) (lf 139649654702126) (lf 138551351550132) (lf 138551351550132)) (node (lf 2056403) (lf 801715503818473480) (lf 2056403) (lf 2056403))) (node (node (lf 112159850864778) (lf 3391773) (lf 112159850864778) (lf 112159850864778)) (node (lf 26941189349391) (lf 7822176175558769311768) (lf 26941189349391) (lf 26941189349391)) (node (lf 1663171) (lf 136352327729216) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 8560136003903971360780) (lf 16577798375) (lf 16577798375))) (node (node (lf 3422773267) (lf 3195205) (lf 3422773267) (lf 3422773267)) (node (lf 92487031319406406334308386) (lf 475164) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 100344237589254090412032012) (lf 950352989795991572) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 7674593222366639472676) (lf 1957999) (lf 1957999))) (node (node (lf 10671579283) (lf 3252619) (lf 10671579283) (lf 10671579283)) (node (lf 135802505322663) (lf 9371810772940340330536) (lf 135802505322663) (lf 135802505322663)) (node (lf 1745107) (lf 116010422566962) (lf 1745107) (lf 1745107)) (node (lf 112434528969722038816768052) (lf 846770192460939306) (lf 112434528969722038816768052) (lf 112434528969722038816768052))))) (node (node (node (node (lf 1204357) (lf 9298262528114529304756) (lf 8560136020396645777450) (lf 1204357)) (node (lf 4362330141) (lf 3178881) (lf 4362330141) (lf 4362330141)) (node (lf 31339638497305) (lf 11677319212) (lf 31339638497305) (lf 31339638497305)) (node (lf 679959) (lf 855787289669255228) (lf 679959) (lf 679959))) (node (node (lf 110511187370117) (lf 1148553160883421374) (lf 110511187370117) (lf 110511187370117)) (node (lf 31339370061833) (lf 1080943082922541072) (lf 31339370061833) (lf 31339370061833)) (node (lf 34638307647519) (lf 131953475846196) (lf 34638307647519) (lf 34638307647519)) (node (lf 2089183) (lf 7674728314962298044424) (lf 2089183) (lf 2089183))) (node (node (lf 113811198713999) (lf 3309863) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015105904807) (lf 8855301930079440338968) (lf 105015105904807) (lf 105015105904807)) (node (lf 13893181639) (lf 138552290541646) (lf 13893181639) (lf 13893181639)) (node (lf 132506789404841) (lf 8781451897892126474254) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 99516071190661) (lf 3457359) (lf 99516071190661) (lf 99516071190661)) (node (lf 64324987412517) (lf 95668115193886) (lf 64324987412517) (lf 64324987412517)) (node (lf 100949364644900102929465414) (lf 1044951123033391140) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773485231) (lf 801730897383931940) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 4630618117) (lf 8121147509) (lf 1071960072789655600) (lf 4630618117)) (node (lf 88255274414894044227608610) (lf 10201096216) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 94902964506261946789871642) (lf 12885426220) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1630359) (lf 6272532570977943535624) (lf 1630359) (lf 1630359))) (node (node (lf 9597722763) (lf 3219847) (lf 9597722763) (lf 9597722763)) (node (lf 58827831877675) (lf 95667175669776) (lf 58827831877675) (lf 58827831877675)) (node (lf 1144019871287656606) (lf 138550679928886) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990891) (lf 7010501415318493364236) (lf 1990891) (lf 1990891))) (node (node (lf 1140973577) (lf 3195187) (lf 1140973577) (lf 1140973577)) (node (lf 35737416622125) (lf 1134993975837704220) (lf 35737416622125) (lf 35737416622125)) (node (lf 128106595147973) (lf 950352988990685192) (lf 128106595147973) (lf 128106595147973)) (node (lf 8855486620552901755048) (lf 747678905225494548) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10268893331) (lf 3359067) (lf 10268893331) (lf 10268893331)) (node (lf 99517816152213) (lf 116558836432926) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535523156041) (lf 93464058789930) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856716849) (lf 765703199876530214) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1006706695) (lf 2056315) (lf 9002857882564526833714) (lf 1006706695)) (node (lf 88859811120682653817520134) (lf 1144021519413788718) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 68723839311925) (lf 105564793733166) (lf 68723839311925) (lf 68723839311925)) (node (lf 1117012018828214424) (lf 747672308155727880) (lf 1117012018828214424) (lf 1117012018828214424))) (node (node (lf 24740957888517) (lf 3391763) (lf 24740957888517) (lf 24740957888517)) (node (lf 24741897609229) (lf 138548129792016) (lf 24741897609229) (lf 24741897609229)) (node (lf 532537) (lf 8855337980866691924032) (lf 532537) (lf 532537)) (node (lf 1876165) (lf 882782497342357516) (lf 1876165) (lf 1876165))) (node (node (lf 114908697059469) (lf 3326265) (lf 114908697059469) (lf 114908697059469)) (node (lf 62126769446953) (lf 98959939239964) (lf 62126769446953) (lf 62126769446953)) (node (lf 5302231115) (lf 950352989393338382) (lf 5302231115) (lf 5302231115)) (node (lf 16175161549) (lf 846758097833099284) (lf 16175161549) (lf 16175161549))) (node (node (lf 84122774184073) (lf 3285391) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772698647) (lf 8855220874082240544808) (lf 31339772698647) (lf 31339772698647)) (node (lf 114912724066449) (lf 1071979318270083114) (lf 114912724066449) (lf 114912724066449)) (node (lf 9224480056519836713138) (lf 846767993437749286) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 22541666230281) (lf 139105067245757) (lf 8560172059089269456956) (lf 22541666230281)) (node (lf 26940786663461) (lf 16107044931) (lf 26940786663461) (lf 26940786663461)) (node (lf 1564735) (lf 9371765743541136310324) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 882780298319101960) (lf 2056347) (lf 2056347))) (node (node (lf 25840603766799) (lf 3522845) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026184060967) (lf 10200907800) (lf 61026184060967) (lf 61026184060967)) (node (lf 97926681079912863791333380) (lf 9372026958916594040896) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 666610813397794830) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013707411) (lf 3408201) (lf 12013707411) (lf 12013707411)) (node (lf 133602810945683) (lf 13422362652) (lf 133602810945683) (lf 133602810945683)) (node (lf 12249052440094493409292) (lf 1071972719723921428) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 69826438324303) (lf 6567806592340562624548) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 4093878285) (lf 3449251) (lf 4093878285) (lf 4093878285)) (node (lf 1107986125593821334) (lf 113260972589096) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1744981) (lf 846774592856358962) (lf 1744981) (lf 1744981)) (node (lf 136905641320661) (lf 1044928579018031146) (lf 136905641320661) (lf 136905641320661))))) (node (node (node (node (lf 1597575) (lf 8523800631) (lf 846774590507466800) (lf 1597575)) (node (lf 1946361873) (lf 107212047613968) (lf 1946361873) (lf 1946361873)) (node (lf 66524816023593) (lf 98959939239980) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777875) (lf 1044957721713770556) (lf 1777875) (lf 1777875))) (node (node (lf 110512261243017) (lf 8523849793) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919941079177) (lf 6715371526736136437776) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115691372719) (lf 12214288438) (lf 106115691372719) (lf 106115691372719)) (node (lf 876647) (lf 639588116121894924) (lf 876647) (lf 876647))) (node (node (lf 113811198697607) (lf 3244331) (lf 113811198697607) (lf 113811198697607)) (node (lf 131404458746027) (lf 9150485864056349065240) (lf 131404458746027) (lf 131404458746027)) (node (lf 13893165191) (lf 138552693194836) (lf 13893165191) (lf 13893165191)) (node (lf 136905372803301) (lf 7231970431693979353102) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 810731505810817156) (lf 3375445) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638464533) (lf 100066161770526) (lf 31339638464533) (lf 31339638464533)) (node (lf 131405666967755) (lf 1099000915631702052) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773255855) (lf 936838887815708708) (lf 140203773255855) (lf 140203773255855)))) (node (node (node (lf 9463472261) (lf 66528306077753) (lf 1044942872669356080) (lf 9463472261)) (node (lf 98967322140804) (lf 1597468) (lf 98967322140804) (lf 98967322140804)) (node (lf 1548349) (lf 14227767340) (lf 1548349) (lf 1548349)) (node (lf 5973385289) (lf 8559928836122088685576) (lf 5973385289) (lf 5973385289))) (node (node (lf 10403045515) (lf 3318163) (lf 10403045515) (lf 10403045515)) (node (lf 90068884532267570048622626) (lf 100065222246416) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1581121) (lf 1080969471201902650) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 747674507715854348) (lf 1876069) (lf 1876069))) (node (node (lf 44533509398543) (lf 3391797) (lf 44533509398543) (lf 44533509398543)) (node (lf 26941189333009) (lf 954855485616750620) (lf 26941189333009) (lf 26941189333009)) (node (lf 114912455598217) (lf 1004406080123928584) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 765693304271880212) (lf 1925227) (lf 1925227))) (node (node (lf 10671546515) (lf 3318163) (lf 10671546515) (lf 10671546515)) (node (lf 134702859460773) (lf 139648580960286) (lf 134702859460773) (lf 134702859460773)) (node (lf 44535523123217) (lf 950357389318963242) (lf 44535523123217) (lf 44535523123217)) (node (lf 7583965233) (lf 8781415882289246978086) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 79187223900077411688054791) (lf 8255332411) (lf 936852081955274808) (lf 79187223900077411688054791)) (node (lf 100616656707719) (lf 13087719478) (lf 100616656707719) (lf 100616656707719)) (node (lf 68723570810909) (lf 109962840309806) (lf 68723570810909) (lf 68723570810909)) (node (lf 1007691) (lf 7674593206973476683784) (lf 1007691) (lf 1007691))) (node (node (lf 81000833945388945089052676) (lf 3277077) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538393350157) (lf 810731499300290584) (lf 33538393350157) (lf 33538393350157)) (node (lf 12953567420) (lf 7822347334334842257472) (lf 12953567420) (lf 12953567420)) (node (lf 15369543845) (lf 9002812825677532119052) (lf 15369543845) (lf 15369543845))) (node (node (lf 936828446616682632) (lf 3473723) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 91882494649641645491191848) (lf 864791188308672540) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 15772278987) (lf 116008006647822) (lf 15772278987) (lf 15772278987)) (node (lf 16980517069) (lf 7231970434992514236436) (lf 16980517069) (lf 16980517069))) (node (node (lf 118757524684948) (lf 3457393) (lf 118757524684948) (lf 118757524684948)) (node (lf 93696104730989123407855654) (lf 100066832859176) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 941365585509941392) (lf 14965735472) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 68727597867093) (lf 7010609516003201613862) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 79790579942186610048679940) (lf 139104664395965) (lf 8781587031169715273788) (lf 79790579942186610048679940)) (node (lf 31339370061863) (lf 16644595832) (lf 31339370061863) (lf 31339370061863)) (node (lf 69823350956091) (lf 7822284277342989189172) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241820701) (lf 7674647250169005228040) (lf 6241820701) (lf 6241820701))) (node (node (lf 43432789794823) (lf 3473695) (lf 43432789794823) (lf 43432789794823)) (node (lf 34637770743847) (lf 98966247473176) (lf 34637770743847) (lf 34637770743847)) (node (lf 117111478853765) (lf 131954818023496) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870068535266164902) (lf 6272640660667535507470) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1220629) (lf 3195211) (lf 1220629) (lf 1220629)) (node (lf 1089971177462849682) (lf 16107044892) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14027432133) (lf 1004396186398179364) (lf 14027432133) (lf 14027432133)) (node (lf 110621361578709332567834670) (lf 7674611236765148987428) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 2080563215) (lf 3391869) (lf 2080563215) (lf 2080563215)) (node (lf 31339772813353) (lf 9150539916047970631720) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762089264516544363790356) (lf 1098994319501459506) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134706483601589) (lf 6936777505910978658346) (lf 134706483601589) (lf 134706483601589)))))) (node (node (node (node (node (lf 90119) (lf 136905641205941) (lf 882798990016839722) (lf 90119)) (node (lf 999886538786652302) (lf 3539325) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 66524816023607) (lf 139649252048936) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002018649834406036) (lf 116011630624824) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 92918464454791) (lf 115457101795695841518534718) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727112241161) (lf 1135039060579942512) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823350956063) (lf 9371810779537410097204) (lf 69823350956063) (lf 69823350956063)) (node (lf 16980353237) (lf 1044909887320424456) (lf 16980353237) (lf 16980353237))) (node (node (lf 96216999387275) (lf 3260709) (lf 96216999387275) (lf 96216999387275)) (node (lf 61027123585063) (lf 954846689523875864) (lf 61027123585063) (lf 61027123585063)) (node (lf 8412670170696942895236) (lf 131955086458956) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751488355205487820840) (lf 765690005736996878) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 83417800140907063963435012) (lf 3440973) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339638579237) (lf 6420223629252828135454) (lf 31339638579237) (lf 31339638579237)) (node (lf 14832738445) (lf 116009483042852) (lf 14832738445) (lf 14832738445)) (node (lf 140203907735783) (lf 846766893926055972) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 1089541) (lf 16712130743) (lf 114354578456624) (lf 1089541)) (node (lf 303139) (lf 107212584484888) (lf 303139) (lf 303139)) (node (lf 94300641436780481776877592) (lf 100059450884140) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 1728711) (lf 1071979320820219984) (lf 1728711) (lf 1728711))) (node (node (lf 7379454317793767399558) (lf 8389599297) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 127554691580068) (lf 783705503087034384) (lf 127554691580068) (lf 127554691580068)) (node (lf 140200686117023) (lf 9150449851752004452406) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892581) (lf 6936642381429482881036) (lf 1892581) (lf 1892581))) (node (node (lf 7600842271574581174410) (lf 3457327) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 131404458745999) (lf 131951596797976) (lf 131404458745999) (lf 131404458745999)) (node (lf 57729259970569) (lf 139654083887216) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108474212521) (lf 6272631656766815633428) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 954862087250813060) (lf 3539285) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 64324987297813) (lf 1116979577060016158) (lf 64324987297813) (lf 64324987297813)) (node (lf 131405532684431) (lf 116009617260582) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762097385646) (lf 7674692301558441803812) (lf 9372026984762097385646) (lf 9372026984762097385646)))) (node (node (node (lf 11074117765) (lf 136905641238745) (lf 936846584397103154) (lf 11074117765)) (node (lf 1368103) (lf 900827139132686376) (lf 1368103) (lf 1368103)) (node (lf 33539064504365) (lf 810743594331045934) (lf 33539064504365) (lf 33539064504365)) (node (lf 8120901657) (lf 7674512142180183867400) (lf 8120901657) (lf 8120901657))) (node (node (lf 7453250302387237781643) (lf 3293449) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128654538793098) (lf 8855301925681393827856) (lf 128654538793098) (lf 128654538793098)) (node (lf 4362592305) (lf 14227767354) (lf 4362592305) (lf 4362592305)) (node (lf 7852564517) (lf 6936741460621285212172) (lf 7852564517) (lf 7852564517))) (node (node (lf 5435957261) (lf 3408183) (lf 5435957261) (lf 5435957261)) (node (lf 35737416605737) (lf 360476) (lf 35737416605737) (lf 35737416605737)) (node (lf 8560262142083443769540) (lf 1004392886252634124) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925291) (lf 81367618945044) (lf 1925291) (lf 1925291))) (node (node (lf 6715326495144419672198) (lf 3309923) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098981675319574676) (lf 6641611585233067819048) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 114912858317001) (lf 1004406082405629994) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175145169) (lf 936839987327270950) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 10134610055) (lf 17114816755) (lf 1071961172301299768) (lf 10134610055)) (node (lf 127005875298439) (lf 1080973874818842696) (lf 127005875298439) (lf 127005875298439)) (node (lf 139101174472885) (lf 131953073193006) (lf 139101174472885) (lf 139101174472885)) (node (lf 2056413) (lf 7010528434717234380808) (lf 2056413) (lf 2056413))) (node (node (lf 79174300680324) (lf 3473689) (lf 79174300680324) (lf 79174300680324)) (node (lf 1433647) (lf 6420223625954293252120) (lf 1433647) (lf 1433647)) (node (lf 614467) (lf 9150539929242110165056) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 7010609501709550452748) (lf 7986798631) (lf 7986798631))) (node (node (lf 1204243) (lf 3350935) (lf 1204243) (lf 1204243)) (node (lf 32439284441139) (lf 1135007169977434140) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535388872717) (lf 1098994317085540366) (lf 44535388872717) (lf 44535388872717)) (node (lf 138554573144268) (lf 747687701318516772) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 2080612379) (lf 3277173) (lf 2080612379) (lf 2080612379)) (node (lf 105015642841239) (lf 105564391079976) (lf 105015642841239) (lf 105015642841239)) (node (lf 696403) (lf 116012436029488) (lf 696403) (lf 696403)) (node (lf 68727329169461) (lf 8560226090190170095654) (lf 68727329169461) (lf 68727329169461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104664330421) (lf 7010609518202224869418) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 3441023) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35737953542185) (lf 819750793317302316) (lf 35737953542185) (lf 35737953542185)) (node (lf 974937) (lf 134155384815672) (lf 974937) (lf 974937))) (node (node (lf 92918464454789) (lf 1148555360443678942) (lf 92918464454789) (lf 92918464454789)) (node (lf 31338833158153) (lf 79168729743376) (lf 31338833158153) (lf 31338833158153)) (node (lf 34638576082975) (lf 113261777895476) (lf 34638576082975) (lf 34638576082975)) (node (lf 1040479) (lf 8781496930589865377800) (lf 1040479) (lf 1040479))) (node (node (lf 113809185431687) (lf 3211559) (lf 113809185431687) (lf 113809185431687)) (node (lf 91277957943850287122169870) (lf 7379562404179991855128) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6912811079) (lf 116562057658446) (lf 6912811079) (lf 6912811079)) (node (lf 108807751488355205353373736) (lf 846754799298150414) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 99516071190675) (lf 3359055) (lf 99516071190675) (lf 99516071190675)) (node (lf 33538661834773) (lf 783713199668428830) (lf 33538661834773) (lf 33538661834773)) (node (lf 61028331806795) (lf 950363985986175012) (lf 61028331806795) (lf 61028331806795)) (node (lf 140203907735727) (lf 1044925280483147812) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 4630585349) (lf 17114783927) (lf 882808885621522480) (lf 4630585349)) (node (lf 1351717) (lf 878301993096364056) (lf 1351717) (lf 1351717)) (node (lf 34638710399019) (lf 1144014369366392876) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023647) (lf 630578718380752904) (lf 2023647) (lf 2023647))) (node (node (lf 5033271307) (lf 3162371) (lf 5033271307) (lf 5033271307)) (node (lf 1400875) (lf 9664036880) (lf 1400875) (lf 1400875)) (node (lf 140200551768223) (lf 116560447045686) (lf 140200551768223) (lf 140200551768223)) (node (lf 1925351) (lf 6567779557548658819084) (lf 1925351) (lf 1925351))) (node (node (lf 1140973581) (lf 3211569) (lf 1140973581) (lf 1140973581)) (node (lf 1071961176664260750) (lf 864777994168942620) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 99135754527523827993837576) (lf 116009886015530) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136904835670185) (lf 6936714443421567451156) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 3691175955) (lf 3473751) (lf 3691175955) (lf 3691175955)) (node (lf 103915996995749) (lf 109961766567966) (lf 103915996995749) (lf 103915996995749)) (node (lf 8781650092566125265038) (lf 950363986120392742) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856913457) (lf 9002947946860493013028) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 13221798021) (lf 1121531563521933528) (lf 7010609522600271380530) (lf 13221798021)) (node (lf 88858040197222780681601030) (lf 1597484) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 68723570860077) (lf 9150404811357684154414) (lf 68723570860077) (lf 68723570860077)) (node (lf 16711885001) (lf 6936714436824497684488) (lf 16711885001) (lf 16711885001))) (node (node (lf 24740957921293) (lf 3293453) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538393350187) (lf 116557896908816) (lf 33538393350187) (lf 33538393350187)) (node (lf 4362575921) (lf 17046683706) (lf 4362575921) (lf 4362575921)) (node (lf 15638241477) (lf 76969572433932) (lf 15638241477) (lf 15638241477))) (node (node (lf 44533509398537) (lf 3178809) (lf 44533509398537) (lf 44533509398537)) (node (lf 62126769446957) (lf 1080959575597105180) (lf 62126769446957) (lf 62126769446957)) (node (lf 8560262142083443769480) (lf 1004406080392364044) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846250155) (lf 1098959680723877908) (lf 16846250155) (lf 16846250155))) (node (node (lf 31337759285257) (lf 3309929) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638441930803) (lf 7379481348182792060968) (lf 34638441930803) (lf 34638441930803)) (node (lf 114912858284177) (lf 1004417077522071594) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443662515) (lf 6936777503711955402790) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13356032135) (lf 8389566525) (lf 7674701321951836094524) (lf 13356032135)) (node (lf 1035927981128999046) (lf 14228676692) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 16913006781) (lf 9372026949020989390894) (lf 16913006781) (lf 16913006781)) (node (lf 1728667) (lf 74770549178376) (lf 1728667) (lf 1728667))) (node (node (lf 112159649513604) (lf 3440925) (lf 112159649513604) (lf 112159649513604)) (node (lf 61026184060971) (lf 92369177608216) (lf 61026184060971) (lf 61026184060971)) (node (lf 1613893) (lf 138551351017536) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 8781496932788888633356) (lf 15638257863) (lf 15638257863))) (node (node (lf 82814444134824463330082835) (lf 3260741) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 92487031301390908245950482) (lf 136347495383068) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12248998395249496195084) (lf 116008409235476) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 69826572574799) (lf 8560036937906308562980) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671579275) (lf 3375481) (lf 10671579275) (lf 10671579275)) (node (lf 855784546461073558) (lf 109962437656616) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728707) (lf 122607492333618) (lf 1728707) (lf 1728707)) (node (lf 112434676543674628493180980) (lf 855777391849898026) (lf 112434676543674628493180980) (lf 112434676543674628493180980))))) (node (node (node (node (lf 1597573) (lf 2023543) (lf 8781496949281563050026) (lf 1597573)) (node (lf 2080579601) (lf 3244417) (lf 2080579601) (lf 2080579601)) (node (lf 66524279119913) (lf 1080959575597105196) (lf 66524279119913) (lf 66524279119913)) (node (lf 581655) (lf 950373883201585212) (lf 581655) (lf 581655))) (node (node (lf 92919001391241) (lf 9408965512754617893054) (lf 92919001391241) (lf 92919001391241)) (node (lf 57728186064937) (lf 7084261372214724771856) (lf 57728186064937) (lf 57728186064937)) (node (lf 69823216672815) (lf 136351522422836) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826975) (lf 8560226073697495678984) (lf 1826975) (lf 1826975))) (node (node (lf 96217938911371) (lf 3326247) (lf 96217938911371) (lf 96217938911371)) (node (lf 96218744414351) (lf 9150449835259330035736) (lf 96218744414351) (lf 96218744414351)) (node (lf 15503794375) (lf 139651802185806) (lf 15503794375) (lf 15503794375)) (node (lf 136904835915977) (lf 1044913185855307790) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 117108257235077) (lf 3490127) (lf 117108257235077) (lf 117108257235077)) (node (lf 64324987412501) (lf 8855220868584682405918) (lf 64324987412501) (lf 64324987412501)) (node (lf 100948774286038799349235726) (lf 1044957720103157796) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131407411798191) (lf 6936777502612443775012) (lf 131407411798191) (lf 131407411798191)))) (node (node (node (lf 2483200005) (lf 66528440393785) (lf 1098981670956531760) (lf 2483200005)) (node (lf 88255274414891845003001860) (lf 13087473688) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 94905178124558541550665770) (lf 13422362668) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2023575) (lf 639585917098639368) (lf 2023575) (lf 2023575))) (node (node (lf 10403029131) (lf 3252619) (lf 10403029131) (lf 10403029131)) (node (lf 32438747488267) (lf 8855220860888101011472) (lf 32438747488267) (lf 32438747488267)) (node (lf 1144019871287591070) (lf 139650191573046) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1925315) (lf 8560027917512914272268) (lf 1925315) (lf 1925315))) (node (node (lf 26939175854089) (lf 3227955) (lf 26939175854089) (lf 26939175854089)) (node (lf 26941189365777) (lf 783718697226534940) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912455614601) (lf 122604673695752) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150634525732254580904) (lf 6936723450620822208532) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10671562903) (lf 3391835) (lf 10671562903) (lf 10671562903)) (node (lf 134702322573477) (lf 131951999451166) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843434573) (lf 116009885630506) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584161873) (lf 6936741474914936373286) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 2617319431) (lf 8523849851) (lf 9003056040948131495986) (lf 2617319431)) (node (lf 100617059377319) (lf 954870335466537012) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738221912093) (lf 8855301942174068244526) (lf 35738221912093) (lf 35738221912093)) (node (lf 761931) (lf 747672308692598792) (lf 761931) (lf 761931))) (node (node (lf 42333143932933) (lf 3424531) (lf 42333143932933) (lf 42333143932933)) (node (lf 33538124898317) (lf 139647641436176) (lf 33538124898317) (lf 33538124898317)) (node (lf 532529) (lf 9150485886046581620800) (lf 532529) (lf 532529)) (node (lf 1876133) (lf 1044912086343614476) (lf 1876133) (lf 1876133))) (node (node (lf 114908697059465) (lf 3359035) (lf 114908697059465) (lf 114908697059465)) (node (lf 62125695639569) (lf 864790088797028380) (lf 62125695639569) (lf 62125695639569)) (node (lf 99740291179273090748661770) (lf 1004396184921784334) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16980467917) (lf 936830091722686484) (lf 16980467917) (lf 16980467917))) (node (node (lf 119307280490633) (lf 3342703) (lf 119307280490633) (lf 119307280490633)) (node (lf 65424767508519) (lf 9371729708147047514152) (lf 65424767508519) (lf 65424767508519)) (node (lf 132505178579089) (lf 1098994318964588586) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007157) (lf 855775192826708006) (lf 2007157) (lf 2007157)))) (node (node (node (lf 40133852274697) (lf 16980598973) (lf 8781532987974186729532) (lf 40133852274697)) (node (lf 31338833174565) (lf 16107724912) (lf 31338833174565) (lf 31338833174565)) (node (lf 35738356244535) (lf 12080070708) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956932425629850) (lf 936823494652854280) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 43432789811215) (lf 3359007) (lf 43432789811215) (lf 43432789811215)) (node (lf 34637904994319) (lf 95667712540696) (lf 34637904994319) (lf 34637904994319)) (node (lf 97926681115941660810297348) (lf 9298276011418640646208) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 6936642382528994508814) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013723795) (lf 3424585) (lf 12013723795) (lf 12013723795)) (node (lf 133602945163411) (lf 13690830876) (lf 133602945163411) (lf 133602945163411)) (node (lf 14027432139) (lf 950350791846445092) (lf 14027432139) (lf 14027432139)) (node (lf 69826438324271) (lf 765702100364902436) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 33537050976269) (lf 3187075) (lf 33537050976269) (lf 33537050976269)) (node (lf 1107989974220062870) (lf 9371873823335123632168) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 64327403610181) (lf 950363986925699122) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641320629) (lf 1071950177184907306) (lf 136905641320629) (lf 136905641320629))))) (node (node (node (node (lf 1204363) (lf 7986798647) (lf 855781789896425520) (lf 1204363)) (node (lf 4362313753) (lf 878294295977984016) (lf 4362313753) (lf 4362313753)) (node (lf 66524816023577) (lf 864790088797028396) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827033) (lf 1071972722408276028) (lf 1827033) (lf 1827033))) (node (node (lf 6198790635083801870468) (lf 8523817073) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402149) (lf 7084306408210998558736) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115691372703) (lf 1116992771199549494) (lf 106115691372703) (lf 106115691372703)) (node (lf 942183) (lf 6936615359831718608908) (lf 942183) (lf 942183))) (node (node (lf 113811198828687) (lf 3375405) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403384971407) (lf 112160387203096) (lf 131403384971407) (lf 131403384971407)) (node (lf 8486430125394151096454) (lf 139652204838996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388489) (lf 7674692289463813898254) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 954846693886673028) (lf 3391829) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64325255864357) (lf 9371765731446508404766) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912858300559) (lf 950352991003951142) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372026984762366017742) (lf 1044925280483213348) (lf 9372026984762366017742) (lf 9372026984762366017742)))) (node (node (node (lf 10000343173) (lf 66528305946681) (lf 1044949469739221040) (lf 10000343173)) (node (lf 125356406538405) (lf 131954482479132) (lf 125356406538405) (lf 125356406538405)) (node (lf 35738222026805) (lf 16107044908) (lf 35738222026805) (lf 35738222026805)) (node (lf 8120901717) (lf 6051198663690790535176) (lf 8120901717) (lf 8120901717))) (node (node (lf 11476787339) (lf 3350935) (lf 11476787339) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 9150404794865009737744) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 35738356260913) (lf 1135012667535654970) (lf 35738356260913) (lf 35738356260913)) (node (lf 7852597349) (lf 6936723446222775697420) (lf 7852597349) (lf 7852597349))) (node (node (lf 1140957193) (lf 3424565) (lf 1140957193) (lf 1140957193)) (node (lf 62125695688745) (lf 11274616860) (lf 62125695688745) (lf 62125695688745)) (node (lf 128107668906181) (lf 950373879711924232) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449960491) (lf 6936741465019331723284) (lf 7449960491) (lf 7449960491))) (node (node (lf 12282159251) (lf 3514795) (lf 12282159251) (lf 12282159251)) (node (lf 134702859460757) (lf 9372026940224896368670) (lf 134702859460757) (lf 134702859460757)) (node (lf 62127843418185) (lf 93464058855466) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488242360368) (lf 801731996492890150) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 9597689991) (lf 8255266875) (lf 1044938474622779448) (lf 9597689991)) (node (lf 127005875314855) (lf 1597498) (lf 127005875314855) (lf 127005875314855)) (node (lf 68723570745373) (lf 112161863598126) (lf 68723570745373) (lf 68723570745373)) (node (lf 1007643) (lf 8560036922513145774088) (lf 1007643) (lf 1007643))) (node (node (lf 81000834017446539126980612) (lf 3293461) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538124849165) (lf 83566776254488) (lf 33538124849165) (lf 33538124849165)) (node (lf 12953567420) (lf 113262583201856) (lf 12953567420) (lf 12953567420)) (node (lf 1892455) (lf 846753699786588172) (lf 1892455) (lf 1892455))) (node (node (lf 936828446616682632) (lf 3506491) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 91882494582086001678942224) (lf 900819985864507420) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 13893197963) (lf 1004406080526581774) (lf 13893197963) (lf 13893197963)) (node (lf 16980418765) (lf 8560136008302017871892) (lf 16980418765) (lf 16980418765))) (node (node (lf 972861642219094152) (lf 3482023) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 93696104730989123407855638) (lf 11274764328) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1080978823360118928) (lf 116011093688368) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 68727597867061) (lf 7231970444888118886438) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 79791760605864921497911300) (lf 16980353213) (lf 8781695117560772362300) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 16913031292) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738356211759) (lf 105565196386356) (lf 35738356211759) (lf 35738356211759)) (node (lf 8389369933) (lf 846751500763332616) (lf 8389369933) (lf 8389369933))) (node (node (lf 43433863536647) (lf 3490079) (lf 43433863536647) (lf 43433863536647)) (node (lf 25841409253391) (lf 9150395792063801491480) (lf 25841409253391) (lf 25841409253391)) (node (lf 117111747289221) (lf 136352864600136) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 747675606690611214) (lf 1908841) (lf 1908841))) (node (node (lf 29139004497941) (lf 3244363) (lf 29139004497941) (lf 29139004497941)) (node (lf 133052988022930) (lf 16643981340) (lf 133052988022930) (lf 133052988022930)) (node (lf 114912724033677) (lf 116009482977316) (lf 114912724033677) (lf 114912724033677)) (node (lf 110621361574202983892762670) (lf 8560054952304818077732) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 4228112399) (lf 3416479) (lf 4228112399) (lf 4228112399)) (node (lf 31339772813337) (lf 9371900844932887904296) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762974726248130400632852) (lf 1099000916571226162) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028069) (lf 8781451913285289263146) (lf 139104933028069) (lf 139104933028069)))))) (node (node (node (node (node (lf 155655) (lf 136905641074869) (lf 1044928579018096682) (lf 155655)) (node (lf 999903581552459926) (lf 3359103) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 31339772715033) (lf 9150666016837537234984) (lf 31339772715033) (lf 31339772715033)) (node (lf 9002984002601856041108) (lf 127557509644344) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 92919001325703) (lf 140204578889919) (lf 92919001325703) (lf 92919001325703)) (node (lf 31339370061861) (lf 83572547584016) (lf 31339370061861) (lf 31339370061861)) (node (lf 34638576148527) (lf 109963242962996) (lf 34638576148527) (lf 34638576148527)) (node (lf 16980353229) (lf 7231970428395444469768) (lf 16980353229) (lf 16980353229))) (node (node (lf 113809185431691) (lf 3309861) (lf 113809185431691) (lf 113809185431691)) (node (lf 61026049777679) (lf 10201022488) (lf 61026049777679) (lf 61026049777679)) (node (lf 8412670172895966150788) (lf 136353133035596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807456308923179341512744) (lf 6936741461720796839950) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 83418980840614172431630340) (lf 3457357) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638579221) (lf 7600815249972386922526) (lf 31339638579221) (lf 31339638579221)) (node (lf 8117504253868195217548) (lf 122606552809508) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192058063) (lf 855774093315014692) (lf 132507192058063) (lf 132507192058063)))) (node (node (node (lf 872488965) (lf 17114783987) (lf 127550328602672) (lf 872488965)) (node (lf 319523) (lf 878288798956634136) (lf 319523) (lf 319523)) (node (lf 94300641405253634983526424) (lf 12214255660) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 2023635) (lf 1099009165123027054) (lf 2023635) (lf 2023635))) (node (node (lf 7379454317793767399556) (lf 8389533761) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1044928033423917192) (lf 810727101253910544) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 105015642808479) (lf 9298023804341949300790) (lf 105015642808479) (lf 105015642808479)) (node (lf 1925349) (lf 9002677717688710758412) (lf 1925349) (lf 1925349))) (node (node (lf 7600842271574581174406) (lf 3506479) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 855780147877691534) (lf 136349643374616) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 57729796874249) (lf 138555109113976) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803273) (lf 738671705970737172) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1237015) (lf 3359063) (lf 1237015) (lf 1237015)) (node (lf 93089501971846011145191444) (lf 1144001175226892318) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8781650092566125297862) (lf 122606687027238) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372022478413690945710) (lf 8560136017098110894116) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 13221601413) (lf 1121531563521933528) (lf 1044932977064607794) (lf 13221601413)) (node (lf 30239724216359) (lf 13087604776) (lf 30239724216359) (lf 30239724216359)) (node (lf 33539064504349) (lf 98967723868206) (lf 33539064504349) (lf 33539064504349)) (node (lf 14564368585) (lf 6125057697579801018376) (lf 14564368585) (lf 14564368585))) (node (node (lf 1155085) (lf 3178765) (lf 1155085) (lf 1155085)) (node (lf 15704875146) (lf 109960827043856) (lf 15704875146) (lf 15704875146)) (node (lf 4362592305) (lf 16107044922) (lf 4362592305) (lf 4362592305)) (node (lf 6778560549) (lf 7010528436916257636364) (lf 6778560549) (lf 6778560549))) (node (node (lf 44533509398541) (lf 3424567) (lf 44533509398541) (lf 44533509398541)) (node (lf 26941055115281) (lf 136347495268380) (lf 26941055115281) (lf 26941055115281)) (node (lf 7969930299079227113608) (lf 950352989259120652) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846282987) (lf 846758097833033748) (lf 16846282987) (lf 16846282987))) (node (node (lf 1253401) (lf 3178857) (lf 1253401) (lf 1253401)) (node (lf 1098977826827436180) (lf 6715398561528040243240) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 132505178595533) (lf 950363986388828202) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507124957392) (lf 1044926379994775590) (lf 132507124957392) (lf 132507124957392)))) (node (node (node (lf 11208351879) (lf 17114816747) (lf 1044949469739221048) (lf 11208351879)) (node (lf 819750800968704134) (lf 13691805772) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12886450356) (lf 136351119769646) (lf 12886450356) (lf 12886450356)) (node (lf 1810587) (lf 7674611221371986198536) (lf 1810587) (lf 1810587))) (node (node (lf 918813498284261508) (lf 3490073) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941189349415) (lf 6641584554839210524696) (lf 26941189349415) (lf 26941189349415)) (node (lf 1614019) (lf 9298113881832055013440) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 7231970430594467725324) (lf 6912794663) (lf 6912794663))) (node (node (lf 3422724115) (lf 3547567) (lf 3422724115) (lf 3422724115)) (node (lf 32439284424723) (lf 105557411708956) (lf 32439284424723) (lf 32439284424723)) (node (lf 51132458639373) (lf 950349691261059092) (lf 51132458639373) (lf 51132458639373)) (node (lf 138554170441932) (lf 747687701855387684) (lf 138554170441932) (lf 138554170441932))) (node (node (lf 3959660571) (lf 3309941) (lf 3959660571) (lf 3959660571)) (node (lf 135802505322675) (lf 8855301938875533361192) (lf 135802505322675) (lf 135802505322675)) (node (lf 942163) (lf 127558314950704) (lf 942163) (lf 942163)) (node (lf 64328208916533) (lf 801734195516145706) (lf 64328208916533) (lf 64328208916533))))) (node (node (node (node (lf 1106053) (lf 9298276040563618513076) (lf 7231970447087142141994) (lf 1106053)) (node (lf 2080612377) (lf 3473791) (lf 2080612377) (lf 2080612377)) (node (lf 35737953542169) (lf 95661404307500) (lf 35737953542169) (lf 35737953542169)) (node (lf 729111) (lf 855787288863948860) (lf 729111) (lf 729111))) (node (node (lf 110510650499205) (lf 1148555360443547838) (lf 110510650499205) (lf 110510650499205)) (node (lf 57728185999397) (lf 864770297587531792) (lf 57728185999397) (lf 57728185999397)) (node (lf 69823216705583) (lf 116560312827956) (lf 69823216705583) (lf 69823216705583)) (node (lf 778271) (lf 7674701293364533772296) (lf 778271) (lf 778271))) (node (node (lf 96217938927759) (lf 3227943) (lf 96217938927759) (lf 96217938927759)) (node (lf 91277957943850287122137102) (lf 7822284261949826400280) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 4899528711) (lf 131955220676686) (lf 4899528711) (lf 4899528711)) (node (lf 136905372803303) (lf 1044913185855242254) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 117108257235091) (lf 3408207) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325524299827) (lf 819741997224263710) (lf 64325524299827) (lf 64325524299827)) (node (lf 61028331806735) (lf 950367284521107492) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507191861423) (lf 1071946878650023972) (lf 132507191861423) (lf 132507191861423)))) (node (node (node (lf 1409392645) (lf 16577781943) (lf 936852081955274800) (lf 1409392645)) (node (lf 29140078370853) (lf 878307490654584856) (lf 29140078370853) (lf 29140078370853)) (node (lf 33539064487979) (lf 475180) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826967) (lf 6936606350433440595976) (lf 1826967) (lf 1826967))) (node (node (lf 2885804043) (lf 3187075) (lf 2885804043) (lf 2885804043)) (node (lf 32438747504683) (lf 1080943082922672144) (lf 32438747504683) (lf 32438747504683)) (node (lf 864796144030826654) (lf 131953610063926) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990887) (lf 738667308461096972) (lf 1990887) (lf 1990887))) (node (node (lf 26939175854093) (lf 3244337) (lf 26939175854093) (lf 26939175854093)) (node (lf 1071961176664227982) (lf 10603446300) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 99135754527527676485877768) (lf 950349690455752712) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150666052579048063176) (lf 7674584206371291693076) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3691241495) (lf 3490135) (lf 3691241495) (lf 3691241495)) (node (lf 103915996995733) (lf 112160789856286) (lf 103915996995733) (lf 103915996995733)) (node (lf 8781650092016033906830) (lf 1044951123167608870) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211025) (lf 9003056033251550101540) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 7231862348606289805445) (lf 136905708339416) (lf 7674692309255023198258) (lf 7231862348606289805445)) (node (lf 88859811120685952419553314) (lf 107214061125678) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 68723570860061) (lf 11677417518) (lf 68723570860061) (lf 68723570860061)) (node (lf 14564270233) (lf 8560027915313891016712) (lf 14564270233) (lf 14564270233))) (node (node (lf 42333143965709) (lf 3211535) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055131661) (lf 131951059927056) (lf 26941055131661) (lf 26941055131661)) (node (lf 4362543153) (lf 1144046255204073530) (lf 4362543153) (lf 4362543153)) (node (lf 15638241445) (lf 846753699786522636) (lf 15638241445) (lf 15638241445))) (node (node (lf 5436219409) (lf 3277113) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672337) (lf 1135002771930857500) (lf 62125695672337) (lf 62125695672337)) (node (lf 8560262142083443753096) (lf 950349690858405902) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15772246187) (lf 801722101290909716) (lf 15772246187) (lf 15772246187))) (node (node (lf 3825410057) (lf 3342697) (lf 3825410057) (lf 3825410057)) (node (lf 31339772796967) (lf 7600842277067709333544) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178595473) (lf 1044951123436044330) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577880243) (lf 7010564480006927826982) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 7305658333200028598407) (lf 14020088513050675216444) (lf 8781505966376422457404) (lf 7305658333200028598407)) (node (lf 1035927981531652230) (lf 1080980471888609364) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16912982196) (lf 100067638165556) (lf 16912982196) (lf 16912982196)) (node (lf 2056395) (lf 846751500763267080) (lf 2056395) (lf 2056395))) (node (node (lf 112159850864772) (lf 3473693) (lf 112159850864772) (lf 112159850864772)) (node (lf 34637904994343) (lf 810731499300421656) (lf 34637904994343) (lf 34637904994343)) (node (lf 46734412161093) (lf 139650862661696) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 9002857861673805905932) (lf 15638257831) (lf 15638257831))) (node (node (lf 10134659219) (lf 3293509) (lf 10134659219) (lf 10134659219)) (node (lf 100617462112403) (lf 138546787074076) (lf 100617462112403) (lf 100617462112403)) (node (lf 12249052440094493458444) (lf 116008409301012) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 69826572574767) (lf 9002758795676143108132) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 86871821664394) (lf 3408249) (lf 86871821664394) (lf 86871821664394)) (node (lf 1107989974220161190) (lf 7822338313941447966760) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1990867) (lf 846774592051052594) (lf 1990867) (lf 1990867)) (node (lf 112434676557187076642734132) (lf 882798990016774186) (lf 112434676557187076642734132) (lf 112434676557187076642734132))))) (node (node (node (node (lf 1138823) (lf 8523817079) (lf 9003056036550084984874) (lf 1138823)) (node (lf 4362330137) (lf 3309953) (lf 4362330137) (lf 4362330137)) (node (lf 66524279119897) (lf 1116988373152940076) (lf 66524279119897) (lf 66524279119897)) (node (lf 974871) (lf 1004417078730031164) (lf 974871) (lf 974871))) (node (node (lf 110511187435657) (lf 8523849849) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727649128457) (lf 86871082516496) (lf 57727649128457) (lf 57727649128457)) (node (lf 69823216672799) (lf 138550545711156) (lf 69823216672799) (lf 69823216672799)) (node (lf 843877) (lf 8781587002582412951560) (lf 843877) (lf 843877))) (node (node (lf 113810124955787) (lf 3162411) (lf 113810124955787) (lf 113810124955787)) (node (lf 131403384971431) (lf 9298023787849274884120) (lf 131403384971431) (lf 131403384971431)) (node (lf 13490512007) (lf 131955623329876) (lf 13490512007) (lf 13490512007)) (node (lf 136904835915945) (lf 1071934784022183950) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 117110136316053) (lf 3539279) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538930286629) (lf 98966650126366) (lf 33538930286629) (lf 33538930286629)) (node (lf 100949364644900102929465358) (lf 1071972720797663268) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773452495) (lf 9002812838871671652388) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 4630683653) (lf 8121131113) (lf 1044939574134423600) (lf 4630683653)) (node (lf 99517145063557) (lf 1144021517937393688) (lf 99517145063557) (lf 99517145063557)) (node (lf 94905178124558541550665754) (lf 13690830892) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002143725928598) (lf 6936615357632695353352) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 11476770955) (lf 3285391) (lf 11476770955) (lf 11476770955)) (node (lf 58827831894059) (lf 98965710602256) (lf 58827831894059) (lf 58827831894059)) (node (lf 9371810785588483047582) (lf 900825483422728250) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990851) (lf 9002749775282748817420) (lf 1990851) (lf 1990851))) (node (node (lf 44531361898505) (lf 3277107) (lf 44531361898505) (lf 44531361898505)) (node (lf 62125695688749) (lf 819747494782369820) (lf 62125695688749) (lf 62125695688749)) (node (lf 128106595147913) (lf 116007603994632) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579047833768) (lf 765693303735009300) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10268893319) (lf 3440987) (lf 10268893319) (lf 10268893319)) (node (lf 134702322573461) (lf 136350046027806) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535523155985) (lf 93464864096298) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584161841) (lf 7010528451209908797478) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 4764803079) (lf 8389615675) (lf 855787287454646328) (lf 4764803079)) (node (lf 96218610196615) (lf 13087703092) (lf 96218610196615) (lf 96218610196615)) (node (lf 68723839311901) (lf 9298023799943902789678) (lf 68723839311901) (lf 68723839311901)) (node (lf 1007709) (lf 6936723444023752441864) (lf 1007709) (lf 1007709))) (node (node (lf 42334217805837) (lf 3178773) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538393350181) (lf 756688302966538264) (lf 33538393350181) (lf 33538393350181)) (node (lf 12953567420) (lf 112163071557696) (lf 12953567420) (lf 12953567420)) (node (lf 16443547845) (lf 1098955282677366796) (lf 16443547845) (lf 16443547845))) (node (node (lf 114908697043081) (lf 3391803) (lf 114908697043081) (lf 114908697043081)) (node (lf 62126769446929) (lf 12080021532) (lf 62126769446929) (lf 62126769446929)) (node (lf 13893214411) (lf 122605076348942) (lf 13893214411) (lf 13893214411)) (node (lf 16980517093) (lf 1098959680723943444) (lf 16980517093) (lf 16980517093))) (node (node (lf 84122707067016) (lf 3375473) (lf 84122707067016) (lf 84122707067016)) (node (lf 34638307680295) (lf 98967321215016) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178546321) (lf 116010422517808) (lf 132505178546321) (lf 132505178546321)) (node (lf 68727329415253) (lf 936839987327336486) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 40134926016521) (lf 16980549853) (lf 9002893916859104002108) (lf 40134926016521)) (node (lf 22542605918217) (lf 16643981347) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356244527) (lf 1116991671687921716) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241820749) (lf 1044909887320358920) (lf 6241820749) (lf 6241820749))) (node (node (lf 43433863553039) (lf 3408159) (lf 43433863553039) (lf 43433863553039)) (node (lf 61027123601455) (lf 7379508360984463310872) (lf 61027123601455) (lf 61027123601455)) (node (lf 97926681115943859833552900) (lf 9372062987713613070400) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 738668407435853838) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013756563) (lf 3457353) (lf 12013756563) (lf 12013756563)) (node (lf 100067639189650) (lf 13825064988) (lf 100067639189650) (lf 100067639189650)) (node (lf 13758980293) (lf 1004393987374891044) (lf 13758980293) (lf 13758980293)) (node (lf 69826438291535) (lf 6936741473815424745508) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 85837127663780156267462668) (lf 3219847) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9076653868811560468630) (lf 116559507521576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135043605) (lf 936846585403932722) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576213) (lf 1098971775351783466) (lf 139104664576213) (lf 139104664576213))))) (node (node (node (node (lf 1597579) (lf 16712130803) (lf 1098976173398310960) (lf 1597579)) (node (lf 4362313745) (lf 878307490117713936) (lf 4362313745) (lf 4362313745)) (node (lf 66524279021593) (lf 12080021548) (lf 66524279021593) (lf 66524279021593)) (node (lf 1777863) (lf 1071979319478042684) (lf 1777863) (lf 1777863))) (node (node (lf 7379382255801213173892) (lf 8523817025) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402121) (lf 7379454313390888255504) (lf 128104447402121) (lf 128104447402121)) (node (lf 140200686117047) (lf 1144014369366425654) (lf 140200686117047) (lf 140200686117047)) (node (lf 843843) (lf 6051198665889813790732) (lf 843843) (lf 843843))) (node (node (lf 6420178585566483398790) (lf 3391789) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015105872015) (lf 113259898847256) (lf 105015105872015) (lf 105015105872015)) (node (lf 1646665) (lf 9372081013107238862932) (lf 1646665) (lf 1646665)) (node (lf 132506789388457) (lf 8560136005003482988558) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 954862087250813074) (lf 3424597) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64325255864341) (lf 954849988058759198) (lf 64325255864341) (lf 64325255864341)) (node (lf 131405666967695) (lf 1004396186532397094) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372026984762366017710) (lf 1098968476816965668) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 11074084997) (lf 8121032761) (lf 1099005860212703280) (lf 11074084997)) (node (lf 125355601207428) (lf 138551552344092) (lf 125355601207428) (lf 125355601207428)) (node (lf 35738222026797) (lf 16643981356) (lf 35738222026797) (lf 35738222026797)) (node (lf 5973385241) (lf 6272559592575707807752) (lf 5973385241) (lf 5973385241))) (node (node (lf 13624270987) (lf 3514795) (lf 13624270987) (lf 13624270987)) (node (lf 129204361715851) (lf 9664151568) (lf 129204361715851) (lf 129204361715851)) (node (lf 4362592317) (lf 1144019866924613690) (lf 4362592317) (lf 4362592317)) (node (lf 7047258181) (lf 765688905688498188) (lf 7047258181) (lf 7047258181))) (node (node (lf 26939175837705) (lf 3506485) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416622097) (lf 1080956277062172700) (lf 35737416622097) (lf 35737416622097)) (node (lf 128106595131529) (lf 1004417075240370184) (lf 128106595131529) (lf 128106595131529)) (node (lf 1958123) (lf 8781415872393642328084) (lf 1958123) (lf 1958123))) (node (node (lf 10671546503) (lf 3162467) (lf 10671546503) (lf 10671546503)) (node (lf 134702322458773) (lf 954855485616783400) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843418129) (lf 116009885696042) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194345) (lf 91263223595046) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 10134560903) (lf 17114833147) (lf 1071960072789655608) (lf 10134560903)) (node (lf 127004935774343) (lf 13087801408) (lf 127004935774343) (lf 127004935774343)) (node (lf 95507501207548606221221916) (lf 113261375242286) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 104576584825608356753915930) (lf 765686706665242632) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 81000834017453136196747268) (lf 3375385) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11068316686594672508964) (lf 10200776728) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1581246) (lf 8855365002464456196160) (lf 1581246) (lf 1581246)) (node (lf 7449944167) (lf 882782497342423052) (lf 7449944167) (lf 7449944167))) (node (node (lf 114358941237388) (lf 3522875) (lf 114358941237388) (lf 114358941237388)) (node (lf 91882494649641645491159056) (lf 954863182198259740) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8634004080183119200394) (lf 1004417075643023374) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1135039063198040268) (lf 8781505944386189901844) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 118757524684936) (lf 3178869) (lf 118757524684936) (lf 118757524684936)) (node (lf 93696104730989123407757334) (lf 7379562412976084877352) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1080978823360086160) (lf 122608163455024) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 66528306045013) (lf 7674692302657953431590) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 79791760605869320014209030) (lf 1139548161054572732) (lf 9003056046445689634876) (lf 79791760605869320014209030)) (node (lf 57727649128487) (lf 17046683683) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738356211743) (lf 8855301945472603127860) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241755165) (lf 855758700152291336) (lf 6241755165) (lf 6241755165))) (node (node (lf 43433863667727) (lf 3293473) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026049810471) (lf 100065759117336) (lf 61026049810471) (lf 61026049810471)) (node (lf 8412670172896167502018) (lf 138551887888456) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66528037642313) (lf 6936723447322287325198) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 46731190542357) (lf 3342667) (lf 46731190542357) (lf 46731190542357)) (node (lf 133053122240658) (lf 16912449564) (lf 133053122240658) (lf 133053122240658)) (node (lf 14027432077) (lf 122606552743972) (lf 14027432077) (lf 14027432077)) (node (lf 140203907735787) (lf 9002776810074652622884) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 86441664369572064459407374) (lf 3441021) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 66524279136309) (lf 131952670539816) (lf 66524279136309) (lf 66524279136309)) (node (lf 134704470204565) (lf 116011093688376) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028053) (lf 9002812842170206535722) (lf 139104933028053) (lf 139104933028053)))))) (node (node (node (node (node (lf 155659) (lf 139104664461525) (lf 1071950177184972842) (lf 155659)) (node (lf 999903581552459918) (lf 3383707) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 66524279136297) (lf 9372080988917983051816) (lf 66524279136297) (lf 66524279136297)) (node (lf 9003002017000365523092) (lf 127558314950712) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 110511187370119) (lf 140204578824383) (lf 110511187370119) (lf 110511187370119)) (node (lf 26940786647049) (lf 79167790219280) (lf 26940786647049) (lf 26940786647049)) (node (lf 34638576148511) (lf 9150485879449511854132) (lf 34638576148511) (lf 34638576148511)) (node (lf 138553297895628) (lf 7674692286165279014920) (lf 138553297895628) (lf 138553297895628))) (node (node (lf 87420906365063) (lf 3326245) (lf 87420906365063) (lf 87420906365063)) (node (lf 91276186993368266130636814) (lf 1116976278525132824) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1630279) (lf 138552156323916) (lf 1630279) (lf 1630279)) (node (lf 108807751456828358694338600) (lf 8560054940210190172174) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 83418980840616371454885892) (lf 3490125) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 64325255864371) (lf 92369580261406) (lf 64325255864371) (lf 64325255864371)) (node (lf 1695823) (lf 950362886474530852) (lf 1695823) (lf 1695823)) (node (lf 132507192058031) (lf 882795691481890852) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 1409359877) (lf 16577880247) (lf 134148203675696) (lf 1409359877)) (node (lf 352291) (lf 878294296514854936) (lf 352291) (lf 352291)) (node (lf 94300641436780481642561560) (lf 1080963973643681836) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1728663) (lf 5239505895649074839560) (lf 1728663) (lf 1728663))) (node (node (lf 1138699) (lf 8121098305) (lf 1138699) (lf 1138699)) (node (lf 127554691580040) (lf 819734300642869264) (lf 127554691580040) (lf 127554691580040)) (node (lf 140200551833775) (lf 9371810780636921724982) (lf 140200551833775) (lf 140200551833775)) (node (lf 1990885) (lf 6272631652368769122316) (lf 1990885) (lf 1990885))) (node (node (lf 7600842271574514024582) (lf 3522863) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1071961176664260774) (lf 138548666662936) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 99135754527527676485877828) (lf 139654620758136) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803241) (lf 6567779561946705330196) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2080579607) (lf 3408215) (lf 2080579607) (lf 2080579607)) (node (lf 93091568025198314593337364) (lf 105563719991326) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8191291231262545068174) (lf 950362886608748582) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974385) (lf 8781496945983028166692) (lf 1974385) (lf 1974385)))) (node (node (node (lf 11074183301) (lf 136905708437736) (lf 1071954575231483954) (lf 11074183301)) (node (lf 30239724199943) (lf 98960543219756) (lf 30239724199943) (lf 30239724199943)) (node (lf 68723570860085) (lf 819750793585803310) (lf 68723570860085) (lf 68723570860085)) (node (lf 16711885013) (lf 738665108900970504) (lf 16711885013) (lf 16711885013))) (node (node (lf 24740957888523) (lf 3195149) (lf 24740957888523) (lf 24740957888523)) (node (lf 128654538793098) (lf 112159850332176) (lf 128654538793098) (lf 128654538793098)) (node (lf 35738222010417) (lf 16643981370) (lf 35738222010417) (lf 35738222010417)) (node (lf 1908965) (lf 9002776796880513089548) (lf 1908965) (lf 1908965))) (node (node (lf 3288473609) (lf 3473719) (lf 3288473609) (lf 3288473609)) (node (lf 62125695672361) (lf 864786790262095900) (lf 62125695672361) (lf 62125695672361)) (node (lf 8560226109437932765320) (lf 122604942131212) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 855765297221992468) (lf 16040943819) (lf 16040943819))) (node (node (lf 1677893641) (lf 3211625) (lf 1677893641) (lf 1677893641)) (node (lf 1098981675319459988) (lf 783718698031890472) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 114912858316945) (lf 950367284923760682) (lf 114912858316945) (lf 114912858316945)) (node (lf 1990771) (lf 1071947978161651750) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13355835527) (lf 1144052860663513322) (lf 1098992666072973368) (lf 13355835527)) (node (lf 1035927981531660455) (lf 1080976073842098252) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 138551351550132) (lf 138550143057966) (lf 138551351550132) (lf 138551351550132)) (node (lf 1728715) (lf 8781415865796572561416) (lf 1728715) (lf 1728715))) (node (node (lf 918813498284261508) (lf 3375389) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34637904994347) (lf 7379454317788934766616) (lf 34637904994347) (lf 34637904994347)) (node (lf 1630403) (lf 131954281152576) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 7674692288364302270476) (lf 16040927463) (lf 16040927463))) (node (node (lf 3422740499) (lf 3178821) (lf 3422740499) (lf 3422740499)) (node (lf 63225878470707) (lf 116553870163996) (lf 63225878470707) (lf 63225878470707)) (node (lf 12249052440094493458500) (lf 1004392886789505044) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 138554573095116) (lf 6936723459416915230756) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 3959676955) (lf 3342709) (lf 3959676955) (lf 3959676955)) (node (lf 105015642742935) (lf 9298023796645367906344) (lf 105015642742935) (lf 105015642742935)) (node (lf 679955) (lf 130856849883184) (lf 679955) (lf 679955)) (node (lf 112434676557187077582389300) (lf 93462246850602) (lf 112434676557187077582389300) (lf 112434676557187077582389300))))) (node (node (node (node (lf 1138821) (lf 9150688575524852891828) (lf 7674692304856976687146) (lf 1138821)) (node (lf 2080612369) (lf 3506559) (lf 2080612369) (lf 2080612369)) (node (lf 66524816023605) (lf 864786790262095916) (lf 66524816023605) (lf 66524816023605)) (node (lf 680007) (lf 950363987596787772) (lf 680007) (lf 680007))) (node (node (lf 92919001325701) (lf 1148555359906676926) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727112224777) (lf 9663905808) (lf 57727112224777) (lf 57727112224777)) (node (lf 69823216705567) (lf 9150539922645040398388) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827023) (lf 8781505937789120135176) (lf 1827023) (lf 1827023))) (node (node (lf 113810124972175) (lf 3260711) (lf 113810124972175) (lf 113810124972175)) (node (lf 91277957943849737030778894) (lf 105563317338136) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5302181895) (lf 136353267253326) (lf 5302181895) (lf 5302181895)) (node (lf 132506789404873) (lf 6936777490517815869454) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 117110136283283) (lf 3440975) (lf 117110136283283) (lf 117110136283283)) (node (lf 29140480991253) (lf 10603560990) (lf 29140480991253) (lf 29140480991253)) (node (lf 61028197556239) (lf 950373881590972452) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773485263) (lf 1098968476816900132) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 2483134469) (lf 2039929) (lf 1044938474622779440) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 10200834072) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 34638576115755) (lf 136347495383084) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023623) (lf 7674476113383164837896) (lf 2023623) (lf 2023623))) (node (node (lf 5033287691) (lf 3195139) (lf 5033287691) (lf 5033287691)) (node (lf 32438613270539) (lf 7084333429808762830864) (lf 32438613270539) (lf 32438613270539)) (node (lf 1144019871287656622) (lf 136351656640566) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1892547) (lf 6936714439023520940044) (lf 1892547) (lf 1892547))) (node (node (lf 44531361898509) (lf 3162419) (lf 44531361898509) (lf 44531361898509)) (node (lf 26941189365801) (lf 1116979577059786780) (lf 26941189365801) (lf 26941189365801)) (node (lf 99135754527527676485861384) (lf 1004392885984198664) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9150666052579048063144) (lf 9002749779680795328532) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3691175943) (lf 3539287) (lf 3691175943) (lf 3691175943)) (node (lf 134702859460787) (lf 113260301500446) (lf 134702859460787) (lf 134702859460787)) (node (lf 1712209) (lf 1098994318696153126) (lf 1712209) (lf 1712209)) (node (lf 7584210993) (lf 765703199339659302) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 1105927) (lf 136905574121688) (lf 8781496953679609561138) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 13087653934) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738221977629) (lf 1116988373153038382) (lf 35738221977629) (lf 35738221977629)) (node (lf 16711884953) (lf 6272640657369000624136) (lf 16711884953) (lf 16711884953))) (node (node (lf 42334217707533) (lf 3293455) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538124898341) (lf 136349106503696) (lf 33538124898341) (lf 33538124898341)) (node (lf 4362543153) (lf 109964048269376) (lf 4362543153) (lf 4362543153)) (node (lf 2007269) (lf 855760899175481356) (lf 2007269) (lf 2007269))) (node (node (lf 79724190736521) (lf 3309881) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737416572945) (lf 819754091852234780) (lf 35737416572945) (lf 35737416572945)) (node (lf 1663051) (lf 950350790370050062) (lf 1663051) (lf 1663051)) (node (lf 16980517099) (lf 9002812830075578630164) (lf 16980517099) (lf 16980517099))) (node (node (lf 84628054252196339615170568) (lf 3162479) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638441930791) (lf 95668786282536) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178579145) (lf 1071972721200316458) (lf 132505178579145) (lf 132505178579145)) (node (lf 16846315699) (lf 7674647266661679644710) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1122313) (lf 16980599029) (lf 7674728343549600366652) (lf 1122313)) (node (lf 1384489) (lf 16107044899) (lf 1384489) (lf 1384489)) (node (lf 138551351550132) (lf 9150404814656219037748) (lf 138551351550132) (lf 138551351550132)) (node (lf 1663131) (lf 855758700152225800) (lf 1663131) (lf 1663131))) (node (node (lf 1171471) (lf 3490077) (lf 1171471) (lf 1171471)) (node (lf 26941189316623) (lf 819738698689380376) (lf 26941189316623) (lf 26941189316623)) (node (lf 42336097181701) (lf 9150666030031676768320) (lf 42336097181701) (lf 42336097181701)) (node (lf 16577847527) (lf 9003056020057410568204) (lf 16577847527) (lf 16577847527))) (node (node (lf 10403094675) (lf 3375433) (lf 10403094675) (lf 10403094675)) (node (lf 133602945179827) (lf 12885426204) (lf 133602945179827) (lf 133602945179827)) (node (lf 12249052438445024641036) (lf 950363984912433172) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 62129856700463) (lf 765702099828031524) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1946329101) (lf 3424633) (lf 1946329101) (lf 1946329101)) (node (lf 1107989974220161174) (lf 112161460944936) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728659) (lf 950362887414054962) (lf 1728659) (lf 1728659)) (node (lf 139104933028083) (lf 936842186350526506) (lf 139104933028083) (lf 139104933028083))))) (node (node (node (node (lf 1204359) (lf 8121147447) (lf 97860293378096) (lf 1204359)) (node (lf 4362330129) (lf 878285499884830736) (lf 4362330129) (lf 4362330129)) (node (lf 35737953443865) (lf 819754091852234796) (lf 35737953443865) (lf 35737953443865)) (node (lf 103367511432038938879508502) (lf 1044951124644003900) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 110512261177481) (lf 8523849841) (lf 110512261177481) (lf 110512261177481)) (node (lf 57728185999369) (lf 6420223621556246741008) (lf 57728185999369) (lf 57728185999369)) (node (lf 69823216607263) (lf 139650057355316) (lf 69823216607263) (lf 69823216607263)) (node (lf 876645) (lf 9002947931467330224136) (lf 876645) (lf 876645))) (node (node (lf 96217938911367) (lf 3195179) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015105904783) (lf 109961363914776) (lf 105015105904783) (lf 105015105904783)) (node (lf 15503843527) (lf 136353669906516) (lf 15503843527) (lf 15503843527)) (node (lf 128108608430249) (lf 7010609502809062080526) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 117110136283269) (lf 3293521) (lf 117110136283269) (lf 117110136283269)) (node (lf 64325524332597) (lf 819741997492781086) (lf 64325524332597) (lf 64325524332597)) (node (lf 100949364644900102929432590) (lf 1098994318561935396) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773452463) (lf 846766893926121508) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 4630814725) (lf 8121131065) (lf 1071961172301299760) (lf 4630814725)) (node (lf 125906229469349) (lf 107215269134364) (lf 125906229469349) (lf 125906229469349)) (node (lf 94905178124558541550600218) (lf 13825065004) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777753) (lf 7674485120582419595272) (lf 1777753) (lf 1777753))) (node (node (lf 13624254603) (lf 3293443) (lf 13624254603) (lf 13624254603)) (node (lf 90067113590792198824411146) (lf 819734300911386640) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1144019320927797406) (lf 12885426234) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1089999768121016514) (lf 747674507178983436) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 3288473615) (lf 3375413) (lf 3288473615) (lf 3288473615)) (node (lf 35737416622121) (lf 92362869375004) (lf 35737416622121) (lf 35737416622121)) (node (lf 128107132035269) (lf 122604673761288) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052578913616040) (lf 6567806583544469602324) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 12282175639) (lf 3490139) (lf 12282175639) (lf 12282175639)) (node (lf 103915996881045) (lf 138549069316126) (lf 103915996881045) (lf 103915996881045)) (node (lf 62127843434569) (lf 122606955397162) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129454063665) (lf 7231889380094826070054) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 2617368583) (lf 8523833403) (lf 882808885621522488) (lf 2617368583)) (node (lf 127005338443943) (lf 1116999922052169780) (lf 127005338443943) (lf 127005338443943)) (node (lf 33538661785629) (lf 9371810776238875213870) (lf 33538661785629) (lf 33538661785629)) (node (lf 1007699) (lf 7010510420318724866056) (lf 1007699) (lf 1007699))) (node (node (lf 80999653353768227677749252) (lf 3227925) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 83565836730392) (lf 26941055082509) (lf 26941055082509)) (node (lf 12953567420) (lf 8855355995265201438784) (lf 12953567420) (lf 12953567420)) (node (lf 16443547813) (lf 801717703244398604) (lf 16443547813) (lf 16443547813))) (node (node (lf 79724123619464) (lf 3440955) (lf 79724123619464) (lf 79724123619464)) (node (lf 91880723694654925561987088) (lf 1116991671687872540) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 13758980235) (lf 950357387439915022) (lf 13758980235) (lf 13758980235)) (node (lf 16175112397) (lf 7010609506107596963860) (lf 16175112397) (lf 16175112397))) (node (node (lf 972861642219094152) (lf 3408241) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 93694038668630720082395158) (lf 7600878305864728363048) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1080978823360118984) (lf 14160429104) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 64329148440629) (lf 1044926379994841126) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 40134926082057) (lf 16980549821) (lf 8560226102284798001212) (lf 40134926082057)) (node (lf 57727112241189) (lf 16643981379) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738356244511) (lf 7379562419573154644020) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389369941) (lf 1071931485487235080) (lf 8389369941) (lf 8389369941))) (node (node (lf 43432789794827) (lf 3440927) (lf 43432789794827) (lf 43432789794827)) (node (lf 61026184060943) (lf 7822230218754297856024) (lf 61026184060943) (lf 61026184060943)) (node (lf 117111747322053) (lf 116561655005256) (lf 117111747322053) (lf 117111747322053)) (node (lf 15503777959) (lf 6936714440123032567822) (lf 15503777959) (lf 15503777959))) (node (node (lf 7748434236364146507923) (lf 3162443) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133053122248883) (lf 14227767324) (lf 133053122248883) (lf 133053122248883)) (node (lf 13758980237) (lf 950352990869733412) (lf 13758980237) (lf 13758980237)) (node (lf 69826438094895) (lf 7010528450110397169700) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1302559) (lf 3375485) (lf 1302559) (lf 1302559)) (node (lf 35737953558581) (lf 8855392010868080934952) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726248130400632900) (lf 1071972721737187378) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664576181) (lf 801734195918815274) (lf 139104664576181) (lf 139104664576181))))) (node (node (node (node (lf 1597587) (lf 17114800375) (lf 103358120001584) (lf 1597587)) (node (lf 4362280977) (lf 918841536031588368) (lf 4362280977) (lf 4362280977)) (node (lf 94298575369917379513745432) (lf 1080962874132037676) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 2023641) (lf 1098994320172548156) (lf 2023641) (lf 2023641))) (node (node (lf 7379454313395251101828) (lf 8523751489) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447385737) (lf 92368640737296) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115691307167) (lf 7379562420672666271798) (lf 106115691307167) (lf 106115691307167)) (node (lf 942187) (lf 6567707499954620760076) (lf 942187) (lf 942187))) (node (node (lf 7600770206283894702214) (lf 3457325) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131404458746023) (lf 116558433779736) (lf 131404458746023) (lf 131404458746023)) (node (lf 57729796874309) (lf 136355548954736) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899593) (lf 8781496933888400261134) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7822230218758660702340) (lf 3473749) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33538661720085) (lf 10603675678) (lf 33538661720085) (lf 33538661720085)) (node (lf 113813078204559) (lf 122606686961702) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855513644349823500462) (lf 7010609514903689986084) (lf 8855513644349823500462) (lf 8855513644349823500462)))) (node (node (node (lf 13221568645) (lf 113643491687329514818043960) (lf 846774590507515954) (lf 13221568645)) (node (lf 1026919682362613892) (lf 13087522846) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 35738222026781) (lf 16912449580) (lf 35738222026781) (lf 35738222026781)) (node (lf 8120901705) (lf 666607515399782408) (lf 8120901705) (lf 8120901705))) (node (node (lf 11476885643) (lf 3408135) (lf 11476885643) (lf 11476885643)) (node (lf 11678343306) (lf 7527136352371890192400) (lf 11678343306) (lf 11678343306)) (node (lf 35738356228145) (lf 13690830906) (lf 35738356228145) (lf 35738356228145)) (node (lf 7047258149) (lf 6567806579146423091212) (lf 7047258149) (lf 7047258149))) (node (node (lf 44531361882121) (lf 3522869) (lf 44531361882121) (lf 44531361882121)) (node (lf 62126769446959) (lf 95660598984732) (lf 62126769446959) (lf 62126769446959)) (node (lf 128107132035209) (lf 1044951121154342920) (lf 128107132035209) (lf 128107132035209)) (node (lf 2056427) (lf 9002776801278559600660) (lf 2056427) (lf 2056427))) (node (node (lf 12282224791) (lf 3195235) (lf 12282224791) (lf 12282224791)) (node (lf 846776247694688404) (lf 11274649640) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 62127843385361) (lf 93464864161834) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194321) (lf 846767993437683750) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 11208302727) (lf 16980599027) (lf 1098981670956531768) (lf 11208302727)) (node (lf 100617059360903) (lf 1144021520621748288) (lf 100617059360903) (lf 100617059360903)) (node (lf 95509714830349899919687724) (lf 8855364992568851546158) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1810643) (lf 765686707202113544) (lf 1810643) (lf 1810643))) (node (node (lf 112709673787531) (lf 3408153) (lf 112709673787531) (lf 112709673787531)) (node (lf 11068316686594672508940) (lf 1134990677302804504) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1581244) (lf 116561118134336) (lf 1581244) (lf 1581244)) (node (lf 7047274535) (lf 1044912086343680012) (lf 7047274535) (lf 7047274535))) (node (node (lf 114358941237384) (lf 3178813) (lf 114358941237384) (lf 114358941237384)) (node (lf 91882494649641645356941328) (lf 12214255644) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1679437) (lf 1044951121556996110) (lf 1679437) (lf 1679437)) (node (lf 138554573144292) (lf 9002947938064399990804) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 118757524668552) (lf 3195253) (lf 118757524668552) (lf 118757524668552)) (node (lf 93696104730988573316399126) (lf 7527136365566029725736) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1080978823225868432) (lf 116011227922480) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 66528305913909) (lf 8560136018197622521894) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 79791760605869320014209028) (lf 2089087) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31338833174537) (lf 17046683715) (lf 31338833174537) (lf 31338833174537)) (node (lf 69823350956087) (lf 9150449850652492824628) (lf 69823350956087) (lf 69823350956087)) (node (lf 8389369885) (lf 882780298319167496) (lf 8389369885) (lf 8389369885))) (node (node (lf 81605370723237347941498886) (lf 3178789) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 61027123585067) (lf 9150404799263056248856) (lf 61027123585067) (lf 61027123585067)) (node (lf 7822338331541218279556) (lf 139651399532616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642281) (lf 8781397854696597929998) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 46732801155093) (lf 3375437) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 17046683676) (lf 1482805) (lf 1482805)) (node (lf 14832738501) (lf 950357388916310052) (lf 14832738501) (lf 14832738501)) (node (lf 132507192090831) (lf 801730896981262372) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 105014032031887) (lf 3473789) (lf 105014032031887) (lf 105014032031887)) (node (lf 35737953558569) (lf 136350717116456) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002018649834406084) (lf 122608163455032) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028021) (lf 846770192461004842) (lf 139104933028021) (lf 139104933028021)))))))
set_option maxRecDepth 524288 in
private def p37542 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b4094876681b3061c72190c501b238bc021824107720eac74b8e791d02435c46487670abe160474886c1116a15d23b3c1871c86010c12083b91d2e435c69d8d3d01d602d40588e651c6e399c3b387a713bd399e43d88732105277e1dc8e97075639e43e48e81030a09bc8628e730eca1cf474a90e51d260a9c35d88390fd2399c4ef89f5138d439673982e9030a09bc14d8e590dc2133c73188d7a1d60d72464c0d91c5e010c1208e81075639e41dc8e97030e390c7398129069a23242af80e7016204dc71b48c98086435c0b287c90452061486288c911ae22b4749892f05360dac1e68e58a1af17c42fa8e910a0b13942c0850491af20e435d87c9030a09bc86288b50fd215d44ef8e91116216044e390e49193259c2ba8e910b0203b22bac4e10d8217d427a40d9830e390c73982cd1cca1d0c06c8e97077243c41624187808e0edc12040d98fa639cc1668e650e8642640c2826f218a34ec69e817921ae09041d58e791d02059445c8e91221a157c2ba82c510e6029c05d875f1c6e1e9c09681ef01b2061c46390cf1162147439489c71d2620e43844187830e036446b89e91191443627285050eca4344341857f8c8a180a2bac57f0aea19ca871c8ad125e0daa45cc1650f92138436085f5116a13d42af80d50eca21a445c50d79ce60b348718e64830b39cc0c286d3047a003c0218e2f059a432c73249e593e624ba22ec4bb085611720c2c1851d0122e63f58187117227920c2d0d71d2e061436090bf1d21258671780a91d0e39cc0f9802d221906160c28e8721ae3a5c4358960a21b050406b496192c2236a4f0c4e50a0925865de8e2f1ce6061474384c721ae3a5c862804b008e3a4472181f30bea11844b088b313c220dc3f6510b80d618d2884c6e70e61441e373872e9783138427a87eb12d725ac4f1c9d113c52ef602188db8da608f20c2d0d71d2e39cc69d90f5076e390c7408185008608f485f86cd1d223a4c2fa829310722ef446d8bc0830b0614882c6d321f943e611e90e3801e0b120c2ce2f217e3a4486b8e970d8243d41db8e43005a13842fa90c5075639e474088b509ea05943e48e731cca43e4369823d001a438c45688d5125227740c281870fd2033420e841b06ad438e05490f5076e390c1d58e7902ca435c74b87c904523a048628e73122a24bc87182bb06d610bc39d83cd1d1a3a5472c86f3063e09a245ac1650f9208a44b3896b115a22d449788d913c60dac3f484090309440e0218238a203019413450ff85c639cc17882ef1d1d436e1328267002a436a86bd0d70dae43f611e90fb801e432a86bc6d7218a39cc732822721f208ec11e83bd07660ee40218e431d0239e47438e2f098e10b486b50f99cca39cc39b82e921f2019471b50f99cca39cc171873705d609a43798e94a1ef27cc48450f58da608ea486c8b3121943ce0218240a1e3003c877c6d3048143168628e7906fe3a041c283871c863a5c876c0470de31b5c120406789ce019c2d186f10a35438639f87410ce543168708e4306fe05c41ba8047218943ae48489f3125143a60e083f2a1cf1b5c3e5824100220de2872d0d10a3a1c22870ce81073a438474b50e381520b3415b50e186fe42da86fc9f5122d4376006800f04d2436e35582c2885f10ac2178e7907563a1a49ac8b51269436616187491d29435e0f980a905a6117415b90c912bd43564f9894aa1a70eac73750d189ca012c36c8500a19f17c42fa8e91219b139402586d90a05432e3a182c491b7191c30248b99172236a864c9f31229431e48589f5126143160d08199036e19240ee50c3800a0daa860c0150585232e4dc88caa17f012c36c823ca17b010c07150bb879a3a023a6c74d01820b1285cc7cb06f542de36b87cb06f6004412049c1916627043504e8f9c6e3a5473bc0bb0f4539be1ba837700221a9c1204e6785360ee47498e970f561aec36e87028ec71d8c35287669cc7089c02b82fb049d23ce50388f2824b185c47b89f11351048e09180150249334e3e583b3101d321e02986df049d2c666698b19081a321a72bce571cc639bc17f8e769cc70bac1738e8e9caf397473382f51cc5393e72b8e4f1cba0bb47314e57a16e395c1738e50a16f0be41728e6ea16b0a9c15086cd0e5942ce35b87850ec142c630d8619017202f433950af817642b63a182c69f831bcc39e87a4981b0b2c2168c0c92eb276c4ba47379cb239cc1728e648e6b1cdc35187349ec31a3c851453b844a088c1138f608a6314ec29886349f6f3edc17d82ef1fd93ede7e082e91f6d1d1e84b820b0a9b07ac01045478a9a18742a347458e8e1d1433950ab8c9a0772385c9fb13351c2638586950e1142a60f580c2a14f26744f888ea8ad315442b449938ab616b245ec8bd1325429634785110aaa170c2d350a38a2216aa850c7cf06f5427e7288e6b050239d23d1c749058d1e863d186ab0f41427632781dca13723ec4dd8a0e83bf0794222843483ab077c31081d4a13302fc1625097837207a41055095864209b2849c6c90e5942463a9875b0d6d10f68488b69087a2d0a848c43f08a630b2847c3f708e642361b183daa1170d8c21d83a6a11333a45da8217159d31be8448c6f19460fec63f508996262bfc1fb8afa98df10342008c6ea10f1a2468750859c8607247405083816602dc3395081808e090283fc17106f1) (ReplayFast.packedGroup 6 0x21ac22f48c5830a09bc7408e59056e3a341e790c51ce612fc17a8e65044e1cdc22e824d121222b44a58421105e036449483590f4e242c458891712ce0a9c3668a471812090419380230086012c02386e71c5e3a4472190b50152147415d8697216e13cc2fa8e96856f061415386cd1d020bd439b80d9218a39cc15b88c5098e3a1c1d58c0904820c8c0218aa4918b0bd439b80d9218a231c1d988c4918f24cc60d48c59a7a061415386cd056e1b9c39e87bd0ebe23143b08685218a036417a8737123221f2462c66d10be221c35b879d0f36139c19185a6856f11740c28e81056e0bd439b8e591cca036413790c51ce63a5439d88c712322a8c45688c512520d5c0948aa712c2306a553ce951ce60bd439b8e81030a231c06c826f1cca396422e873b154622b44948357025223148628919056e24cc4b0c2350762390c07189609547089c4848915049e000c15d49339812126473749198756434c60484991835231e2678e728d3b1ac41bd445d9cb21b8474a86db0d3a1a6434a8185054e1b3474082f50e6e399411380d904de4314739845d0046010c0258047046a38bc5528e911c863024054832312320aec7468e79122a12fc1e788ad1252252c4b3835908421e9c41790b50a3a13cc2f885f519a63a5a22ec69b030a0a9c36682f50e6e3964732822704de4314120845d118e3a1c1d581871cf2390c48c816500062a8a463c45d030a0a9c36682411cb21b8474a86991d020bd439b8e65044e036413790c51ce6131c46382b9057610bc00180ad1d1a092c71b83231212303c60588ad093624a44a58b8b06ae084c20f48c79ce63a04263845d030a0a9c36682411cb20bd439b8e65044e09bc8628915122e22b4458894b1216107c1258003123239e41d8908488bb0bd439b8e81030a0a9c36686991cb21b8474a8241079a39e41d58e871ce6131c1e78e8d1cca089c06c845d115a245415d80ad1c6e0c8c26f8c0e88c31a1443e445d9ce63a040c282a70d9a090472c83cd1cf20eac74384c707663a5c5538e43056e0bd439b80d904de24a44af835708c204a40f980e31c5d0ade606869b126639e4463800f05ea1cdc72c80d9030a09bc7398e81054e1b3412083b107560ecc7218e871d2e131c15b8915115a24a44af89dd06ae303434a86e11d2a117471b812d1c5e431486b886b0fd5118673984c701b24314435846088bb0bd473280d9218a39cc05883231c5e3a340f9845c981b24cc73c800f030a0a9c366824107560bd406c826f056e245445688c50762390c6068e591cca398c71b80b112c10ade60688c7014e0bd439b8e591cca089c06c818504de0adc15d842f0d321cec7468e631d2a0c8c71b4c0d926639e4053800f05ea1cdc732822701b24314484890b115a22c446289dd122e0aec34b869f0da609041d883ab0766390c7438e9710d6258486b87ea9267029c17a87371cb2399411380d9218a24cc48588b1122e24c415b82bb085a1a7c74386d3030e390c7408165079a0daa499c0a712320bd439b8c0c92330bd439b8e591cca089c06c818504de431434c869b0576245c48c88b111663a044858933079a430c1254c0d9cb23994113818504de42ec1264b3f893a1e72554c6b10f392a9e1d890bb1cf1231e17a8737118d2a8e1b590c70495231e4638e3701b239cc09b815f154522ae455800a918f0bd473280d9218a302473980b11c5e231c7438c0d1cf20ec472181f3167d231e0c280d9218a302411b81871c8607bc59f42f5830a09bc8628e731d02307c11b82f5098e12fc7438e8d030e0ee41d58e431d2e39e40b287c90452231c72c90ff079a0dac49888b11216093412586e100ae3a5471b83191ced231e7408e7305ea12fc74683110ecf1d0c16042f581b239cc17a8e8d0ece396418888c7016a02ec717815b1c6e04b455182f71d2a23263a482c0918f0bd474687671cb20c4415f4767a1963a043b383cd1cf243fc1e4822501b206141378e73003602d405d837d1c5e38dc358812d05820d5c87588c88ecf0bd474680d91ce6432c05a80bb1c5e056c71b812d05de2a8c5548499154d0bd6740818504de39cc88788ad12120bd472c822505da0f3c3b3824d04961b8402b8e8e85eb436446382f5016a02ec88642f581b206147399113184e304c12982f4a227061414d8e931ce61eac74a91118e860c541614c139826094c61348c7a1b23a041e483cb1cf2231c88888b522194446189806505861aac136510d9c5e061414d8e9301b239cc71b815b05e604b45518aad062a1eac74a48c7983e0eac74383b11c86036473980a7016a02ec8868e2f1c6e24ac096802d03e622c446380d6a1b3443c45689091d0203640c2826f1ce6432c05a80bb1c5e056c71b812d05e62a8c3b38e5905360c543e242f585ea4362887c9292196443606c818504de39cc05a80bb1c5e38dc17990e5825a0d5a60fcc1f0d9a43ec1204aa59c5e03648628e731c6e056c0968aa4983f439406c8185218a39cc74982a7062a3a543d587c5183d439687890ac86d308941e6836891930b8c3b380571d1a232412748af915e002a69dc6d30ebd277e100811c81b31b4c73980d91d0e0b641658e2f116a3992464c6e106323a5245ac0b521951d9e1718225079e093412586e100ae3a5418d8e368aeb1eac38140d9830e390c06c8023005a00d47178e910b02)) (q (ReplayFast.packedGroup 6 0x10d4891c943224327ec4aa511f8bc613b42fb511d8072039a4a0ca071281446e3c89116a23314244d2ca07134a185a88bc82510521ada88aca0d1323276c4c8511390ba2232888c80b0d0621f2846c81707fa4232887c46309bd44361b181de8c07065430150ff8b9a16aa875c8231091438e38c90d98e9e1ada86bc6cd047538de349849b1c6e016c1044e378d26126c71b8aa503d2008286ac6830c05433e08890a4928b27c44a248e193e22382862c821103a1ada861c7890b49430634884a3111a19c410250bb90ca218c35b50958082066400d80eaa10b17b443187d09d2f0c048184e958bd21a043014e938bd2180a2ffc4f70bfd3a462e385550b093a3e363875e9d1b17a42ff4e818e7a1ef44984e7982e20dd2052c69109561e2c44840a3814600340524c158e32305215bc6e70d8e0ada73bc7910f2e1ada739c7f310061ada731c81f0d221fbc3fd885d1cc539961b1904a9cc7222c72cc77d0f061ada721c64f03b138de349849b037e0812609c64f182538be0f58101040534f63258725109928165038a0499a714442a549f993f627e2617c363074d309e297899b933630864fd89709833193c60c499d93e2267260fc46b0ffe119260dc9fb141130660d981d8982f1b9c4454c15903e1a4438686b710ca1df44454c13836e0762607c5e910021d1435b4c0d8fde1fec35b48fb937623ea474c9fb11d1302e0db882b07dd302640f8b8b900a2a9e3238848954b07ac1024aa38d0213dc3004a49816a4442523c6f70dea18d24f4c82b1119279e35d88350e050ad637b82b493931aac4b6c05f04d1259e02080ea91cb26ec47249618082420c07149338d8e1cba498c6c70ec122b637688ac925f21dc367876492331bcc3ce4915817e19ca076c6cf10f903a6074800f01d9231e0cd81c5084d22ee32586349167193c0ed48b18de61d24860826c915b0194136484f8c66076a423c6d510191cde41b87e68e0f1b9c3ce43b582e20ed485c469f8c961cac4254699801a047234bc9b912d9145687b88fe89e703ac25fc5770b0619ca237c87708dd117e0b88041033110be28a8020885b13842fa84f288571aac358826d002e0df217ac015003609b4356837c85731b2439842b78f7a1cc215ac06b04d506163e5837681b30c7c1364009856e0bd473280d9218a002439d8e950da606141208043154a0c8460482b51831061600482f51cca39cc0c282b51161061615b82f51cca002439d8e950d32061414d8e931d02036415c8e8707560ee473c8e970e0e20e41e5842e85cf22ec4f342b99ce63a0426382b700121a6434b818505363a4c74080d904de39cc3da8359125a22cc41e89c90e0500260c282b705363a4c00486dd1d2a0ae4743842b085a117c1d988c71d190ae60c282b705363a4c00486dd1d2a036486282b905ce3024190896085cf0ae417a8e651ce60b9c34f89e91d190ae6004869b0d2a061415b829b1d263a0417a8e65044e09bc86283ab076e0ee473c8e431d2e059441c82b90d3e0f2439b836b125e22b44e289dd12661c2215cc185056e3a0414d8e9307723a5c41c83ab1cf2002436e8e9501b20ae4217ce8d063e3054210c8470c3e213a15cc1851d020bd4732822701b209bc8628e73097e10bc1e582b90842435448a400985ea399473989191d0e24c474682e712ce0eac0048e7892cf061415b8e811ce624c474682f51cca0b9c06c90c51812094c60b83cb1cde39e2498c9191d0e0adc4988e7912ce1a7c1e489e90e0f0bd47328227218a0edc1dc8e431d2e05943e490e30e0d27a615b83e7030a0a6c7498e8101b2431441e86d31842061c84e908515d9259e15b89191d0e24c473c80d9218a0024604831d12c32a944afc04321dd00260c282b705363a4c17a8e65044e03641db83b91c863a5c3e486bb0e0e22b448a89bd057600243504707830a0adc740829b1d2620e435d826f218a27144ee870712671fa428e90ce92630f848694919830a0adc14d8e931d0203641378e73098e10ac21683b31d2e1aec41c845f1d1a0f8434f88c71d2a1eac1ac8703122f24b4484c9e91391231e15b83e10d3e0614740829b1d263a5c41c80d9063e1bcc60a826d002e0df43e688468d3f0adc17a8e650d3e39ca22fc42b05ea399473982e7085e117a216c42b1ce60bd47328e79085a117c458c2e711623a3222fc185085608dc73982b71d02131c14d8e9305ea399411380d904de431415c8915115a24a44af835908be1e9c3d588691d2a231639e875e91630adc17a8e651ce60b8c17582e91d2a38dc379806504da0fa406c8a49056e1bcc0c2823705363a4c740873d0d6e20f461787f3108d1cde15b8e73030a0a6c3da8e9288570bd473280d9218a10ac73c842d183110ae7398185056e3a0426382f51cca089c06c90c50e6e3a34173842b18120ae4129891521ce22b474b895f12311cde15b82f51cca03648628e73118e0f8434fc2eb05d23a5471b845d8de6019484a42b785ea1cdc72c8e65044e03640c2826f218a3a0415386cd08ba0adc73c83cd049a242c458891712622314743842d06d21a7c15c48c585ea399411380d9218a061c721816506d61a7c3e482bb1d2e02a41dc90f31c5d0ade0c2826f05ea39941138e590e6e117474082b71d1a0f3c1268909115a257c73984bf01b2431446283ab076610bc7438e971233) (q (ReplayFast.packedGroup 6 0x7f2441c68b1105165e34485968b231a242c845958d121652119c223046508be111822e92bb25944ae493f92ca24fa4d6c9bb135925ee4dd897a91df26ec47749af93ea26ba4bcc9f512f122be4fa88ae92d327d44b4490193ea24024c2c9db1309247e4ed891e92fb27c44be416b93e205aa4d5c9f113dd24ee4f8893a935327ec4d448bf93f622fa4c0c9fb130124e64fd8938923b27ec48e4963940e26aa4a9ca0712a523464b188d0936f258c4e949b592c627324cbc9b9132d23f64dc88fc919f26e446748c39372230a4a6c9d1129923664e888d88d4327cc350455393e6154a455c9f3115526ce4f989ce8d4326f435049b193861a824d7c9bf0d4119764da865c935b26dc32e49ab936219724d4c9b30cb9185e4d58616934f26bc30b497d9352185a4bdc9ad0c2d25de4d386168aa725dc2a9497992f2154a469c97b0aa523464be855282d7234c0b548bf91a205aa02cc8bf00b1473636f8251844a09428e5c01b06f517fe32286810bfd47260d98204982f1a4460b51838c9e460a8c8c64d2321428e2e490a2a38f21748aa4aa58d262a9285bc3b3216d439e1d990e693271a3c4c944fd89ca13f2281c4e50a051f462f687d082ef17bc0bb46078bd2181a300c5e90c0118162f486048abb13a42ae44ff89ca13fa280c4e50a01169e34785a68a37139c28d45a98d1e16a22d2c68f0b4916ae34785aa8b5b1a3c2d648938d22224a445c6911115223e348888ea38b06dc84e42098d260822101c693040508163498204911b1a4444648918d2222428a6c85d2299470e24e9112a10b209484250978d26425a8c7c33b231d470643288630f063054739842084171a4c10551bf8c8e1ff442451bd8a22172c2a551bb8c9646e63928844840f1a4c10351b78072026a8dac1a907b9305e4148c16a367201c3fa8e58a3631d3c88b51af8dd21cca8d6c63303b146ae34785110c6946a67168ebb05063ba28d3d12111e946960ec81dd031a44aa717c6931c5d468e29a8634a34302540d990aa930f26ec4c3519f8a1215a42948c21984226028cec6cd0e61466e0db81daa333207c424884d0fe630528cbc99b0a4d44b6896883ea32704040838020a267190c33f9132a313065489c5185908a307e37d87ba87db30c48a48c31183e0fb43279188983f0fb48c29193103e307c6188bbf185a10fc61d8351232b134480f519398620fb48c4cc3d114e30ea8c2cc3107da310444f8c3a983705e40ec486190c2217c35b43ed9862306c1f6864f229125ce4f88972a2f31ef421043ed9862306c1f691491496461260fcc1f109144fe35b8c0d103a211286cc75521b10fb661891491862306c616821d231a2aac6208a4b10ae11e48c48a4b22f230dc62081b3177e304419b8777227e208c84e884d1092304c040870d076a0fb289fcc1118821a2c34984af184a082440c824501de44fc44151718ffe452a60dcc311836464c5df8c311836462c8a4885d0c3e186c44587890ed218dc3248c33187a30e461b87010d1214243ac8c350b621544276859122e2149a8c9c64d229123c64b288f0983730c48a48c31231a30c460d81b3043a44bc5555191836602540eb50a38f1a428a8c6c211171d306e60d8c32a2fb21748bac4ab22a9306e8c6885d177e30c4108821d171e2aac61e8a4b036627a48b984190e0230dc3ac8c3522fa16c46088337183620a48ba8c2514962efc2e9917d1822099c8c7c2451f7945d66128a4b177e45ec8ba8c10983730dc42e89e9184a1a445df888b014a1e0c6088267048a463c60d85b10eb230d28c7c7c11f894636618918b987a22746205189a2f6174c8be51879046378e3ff88489837378c7e182b50c69255660d8954a30b193c40f8e631091460e411884ca303215c244910ca2ff1ffc210517d83661a4c086820303d207ac89581d712ce055a8bdc1b30d2604340af8203010202240f4854ca2f306cc349810f040607a40f5912b213945de34887891116223c317882b095a044487f46038c92180a4f4c693095227a28bac267048a3f528b9c6930f12043c445862f21fd45c64c5896ea1471a4c851516f81c20082851c11b214517e62f185f8a2db1424296516b82f2435632390d4916f207c424400b801626e445b46039016180a8b4c6c70d6d459e04a91658baa057a861c5112185458e326809502c2057c05880eb008a01042a291618c62075a471c97511c526864dd89a09317281c4c54aad86a20d3c556515f8072038a8aec4932285456e4229085182945563489154a1ab17a486a51599872455e2f1863b03021f7c33c85fa8bff17a42ff4aa38bd22a8a8aac78b111d27664ed89d8a2a718843198848a2a319cc3a787590ab9453e410870d10893bee7d78efb06023f1a8a6c691103e22322bfc5e90d06202c2bf514ba28e212286ac7fd21a9452610d8af08c0717a43418602a28b06cc349820303ba07640809144a13f3f1414b909ea28f1d543a790c4a28b062c895492792ca249a8a1c24507b945062e48f60a27f0c34506892393b6248a89ec5e90c0544ce2f1817d226544ee2aa86728a6714cc31a43ed84d20fc21f5c3eb0c660fb2889c82b222544e60db91378c920762889c691222544d62f191338fb217ea898c59d024544be04a90aaa25b1c2c4f6512b811202040104e3783ba076401d8e36a253079c893c3db224b) (ReplayFast.packedGroup 6 0x4c9677688351dd14c8e4478891105242ea990c4a30a994c7e05880e4a63b011c303531b808e012c30053198d5e1acc3cf531781160a940218160a613171498450e3a1c621f2406c6cf10194c562ad80209547191455153138082011430045918eee14242a885911105153697f854ca1c721748d890e2a5e34bc41ee5311855a3fa28c9c6c7054915368c981bda5fe082410381bd0a994c3e88b88908213040c0848020a61b022c0418020a61702c409053098f1215543e285a50e221c74317927aa60f42ec88dc88d2236223a982c5c926071e243e25197812e057a4b8c509232e149c4b8898103de15a2980c5190216169a7bac0971ee94bfe0f481b904094bf62ea8160a5f72df444a8b7ea3ab07a48ea52f983ce111c42a92dea5ef121c0d6908d03ce252447d81fca5eb08345924c2f9e820b2479b493d8bf624f461752f384322b3a978c2f111054b268ab8181088a0d8c96449cb9186272a8f3c5d523cd4bbe2ce85da8b2b15442ca52ed86663b32975c21915714ba6594889b16454b9e566889b15a54b9610c8acaa5c719b444751e1837a4782970c10d040d4b7e1b18487224a423296ec49f021a082296dc61f0c42430296cc6650cc6128c90992d78946223296ac03924114b4e24f8208a2331a2488c49758d1214244ba512d8c7644b42fd508d835a4232968c95d134d4b3e3588760a59b0d8c243844720954a4694881fc8bef19d427685f6a11b121c84652cb8bf64b2649e83a6a58f3b541688ff4a58b0c6c15f52a9927a4aa27bac7290baa151a753c7db0fb23232169c2d31eea3a9c7f482db1d793dd616482d705aa3b0a753c2cf05a23b32169cea71f063aa41698f6e9d4f4b1475382d91ee94b1616682cb1d5d4b0e16482d71d8d05b60b681c2a58304440af51dd8a12477295fc89b19894af637586e90c6930be2218c2ea57718f431c8b16a5730d8c55c52b78eb2039a95ac10f04054ace648889b192d4ac63498691096d4abe27685f8a55b205440b8cb2a557345c44a8d1aa4bf13b492f493d934224f2954c447185d4a9e0d483db86c6122440c918122460f6a86fd0df12554a9604c81b721554a8e3c58890a543208c69e529f8e1a108294ec8ef12b5068e20a8f54833b068c008819ca537192c3928542a383207c44691c111214a66376826ca52f174c0ad5295801e02724e0c49909ad234e4e088d2a527046c2d64d3b8e8634ea948d2050b2d4a3e2e285a8a51b13a4339528b8f121692944c72108414a1e276906ea50b12843cc8890a507208c45b849d109a2234448880325031b9c85d527f911a224445b884d10ca218c93ec6e70d921ada93dd0bb111549e644d8c408e47094c15147178e2e1c8c35b52778d9e49d639e86b6a4e70c843cf52718e562132937c49d21762232936cc390c7a2bc2935c8a1187d49a63ca878f0d6d499e7498e8d032649963688500a4c706048cb526183d60454101499f8a3618d22fbc5f7133e15c292fc6750ad2267c2fb525d92c625fa92dc85512c5496636a84fca4af02c407152558a221692929c1b703b9494671789d2a49f19642b6524d812a07528d8c7552361492e2a88962909f187c4275249808a13fa923c64f235a48fa922c72722fd490e327914aa4831424861523f8c9e48f6393884ca477024c15452398216008291bc7270841045e36885028227044c08b8020a46b207c4265233982e1cc2918c09303a948be42e922d903e222a915c09303b9458630e9160a4531c8435b52278db22782912c63303b9488e0d981dca44314442ed521f8f2e1e44606521d8e7a1d8290dc05f0545486631785aca42f12a41024c2789da19d461385f8a42b011428052138c660812908c67702fe1f8c2fd520f837e20ac25483eea41b20ac2548892a41715b44c288eca413016c04e5207802e0662902c99111f1480e4308672a40315f407351ff8a9247f6317884ca3f70104071436f904e0dbc3e851f9a106039a4bac61712ea14b23bfc6b70ab21dfc2d251f7803606624cdc99b0bed1d1601c80e7002a02722d0c7450b4215728fac5110b4d453e8a791f390c221f28f8c5570b0947be2848592a3db1c0c4d789c6a3d700fc27f51e98d9e1d7a8f3c0970e5205840af8547008a479605880ea93e707044f951bd90e619ca88ac0970c961cac8de4591a22a16424cfc985133d478e255914ca32f19d427691970bf130862938c210acd47860dc8020a3bf19bc2d651dd92fa282c44151db8daa14028ecc7d310d9475e2a88592a3ab06e40bb51d390ba223a005c00b13614746415888ca39f1b2c28051a584a60fca874c25921d145de05a80ea8a5f1bf429751738e920b128aec04b0db2090287fc85d1115438e8d9888aa18715442c850b39d1a3a4c0cb8500a1171bec2934c878aaa169a607c82304d92f0612983ea955b1cac2a34a078d9613f24fdc03b007e18024fac0610c6927ce0dd802093e3159c2c8898b12fd22e61c388b893df1c3487149db8fe2303a4e9c6492349274639e90b2939f193c8cc49cda2e645da4e1c6c117811d1e3498746937f20648ae49bd87ee422a4ddc5c9218526e61a18aac92cb1a3c87f44f58506321a125c22504950dae114836a849f0894127424d844a093215dc227057513c627084f08463138427a4223844608c22c9c6890b2517ee2f185fa8bef178c2fb41fd8d1a)))) (q (q (ReplayFast.packedGroup 6 0x17f67228e4c886717f428144318866196c2184d7d8e2a48a26aac0bb25890a1e1438d7d177e35549dd8aab0d262e3c6dbc20f168535566be94089aa7354c6db8de706023552615cc2b171a123c6114d7d9a8622d46bccd7d27de370c16a8d78a7df0b2c9f74d7d9bba35f41678db6850f0a1c6ba540b802a038a9dacaf1041a2d0a143d3b5050d5026349940796862e3ca02c20d15e14ed69da93c107b227044e25403916a0caaa00c00d002a039a9ffc3111ae9141602286d10a094ed66a58c31276a350c9ff8ddd1afa0b3c45a8db6a7ff352c61893b51a864ffc6c482cb116a35e29ffcd4b18624ed46a182d5059222d46e153b78f0e1e0435b53b5a76a352c9db53b59a9618b430d86d3047a011c9da53fd91362eca9fdc68f0d264fe6006800f024d4fde6348c651136318a9ddc62d0c3648aa603d3bb180d4fd618f82a689eb084451f4225844a13d29f9c05f01354fc616286b300414fbe1648d88a7db01042c0938103354fae05a82bea7d31b34021823ca7cf08445dc53e384362b826ecc21515e1352e26884d31bb1351e37682669a874f8c6a38d4b05aa350a9f1d3e31afa0b646c453e585120b5c5df53e385ae0b6c6ee53e185ce241a9efc3bb10914f76366829f279f00f411e49c5853a4f3a4d9c9b313894f6e48288c300f14f66355876086b70b341ad4d3780be34ce379826a9a5f2edc1068b26850f0a1c6978d7d051634ca697c291050a34ba143cdd91b0a0a1c69b53d78a7e027a9eac31109ad4f4e10a8b2ca76b07649da8b6f27a308345874da58dda09aa6cfc05f00b60ca26bacd751bb235f41398d9e9aeb4f446ba82851b494f4613c82711b094f3e376805f04d54f364e493c2a7971bcc1334c5f80ca09925c9c68f0d262acc5c980f318bd4f2644b8c62a78f226463453c5912a31926d4cd891bba09c46d453c38dda4eb29e0c3d9278a4f0c9e08dd8a78b0f641378d7d1b0a09e41488d75277e34ba9e1c26f04e20a141438da5277e34da9e0c273051609bc1ec8d9f277e34ca6b0c05f04c9354e6a98d609a7337fc6ee8d3904f236a269cc26f1bba37fc14882931a7238649dfc05f277b1bb413453bb980222545ff53b9879a2cd228ac51527494ede9da8b6f0c5a186c107820d158248ac58753b58d262e9a9d9c21d15294ec610b8211151d4ebe36187c90fcd2e5e241847f08f22e5a9d6c26900321ada9cfc053273d4eae44f88a51a514ea60298250a74f228c6944dd18afa4bba6b0cdd105d235826cec68f0d2602c46ce539982aa176a6cec14f2731354e347869305c60bac17882f71b3a354c03280b1024d4e9602b8305273d4e8e373868f0d221cf43de879aa743073403c539f8dc2093a549ca93041a2a329cec84d10921c34739539b936a244a9ccc05b023d2e0e5c18b3b272f08345754b838d262e1a571cb83166608345714ad583922b521cfc39f06ad4e5637991009c0f00bc11743d987b2381c6ec82891b09379637f833b080e40926c9c64f10990f661ec8de5051a35f21ecc2850526364a1ebc3d90c2a0f5a9c9c64b0c9e02820b6c1d102d94e4605d831305854e3e03580650b4d0d6e054835aa4e71cf437987bf0b3a49ca86fd0d10a0200fc1544f4d8a7243421adc73b05d60d6c1cfd0df05750e2e1c58f4d073e3e421c5c38b07123ca29c6c3fb254d4b8624f92e0a71718cc445888d0de60c7c1f3826ca7131f2c1bc42018402137298fc039029e4c7a9c3c399070a3dfa9c2c73d0eb94e0e2d285ad02a6177a9c0c6470d061ff4746537f8f0a145c2d252038d0a480a9bec53d0d9600fc281537b8c6214d40eb45f78c7217da9bcc6c70d9e211205cc16f017200829bbc1bf093608229bac8170e0220fa9b9c6490112064c0eb53718f920da29b7c03f0d9614f4280536d8e864dae3698760a6d31bfc37e8beaa673010c0754fd3848a124c7e952f5976a4bd45bd4f7b848a3f12726cf7b1f363dac13f8e4c9ef73dec139828b1cb53dee74182751fad3946341868513c13916728828904fa0a547224e519ef60a3c13b8e509ef74ce47234ed59f1e0b6c76a46998d320392769ced320223e94164902e9da73b4c16582d51ef53b4e7c582cf1fe13ace7598fa51dd20b5c8174eb3a6d23b4c16a8eb2a6d30b6c16c8f8aa6cf00ec0505365878e05c41be5363906a17d45fc5361801a005c0cd535f84ee09f47c1535d8f7a24ca9adc23710120f029acca790dfa29829abc1ed0ce54d5600c9116a6671b4c999823c91b700f446d535394e629842db8a68a6a32cec10c8aeaa69f20f476d423b8dae08ea49fc22d127d4d367b2895f1d714d2e16482cd1f22257c76b5349862a23229a3c2d11f014d1634188070da23a3249fd1570302268c49f83a89edf0ab47b752eba5d62bf29a1d0990ce54d0619a8feaa67f31141568c72a67b2ad41078b94a677083c5cf533985063d8a7b7c32f1edd4cc66498cc706c632ba846c1e7211a121c998533780360682829cab1169208645794f4fa0a63d3c7ca839d1e4d3d3e1cd83991e9d414e8248f4d07463e42822d33720a620dc8225337907a20d48244eaba66e3aac1648ec8a66f0b441668f7e9d7f3afc7f282d71ee144b63ef912ca66b01040d053338026445a998c943224210c2997c67d01aa07d2996cc2d01962af2995ca5b14b24a9c51c532980920082993c08b02c1) (ReplayFast.packedGroup 6 0x1a9c967457185521c5c849456b8ad6194c2b8546ba8d6123c2438cb2a8d7332c24a8c98a1270aa415086ed2125473e29b91cea26b18ec89a459b8b3619caa34c6d3047d519e355875ca8cb187c31083ee84b3188430f825907e1518e02d809a883b12748e843e5883a2be42098aea83770fac1f981bb06f50f8e1f283e30c6951864158890a8bf186c339545d8d9e1b44303525b8d1a496aa2dd2f917b5516605a80e6a473041491c54578dae08fa20ec415083a2f52a2ac5cd0b51514e1978ab0a8a31e3408885a884b30964010544f81760cb290dc2a924360272a26c49d09b148862a492210a8d512e07785aca89314446f3544780be027aa22c5a90b5a14442ef4c9d88862e961568436973727ec0eb447d88fa11dc64e4b97972e2e6c5d245958ede1652a21c9b906922efa927c35106962efa672c655249d3206388871d217531e664087db0fb231e2640cc810fbe3392a20c2c50d4a0902a1fc4e70bd618d2a1ec5b116e950ee9d88b2ca8631e2ca18942ca8731a943558732a86f186431381d8a35b187c8d65435836a01b2960c5cd2581132e31285ed06f60fc2261d02b206617d47a244bd897a132426084cd205112f625e90210996415225ec4c3097a407a5cdc477173550ce2a585450d962782a18c7c50d8e46baa17c05b0072027aa16c85d0f16222a4cdc5e30cea26a2293c99b0a4d01fe0ca923080fb01f4000807ea4b7079c92d542b836e48aa8d2c4a7105606dc8d243c7878e0efc3e5837ca85306d404381d6a84f2174255888ca3eb172c8fa41f98d1a1544284852712de262c4d281f90b255096415882506f1508e0df84a5041116ae08887990b5550862ea9196a55f19d49574b9b88e611e45cd53d1843e2a3a9d6cae1042e2a129bac40726e942361b1908ca5bf079c96f4c278c72309a9c5c21127a14dc61c39370a6f718749bd416b8bce05aa45fc5e7117d154e271855291a3138c468497989c625e236ac691275910ce36a8432a6bb1b9c9ae416d80d24e2a02ec05d02d9507e05a9338a42f06fc90b52118c7a48424ddc691137522c618a88b0a83b1f3435886ad0f3e1f3c44950ed877a43b298ac5ab0b52146498a45a19052209485d8e59111d02f633980bd0b4127c62a889f0a83706cc0ee8e2f22554eb62f584e70c9e207c31a5359812e175a832c5ad0bad3f8e0498730943f035450f4f5588e21372797c81f1b25294625084dc9477419481d82791fc507460e88634927f3d3c7aa83831e5d21e63ce85ac90e31dbc3b58a508347137c0098f27282a4d6404986a9221e08fc52288790d5e0254399801f003a07dc21c81ed10e2068c51d8a7914aa29ac52587df082624fa51dc6b50d521acc3578c2f1475068e43c86b50d523c9c8879359282a024c35780950e662914009823f003a007c0fb81ed10e206840d1487189ca13a42f586830c923a3443883d90ce54d66a0a8f2709ca004c27485eb003e00740fb93592462443c26f81a10d06192474681ed03ba21c43168672a6b35054793887900261acc35a86af0d5200645229359221e08fca0987330bfa09aca0d93aca8271754a09535980321abc793887926b2506c13586a90e5e291400985fd221e08faa0dc013003e06dc24c81d503ba1354324846303414d66357801904d23c9c354872f283229cc5228a4f26b20cec8128e7504fe3f12a0cc4e509ce19342a4487983ee3c9c43c84dea82b28e41078a2090f3193c27293810026007c00e81ed10f2118c0d081d890f313a42f5862d0c66212443888790ce54fc639382a6a6571d6407541a394b628e40f28019003e007400993f1149609041bd843914aa4cac53586790302068c519941514f2203c3ef91571e7e3cbc4d182d1282f23c40fa54158302491c522822d1e52359c1fc940914b1068e52a8a3914d606040098a4b0482068ca0a8a450e4e21dc2105415882208b479441a394d6295453c880f0fbe068a995c4e509d217ac00f801d27021a0c300860714f2186c30f86210c9221c45198673082a07b496b8a812656126c1f753ef8d2217ac2738f1990564fba52bd02b1e320ba48064a5389ca295c9c08a52a827139427380950c9a1512a08c5cd281d4a1e2d89286a81f13a4273928aa5371394273929aa81b193c8c354098c9e17ac273882327df06dc31a53bb837e0fca9c2c49d18154c663259270985f1adc7228a79185e297444f931915014d5e0d98634a633207c3488a5d0bd6139c98c864f0c6a06cc27a531994664b1610d8a38a4531ffc7dbc64f116d13d627a8a389e4f28cc726c20d147130be35b8e4514f21394009801f003a006426f84dd1c9a128424c8a8114b60df452c889714f64e042318a6b034228e49f88241149629540c08363185e3c9a726ce4514f21e9c527875f09ca004c00f801d00324e042318a6b14724fc452581a114aa296c156833503023cd2722c01d114e226c5408a5d09ba128c2508a3f058e293c7db8e451c993ede44d8a81114e29744508a7b09ba12845278019238609b42518a3f0f4e13a427393191c9a03bc07885a71442171c2e58a6514c213742508a4f0946217434884e509d217ac00f801d1f6e13b4535868326ad39364538a5d11362a044508a7b09ba296c2518a3f2386296497b910f14a9391627484e701de03f42d68a689bcf04142ad85a69b874e143ae873f1115)) (q (ReplayFast.packedGroup 6 0x488655992210bbd4ae655e92b915694eb69d68b0eab03007400980e69567192c2ef43538ab216b21a7cab3069e0d4c6294ab395660d44557557f99d2347c44f8d26aafb339cabdc89d114e348a215c00d002e06842155417a82e268a0b9c3751cf205cc0eb557982de07b2a33d467126539167228a72aaef02ec1635575914232b2ab9c4b709b955c615482a300be09b2a48d491066e0d0c608556fa1ee27949d4869b06d555b644a88a11a4531c640a881718e155ae25184dca18306cc40f90c0aad3430430f9564aacf193cab2c1dd03b2016c01d80b8aac700f4ab0c6cd047d556626e95512ab2137aaafc4072abb09141978fbcaab748c404981870541556621c84a3093e11c46398c45255a325c42b8b55183a0794156843712b2448448f8a0911061ddc645810f156a032c19982deaaaf17bc2f481a0a37b21ec8de55558d0e19caaa9d2310126061c154555189361372a27d1ad07dd2e6e3248193173544f60d98e2f0406057c0f4912aa0bf079c0d6848703f925a642e89e8844b1af411284f112d2242a828c2c1289e0b127cac64922790e563a582c487130e247ca9051072a41221c4c3891f520e0c82f438987020e247ce554f86c60fe47e4554d87f209141b18fc8aa97126c26c54499042207435b8c0d289155263c4922eaa8f16942d485190239510632788488d3b0eac34e837b00365102aa2c05705de093aaa1cf811f3609f47b255419e520e4c7ce553f948e267aa9ec74b058154ee0b78198aa7317a42f68810a287205c2039142aa6f20ac449553590560b1c3a5888a8cb718c410146578f1a5442092c65b0cae04940fe55338366082234ec011001e1a74162553186ea0ddc00b86ad04d950be66785bf19cd45168a281e9283550a640f923e972f07041f7471f8e3e1c4c85d45958b66165223ec47d172d4f4610d93d0a6eb18fc9ba515589424552957c639255d45460a7942e88571934a1442f587c20c4417a842b058d22e69469150806300c445c52678d06499a2c8c5b10b21498e31c9262a4df20ac937519f8b62467a722c6af1c89520640f9480aa5f12848aa92a310ca1d5c88b5219a4322242a96c5790f8954a63239528aa570ecc3e58810aa531ff487551fd8c3a47f2a93c7191095103620683fb194954963c5922caa47208442655218d9a4202a8fc5ef0bda0de2a8ec7992a21546e6be82a6937f10144df55199afa0aa2a8bc5c702b53a563238e948fab1f543f089b0aa2b006400e84e7023a169aa24c71908411dd63b483088b57172c2d540f781ee1dd4005471b8b965122387c71b0e1d14be276852ea8b3010ca2c470f8e1e1ada946c5eb2519544e3c4928eaa2304442e3950f8aaa16a2a86c5ef0bda0df2a85c255286954261a4834f177d4a3e2aa928ea2771a3c89d44fb89f61802a83c57d0aee16923c9c325065609843c986b6938f25a44e345c38aaa170c92a55058666540e1568fe6aa031c0429654ff90561274448528b8aaa171494554fd8b9a4a2aa7dc51712c953e60888964a9ef112465b54f58212055aa79c769065153c628b8634a9df115c997509ba13607f2a76c1b10316075aa75c1790bf14d869b09366a9d305f42fd54d3818a534aa73c85d1399539684180eaa9c721743aa85a0a9c33a4c303864521a116862d0888ca9bf248c18554dd8da22782a6dc179039d536660b9494a9af100c20d8afc8867012421952258c3e4892a6ac9b71225528e0c894a2a3b718048ed8e92809b19340c9804ca9a7055c0b080ef0b5e164aa68c27b273d16ae28885aaa99f04443c68964a99b05e491845298a1216c429454cb836e44baa64c06504d5531e8fa8cdaa28706b42489142a2db1b443678e8c91c7073c471916ca52316dc28480fd2521321e2e38c86a98b1aac3af54c38126058284cc7432131530624e84dca523122c3b79290a97f24ec4ab54bd8116055aa5dc05b004152e604481d4a96f174c0b054b5805208ca08bc1170b0952ce04794b183220752924c57b249152be04982a0a887024c0af53139056493e253888c9543057c2e68b748ff31fe43e849b9935a256a27cc9b92886493c550404d89f227ec989931b009952b6317888aa48316c492051358cee44d2a55d2f916bd52763c5949ca953113c5b648478c02211c74954a7842a2b72a4fcc45234a2f52830c4ed20c13a9ea4f8ea71929529620c840317b1512e47981ad03ce121c92d81fd0a9e512aa19c5110b9650caa51d12b03a9528642b92dea93f0dfc75387df1a31202640487f70d6d16d62da8568885f139c217549d9056129c449549b9056129c95154999056222aa4bc097292b1b1c396447d890611f2a49d493067e0d2c608549398c60cc461d5491979e0cc45df548f90121fdc73b548d900e3a4a8e3c4a7238d48162d980fd03fa48142ca460f8aa2262c4b1860f218551563c494549bb33764618548b948e09aaa44c6a90d5e1cbaa33c6a328cd521e15088ad055121e635784e70d6613a443c54838162520aa42c5072895520e02d811ca9031284951547f87e60fac413837aa5fb025497e45378a7214dc15492278096489aa3ec4ff09fa434401f86cb055151ee4be865ca8f31b4427e5477982e24caa3ac53f0e6951ce18b90aea6cb011c87743c1a6ca0f02a38c0b1023951be36382a8a8db05c41bd52cf84ca099c0348a468ca7) (q (ReplayFast.packedGroup 6 0x597e5df8c25185a304460e81851f9158f6935881f2882364c364864f1bb2304452588690d2250a44e7965d1a7a30545df8c1d2a721e243e58c2d1f9230940db83f11e3201aca9f4fc9879209141fc83632cb23f22935d63d1862292cab48b8f24d636de6db8aaaa4d73764608886924d630ec525963d186255a45c794ad187a137424e8c25185a4bdc82f8c1d11ea23dc385894522862efc918807f02f244d461c55cd86c60fe48215281903e56b4940888c9bb337644348a4b2b9a1e2cb2f965d903e56ec6c955cd9496590461d8c3124d6484e40f95cc9bb321a46ec96412cb937669098dd9171d484e3c584ab014a484c4474dd99bb2597eb1e965d94a230c26ecd4811bb1596e7df8f0b05f63fa28cfc4ed233d596634893cb259e19a4916564b848a592ab2bc31f279559561f68b42a29f4e043fe86830da2453ab29d64318393f3697f83751f9959461b181e7088e449aa50c43908c652828aac4a322aa0294909c6712425449689283d6a95b03bc07880fd155630dc3c4945512ca19b4a56564f84ce4f2c41490fea943310461694a118394b5e10482070c6619c496b564d84ce317c13286af001a06f2b25c4851f9959264ab894507ad4a3600e801f03da4a3292ac5c924a9591e1078acaa25b060433c912cac8b11cc732512986c644a2b21cc4115e230945a1938d1859590661f88a5187558fe61e8c41112a30fa935d26b187949e661e92791875438e341885d21c54636618918d168558f64518c3cac7730fc44c8c40ac731fc472c5633ac6630c2b1bca4b1cc558d6578963384362d0ab18c51d28f24a1a4e5c6c70f7a1d7a028c0510a4601ec4e58708ac5f0e1cacf5547aa8e048a8e7c57b239d58b63659214ac571924746556f82ca55bab14d0f713b9012e340804aac4f1b7c9cd5265807e49929f0d3e11d3158961dc86f0ac47024c84e5621a17e18128ffc64b23fd49c6325882324e1584610d8b54a63b5844957404b80964c72b0fd2170ce24832a11c10d284558768f086348573208c327918305722122a69c5090aa2534c2b4561b8126055a8adc0b1256d265640f915a924f249c4ca5619913a324ab0bc85f06dd58560be85f8ac2712345d256119332262c920560f81de081a971c67929d148669719218ac1b201474a560b8e56559234fc81f0d3d16d633e80cd0b6958263279144984f1084a2086fb184d497e31f87d924bd4b4e0d992d2ac0f00f40ea56058c9e0254049912b109a21242f786c9257a1cc28f8c1b31c5e47c4895525da4ba15a2ae6c4a10c9e5732b01c64b0e615806325884cabff12343bb885711055596325854aa77f02e40da9564a743226c5fe4f07912e3002003c00700060f341b5869b04a13be609d93a09c6309bc139828d05163be478393bf1c610aee370873b05fa0aea9cdc24f27361c0aafec6c70eb957ee255811b112619b433885ad0c62082aafcc099215557de0d8818b1c8557d61698c30984f46b4912817900de309aaf9d11728594d0e3a68743268552d61b183fb06ee40fa54dc1b3040513e627c8c31296a2f941a68a9aa96b0d141a38ac29c5304c40958e289e331a4478c49f5836a27d2671c6a3298931e663c8cf319c61f8c63f4e998d8652d2719ce3302763a62af8c1b7036612b2af7c57d0ec5166e0ff859a8a6354f4464888a8a071ba495e85310a06191c39a48bb8e621cbc41188baabdb191c34195b6abd7043c9bb529d81964a72af4c2191561579e0f58202abcb03a43429082abc708345c8507d907a20dc83e55e1851609fc7b355df8dce1cf461755dd8afa03a2a3bc85d28ed0e861d08f90871b0e341c44f93abba0e1c1cd8f92abbb3e5c1c8903eabb72e441068af2a14312744158c0b21422232aeccd930d923edaaebc64f24e1575641183eeaba706dc1f755d19826471401d81a0aad3128c0d991c92ad20822ae7c49f09a9559eab38208ab9b224445b888d109a1e5c36490baab97126426e4ba583ca11245d255c990aa112c5d255c790aa11340f28434a2e3193c8b855c593d2570e3389216ab831f4c1e255bf9afa0a8aadec06b04d156ee60a8863245956e68e28c13036e193c40f885d229a22dc9169183094e1fbc3fd83b50dce1adc1f8829d139156de43e842110921ba44304087836a021c85555b588864232ad9d11721fd476e3ab86b693f727ec8ed55b1900656be363842088cf217423355ad903e2242a2ed45d0c0e3a4c2c08645242955fe6738ced112e33aa4b5c6cb0a0510b62fa842d12d61fa2abec58d0f5a3432abdd57f2af655f444d8cecab570ad413580690c6956a652e8a7b114629e2ac9c53d2b2550ee6338c651146314228ac51504654ece07180b304052cae59593b116de083c5604b2b96564ecc5d34b2ba8762caaad3c015001e027aad2cad3112a2b42ad1c015001e026aad0d18d1861567e3e4836aab3b1b0c1d180330465566e35f8232aadf0f34ab7559984e608ca15dc24f00060aeaacbc1bf2a6e5656338820aab271b2c39954a3a5fe528c2a65591821e173489e558f85e20f5aac6c819035a079c221885706c6449a94ed29d03e9562e02d930aab1306cc0ee941b23e3054c27bc1e9040510be0da81070405013604a864d0d0213dc55185d1009a15140c6842f01be47c2ac3ca85043a2c3aac2cab5043a31ea4e1c5f50f92270aac1c1650305) (ReplayFast.packedGroup 6 0x3f0e0db864f1046460ca2091c528560fc436487ef279930fe61682e311ca06dc525838b067630fc5559551171e079c7e192790c9e208c8c19529281a4714ae8942b27ba006c5df93c12c093f0e472833b1882123442b82e30716137c5a1910f0872307421a8957224226745048efb012602047e18c3d0c9e208ca208c13250209a4b1a4fc39df602242468857036e292c40a91572bfe220c61c8c370ed244e40c689d30b9a48e42ad85a89df706dc0ee91c50c92456461e4c3f968655441078b8e871753a45df8c3f0676310442988e52c7e193c1c5944121d6204c6128efb183a0fe47e18b8f092a30b40d696509f870cecb1f88e50716510440e91ad2c7630c432790eb1df641fc60e8c2529d22efca028949185a55346084efb91ca0cecb1f838b288246b4912803b2b424f74b1d8c310c9e43ac6128c3f1882225c61d872529d22efca028a4b22522e3c4a4914518222aacad3809f048a0ce407182bf00b63bec7b18fbd1d6e1f040a18fc2a2530cecb1f8c3f1882225c61d95a111ca0e2ca2091ad168657dc912803b0c9e4a0438c8a4b103a1adcb1d8c3121d650140fb91292713083c555438b867658fc61f8c41112e30ecad08719280a23943279281149658ec61894db1826390c0ea81b303622e3c1c587f31ce62d0c1078aab011244a689584dd096e4edc08482bd857a0ca21c5c33b188258fc47294db1826309472181b3171e125440c95a103aa4f740d881a529d22efc61f8853183a4e241fc838b225230b2a6dc33b2c76536c6185635836e56e61da83f0ab43239419d963f2c7630c46c991ad29b61082a74d405187e0cec6208897187658fc47292370e4e0a8c8769246a80b30fc19d8c41112e30ecb1d8c312c7e2394a029237248e536e26f83bb08d9501619d963f11ca193c61f8c41112e30ec940963b18625014a56c1b703ba572c4b65405a95a0cecb1f88e50c9e30fc620889718764a04a0254ad867658fc472864f187e310444b8c3b2502364c8c1863304d6017c0ee540584d627149dac1b503b94a06410870d109949de24c896c84770ee411d526d904220747784f699ed2408c7ea82711f313da67e18f8904f23da27e1c273050a3f0a778d2770f8926fe0d489be9cfb39ac72982711c91252624f84dc91cb4a0419d8af12c762d0c4728c1d041a2e3c4a4964291cb2bc45a188e5041a2e3a472c33b250258fc61f8c41112e30ec77884210e4a48dc8a98b4310a658ec6188949185a079422688e49293554461848e595e230cc3208bbf00ee30940d48819080a1224893836111ca127c96e80a31cf923965df8405035230446a38245137e394c4a493dd11ca536c1e24ef1a50230fc5a1867f067631044298af12c7630c4b1f87d3280a08645c78aab09ba137c238849f093610e4616846d182230940f28805077620649368c3929d205f44cc8953140a10dcaff8883060230dc175810f1de14a06940963518614ca64a0908ea5ef1a0c2f493810ffa43542108aa709ca1b2c024862b10422074a9d90e10d6d4a0694083c90676443cb29446190be118432952c98d5a20b4954c37b07dd4a069da8c252aa22e3a93fc6470ffa452a90fc7df07fa4b228dfc095225e021c0ea81b12651463625192db24fd30d6364928086770cec61f918d187a207c61a91bf187130d619d8c3f231a30f442e8c3513d23094ab58c31185a487c60e843b07ee0d8c5a1818108ca40fc73c8f50a43f48a4b1a518d986a55ac6188b4322920cec61f8c352ad630c48c68b4307da229c61d8a4b0366487c55592311c5e024ca59818b0eb203ac010810702ad487e61a956b186208745a1518d867630fc61a956b186221744f48c25080630b460e843b09a6119480f4c35a80e30d461e92a9183a2e3c616833b187e463461292f706c60ff490f876921fe20941bb94ad182229446188211168552b617b9016a43f30d461e92a9183a463461283fd185a0d8c5c792f7067630fc90f8c3b114e30c45288c1101fa03c461b8aab295a23243ca95a106ee39e43539231177e1cbc6f255a19fee0ba480b54ada1fe411c4128376a43f30d461e92a9183a463461283fd185a0d8c5c792f7067630fca568c11285a1e2c41291ad28da411a8c6c33b187e470c8c64c35985a2e3c0f3833b187e292c8a6922f08e2568490f87fb0fde30449348c37186a58dc61d9205034e06b457895b9184930d661a8b43067630fc3ac8c3b2b421fec91787ef103e2e3c1068af12bbe364aad0c81f171e51049da52a99686568419d910f187d49be24e94610f0649ba0e1c019003e070ca1f52118fc605fc90883fb255158f696d884cac67191c42648f9903e192c38f884c86770cec57888f92c6549ae3e28dd98ba61d9247cc4dd09462e3c19d93b48b7f3f5c1448fbc867721a4525926b103e51046c986c92c7a5904618833b0e2a42ec2df8aab0126137caad816d213916fe9358a4b103e51046c986c906761c5485d922d0ed2575c61988692c7a59046189569171e4a0424e8c25185a30ec37d8dd918220d0407885bf20be23e44ec87ba867749ac40f8d9314965104364928110d258f4b208c31093a3094ab48b8f0c9e37646088bbf2cb2091419d965e9e63578472a433b98762efc19d88692c8230c43648a4b09be0eecafb81d516863cc410781ef15563adc926912b22a21cc405a86e71df5))))) (q (q (q (ReplayFast.packedGroup 6 0x6c065834d01c63b224b7d10f038a25ba469c5090a16234a49ec6890aa2258c508493b9cda238609b8e348c273b2c75682c91d8114ae24f8c4d127a06cc470849b093e128c6348c65169214ac44a8c668a57312451d8c610c92180c3418c4507fa46041b1844507b6255c3068613127625cc52687d3106a3a4c7468e7909d60774822806f0a7a14ac62c4a4d87fa306c1d34a3ba43e44b46224a03832a44da4b7cc4924f231a249ec3d1093e414a1e9c3d309ca4e02470c3d10936127c2518471189231346348ab110ae206449e84df182210e42318b4918ce19fc065896f11d623c44708a0311be1c9c3928d4714762f3c57983450366193c72181dd03220edcad380e313233adc76582731d5125be0f2867f03ea05e410c8c1915e524f6251849f18d2313442b83d11562293c24d8c4908e2311449e8af30366390c26f817908722d240f2910d12b623bc4b78c6724fe31846088679019607d24b7c86908d924f624f8c4d0936312462284a322e631a246fd1d908410f4624d849f094611c41e8893d18923134634896f1322319491e8c4d10321a2c42b81a909be2d2459988df1412220c3b48a3b08421f1440285d50b9a174c6308c5918ba316c31e86169477079421c81a90e4e1c945e78c59080a01dc3209127149a073c1b0817902fa28ec1e24b3383ca19fc21c8c1111d244844fc95c7086e21b41b087d3084248dc3928bcf18b2101403b8a4d078a05e40fa82cd268d29361db93dd27d238fc0f78e2a9477201463049918946127c6348895127925be24f8c63093e128c6348897127925563448616927b127c2518c69093e31341e8849b1892319c5a4938d221e311230bc5b10a12178c33a84ed12ee269430b898112de26444aa43d187a2127c57943d38c8e453a1e8c49f094631a424f83d318ca44b41e843d387a2127c527960887a348e42f881b30936127c2519299228e193c721912f127a077473c80891ac228ec52695892316043c1e883d317890f461e88bc307a73da4ab0945708410f462f183632b9a3f3c6fa904317962f345998bd307a60f4431c850925a24602526c01f034128ee0d981dd1ac202246238a4d18862f1cac483f91ed2408c7ea956104fa28ea94cc49f189a126c24f8c492532127c6325299893e311491c921f093e2d2291cc1b31c5e127c52789d318c144f624f8a4f2c1231942518c69225b22548878c66927b06cc8978e2f0936127c2d79239225a31245278c4d18b2317489e89d30b62041c0a78c6118b607540ee863901c205e43278b49182200846328679031631141fe87df127948e62d781b3021e080c33781e90b4e1874273941aa25b16bc24f912d021e293c89e512d8b5e06cc8978e2f0936127c2518c691892293c62c8c5d13a616dc2d8816118c2318c62d8093179e2d2426f912d18ca1d6491c512d9032101c380912d188a22542318c66a4f32bcc91ecc4522e74e345a44f51a2e63d440e68e40a2e707240e38e7a865b1a4c08692e125ba0cb433581eb0c4218ccad586ab0de60b14195432d821a4b84192832d03d645ca91cd60908d9462eac4913ca2b30a8494c82a8a28f06ccb1151298d0a44ea81dc7fd10f93f0e42e94d89f2309cc8124f138fee585a77dc823247936de25481bf040a19c49894c3f832a181261bc73520753096255810d2a6528560ca960c9427496427e86cb084128464bf856c92ab14a403794d291fb2064249859091cb4c6c37848a99fae3c4c17d90048eff18bc40e877e900f442ca9f45278c7213b42d885090a4d1dce1fc83632a9e3e441389016871714fc2ef40ab871630fc8878807184a0cec62080ab091230b2055cc1d0716239419d80ab24f22d0c3278c3b100e30946208a4b0ee630b42a987690ed630dc34788a910ee21eca2084210c4a18bc410881d244a1b1c35b803b21c24efc1a948a981560cec1c588e524f21dcc8d6887728811dce26f8c3e8aa7206442b918107bf255444142219b6e2e3a055c0ab187a30fc19d8807184a0e2c1108b8f2942137a110cb43187e23944a48c110366201c19d8c41015630f41c58221221e3072110cc25185a122442b881906fe0ff41b1918112ae44844ce89451412455c1eb888318720bc432481d91cf2405a055c7a7187e12e419d8c41100e309440c868b14960e2c43488e5038a20bc93f917111522d0c61c8c1d1426284450a86790302178c48688fd185a215c244910d03ca11144ad912111de26b450481f5110602ac1ef8b8f044225240668c112bfe1dcc2a943df90ae122440c910d22422824441895b11f6255c4a28363035a417c1ed83df07f24e9261fc33b1882292c1c588e51862462c44f8c3b186659541c54c33a28e48fa403c33b18820e2c4728c33100e572c6084c339862462c44f918318761c9cb2a480785c623940db833b1882201c618918b113e193c4119183288230ec9408727238a304c4b695b8900f30fc1b08c2d2aa22e3c5a181e727120e2c8878b4306763104472838b05c63f0c61e881524f2123442b81b70d16307440381dd1df618743248999187228142f18679110657fc4b18769186e153c2e685a4900f307419d8c4111ca0e2c7e18c3d102a06dc8978c33012602245df823927821c04209912d187217a4324912907e220b44039543204a09c47eb48078d0646bcac988071d1944a60db8a472959) (ReplayFast.packedGroup 6 0x293c07e905f024a23d48908ba506752f1e5218a3f0346225453d4a4b94d203cc07a8a39148628fc359801d0d5e006426e849d09322a041638127149e1e9407e87771e120ab45254a43aaa206cc96e8a4f2ad6296424288171502215caff8a0922422e9405540f581e61ad400f8a21188e2f1c5408a4306fa296407a8c3e9487311c52180f2987f30fc0794bc7803a00645e34ccd894647225e3c4a322aa048496b4a43893630fa515c245065e3eba514d00f1fde0b547bc4a278bfa291227ad3a1180503ce52e80f309ea28e410d8a330422468451f4a258c9a3c62079c6b50d521acc35780f31ab922a640581988e17043454d430f861e289a2c9c4ab021a0caa27aca5d1442087451c40f394ba0a1c53486b30d6a007435786a9003203cc27a8a79113a56a45308a8122fa25a451c82c7149e09b452c843f03ca086c10e8a331442024c0d9875914ca164c4c688e91272260438588a903de4abc5358649178e202c3e989bd14a922a633e85b103ea15a40bc84ed03ae192453545938b6215442849241144a164a27ac4f514b903ce1438a690026007435786a900321ccc51488a90252027c08f8a7914c2291451f870100ea03cc71c48a9850e29e451482870d521abc3998a5d0d66007400c889d144256a45308a4515021c0420c88a90f16471ca169333286209ac16285fd02a60ca2454c6b3003a1abc00c82c7149e09a409388a894530a1c35486af0e66297400c8a79113a56a45308a45150245f44b48701149e09a452c83371ef5289618282f706023eba49fc85d251921c60f392908ee712a4acb4611895227a40df9594861f01cc0388a4281eb04a453486b3003a1abc00c83d1093e03d43bb87a5024209b47184287861e2a0451c828710e228cc106956b147d14ae49f8f4f070e0e44aa0430f8c222974295830f147e0f4426e452b850e3c9a187c87f050e29a435986af05c61ddc3d2852b0ee6289407795510eee123435a801f06fa28ac40c95ff141a248c18782ad14510c3e359801d05c60b1c1878ccd1ff52896359801d05c60b1c35a801f0d5e00649bb837d145609b47188a251ff63ee4666c3cd200d289617d82e91f8d1dce1438f27144914ae43f86af0d660b8c3d28a69050e14ac7938a3e8a571ddc246852b0d26004c00f81bf09363ab4831819b03923d72295ca59103257fc5049121091a215c51c8ba514950a1e3b98a2110e23334860801f0d6a0a1c1e4837d0ee629a4359801d0d5e00647118c3f129214ac13681210f4a03d47188777150138c67888f15079a3bfa711c6b30d6a1abc6e5c6a91abb30bc5394ccd8ee6311ea0a8a3e9727128426b43a1988e3e147bb82cd1d610e5e1c4839707423e4a1cbc389072e3e4a438c61114b90a1e3088a5d0ee6193c53486b30bd6139c00e86af00320a1c7188a591e3250244118ccd093248fc08f82c70f4a2e4c2ee935310e12e4e04c872b283121c67118d5d1b9621c41808b929c630a1c52c864f0d661ad400f86a9036e208c1f7837b1bc648fc3af4c3f803a00640d9894902420822143ca59187e004c35a801f0d5206dca04882307de0dec11e8287075a304a61fc6b5003e1abc00c81b72812208c609849904d20fc41bd83ad07620a1a3b9ca690c22297475b8ec100261acc35a801f003a1abc3548019147229cc0f2941314c2137c26e84711dbe2914777837d14b209ac3b9910f14f60b14525823d10aa30fc40283bb14d6390c8d681d51832178c31c81a51b2601bc51f86fb0b162a04a408127149e03f4156832f1dea38c4781458b9032162a61fca690c2229743578ec114e6137476f8eef003e1ad41be8a59003209ac3b9910f14f6215452586b3003a0b1452284712826298451c81e51d6e193c2728fb70842454c4248c3f15021bec0ee881314d601bc2f186390b1606b451f913d093e0ab43bb832f0f4a3fca2c5c5090d1225d44bd897d141e19742c588828ee7291400986a914aa08fc3b94eef8c9e208c60994ad2c6a43aa76fc64f247e18cc9154eb7947219fc33c8eb68acf19ec2f184ed24b625fc2b346118c2213d2765c1792b8118469628a691d8228cc5418a8110ae1a4ca048a5914e606cc3448a39087e07947658a650aa219f476f8a5523020fdc4ad83db0c2226b276fc67d1406390c53581790bc6258c473932f01553b2e44c875914f53b0635986b50d5e1aa46174a8383661b52536c4e514da4e045414eb789ca29ec9c08a6a814b207c0524ead8c8e208ca1f4e3f900a30fe3248c3e9c570d8c824493f9e9e24fc1c2838f1f3937d614f9562999b208c34981bf287d0236070808d02c1311e62382d705a23faa623cecf05923b12621c74327213046634847519952f2e5e58d2697a711dc6664bcba74e33b25e3c6830e9e3a3427286b697871a0c7464b33966620d441b90251f360b5c76f4b3396662f0c41e8f9d05ae3b825e1cfad05ae3bba599d03d107a409a526c6cf0d6d28ee02383b70471284636b952a87a30f44295849f09464f2463443d18a56127c63183d1093e128c44d8c6887a30f4424f8c67093e31943fe938109ca284436895ec94234e0427287fd08c62a9c21092f7244a25be40e882121224dba1e8c52b093e318c24f84a318d2226c1e8849b093e128c6248c4d1562319c632910f188a0d8c4b78af30366193c72192231cf200ec5a481a11822)) (q (ReplayFast.packedGroup 6 0xdfc265836a800309cc2f48023120a230c00086c50d861afc6e38dd31b9a14149be8d451a6200bc029813b00f601e428e81cb086635a2002c57d0bbd000600083cd1b7217b41e49042800300146a280230092371c01b8905118623fc87b800104e6090c11580dd02d2001c69880532752092c3708dcf046235441778db2846334c46e382311b6634c433582a1049a44c42ce87c10f42485c0a38a98849b34c46e386230c3237242a2852102962a72118c12902a201ec2908dc8800f36cc118824b00ae001a118c2ef000d05a6171824d04961b8402b8dcf0646354206ecdcd0dbe47349d480571a62001e8118d50800b008c0248dc7006e2414465890313c6253446c88ff13ca43dc000827304560bb400282db000e36e40b483c90bd2132406e841f1ad2071401d8fb882d308ac1398001004623fc87b89e5120a232c0248dc7006e0bb448188d913c6001416d80072a1a36e206ec4c91495001e0f883cd04861894313836107e205a46b4803b000e17a42f780dd166a2d740cd809909da2d6a0c4c03b2aad05a621c85ef02f207cc1e38b4e800b1a5c6e080051ba613046dc81691ad207240f7958282d300ec1dd955682cf07144178424800b37042388d2b0bc206246b484ff1b720f34b1787c926e2059c002816904a21b9411886e30be625ec4ad843710aa1cda118c2310ac215943f587e910aa20cc41d947a89ff17b42f783ad06f506260e481ef0bea0622260c5ed0bde0ebc1bd42ed804601246e38037120a230c13984c11a61012648288c305da35142f4804909fe34c429c857923d513fe01782730983014c77c404985da351401782731b92130401f80491a6235a4029813f1ff513066e48d45120e26d448288c30cce17a432f84c11b9a1b7c34a851d022e13fa34ac7050f6e36ca260c5e926fa25ac698851d00a63f12176c5e90a09008e2f480232b3200ce01b802f1b8e14146a2402384e617a4019400184e6090c2f486250c4e0fcc1b580011216240401180338d8a371c2828d451c0e0b5c6d940238002243c4a6890b12021894313824307e60dac6e283cf04e617a42f79599004600cc6b484c1083e07140cd40018c4a189c12183f306d637141e782730bd20bb44f288ff000247341288dcd0d2a566401b80291b8e4df4698400184e617a400080532b32566c69886c51b9a4df46e3436b86fe0e0ca8f8db885db37141e7827306d60bb4126436b9b8a0f3c139869b208a36e41b5800520794116312862704860fcca8650438bde0df281ec24b05db0bb46d95023807217ac2f780b12975401e30c945e9ff709d4014839903964f6cacc4fd78d9e54e27eac6a30d4a1e722cfc59f0b492f2e4178bca823b006400e811c97972f2c7c9889519d53f3e31c911e9633147c58c4fc78c5e22242d2459f8d1e188c2cf86729f272f2c44e88991a490e5e68388a319a90e36256949909650e261c68f9307110e361c683969f8b04fc03d4fb982e2066a19ecfb9067a0d546314fb995620cfc5664fad8c262c3c560821916dd184e9e8958715b90b4630982d11f020b347b942d185ae0b447f34f9ba4d248ba7c8cf4f2a5d0896015822493870e4c4e14f8b890e5632297c5bb0a5d02362e8808c8a4f19d429345538912154a7c2c4a325ad3dee042950a9ef318f4b0a4f77905614c27b5c391275d3d9640f95d8899717bc26549cb8e7a272a7b1c14f29053d7631e92e29e0f13a4783487990f203ca7a7d40f01e53c9ea0880f29e2b0cf41998c308ee30c4c88086ab272103de3b880f68ae354642b841f98b6207e2471c64111c514be31d852e8c1f1a243074f118c92499a784c67b0ad914de29b947c8997189c2654f07aa2a03ca77fd2b104da01a48854edf8dda0a7493b89c49d8320843768d92902358cc4084eb783664dcc2a64ead8072495a11dc23b2c413a8619093949d072b4410c8b7c9cfb2b34591821916f139d613d82791cf913ee34084fa9cb72ff47838c029ca7043485742818502394c84f82930522396a729c2811ca63ef414a8fd685030a0473a827b04fa3a0a73ac2811cd60a0c812428184f20a0413f8e748b7f16fc750954304f20a047c545bf9d5a16fc142828d1f893ab67b28f6305263daa750c27104ee3e4274fc68508d939163a1892e840f42bc15f81eb040d38e67508ea5070e3a7a602c4f5180938c65e384dc987f193404881d6978f127c3b34a69837e51fa525c1c9083d290e521938b294e2dba521cb2d27c62e9a50fc4ab0f32046c90c4a1b8f3206cc255811b2bf6082c31791de942f193c911499b834200840da89d2927f319c7e48c008b23164453d40f581ea29ea454c0cb143d03ce0798a5a8cbb205c0d489a4861f0c3c50d4645942e086c50c433b8d7a47b2143c4a12b5903ce14380f314f10496348864481e703cc3598e4481eb1f6453540f381e629a434480f5147228cc0f2820d043228fc510893f14ca154433e88a92ad62a0442b88150676049453585e313361974504899d2bfe455c5278a5508c6573a454ca7b146608344548a3e927f1d6453d88a9aad6164644a8a80867712242468a592846293a092c1250676188453092dd0b22293a322d56b127d0cee32281258d061394009801f0c0222a474640f581e603d4a098a6914722984284863f1486292c52c8bc71502294451f81ad090e205c51c8a690d12) (q (ReplayFast.packedGroup 6 0x374c1d88db90f92013c021837f0bd217bc6e686bb10721f9c1738951118d060e0008d77031201241de8222809337046d9824d1b82060c26f80011aee30c42258d690c4e18646de80491b9a4f7469881db03962c02024cdbd009e17a46d984df000235dc06d85051b8e09bc0c188690c46186437d86bd0092408c14c8d511b361b7c0b48913136a07c428e85430e0a15f43d3876283e3036c1378db3000235dc02790231aa20a646cd8169121e25342f481890a0a371c1bf81f10a3e37240aa857d0e8a071411841f19b82137c6188183089632d2024c6fb1b7a35a40008d770c4e186469881db0496072c0248b0a8307013c0008d77177a137c0c48dc11b6618943138dbd098e07c41d98db903064f7414c8dcd1b360fc41e68ca50ffe20f465141839ad200046bb818903e20ecc6dc816509be013c6e08db31b7a131c61885e90a0a371c01a8bbd04de0dfc31386191a62076c0e58b01162a11243ff81831626235441e956f1b9a0a6c6cd41f19b8236cc6de84c7009e17a42828dc7000235dc5de84df1ad2189c30c8dd303e217d43608b0d03b609bc027818906fe36cc0008d7720464f7414c8d511b9a366c41c81692c521fb2111cdd310d637020f8c1c91b79036e0008d77177a013e111822f1b6636f402780db04f2366c76f84d481b7088c2f4804f26fa371c6de82ed045e35140c48dc1000235dc312862703e235a40f98b390bea374c1d98db9166e10a406d8dc483e300046bb8dc11a8a088c1768dbd009e08bc0c486250c4e0ec46dc84d503e2036e76f8d9b07e24ee2027cdbd05da00046bb81891b663734149804f077a036a027cdb31b7a3734149804f05db088c6d98dc11a8a0b640c480011aee189430c8299053e36f46e682db1ad207cc17683b31ba6212c41c8b4485db366c6de86250c4e36e41f883cd16810b6e6e68d9b1b7a00046bb86250c4e18641de83b11ba6212c6dc83f104ef20e41e68c28844706240008d770c4e186413b823505b6077411142779a8a34c46d98dc105b209da16dcd311b6636f46e08d4505b2189c30c8d6903b607cc0e58ad684ef36cc5df82911b7909362638dbc845f36cc6e08d4505b236f42638c30844b189c30c81dc831317b42f7837b031208946de8d451b7237040008d770c4a189c1c083f1045e34c401e829928d106260c482251a89092e2f486230c3215242a5857b244d0896000895f1aed06262f685ef06f636e46e080011aee0894698803d28d20a646cd8dbd079a0e046e081891ad207cc5a742258bda17bc1bd8db91b820894117c06f1b8200046bb86270c3236f41178d6903b607cc0e58ad8845f17a42f786270c32011c0cfc1dd033d08961c08dbc844717a42f7819a82d31b7caa2403f807e53720b3c6bf04ee1b7c38240dd8d8e1f0c39840d785e25342053c6e702cd00060008dbc809317a40b4403397963e4c67440038a460892000c0011b3601240018dc11b66131c16a8285014e1bb401989031202253449580d706ae0b8c06e8d5105ee373c0b3c5ed0bd61b1c93a40dd8dda37046d984c7115a44041e4829d083e073469840d79b66035c6a88147028234c48118d4481af04a40968133027235146988dc90072017c14e93d6806736cc14280031b820b540248033045d029e6d982850092000c6e082d51b9a1afc11189011256131c06e8d310066029c8118d51026e059a053cdb3050a01240018dc105aa1afc1118905119617ac2f78d45028207c49f28a8701ae029c98640338bd200ca06ecdb3050a000c6e082d5045601bc1548bbe81b7374c31286191b9a212c41c8bfe809f35146b4943703de2b52001c0490002366c6d98285099a03746a282d70282381c480892b06be000c06d87b51b99000e6d98d4505ae050414284cd0092381c480892b06ae0b8c48288c31196240c4a6802f0002366c69881cd0006107c03c86ed0792013c13640dd9b66133414285e90c46189c30c80dd1a6207740e68147049a14141258dc71b9a15242918ae6849b34c46d9828504560aa4125c0011b361bb401480490bd214143638dc70d8a08cc4818905129a230c213807d105e1474290872d0f8637220b3c7b506bd03766d980011b36408c6a881370bd6017c01c84cd050a037402485ed0bd214146e380370d8a08cc48189051202253434b892b049613c42af824d0dda0a74363816704d21adc29f82e30e7a37241ae87b11b9d09366d984cd1b9a093412881c5286e109c1dd88391ba5094601c86230c32028404d81550a8509361268251012e03a2128c0390bd217bc0cd8d6903922c5a126c09301d1092e2f485051b8e00e428e81671b9a147c6e481552bb9059e02f86ed053a271436380a10e660f240b341698a3a148c2928dc72492372206dcdb31a8a0b5c14e8bbe800737346d98d4505ae00bc2f48d31027a01e403e80030a3a148c06d8dc70abe51e206ec0dd1ad2072406e943702d108c641e84cf084d05a602480011b3608c46988db3050a2b9414e800702d108c606e8d69009217a4313861900de0a2c0e581db15ee001c6e9959d0bea24146e388c302d236cc1188d4505ae2bb2118c5e9008a25ac8e7851d1b92052c03e41699ba6189430c8dcd109620e457d40dd8bd2067431386190bde068401d81dc809317b41bf8399070635a4a368db880470104aab400790ee3f5a000c2430002) (ReplayFast.packedGroup 6 0x44140168625000e000401386230e8607cc37c8257058100b63668007000207cc016871121f900b601682d9015500b6003800126da157c69d886903e61bb49ee87430d9a009c2f685eb0bd21894313861904ee1a741dc846307e2076c42490cb001e08f438b90cd005a35c41428d6c805b189430c8849005a02ac16d8285009238840188df685b7382470189c31bd10a163d784cf195a2c442048cee84ef19a431286270cbe21f46d38e1b0f5e0ecc6f783f11bfa0f34656423181760b120b4c26f02d209e413d823102d209c413c8d828463236c69a416982d209bc0039105000105a60b48d73050a368a0b4c007000205a437681658bda17ac0b241f18abe158c6c787c30e8624c20b4c16903e108be6c382891c2d07c611781f11b2108be14282891c0908a66c382851bf905a6003800102d207ce2f685eb0e861b4c35b41698dda05a414882951c0905a637681691a7e0a4c69a41698d4609bc9e741658e8645a2013c165004e360c16b80aa82cb001c00087490462009c1bf85ed1ada38140f98e01045237f434e83b91aaa4d246f48e091ab2368c0b283d504fa05a4863959e8453009c0f98e0108720b6425d822883e7001c1738000804f001c00082e7000e00043a4822f046207cc16c85ed0bd61894313802707720ecc36b8e0f1c2e37bc1f783cb11924edc3da8cac846317b42f586e70d9a1ada013c6250c4e001c000822f03e60b64013824307e6186426788490462387c70784d7106e08de1e78ca2846319a4312888d0c3221241188d3b08c655ea118c5ed0bd61b4c9db88c8804f355411585ed0bd61894313861904621a749a483ef004e36846d58849106e0f2c05386d31b5a1ed46568d4f05e64edc625423184620f0a0f9c22f000e000433585ed0c4a189c0f9869d1aaa4d241f888c90632082c11b8da11a9e36ac1e581fb171908de00380010e9208bc0f985ed0d3a0ee46aa934911920b8c312862707e217ac13c8bbf046e1adc36d86e705b61864312884b1abe358c13b8d5685b709e4aa290f71252133487241f3800e00049a4822f000e00043a485ed0bd607cc35b82370d9a0b6a0f9c007000207cc173c319119107ce00380011aaa1a8c33585ed0bd617bc312862707e6082c1be88c91cee07cc6d08da71b560f2c2148c2283e717b42f7837d03e60f3c61541f39be6383c6b783cd03e62d0216dcbbf04f20a4c6d6424b8de60c5413480150f4508be00380010e92355416d8231078a4d24125822f054616fc16b82e71a9a0bbc6b942e79ae617b42f586250c4e0ebc43b86cf1afe0fc48f493b7079a2f1216dc007000208c41df424d85ae0b646c3424b8bda17ac93e42318bda17bc312862711920df418a831907e508be15185bf177d08a626a8c30844700bc0168d6483e30a4c6c1419f87c203620c4c73d26d5060e36e86bb052620e42ba40d98de60362027cf7b0041012670d83b91c49009e6d38daf077235ca003c2cd015500060008d77000e4f740008d770092001c0c18dd3009e009c6e38dcd1b6617a431286191b7a212c1498839033e06241db8d690bea2b2c5fc809303922c820cfc0010da635da0c4c0011aee001c01e8240830717b42f486250c321b5c1dc8182809f013c6a281411b65060e426880e809f001c6d990231aa2060c09b804e830700046bb8007007a0124b128dd3004e371c6e685e90c4a18640118d691b7a212c2fa839d1072323a027c0011aee001c01e80492c4a374c6e680271b8e1af42f4837f076e0eac6de8d691b7220e42fa80350f922b2c21681550a3e3722013cdcd000235dc003803d009236cc2f486250c4e186486686d90a723724027902321e608f4b128d5107560a6404b8dd3109604e4013404f8bd200046bb90cd000e14e46e486d91b9a00f40248db30c4a189c30c8d45028a457411e962507560a6404b8dd31096009e6de8db907e2366c41c83cd1575001e6de804f000235dc8ae8d31009e009c6e680011aee01240c18d690396186431381db0c46371c2a4852315ea0e740038dd2809f009c6e68d31000235dc02481831ad2072c30c862703b617a431186250772374c4258839164217d46e39227219a15e42a540279a6200046bb8049030635a40e586190c4e076c6d982910bd2009c6a2804f05362ba40c483b91ba617d485f8dc68313000486b8d76830717a42f786270c32011c1db819e809f366c02980251b6604f414881cb00f2230402780db1b720e14ab740db8bda17bc1bd404f9b660a4402480011aee0dfc1d5956f1b71009e0008d770d9a34c46d9829100921894313861900864fa4120818705360dfc1d58d6903b6366c1f88db9004e072cab78053079a23044a58aef00f20d2420f40498cd2197c0008d77031201241de887d000235dc0c48049077a374c6de8837009e036c0c18dc103e211242258b80809f370406d818303e2112c0008d77031201241de8dd3009e17a42828dc70d8213841d88db90f9208a41bf85ed0bd6189430c882f109635f43f3829b014e1ce44ee8d9b1b9e1b8435041f1800235dc024804f008617a42f786270c3207c40ee819a83e3036c0008d77031201249ee829905b5060e0c180011aee062402483bd1ba60ec46dc87c91b7a0dfc6d981f127ba0a6c6988d9b06d224d448780a701ae373a0f8c26f1b8236cc0008d77031201246de84c7077a)))) (q (q (ReplayFast.packedGroup 6 0x35f46a38c4d19322f6c1fc918e8883072c65b8435aad62e7a219c43310022112214c1df084f22846634369841a2c12102cb690ce208141b48ccd10c6109c1bb8b5503be219421484351e5e193cad684a114722d7c5a48d7d1f922cea21acb7b29562cb21b4c36915b910a62148204884f5304102428390c61274141436996aa077c0e5836916ca111c42e8469038a218c3388a43242e52d45ac436996aa077c431885114a22da422394c106ee0da444384a3084d10b61fd8168884f11c45a48b5f165a0fec1b181e7208e10d44ab9017128a563a1b4d4c106d22d545b4881f03be1a44ad68a3916be10b49088b76882b128c42e846d09b50da65aa81df10c60da45bd8b690fb6105421395c306ee38ac5af442790c621744064369840a077c5bd8b2d16d2069c97c8b5f06d20a12212c213151d0da65b481e7293653fc5a4878909162dd407e81fd11ea4484ae48b42850b22845bc420583962dba0f8c621050a454a0efc85d16fa19c41028427199a07c40e5885d197611142348205084e06cc212886310ca214433486912c3e0ddc6528363209e0da423888850956077c62a82db12ae3f2c4a283bd07ae193c1fe8cf286d3109c1b48204884f081421281f103962174675886310ca217442894ff06ee109c6588cc914f63cbc32792131afa24fa219c6cb0d923a32102c20508662174206c20d176d081621981f10396217410284691976111442e8cbb10c619c490b8377194a10340b4420583e21094219885d0ce2214425195ad1992349422281e5082a11049709217040a319c65881a5090a0d8c40b912688832174741443390ba2c9a216c6710cc6191c553884d0dce276a214c88709b9109e6648bb71a4a32c422292de884b221c0e5885d09ba33aa1afc62f112107c642e8c94839721740e58c95039607c41af88a51146324462280a519250d7e0e583cf16a907c645188a503960d7c171842503e2217425c84690cd21a446488c6d192650a432792cf17aa091419b8fbe884b072c57c81cb2c210d7e338921706be072c21288a316ad10960e583cf84222e521afc4b90ce2485c1af8887079e290a1afc671242e0d7c521441f93661de21deca471dfd0dae02b86df05de4e6a142c6c9109907ce36b90ba839707cc451885d097211a40f9836b050a0ef420f88630ce2485c1bb8b6b03962d8220fc8630ce2485c1bb845110ca2144451841f2392221c2558c65198e32bc99883f7221a413c16d9648883f12e4637903f04362c1c1b18afe877b07cc4518285077a0f561088bb4877b0a140f988a316f50a160f9845110ba12e42348863050a0f545b48a43077a0d7c1bb964516bd0ef651c84b9148607cc42e846910c6221c13b837707790f561428b6910c619c490b8377050a07cc42e84b908d20ef60e58b5e850b07cc42e84b908d20f540fb828507790f561088285173d0f3e348940904ed0ef610d8671242e11443348691043a32645828abd07ee4724327914709564b3c5ed8c4d048a3f42142c1f308a2217425c846910c619c4142921706ee086c1de964523922bf21dec21b10c619c490b837708a20ef44438671242e0d8c57e8a59114a5974656428583e6217425c8469148628fc14283cb86be221c13b428588a2218c1bb828517310ef62699018876712e452143b1812625b21c0c649108d0dae238885d097211a425e43698ce247221afc8630c9e0a0e0db8c0b28da07620f9c28303e621741ab42fb85f60c047f0435784222eda179c2d301550bb6369919283e707cc42e8cc883e70a0c4318671242e0ddc42e81f3097211a4176836319610bb6338921710ba32c4432885d10a20fdc239910d2096255c44384ab128a413c1eb8c6705b70c1417e8f0f2aee3fe2142c3f702d10a0e42e8b7c84ef218c43286690d2206dc327918311f259746be92bd057109360bf8f56844739b4141902e83e710eca5441f188aa11045a841cb87ee11040b4c363207d01e642a81e5137210da016c47b08fe31aa013c0ab005a088c0b48027000e000433485ed0bd6189416b824d1aca36543a181f30d8e059403c8d8d03e235f4388875f08c6222cabd407982ca1bb46b985e926fa34b409e80d700a6244446180790396360a0f8c6c70e86365406285e909d607c413b875f10ee365c3d785f517ed09de333865f0f8616145f741f3800e00040168743004e0b5c6ca8d65049a05a406286670bda17ac31186250cbe36443d581f304ee363417686b705b61be42c28771050a353409682f717a2174c54b42ed85ae00b40038001004e05a40f982771b1a36546c887ab1aca17a43678d970bea2fdc3ab8bed01aa2ce2142c2771b1a36546c887ab0e8619a433385ed0bd617a431186250ee20c442d68d4d1126362c09682850d6e1b3c6cb85f511022fea142c6270ee219ac188820b1b1635343a186a304c20a142c68d8f05b60bb43af85d3153d0bb6231875908fa2f9216dcd910bd2189430c8e451b2e21149b142778e86365433586690cce17b42f585e90c46189431386d10d6e1be43b885ad1a9a0bdc13b82610622224c6c5820b050a16346c7857921f62782142cbd717e612545c242778ee235342f490dd179a53742c685791b1d07ce0168007000209dc3a185ed0bd607cc52683c484ef17b42f787670e460df20f9c2a30093095c3b340318416290a016c0070002) (q (ReplayFast.packedGroup 6 0x25bc2104a69836655ac4f18463152629a41e882092ab2324a534ca692aa231b2534c48d03660b8c5228a68952755ac543c463192d29a640c8c9310ae0ab4aac92b316aa29545d29121141257fc4418c8b0ed256449478ab501d229361998a4b81963af2522c2bf215e02fc10149e588c64bda4f1c46318e5277e01e93dd0de21082472c68322ba23945e149dd8d06181a4edc2cd1e823d2c1c38f429387270c79c900907263fda4e1c9c31e7e0e147fe49c3873a0e1c79b47078e7a1ef438349b98eb203a24daceb5059a3df2279c01102ea13ca4d9c9510a55264e29583bd219525364a68d8292f7291c95e85be871f25ec4c98f43071e405a4c9c39907063d024bdcf81270e3c924b5c01b0022038a4a8c00f266d25366cb80db12970e1c6bf493f87360e747928d671d3a4d0c49ac2cd1e4524c61d18f4305923ce2495c3991e960b5c1648ea5116a3cfa487c6a50d4e472c1624903855a12349a04901a7c23daa47cd2f7033923663a68915057d235614d90d691974d2c7fb48c7807a08e2460c64f21d522b61bb83750d62006c162484b8dda25b44254885903e5802425c1b7238a42ac39a480f87d61bcc4074847905606fc1f9883bac3e3a841044839832a075227ac4f517fd045608a899290671ab4554480f84ce09a44158b968fb71f6c5c347ed808e51b4353823e837706ec8e847eb8b1630023f4d2ff037e082453492c922011f9e40f838111191f6e59d820f153d1f2633688870b591eae0d9956723911cdeab5858b8b162e1a302c95d1345162e5ed8bd910d207dc2c58b3b17fe18149cb8895180608445f1844d0cfe121c0f38855035a1eac0ef848703ce254c39b47ab902e21543e987d9106e2fd4893819506c20f0e32483c28e6f29445e795c9177d162e5ec8bdb167621a439b93970f560b6c4348e5b090e215433f87c9288210848a986fb0e321c945f58a450c9e4a0440e86b70c5e300c0f181ad03ee083cafb8a03235a489454f8bf5032201bc2f1863909ba162c25b8bf1276e04241a947c9889a21544028bf50fb61f245f747db8fa619fc1078a9f09be21b41dd8a01249a26847e78bea8f93193c9408a450f6f1d4473947b18842454c1e28719279e22ca3d5ca4524262f3c7db87d3089a121c42a81e30cfe2efc3a4c2052b910f0e1e1823b07891cde59d821117c518165ea8bd91802516c5c345018a021812391c09305da556a38bc5a50b4e1da4077909b11051c161bb81850f9a510211ac00d046a4562372c10f02b91b8e73186a08dbf201c1f8443b8dbe113c21d8b6a8dbf2d5c21f8c74842b4eb410a86df04262e9a36fd3ad043e085236dcb2504362dea36cd08312cd1b2e804883520091b2636486cb203a0e0c7c746cb87360e1c7bf46c9a04e3e041c890168d7f1a0ca4646a18c96207c8dc469da46e49b4426469b9afa108234ac64f1bc508569d68a93042a2a52333c0bb0241197e35193d88c4f33e42768d148be71fbc3e845e198a2318c4538c648af731446318579914a319a2bac63500c7018c4ef45658d0a16122b0c64b0a89152e079879f260e1e6a2a4c6d3030d14e637993cb04d201ac45d44ff90c6219473b930e899b2c8c219c8a1164907062198ae08377218c41581bb29fe1bcc134801703824aa2264c20d1765131e4508c908983218c4328e59261d12ee92b800d261512563939570885b10b45ca4459801a481a223c20d0867083c542442d841a2be220ac21915290f2e0c092ca8753121412291248703072c42e82db88da137a141c9f910d908164a981df93ee21b20e5c381082a072c0ef83cb1941077e1d48381082a2174234820503be0a0c22681cb10c60f241bb842d0c9e207c0d983c90ce2472443286690d22221c16d442d840a077c141844d10c60f241bb885d08d20ea41b18df11bda0e040f2867f039619b44288ba7090e4b345958a5d221a221c256895b209e23ec4d6905f01de163c66d945523ea54442d485ad19ce333c66a85af0a0e145c3d49263086642ea1e5c69128120f2a20ac42d039619c420a4433903e198c2198cde885b218c1e48377040a077c141885d08d20ea40e5844d085a2c3a1c0c1cb18f6111c1c081cb10c619c41bb83c90829111e1c0885d08d208140ef8283089a072c338841506c610b481f83fd16251056521921719410ef600791f687031054331885d10c60e04a368649075211a410281df0506113433f81cb10a20ef467487db174e4be465088a119ce526c628848b10da07944fb8953193a30c21dec44d10ca19c433486910366485c8e48887110a0b6e25583bd194231441b1904f05b63f2a20ac3a910ba08140ef8283089a072c4288c7919d219fc2238cde8753072c63d4283839632dc1418cc50752207c102886314b630546c98b05041a10545cf44338c8e10ca1d4c1df040a31cc1d48451841a10d2225c21915790ea66638b050fb6116433f88510752330c223d157088326744fe886c875319c46668663173e078c52d886310ba19241c08179031a428464c881707fa06b41078abd08823134248844703fa23d447b8939128a0ea48a183dd04562f6c12194ae888f19b407780fd28aa3302220c8650cc612842204445841e2af2220c78b22da4c3a214c4e701e63c9c08e87890b590a0e63981cb196e296c2148441040a218c432820d160a3cbc32792130506) (ReplayFast.packedGroup 6 0x51cc0d1814f00761256168887b10ee21cc0e3c52b1256036c49f8494834713744f094731552173426f808d034612640b080c5008221dc30083e11576071c498900915ab0b2481341c79c924d347c08f29038e39d45754abb92562aec1ce8f6d1f1e3df40e482e515e524ae1cd892a95773c847928e3b04f2073457541a38026022c15083e907c2096c0d14aa98932126c26f846321ea2aa42e686d321e64c9c1204aa9a7f243ba4f0c4dd0936501a1b9c82706e60082314cbb10a87083458f437386e61f42128c87b10ee21cc3ac87550f7e1ef40ae815f212a00e4a2e89e101d6005405980b70142094480386730c52150a54ed10304722a6601e8156834721dc43981a2950f576c5a44a53a7d60afc857815d02ae005400785d50141278e24684851965240e2e685a686d32da41b48b9e8c6f2ca45dc820d16fd132e2ea9162885b532c3b3842d0996208c8d744cb8996532c0db944107e21ccc356946d06f652e400d80eb05a224fc4958495936a3e3a216c3e907c21f449e141d38eaa21cc43b80930e46554c388922507c2068e3e890d8811b118c21c89e3092a2a1c42b8a5303ca02340e9842d1532123c0d18c45267e2e944ac895b123e23bc3ac8c8901aa4cbc16f8179065e48c45ea41a3950e118c5298a99011a074c24a890319262054216868b09ba126463681ad1552068c31b86490c9a32346428abb0eb22a7464487c50c2e1e346454abb8ba61734644861719152aa654c8a5308c602340e984dd093231b40d68a87092a240c64988150d161e1c231842d10ee1d646448aa90f8a458c38886ed0dd632145ea8a4b1ed216c4a7c8c8a9553322421685d50b9a32147888c8b0c7e185c64641a3811a074c26e849908c6294c54c8495034610b4554875521b2554c2f68bd514960f642df95ab04d6017c9124aa99532294c231808d03a6137424a8903085a2a763ac87550f86458c39980930e460c740af490388c6068c15c842c8a2f3b7c1f843e38c9e4a04606944928810ae643b924283a7294c24a846326790236529849508c64cf42318c9108c6278c24a8a8714a610b442b887f172a123c04682e3055a2e9419a89030eda256489084b7124628240db94cb06120c2c441889b048603f44098c9309961c8c64583f10c9e0ae4347851707c502365298463011a31120e8c1d32aae0742549c4dd09321d9a543c46316aa2a4c5434a9988c612545ca4a93892a118c54c8a9308592a668e1846318d92a4e26e8a512386217424a89e308c64cf462282ad14aa2a4c91880930e4648940b690ff245603643248017001a0682549cbd52c9e28aa52aca510ecd27ee32790eb036e304c1da95d493cb060433c941722ad240e2468903066a1db4464903682f706040bd8b02837b044c0de48f5abd603cc2a64659a8460cb408694bc8c030104021852a8adf08b41a38f80885706dc5e0825328fe0fcc0b891ac811b278c24a846314a210b499e808d0d0a1a0c646865913c902362318495267a15bc52a8b95085a278c0f284390c02532c04a804d0c9a02342e88c6d02be32342158161035a121c07780b10cf203140fe802111ea06c447481d702f207d2300c49508c64cf42b7842d190a18044fd4a4b847228eca5c49fb88c629543d388770eb61d4c9598c930c9e27c686288488c031254231933d172a10b44f191c309ba29446368c45267e06b44388c8b0aaa171c7e3930121fe03644648723149516ce9598c928adf12544f184630b6610b46448601191a15bc6228a510cb327c46448c8d190a16ec06a85f70fa61afc4bf8c9710ae04440f2865893e3172c8b146bf8b7613b42b54659992e1a2c64685e3191219f421687a712c6153c8fa8c850b764acc6138c928adf035433e89e303ca10e417182ad066a0b7c48d892112a623bc4c389a1265e05e435f87671eaa10dc32c856f0bea3fd235fc67d092a118c21687d31f9e27c2300c463092a322406a842d13c6079421c86490c023114156833505be2484477932f02f221dc74946018c92035433e89e303ca118c21c811110ee3a4c5e1817909d64cbc47689850ade15ac2a785bb23ea32122d9c4631912125423189e5085a322c4f181e5087219f406a85b30aa218042b6898911e24cbc0bc89f08c0316ec28e80d50cfa1e9c2a8856d12fe26244c588f123de4cbc0778179085a175c64686490d7e18044fd921502b1279633c89e303ca12542318439085a322c64485b301aa15442b6898911e24cbc0bc89e513e3493464249e58b6618e428486790aa213b461087a913e1125623189e51926278c52984632ad6125426e849f15f20f44156849b08e231c4549885715322e946369121081228247f395ff148a0afc4648c8b0c62045254ccc7110ae2e946368957224206a4204894514124bc2529c46316a927967188a5308c612544f289e309ba0f44156819d15f229a653481c70392397a534ce3d039a3ce2529c4632ad638c464b89e310ae12544f28463087213744ef847107a20ab40ce8b55191a2be40f28ba50cf205f44ad8f351e4623bc16b81f492df00e475693b2892b278c23181b314d213741e8849f055a291460c8a17007606cc4b781a109ee285c26e83d10936127c24a8d6118da292e5158bd4892b277c32791471d5a292c64892810929292e19a8b5514962ad24b7c82f0be24e043fe8aa714a6))) (q (ReplayFast.packedGroup 6 0x2aee3ac8d148fef1a146618a6b2ad6470c528885d176232ac0558c6108920ab48468c8d15761d9c43e875b0ea63ffc3fb86b7107a305c80845a19986345c4508d15112a346c43485430156168426f4543963e2ddc5c18b6717062d945bb8cc3163e29ac42a854317622dac68d92e50ba62c54055848d174a255c890894514122d44aa88caa96a320644df8b511105150e2a18b7697072d9458f8b771a2a2e0c68c89f319862e16aa8956b1956346c9c6910f19192e0e5bb8a6b112e346c4f98b6b903e46325b3c0071a312d9658f8b7716ca2d9c003c00725c92d9e68b8d19112a346c58f8b6514d608345d884a30eae13025b2cd171a2a2d7644d8b5b1a352d463b48bf50e4e1f1258acc6107a22c5239bc7051f922fd22d0cb7714d634642368855139e530452895691a2e32ac6308bb1161a255c4ad820f128a23ec565914320be174c5a88736898313042d04b5baad627ca5acd647176127eea9e922c8a2f06dc32791c51046304c6c98849076a145c4fd42dbac120b6a5a8c0ef28852d1634994092c112d062328fe88b0b198c33685849097193ca0690eb13f61fbc24c884a967302547f14aff8c9e4fbc57f484b9046460c0db864f2856390c425946d07e12cdeab98b35a3061c9c32792811ddd2c8601c809c962b174c32b80f30a9a043432d4b1390ae215468e4b0d890a2e92583c7d328812c0e1c0922c9603174c8bd408f895220ac87481b304161d1c335808f0322458478c4aff893a193c94187e695f71d448ed4aed84d225b400681a103b52b662d680f2952749b4210499381be45ba3c8c81f2b5a22343cb879110c6264a514c4a30fcd277606583451d99264e739869a92cb47043f3469d8e4e1a7249fc093244524d61f383e9100d064e0c994b8925f0b4c5df47858f0a53ea140c5bf118e0a0245ccb7f11322df232dc15f00720572165cbff05962f8a216cc972c3231ea1b9d3cb056a259216ccc69113a319216ac789059f043c2e685a912ca19bc32d42cb913a300a15cc3e52669074e49f827104ea2bb20e3c1c703a60b5416b8eec83a73b5481941c79f523e3c16c8eb482f728a40bd82cf15b105ee1658fa2809b137c3ac804c81c32bbc6d2404d81560384003910f0e9e24bc0268f1112a2259c1629365011a0b444ee8007221e03849b2874f125e01344398f1112a2259c046887b04020ae426e875503a6126c24c9579085a071c0bd86190bde44ac92941c7a7822ccc5ff417b917217340ae80bd0f890386003910f24621d643a7892f10f621cc87a80e1152606dca1b94b903b2186ca7280ab038e0232070c7590e9e24bc003910f01c205ec0559231221e43d4295808c81c31d3c3ac892f000e48c488790f501560234070852a820b3a7449a8f2481c302ac046887b10e6001c918910f21ea1d3c3ac892f115a071a026c007012a075400392fd020a443c070804d034206c489741058996001e055800709be118c4c98105011a0dcc3ac874f125e21ec43982d1038e277673c89dd15ef3aac75f437389be02340038463020a0dcc0bd8759212a14aa57ac2d113bb27743644adb98be35840ab49dd87060e1c4da420181e624ac347810f251905ee1ba801b00224caa003c4df08c643d426f846322ba3dd457a81051326137457b800d001e00f40238161296e055c2e6874f0f8624bc153842113ba0c7432892b1024e09b410083d1148e00040bd8d6b000e35020bdc0ab011a0ab40bd8adb02fe2d9a57bc4df08c643ba57ac4df08c6257a577c00d002a03aa576ce6d059e3972574c6bb106a0daa17bc2eb1dd5014680982f71e0900ae0158050925713a44954917922e0d72573ce612026035c7d94ae59c5a3bac06b8eba95c70a6c37694c8859728a41658f8895b3403c164902c95af139c27485a501e52aee2318aba93271d64082874f09be0b14231892f001e43bc45689931577023460e4495816a1252554c7f50d6d2a6605d815c94a73b8c76782d51d6127ce1068bb093c327847cb8fff0592407a4f0c9e11fce0b547b949e1859e0b2c7c047f58d06217c3fa887c927f24fc7d982c91f7d24fe16a82cf1f5d24ae273890301e518063c680f3276d09463ff929e820b443c082825109e7257c54c90ee84a3137424d940704a2137426f910f020a126424d808d10f621dc43987590eaa1d3c3b384f3212a14ac06d83e105420a8c30087bd1aa62a1a279d42102ba071c2e687c3033a0ef4abc855d21be401c74643e5803600440754251a21e04141f2815f0ba6137c0ab90950b9a137424d9407011a1264529887b10ee21cc12887c30a56036c1f085bf15c6354c73384f303da22e21f2c4df09ba126ca03808d0932294c887837312560f94168887b10e61d6401c909501d614ac05980b701b619cc9e08b8287cb0f9497a492b86e6137c26e849b280e023424c8a53221e54a44118849033a186430d860190f621cc3ac81c72106125601c80ea86e721dc26f41a385de3eca082c4df09ba126c24c810527f227845549473011a068c0938017033221ec43b88730eb247940e341a381620ef424a41058eaa0412085cb3b15d608345c34105834604143ac91e4820b068c4f084df011a041408585cd0d1e137455494730936058443d887710e61d649468373038e51b44f990d913a220b428b87c4838f071c16841a393c2137c04684dd1552) (q (ReplayFast.packedGroup 6 0xed413784b908d20e940e595370be240a43f681811e8a25440b881a1266a1e8c02382f28fdb527c23a8c7286ab193c25c8679043a561455e8ab90302113c1fb860b0fa622da048c09109722caa048c4b90be2478c25583a508d2024410e958525fe2af455c83752c8902468f184b908d2207c0e584ab1126286c54181b30c9e1a448d28c0b07e60d546ed901f04be0c5419088070e8e425c04881db1cda4cd43f6892f0ee70a2c7c146d587fe0fdc5ea43a783021f8c1d3460d835e1c6c914821d0a73229456843cf876a48343b98669148e44021dac4a903661bcc7508269041601ac3358f1886ab0d541a88a9e835f06bc38d84b911fa072c64883b514520cfa1dac181198a10fc33c8d2104221f8c5d991472b8a2ff4656840b0c150cfe1088bb2835f216438d864f103e1a4425c85f111fa072c3f3922d2be21b540d78b09095a460c4608c170fde1fec59c8f9b03b60ed41e7891b07e20cfc30685390bde2bb2306c64f2bae0a6c4038dd71baa0e0c6bd460b86c626f496589370c1a182c9944b098972072c514cfb70ff6451c327881f109a468491941af8e36216447e84b9074a11a44528c9503020d5c64a8cc918ce193c8a395c52cb230040d78363048a3f2c73c8f3291fb1c6c40f869511fa193c5419144923708445c848598e36134c1088c25123621645cf8b99172a0fdc1b189e38e0a405a48dc81f0d2a23f6108825890b31a448c19409094e30d4460484b8b162e223d8c4b91f591c6e1d984d104361c6c15947a58c96211238dcb2323c62bcc19f871b22911cde30e88b68e372c148f18af3055a48bc4648fe68cab1ac43cf4543821e321a26cc43f08aa2c221d2c44f08aa3252159cb23114a2c9a12ccbb7114a2eca0d7ccad114a32c20d5cd1509b2345a017c43f03ca11ec1b1908f221a0e944de83d7086206ac0d7865510b2216c3618249056607d4017800a80db50ac30e9231012606dc71794b30316153412c802107c2041c03644d9914e001c66f444d823642921a0c2711f45001e0038b7685b70254a1940079986001c1a082db14d6113468b874f07c51136226956b1a365544655848910ae252463084d9191a0ff41b1910d0aa6255c4a283d705e20bf47188fe689b3443c16dc543000e0d04226956b05b6340426c8949183205e45898d191a3632ac63089e30e362d94565471b94d606cc897959119ee23f468544d9889a55ac26c4543aaa2113226cd2ab1a3111361a0844d009a2d62226ccc316b23464003834109b2346c5898a2905b6340444a8bb11a2e123c26f8b3509ba32ac25b854308da1c6c33e8c3901aa1134784471b8a9e154468585bd8b9a5142226c44d12fe26244c288f312a623c44ff905f2b8e07d443680ef06c205e43e9891b0f61150e0038a6b05b634042d785430e4a33dc2d88d0b0f1a4b04088808902ba0f9498a44d99a322ec4003834114a20b6c680844d298228a433e873716b632ac6308d1718720354ae4895712b62514477914303ea53345fa43419a2a330c00384d905b634043d28acb0b7a1c6cab58d1b10ae226c68b8a6b2aa21eac655847107a220643b683411106154c5068c8d13b2307c8bf47a5800e13640d992dd0f4a1c6c6309551221e1db4655855319191c6e38d87a589b255ac68d4511811252c226ccb591a2a330c5d880070f4a144443f8b5d18c21db45b3884b096e32ac61c84d90aa602325b3c89b1a2d2d7600382db1a02226c68b95cb221e32ac3828c8d18723e2c2a9836301aa0fe43d78bf51d920ae4918491ba462586c0bc80c503ea112461c47a59a2a144438dc8971a3114466618b591a2a2ec468d8b6716ba28a416d8d0118c2137423891c314d632ac0d692051a16144461c80d508920ab419a82df123624844a9898719ca2c32288c00705b634042d787a50c9a0254288871b237e15125b3ccc316ba346c68a800714520b6c68094c10cfa34646308b5b089a228468b864f116e1f4c3fb8c3896bb294468d4b5b9762121c65547a58b7633da289c5130f492d4640f92849577207c9bc8dc29453078c0f28b9c93e704443a6832a8c5351142ed400796ee2c7c6618007170a18a22d0c6610cda21f2003ccc3163e001c68c85a1195608345d889f31a2a2aec646938d1452346a55dccab041a2ec442a8a6b1576346c24488190432252456580ab18c22e944ab9121128a28245a895ff0b9a342a55dc4a3238127ce535889716d6346a2d0cb1f2aa227ca003cb770b42345c68c8b1f16ba001a549c3810839001e0038d148b432ddc68b88951a362d6c58f45439526364a16dc54316ee168416d8d191576145c6558cc314d6193c34e8c8d06c61c145b38d1b0aa61da43b5876d1a163184a888acb041e2ec45c1c3d10f552d9e6618a6b242648bc63080ab11922c5619a82ad1fc91a7623186850ffe1d6cadb42db8a8616846618b7714d621a458a8b3519561cdc68d869d09122ec43d582db18320f44565817916cb02ac3dbc44d0cfe079494e95c88d3b2cd439b8d1b1956193c6618a6b035a1edc64683db041e0fe45658bf50ba61a723dbc64f25021edc32792812882207457d47379956193c6618a6b24264664a148c610e6e323258ac54319862ddc226867f0b4207945358d15112e346c86092131f6e2ec463087d3091602ac3fbc8550e9116865bb8d170b4234643fb8d1b1136) (ReplayFast.packedGroup 6 0x2a046348ad3019219aa30bc89909722a0449c8ad289fb06cc72181910c9e488cafb84b9095e0824552805b09fa043c510802089fb13f4090424984920fb444c8a7b2c120712309c64f244606cc0868e2f125644aa124c00b07da2a04b04824889fb03ccb04443f9966300c1228c6887db0cf4005871b043617c425c8b05087e1d6430b84fd0ffe067457c81810c2649c41f68aea8c2717c40ce8b1b162e496427684d31e9113f64118b1b0be212e491b91bb15d62c5c276861328462bcc19b942315e6208c8dd81bf160a2bc45228421055a1c6427e8fec8c2f086c582843f0cf22bf43f684b904361f5c58287591636184c57e881908f228cc345923715e22bac06a83431036185c497c725237617543e2881d0eaa4eda40dcaeb15e22bf45828af3095e0ab4122964d040e3ed230bcb1b162e13b45758a330d2617c40868617103651e47688de1177a53947c3865b00721f0c738828f2071206e338885f040627bc31086331089185e0868b17257619843328203034a18c430b890316391fb63e987ff0fda2be21f6c46507da43d41168f2a8e37002c38d47e58ed20b3c58e4481890211e4626471b84361c6c30ac89916510cf63f2800b0c2a206c19f8a730be224bc064833c925f24bc648844f1a4632b41fb8cc503ca215c1b1821d07522b348a38bfc925f24bc19f481b8c2a23aa3f2c6150fca318a30ac00b0c2a227c9f346158c2a206c3f2800b113e27342f88a810cd60324124466b9996325c349864f097212bc6598363043a472497f8ad30cd60dd48a392cf2c96300a4e6c89f18d103260d986930c9e506c06481e92569185640d864f0016087410895f7113e18524d8c8232ba5267e00a826c931f0e9c1f8481b8016206a4b0c89f16511f963f2800b067e23ac25c8a73043a2b3449cd42301a524be10e8acd14e65822475c21b16451f9610e800b113e1f9440d88bf95a64f9c540864f0be2216e0d9810d040638bc0f4912b03ae4cd4514481b913e1f5a3f2c7d715a62a04b0493e68faf086c59446df887e113c639461595a62a04a0d8bb888ff11fc23c8ab68c1706d404081dc89ef055c854808b261a478427b45958d0a3a4222ad5e700410e9e31a8a472b79092610e8ad2838b087456840d38c9e488c044854d2b1245ec25740c98366193c4118b45182657448d085ef02e21b7a048d3ab1a422264691400b81220f54048800b005f0874567400b933e11541c089e9012232bc1fb8a79089e06041d389610cf212e46128c65125e331c0f2860b0fa61f5c3f284d3117e341401781f50016031468f92fd145226f44e68cfb01de2664687807d8a1216c44c591d6805f4cc46638129195e29d453b8181038a239c475894112a626741eb910d255e0924122885b19f626c43268095118605cc03e8e688017024425c845507020e9c4b08679133e113c4f48caf07ee0604663860b0fa622fc68287e50fae07949988c25125e319453c8a7514ee178c0fa80c501a6032451480ef021e421c68785950aa226344c789a9127244844a2885b005e0f5c30a881b048e002a514c1b31c5e080c0f4912b02ad22fe342846510f9002e45f800a933f11540488c92874f0e9c10e899e874f02441d383d508aa287e1c089e8874f02441ea845512c20244612892f0876331c2689331192634941d394bf2b8d1f8e3f18d24933f02445674455843a0244567845512c202441ea8965836e12a448d82091076043c079806c92031a1442e875b10fa1d4ca4795b288ab02441ea89610122115410e8acf198e10fc2688c2518ca331c6928caf0366291461e82ad1ffe24045ff964f048a3ec2480c37f04de024c9188e5f076e0eb41dd8f731fee240480447fb8ff6474a22ac9610366024425c8455043a2b3c6128965133d26f633c81f5255e031497e8cfa933f3194663886908d602ac522931092cb31941988c3c8e3b1a8c38e9570925f24bc64d847b189d258604886da926f0b0c007823c8ccf016c333492f88ea11cc625491b905612a49dd48fd8956287c97f80f30379237e7858e971fd11366448888f0c6656521d2c4ab06550dae35e836a8123024426c83a4912725bc4b081d690b319541ba44d989b2072e40f84b9039648b43de8d928cab005c0d8899e89b313644e78f27188d136654189ce874b087426c87e709720e942548a42874b13640488679074a086c32a87d315f22bf458287ed8fda060430547ed95f20fdc57e4655843612e40e5922d0f1617c40ce923715f22bcc575865503020cdc7a143a58972072c916878901e60e94731917889b313641d9442989d210a2322c4210e1a1c6460a90bb06dd136604888510c8a1fb410d84d890a312a4b0f89650ff71e2407946458122191404887ed8ffe45e4917465595d60ffc57e46458c8a195440f821b164e2bcc57e8b052332079442a861d0c421fec40187f31086396491687ed0ce242ec1018c5f0df11fee2109237182a2bac84283ff06c20ea23f6d22d0cda214440f8727109a187433c85e3160a2a140f294fd0f8a237c58e85d313ee1a249258b1a8c8b3c9c322471b84362c9a32ac4b9014a290a306ca6724d10f3e3568654876b1e640798e7686ab42ec91641af83661a441e783f2812306bc048833d843a2b32048c1af0e3612e43068b2b01220cf425c81cb0c9e207c0d98355095254dc60583f3229a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x114c3d88af306620ab445182d5164e2c7442e8759163603542f991e7162e17fc4c692410ed246c444545ff81aa247416f45f395e62bf4b278aeb048a3ec49f58eb88b37229c00545938b1e2c722adc2cd086d155e33c867d1a01146e2ab8116867f155419f92028a072b5c98a45018952211a11dca3b04750cb624f832c81230244abf44ff809a539a159c4e7056513f61d68e7889f720742f944e3829e3ab20f8c63303e1120633c8f78819320bc064447b8f061df43c480f30d6d03e6917877d0f0655240798c0c81ef03e407b446989c6234a227c55f2c6110c6351850288171ff4af643f790421dfa1eec68f0b350f6e36395de87af190c32e432da8460cb21eac48118210ea62d8925e86df2a8c1dd85fe86a306cc501430d895606320cbc19709f501ce0398e8683af264c0ad400b843a032456780c907aa0c3400580c903ae345a19fc68f105a53c2186c0c90db5072e40c88571282254c50283dd086e072c44142b38d521ad438d4259905643fc42e875521c646cc72c836f08c90806255878b021a13620edc78b0b25075e53c81c5836649420d7c4e709d22b62047d61f143e20ac0db84a90bd2192478c93ef032a076c0d7809900ce023a0c6c4ff223505ce1568c3c81930964108800b09720acc32780c916562ec44c781c503ae12cc0b98b99104606dc60991c528560fcc0c692c912d905ce108898f172a07145dc8b9f097205cc59541d784222e7c4c78b95089e07145dc85e9147e12e4595864f02e62e6441181b7238a50ac400937324fe44bc4e98081170e08fc234840b1bfe18d44bd851b0ab616f20b9c47909720f241fb83db06c612c426981a520364dcc0b941c5947e12e4533830d0fce230425640c9843a086c064833f03ae28840e241d7867e21fc0eb81b30d2612e47179373103612bc8e492ff0412199433881070402008219fc98f0bd21a4c327821d067e2b4c510881f10a22c0c35083510f121e0c42c433f83ae06cc349864f097238bc9b9881b02e60cfc5418351861a265219fc4af15023ada0ebc21d067e28840eb81c5913249fc0e2433f8e1607a430941d7931e1b7c05281b30c9e2b4c5408c9719963adc8bd91472846043458081e508e216bc2ea85cd23e213f46598d0919fe344c0eb815706c619f42848179018a07d4473894112a6262c1eb84312186072e12182ab29e5032632784b914d62b2c0649609228e32ac6468bf510b6318423d82450396330c25783632c9a3f32159c2590436002c58f8a330566086c30a8647146622dc186c81f100220143f88e5916050ace93f8b2684b3002c108821d04360acc186821106a20cfc12c889f17710966108835109a209621a8c351075206cc717889f14e6274a1d4c21d113e2b321a8c1b3043a0d44540925115a50d4626883a906a105ce4c7864f06ee06140b98e790d4e025474a8500875306cc7178a8313a50d4610e8a46861b34545d88acb01920c3444f8d1a861b29acb048c8d089e451c5fa835109fa32ac0d98c25198631840f2847306c609141d483d710aa251c68c8923245e593c3b4830d01de080c0f483751f750ace10d8b1f11d6086c4b0821b09a20aca533c3812a4928a604b8aac917f2c8c45f8d228d43207c5818a290d41291e56888a5159928a64009638942b1f0c0b049ef81e6173456b48018c8e2004a93498f900a454c4c749e39ce648da4decd1b113234624c7c805032a38fc50a88b326de108249cd085076922fe6568c91254e3312064ca6b01922c7a40dd40913a5201e6568c63048a2ff23f6cc5b195209145f747d78b4e03ca382cccb18d20ab462044d18c8e1ff445b447d90462e2a21dd0e10ebd0ece918818b012652cc960815f01a703cc084402f8d12492a005c0d307aa034c0178c930766331c44c8d2510ae07940c08a790d1610ec00586790bc612e410e86db159e55ec3ac8d0508fa258c2a895911a1d11f64738999137900be06983d501a600bc069800b08fa06fc26884d328460b640698cc7187a2914a8146179a1e1da4167447d87661a2c069800b0cf212e453c821d0db60f5456781b31c5e55ec66381e510ae11f425794a288fb29e42f1917b160204342d785cd0baa47c468281571a1e33ec2a880c509da49721d9c0d30016349a1abd029067b133c82a40d386ae185c1d980d3067a002c108870508fa23043f7864f250228fc86c470591322eda23ec4b9096211f45ca8b9f173206041b184d3203639e47a343578422034c1d9833d0e0a0d5c51f91708e0b226430b46d58b5a344230bc2110016034c5dc43eda18a4e721d9c0d307650926369957081a70cf400583ed04920874069433b8dba138419d44fd8daa2f642058c6c88ff13b476e40d381a6185c27e81b30c9e1a4c2f887d708fe1d6441188c11a7a48fc3e992590cf22ad436f8ac7158a2a7c0c0863909da102c9658e0306c2263a23fc4b908fe1c1425792b915722ad41fb90408faf034c27e81b30c9e1a4c3eb8823094a230469e83ef07e642e406d88070236425a3ebd2b915722ad41fb84d313c51c6e30084e9252603ca069c4fd0be212e4069466b81aa2b1a30bc4fd0c2e19aa069c1b30c9e076491180890342007c0694617917e13f6327918709fa193c3ff95f70c2628848a5424987da002c124821d0be212e430b8a7b15a2034e06480d28c2f185c44c866b8be2) (ReplayFast.packedGroup 6 0x2d667668b4582563c2a5a0cef305de3cca58fc15505492c4e4538b6e96132dbc576cb7b113a2dfa072caed01c92c0e00a800f01412be63f88aa6801327d40044aed80720a8256ccb6f16f6228c5be4abf89be55ea16cc2d918a11f2601e87c9084239cca2b47c9807a55843e485411ce622da55bd00f05ca3f72556c8a119d52aa626f8090954b542478a834517912a8e40f8d3c95071a4cb0e4a678156134c560833318a1291e5408a7b1132297251dc5572306274a433c867158122c67bb88b08347068c78282e51df9287e9fa84d683470ba40d149f5829604f4773413382663a1c09c8e3493a70a8c3799570938f3d9c77b8fa515d23ea23e7c7cf06f9155e2ab82a8932b2204814498d807a4fca2ffcce70bfe347a4aac95519a90bae1758be293172a0452e889d14f1093e370824e8cd3204404846258c4a19a4445497b90ca42ec987825b04ae12b2012c02500f525c677582f11d7525862539460804f009c6a448b991722dba4aacd091132341a4a0d2fb16f524fea3b957a801338b40a2800892535694567491d827a3a2a19ec4c5067923ae60690c511c3213430e86f890231084916881f10c62042469c09f0146193c4fa4295852a09ec7ef427984f239ea148c2911fa1231e63493c518cd0d6668f956d1a410bae1758bfe857739847458e5505ca0d644968929121a432415d486795a2228c567429385263a24148905a85270a541498e7a90b7051c47042eb91463002028c05105d60ba478f4859a05e0a3480f41678d8a00dc27889c702cd214644588478dea09b2416c4e715b104ce0a581331e35206e32787071ec6207c9ab47c18a7e1f02403c31f0a9520061f285028fdb489c888915c8fcf02ec86547df8da62aa43b247c18f821f221c5c7c307151f26373829f23391b4636892148f631b1c3b2477f994231441228be28efb18e44aa477999aa1d2e66f84ed199d1366255878b09b11c6e01c94628e171e243e4888a8db71d2cabb46a1999632cc2428c688cbb00e48fc4173998e05cc63246138c9e2aea241c61309062f4c678461397522eec23c8ba08907120c2478cb8882b137c52141c1882a07022f9c6a70d621d7a2cdc74b10cd155e01c921a88a73d14751815d059a043408090ad1e7510561068414885f08345dc4419811a11b21fac8c70472011c0ea43a7a7820e9a1eac14f054109661078ad082e305c499a421d8016032c06a8abe81bf037c4e981b1036a264a10dc1b31c6d08461078ace8417083c55c41eb841e2b4a0edc4af18ae320c6538cbd090a3992005c21b0015075e76d901f05ae3e5a0d5c96d02b505a62aa85c72602075a036ce6d205a1484815400b8016227410881eb02d208740368bb9152a2174415924f00da002c10581ab10ba01b451f84b904b213fc3ac949917622ebc5d687690f06076c5ca8f1321b1076e03681db03024c749528baa841701b45c8800b170e106419b820b173d0b56897873484172e445c78f772a0507ae108806d02d22ee40f58a3f0016229c5d991b1285907ae036800b147e12e425694e30357229c5d9416980da002c10888a3176d01b6005889d00d9041e0c88c3e819303cc087892b10f101b6055806d03b6032410e8c250016041c8be8612820f002c612859a8193114c0d9800b150208745698e2f0e16043433781e9225603240e28d1b0cf2013c60188a71a462c042de91651a1210bc689404f8e1607a408681b31c5e24fca59861d009d032638581e90016508c6598403199612e464b846506ea05a2047c1eb041501b605581db0366032436d806d05aa041c1ea84a912ca023c10481ab18150f56a4981db05aa06cc5228453001603241ea8fe90cba100c80f43d5812606cc25c846508d648c4afc83b71f860aa2083c6db00da114c00584b92b8a041c23285f309a6407a1e5c73b00a61b8417e824f849e53543bc42d583b606cc06482d507aa12a44158965011e082441d83f503570f2c0d543d58192002c0d9845307aa5294a48964f0aad197662482ad1931155e8978fbd0e6a201c9b4902487ab12e4a488a450cb90b560ed800b08a6571435081b3148a0f5416a871b2c9e180c00594a5292244bc7de87590aad1c6e00594a529223f9a350d49103662914229800b019212e432ec46b0d423fa22abc55700161fb432e8bcf18ba318430a8c588cbb0ab464c824517b50f56a4884b908ca1972036cc6906621c141ea8a810366291422984b90e361df40368b408efb002c60184191fcd1c6e2578fea8db708740d9800b15a61b6c5588a45157a11d41568feb09522ae42018fe68dbf138c05890bd05411b6e1988349156119ae065866a8d43228ca1d82ad19911976a52901e87970d8497f84b90dbe0dec1e5941d021e5612217c61519fd041e918818b127e186404994b3036638bc3498f27004210bc08386650ce2055c0af85d329c9185631d870109da16c44b84613914e2b32207c6811f290f2e33c800b0c76103c1e545ff914e228c69045f3881e100c636459b91462b420edc4b91486002c44e81da87971f7c1e541dba292114c0ed84b9165212a44b48db708d62bcc582833108ea40a20edc59b03b5164e06a82de83b7452422987b109722ca45918afd160a11cc2f9810d095645f43c581db164e11ac83682ab0e9a19fc7088e0d1e2e16f42c980788be72c1400594d71466)) (q (ReplayFast.packedGroup 6 0x15f419381a305fe02c42519546864f0bcc2be8ad7177643fc3a9875b222d00de072811f014a0bccab5803701621a6201bc0e5023e029403081d303462ac442d82a3034609bc01b411f80c20394312869105e60cdc2ff80b123a6217487f862f029a1d4c3ad84bf2a0e4d540ff811e829b03a4179406189be01820a5cfe920620f2c73640a589420c9a030c0e505e6074c0a58727245a50a43e282a50afa00e4052806124124c14ac540618cda207c3128691035e1be4030864b0a65018604e85d900c216b2052c039065202946cf80b124124c1408f414b829a052c3ac943b10ce3c5417e414b829a039417981d3121650ec43381a3263e0bf415283030f86052c5d4414d915e074a0a4c14d029124ee88b893a921743fcac091b0915f0bcc36f8328806f4dbc1c580370a2a318a072c4df01c9058e28a84e081cb058c07246c589a62fb20b1c1632af6024417981d30afa1d4c630853b95ae56fa28ac7ad0f7240c2270d02d0f5e41e2072c16303a60bcc19b80b101c9058e26f81d3015a00cc39382a2815b26e417940378a763f747d1900f20f23c6c83790590dc21cec9d28057015a138401b86c5121614544d788af06fe0e0c3e3816306f64132314d5ad182903b63148c570cc219b40764c618fde118262bc76118ab1d043144c53a12203a237cc81f0c4218c49bc86f92175313e6c38ddb059200020e9c4df03a5312e36795ae988b2ca410c8b7e95df2b4c566889715a11c3e60695b68b874b9c56741d397960bcc0e983371742053c13f433783460ca42bc427f89f209d613f8fbe83a72f2c0e98ba1051a1f0c56b85c304ea1c3c0d182fd029e0cdcafa4275851a1f0c56b8ba103a61d643a782750156068c1698aef187f46c487f4aef80722b5c16c872515de0f8c05045c3851a1f0c56b81d30b861c3c17e833706722b0217ecfbf1fd20bf4818470f96d656eca1d45c3851a1f0c56b8ba103a61d643a782750156068c16980392802027c392870f05b2209487f41d397960ca45d081d3029e0bca1a0d02d06823f720e9c32904ea0c9c05582d303a602c402d91510072039c2e785c30f8a047c39284ab006509d63ac80ab05a602c40e9814f2239074e13a81d31ecd30f660691f28af3318c2f08579245e27364e68c5098731bb449948df849653fc86d405180a2237a602c6ed0dea3b0498c8556852f318c6028acd0672237a149c293205e407c14b8e6c90b3358414543a798c63014566833910b23e0a114c31f09b504d61d382291bb500ae7368f0b203e40ac817883d005504ce09981351cd91b36366829b047a0034023919b1b4922ee42d886680d71bb49de8d4700d601a436388ba986b460c5e14c2ba38a290a614d3931099308e415964e983f09f44604c1daaf630568e985fe9823460c760826c98170034a054c0795822fee0058a8e92e30604795493b9902222a3d1c673017e1e8a42dc85b1275235e0d18b4a81af25c446b8e2d01ae3baa1b5cee91d364d3c1b54bf380162b02127cbf31cd9014e029824e97f300cc3c5943a826b04d4816485b90b604c47854aaf96f2002c6774305860a589a544caaf00162a225a5cb4b0016314a548ca9100162b0a0d1c1a32cb52fde01e945697eb2e4c1754bf382763b325f7c4db093a128c3f54291980e0a445ff4be5894656b2420c4df17950a4644a8c0284fb2104421827c84ff2f947c1427da346234a13cc27904fd088e111827d04f63a2213fcfbf0522395213cc2791cda09fc80f427984f609e25f6c14d15812f961398271203d0096029802484cf099c74d81311c592eee5dd8c6285f71b34883873505fe0bec2e184a302452f5e323864b21992f561018a4295471a4401e8aa311a52f4e0058c50967b2f940058b3c9783339c0058b78955b12ac59548a5914a2ff22ffcaad0bfd0d665e0835897a3002c58782191581144e325956519a6144a5e6cc5100162d225e5cb3b00162f8a5e4c86510c630ba2bcc57918a122965f188a518012f167608bc3909a192c0514bc19782349c44b8d249783226c4508d28977f2b3c4508ad0977731944508c66955b2ab467488a51a492ab64538aac97533f7480782fd20f12e8613a8f311fa109d65d082752bc23e5a5d0ce4b04e639ea5cac8992b5a0baa451d1fd2c1514965ca85248b732e842dc8d0f1a22228c66d4ba1973a333a5c2cb85199d2d9e83e8c6e860739845b38e8a851b0c0c146905b04e63e925ceccfb114633f25cbcb9520e214962928e84972b147c2908e88913330045f1889918050a3e69e83e301450a369af830285170a2c7d28e4b052e3e5a145c28f05160a34744428fa0b60a3c73d4267825604ec71a426584ce0994351800d04792e3e7758ebb05fa3b0a4dec9bd19bd07ce40f922d084247f437c81f2971b1b6c916488faa7a222a3e7d53d111d0e561ca888f00361f3a5c4d28104d92e1667e889919fd2dae62893c718cd2d9e17e8e5485ff2d9c17f8fe105f2404a5b3d00b20da0bf47ec4b658c9a0852448c6250d225184448861f259d0e5e8a885c92b150c0e7ef8f67051a3f4217fc30305fe3eca1cac395111d0c061cb8d0485f70bec7f08fb306023bf217dcb6505f60bf478f4b65a0260c147824b5d863206325adc2e3062a3efc9af8b5a8f1f1e3c6ae926896b7015cb134a3b947649c44e94149829239b209ac1351e15) (q (ReplayFast.packedGroup 6 0xaec17e402589be009401b86d30152047c299443ba45a198c21d429f807a30a208fc037023e0094270829f13de56ec0f9429fa45a19b440f8625007a2a8c14f942903e62214904882c89c300dc08f80a9004a13842a2815327ba1f122a2c8db007a016c04f842121da491c227453d8162480204fc7270e4a027a08fc0370152047c36980250a67024491686630c4a1a4421dc6710875107e6ae8d7c823f02a40128037023e088c153841e89c3068c1948b6a889f2f4445c441f91322cec0058a4103e5047e0548025006e1b4c39387c30e1a2b5c1aa8279113102a60128037023e02a41e6c03d08421ffc378439f807a45fca3442958da608f492290ee8153047c054822384460a547df433781aa035a178c00902c62b3208fc41f066e009401b86d301564f7463083cd04de1cac38a839f0252113c1788579022203cc2059091244e175c0b185d71a06138428a811f059a133c7ff4515a056158c81644e18c4e3b92227c04302a22b5c84891e4873f1b4c1cf844f0a2a30bc3a985df09c1113e5668a73001242442ef439f80860e7a20fc025006e1c9c9ee83cd84f22f2a1e5d17f12bd052e0058053913e2dfa012c4df079a14cc43f814b006e009401e80530da60cdc2ff814f02a6217487f80ab047a43bc56b94990c5e2094414911705e209bc04b911121221d041e593830576134c66e8cd719a2113c67043cd89be14cc01b8025007a014c19b85ff23a643fc4128829073e02ac1788aad0af10f2e7df8fe9206240bc80f873b0f52107c6569033079a439c80c439f8162039c2be8ad721210bf681887a9205d052e0128053006e0a7c5de89330e6a51d429e814b28ee305c2c294668297009402980371bea55ec8878358804f009c6ed40a9854e2f2a012c025054e02a4012887f02960aec14a805317f90bee021925682973efc7f490311cda40bc11187a9079502a6012805302960a5405442bb8f5e1ed483d429584460a520a5cfbf044602a615384f4804b137c01b8053015214cc0a5802502520cdc2ff8bcb10ba305c85a854502a2134c055811f823e1ebc80982cd1dd5052e137893328ee1aac74740258a6602a40948053006e1b4c7df903105fa39b40a58ecd057609bc9cf89111186009428e94950d561ba487f8e8e85775224a3b93230bfe12845dd414b8a6621fc0548053006e2ef4137814b0a2a40b40a884df066d04f65df8acc8153137c486853310fe00dc17d826f00a61b4c2ff885d21fe305c4128587027a1ebc6178fe120263bac82e890b0e720b9405482cd099e0e7a09ecacd135e04f47308e7b059a133c15d4545a1fe2094317861f10ba2b5c2a290910fd9161e7df8fe920620bf4736814b0dc24e7c39d8515185e244c8168753136e176c2c3877a921b137c01b804300a6495c19b490b923a3baa2fac2cd1cc114ce0298abe85f7014c01b86d3291214cca3b93230bfe519c25082fb177514ce5de84f50b86093c1a280aa852b0a5472a41d39d463b942fa8eec823f0bc41ae892d121a2b941668ae680c304b41668f04801300247368ecd027e40b2029c4df0f4e00dc369806110fe074c137811f0a6627bc4858c3f13ce1f140a985d3135e052c055876505e20b3439c805293cf09bc43f87a70da60a7c49d814b0e7202ac17889af059a014e7d9901300a639824d7ceeb1d763b0c1e58e2c921700dc03086d30a6627bc08f81d30086054405887c512761d44075414b82963efa299c11f03a6018401b86d30a66242cad480ab05e250ec1868b2a883f3efc818902f0dc2107c4f3490b806e01840e9811f0a6643fc05591b105e203cc527811b188d14ce36980430a7602c4ad480e70ea215f449d87c4823f01840d7811e83a700dc030853312160bac5de86d3015608f401e8ad9001626bc3e291a90ba6074a4d7cbbd1429242e29982eb10ce2ef436980ab047a0d1401e8fbf1cda3b34111813f0f8640b2299c74f266643fa030c03700660184299812904f609bc34c88af053e054c3e242f185fa2e3c16682f0915f02ac3d38b090602002c06bcecd01ae3aea34cc7590086479213dc0ab0da62ef411e82cb007a0c047668ebb04f638b2299c0370066018429d853301561a6414f8b090602002c774934f19d11a6601b80610a661a643e182a68df3051c7164699806614ec309c0ab16120c040058ecd1c5a27d4560453b8086456a299cbbd059602ac584830100163b341a28ac08a434ba4592430180662c243ac800b03a7035466a40e59582002c584403783a60bcc01b80e50a42137c18045218e4e2c7c3e2432782aa1f12072c4df01c90bc67d982f12025039601b82f303a60394180c3d5066d039601b82f303a627bc072811f02a2053c3e282ed05ff0bfc3a8893a85ff1f1439489ef05e61b4417f80ab0eca0c043a0873f26463f1c445430182f60c0418184d300da2e72181cccf0b62336a17fc9ef187d047e0d18329187e50ea072c03705e6074c0198759015601840a8814f0f8a05ec39486d101ca0b6417e83030662333c2908fdb05e241ca072c2f3006e01840a881d30f8a1ca438889ef0222029601987590da243643fa8b09001633546678cdb250e337a030c1a306520b6201bc4df01ca00dc91688630e7e48bc03082f303a60cdc052857d0a75029640f8abb0c26370c32592d505d900de03080e505e6047c05280370aee) (ReplayFast.packedGroup 6 0x144c368852517d5040e153889880af00943c680f30f0e000c18d832305c61efc3de873d0156015c08186d3007a1804877823d13c62fe43ac87f510123c4c374922723ca2c2418080a500163aec76d9325046d040e27182f280af00943c680f30f0e000c19187bf0f7a1cf411180570da6180408190c503e609ec44c89bd13c648fc4af915d210200242a38b8500da05845608ab5150a1314126410380ae009400182e30f7e2fe42e7875902064ce40b0417f8a2a3b32052d06b1dc6158c8344057804a1ef411182a51795000e02b86d3004a1efc09c873d014a00cc862800316d6068c1618937001e48fc8779237171643b44de88b900162c3c0be85328007029401980570da600943df81390e7a1e1c001803d21de278c11e4003814a00943de803300ae1cf43df81390da6431430081f3137a1e1c17187650abe088c44c89e3247e257c8ae908104ce4a5c5428ab502fe3ccc7ad8e4100063d62052c057014a0dac01e829505b21d9c0d1436b814a015c01287bf0f7a0dac14a83cb001e099c0ad90ad03462a221b5c2d903464fac133815b01c90296012873d0f7e04e43c380a504f730348bc40a580ae1d64012873d0f7e04e43c387df244e1e3405587bd0f4e09ec137865506020dac4dc80970149195602b80250f7e057c2e7c0e513720022299cb411e8912563de82a284e30a343358eb283e7191c3f88844828b0b24806413989ce13a43eb4057804a1ef4151805681af1ba405580e50b0e033c05dc1391d3500fe3ac86e901561efc0bd82f30f1a1d5430087f5007e2c24074800b1eea0c0a02bc0250f7a0512012c4df01ae1894348802500ae02ec9b68d3b0d0a21749a140bb804a015c36980d70e861e9c118827121961d940d7800f016a08f417587c52a5a174c0f9826f10ce19541b5405781ae009405d862928e6035c05d80250e8606bc29980570bfe48b443195be80af09bc0d7874321fe209441491170156424417686c70d9e125402b8eb28a6702ec01287430a662294747828c8a6702ec06b922f062f24fc0a240bb804a1f9c05d802501ae1d0c0d7831680af015c41a81c6862f0a8c175c6c7127509c611882712b522e3418b95ac84e351cc99140bb804a035c11887430156432c00e80b5017609c429982eb105e56ec02b926a8a670a34182c7c302b909c60d780ab004a035c1188743058a22d4138882f2b760a343e280570eca173cad38267153d09c61758867051a0d1413887c3025f3c2c097902c846330fc8e9801d09d220b418b90ac827f024c52140d789be035c01b8231004a1d0cabd809114e604fa02bceb3006e1ae436781c70a661b847df90311e16015c18246e185ae271a09ccecd02723b9a335c533038d0aee625875e827f312c09f4279959a2b0444f8ad28463035c012874304621b4c3e282bb0ba61d94375802501ae1e9c11882bb02521f142e987430da61d94026827904de175486880ab0cd605540a9830106d519ae01280d70f4e08c415d81290f8a174c3a186d30eca013413c826f283e22ba13cc6d301562ef411e803d044609e459d42bb89be1b8406b87c5004a08c4369874305761d940198a470afa431437c803d0cd6090237cc8b9049e2fca15dc02504620aec375d0fb05290aee11880250eb25164370826f01ae1f1405587a701ca0aec7a687e706d6033c374ccd51a122274682436b9d9a3aec1b58ee4857703943ac9459049f093c15d86f88dc3009488282308cd723844f14663802a4a52118c0d7054608c232ac141168914ce7668ebb15d23a6a118c23101ae0a3426f8898866f312c3b2423181ae0a8c06b8231009a0a34012874320a20b0424f87da84f3002c19b8bde8463035c0a2c28d179504fe475842081af009409f80d7028a137c36387432af6138438a90f8828b4f743a187c30eb222d408f8145125208c494b41458d8e1c9c87e40d7804a04fc9ee936d0f86035ca0f816081af009409f936d0f8651640a284b927ba047c3d380ab04f209bc06b866b151d09e613c8a9e828b4f743e1811f028a1c9c07241458d8e43f209fc4df027d04b60a2812d1e35146e24c82c089a7134c8ca41d182c62f0209fc13f0122198c29986c7004a1d0c055876109c21a1435787150e2620845e58da90a3622d42c286550c9e1a5495e81d122a606c42b9886f122a44aa32acb032195146ead390ca851f387470a957d1ab5074632780890dd6208438986af0d0a074495e90d50362146c895413f8cc614cc01287430e1a059409f8da9051e1ba41478da90e861b1c3e18ad7218a1c340b287250eca22d4370864f153244ac85695110ca91ba639286c70f862b5c862872711a600e405588b913ba301a147c7430d8e1f0c56b90c50e4e0a3c3ac84950e860f8c370c15d1ca6290a147c743051d198e29980252af600cc4c5875926de02ac33187110e5243643fa86e901161b84abd80330eb245da374c0332af6262c86c87f501561d642c386e196120c0400587791dc9198eabd803301561d6429980250596125418082719d9a3aec1388eae8c2745043c287328b0f02d488e453389be14ca2c2cd871bb60b5c6a445458d6a3572299cba105422f2a270c0910e861d8417ecc611aba424209fc7271795047e08f813f205a27d4743413f827e051473642bb8282093a08fcecd13ea38b2054c0332af61d640748612806f)))) (q (q (ReplayFast.packedGroup 6 0x217405580250e7a020c3ad8461189e420c25f832509560f3426f8057017a465ca4a44618f3203cc5ae40bd8006478c05e423f804a1cf4001885d004e020c02b846127d608fc0bf82a5263e144e26f88d6847f009439e84610f3e009c11f84df0006217404180570a26168c28a85e105da4c7c9f58149068114560018691004a1cac15080392412206c6ed86c51c25144e013846127d608fc012873d09be000c42e808300ae04e40d185e1103e1cac1508745181a5102230c23f004a1cf4001885d004e020c23082a5263e009c152858709be000c556832488c33a04012423f804a1cf411f802727d6137c001885d01062f341ea81a2847f0094001873d10ba009c041823f07150c6e00588a716f508fe012800300ae137c8f1914d064602f609f815e8107257c9b5868510fa388c4044057804e000c012873d0afa4dac02b86e70f2a4e641524057804e15f426f8003004a1cf402b85db25de177c3cc93eb03461784527881f15661cac9bc913e80af009439e80270afa4dac0aa82a0804f137c0128083004e08fc17980570dce05fc6aa831a80af08fc17980251aaa009439e80570f3e000c013808309be04e405d80bd05d908fe013805709be009439e823f08c10c6e05d8a90847f1b4c013800310ba009439e879506361a142aa887d047e1592262c17f0987137c5e0431b83120092013c057004a1cf4090808300ae000c42e84df0d22009439e86d3243a1a142b9831b01e61e7c2ee91170dce223401388850bc20bb40d18f150246376c0ff86728637000c01284df0e7a167416081a30bc2293c6308f9a81070c6c02b84df004a1cf404184618f3e1b9c1dac17f17810dae67c8d030b6234321a0cab7205908fe11f84e51011020e012805709be020c2f0831b0682043c09f8160868323240d1431b80ae009439e812100062174012873d00ae0c6c3cf86ef111a1b9c26f80830bc2009c0d18153054d009e42e873d26da1a142b982c310fa0d0400790ed004e1bc218dc05709be020c2f08003004a1e542e3859d0b96068ca4a936d054509fe1048a428107015c012873d0106048616082f2817b30342d087370b4d020e090800300ae2174012873d04fe1e7c373815d01061a1443e87ff262e43ba041c73d0f3e1b9c8a6885d0d22058404192350842186443a80bd216207fc093427f8da6000c012873d0f2a0624342859509ca30f2090c00300ae217434880250e7a0484179827f0f3e1b9c15280970bae1a142b987a30b0a02aa13fc12100ae137c00180250f2a16642ce815701260bcc0018025054645340b283410cca21d48a98bd48243000c02b885d004a1cf409080f30f3e1ab4373827f0d0a21f43ff836a82431b4c01285c72439015e26f8003004a1e643cb83b500ae0bb418d85db024202ec19180e686371e5c3cc873d0eb6152c3cc80f306460c6413382f3007a240487742ed959a2b044538ace80af009400187990f2e1cf4176846101ce0bcc18d854b0d8e1b3c055817f00ad1186191815c85db009400187970f321cf423082f30632152c3ad935905d9118601280030f3203cc3cb86d301ce0c8c90e890109e5114e587840919410ed60128003229a0c6417986d318c20ed220fc73d0dce0adc3cf85a30ac10f364b581ec87170a8c15086e7292d0dae4ef951a86831a4444387a285cb2c0c0ab427f910a175a138c81f0f490486179831b0175039e39e86d30a95000e00184df012209fc26f8003004a1cf4373812101ce0244363827084ff039c09082a7079a0a8a13dcc0d13e109c6630841e849b0f2c151423fa2ba159490e423790121182096c86f200d04860018abe81cf137c0734119a0ee3a1c291906e81cf04b40908003004a02445e5823701ce2ef436980910e7a1c1c373879b022204642ce8279023e37d401e809b0d2a20746ae90c4846f2f2c39e828d0e0e1b9c3cd811104fd04b60968840843b1ff4282417f82fe1ee43d9902e825b04b40f9c28d11b6088a0e9c9cd169505fe81687b520ed04b609681210006009439e86c70e0e1b9c15b879b219e172c8fa875d0272059e3308c3c825b137c096412f90b62a7a096c121000602445e5812d051a039e369917f01cd04b60018279004a04b45de82670f8202ea096c0250e7a000c373879b056e42945e58ba107160d045e087b904e90486012935d000613d414686d306b2039c887957a817702ec096812e81cf0a34111803d047d018605d8061025d015e75982d3051a09c40e386e1106a1aec5ad8f0a8007137c0014047809a03a2004d011059a3ba2001c057000600943df87bd0e7a02ac6aa8009008e1b4c01e90ef047a039c0198a47246e0fb487688050c9e192c4de9209029e22e40058b0f02fa114c52140e7804a1ef43df800300ae355400480470da600f411e80ab0eb20a5437482d901ce040c072809724ca05fc180824c8207033c97640e7829e14ea023c0ab0f4e0bcc769817b0162053c01c80e714ce157c2c08fbf1f0640ac28f8166801300943de82230206009402b87bf0e7a1ef411b85130156000c6aa81f30da61d641e583d3052a51e4004800d001e004c023816102422a2456589d10fde074c261821d06622a3211bc02500ae02ac0018d55046e07ca126cebb05ca3b0a11bc0330d321efc004816101c907ce3de82230f7e1cf41798ed302f60a9444c82cb0eb2) (ReplayFast.packedGroup 6 0x56a01fc003063e135c18a801b0f7a1bcc39e892b004a036401f82a881b3006c00187bf0532057a013c2d30532056a00dc0e701b206bc01380030346137c31485ff0af648b4625817700a21cfc3768ec11a760bd4163842110220efc007801b100a066a0d1c25702ee2e4c2ff417798960d52073c02701b2000c917885d21fe526437a84df01ce05a62f0826d00a2005485640e789be000c01380d921fe474c18883a51486024c91240d9804e000c07380d882cf08a400140d98e7a036415d85fe827f1bcc3cc880681b31bcc39e84d7063e12743cf80d9002e006402f81690eba57f4124410180320362073c003004e137c0738e231162059c39e80030de6009c26f80e70f3e2174055810105e627840bb86850aee15f4852887d271e424c1368611027d05de90e8e810d9e0aa483e815502fe2aba080c6f30e7a1b4c14c81012a2e1d820b3c02709be039c00188b118961cf400186f3004e137c073879f222a21a40b386b509ca04e45278c2f0b8e295c3068a6d09da298a0b3cc4b0e7a000c379802709be207c42e816d181a30f4a2082e681cf000c379873d04a61e6418a831f0a96039c8a686a70d9e1d6c17980ab07ca0df4363935b24762d9c4f0414980a2137c2bc40278006009c43c806309be074c041c76700a1019e0ce817680c71cf43798fd510661ada013c0270e821d0c352800309be55ec048825700c6019c04181af18c24244055840b0a0a05240b185a902f628a41b5414989be55ec01386a50006024403181af0816095c033808318c242440aa84d305521cac2eb83530c3a18c431781dd10921ffc0ce8f51161d009e001825700c6137c048957b18c206bc0134067812255ec03382f318961382033c1af18c24244369829b05321adc430815b0e821fb403341018da6257c11b86b681070a6c1e54067a3fe47f483240638006095c39e831f09b655ec0488c611b96000c12b873d063e136cabd809118c2009e6be8025981a1082001c003004a009c3c4878b00ce059c05e87bf0f7a018c0808083051a4fac5e7834102922a7a0b3c025004e1ef4041828d00061e2c03393eb03462f3c0138025092a020e0018025004e1e2c03393eb00c61efc7a787830f121cf45de895f137204044f180bd0346137c5fc406780c6000c01280270f121e2c033816705e6199c04141678006009c01287bf1e9e1b4c26080830f16018c3c4812309463554269816703e63c541a081431d9907ce5e98b4682cf000c01380250f7e3d3c26084a300c62b02041c025004e1efc05d800300c61e2c39e84df15120b040d14067804e00943df87bd023e088c03382a500c62a7a033c025004e1ef411187bf023e018c54f8025004e1efc001878b1e9e1b4c031878900ce355408f84c10246128c54483410106219ca148fac8107009400180270f061efc7a786d32176018c3de87590fda151c5cb8ac480cf1b4c01280270f7a088c3df811f00c6000c3c5873d00ce2a5c49b81a280cf0094080802680c7000c01280270f161ef403381f300c62ef49f5814f051a059a031c02500c6020c3698067279e07ce0338025004e1ef41118bcb0006009401380670f7a088c0268bee80cf009401380030f16019c9f58101029e068c26f84d318a104063de82a680cf0094031808300c6137c0138003004a1efc7a787830e7a1b4c88b90bb08f617b40f980970126022c03390ef13c6290c080930d15060dc43fc865083e7009c01287bf02c1018e01380250f7e0572022c0bb0a7e099a013c0630006137c02285ff103e009c45280250e7a0a341118d3b053e006402d81a30af61e5c3e44063804a272c022c02709be07cc5de8317004e07cc5de8025008a018c146827105f237440bf8bfc80c7011400184df004e07cc8a6881f004a1cf437382b70c960c943cf82750162018c05391aa84eb4fac5de82f903460d3c13a43258006137c02291e31655011626f802703e62ef4022828d04e20be40a8832484e3137c01381f3177a000c146885d004a1cf43cc879701e6303443e82710b06175c192c17f16790be69f5816783462f3a022c00309be009c0f9914d10ba0094363832502ce053c191841f0a0a011417c4167804a137c01381f3064a04e415b86e70d8e1cf41c5879f02ce47d21c5c1f3004a1b9c3638027177a137c00191e317962e8459c8a42864b2ef40aa8ba117950be6728903a85cf19945ea424da43a1b4c17941f3804e137c126893f03e62f2a126c02700060094126885d0e7a1a143ad887d0ffe43d41798461024109360128003229a487436982e705e508fe56685391581020e6aa82f2804f137c01385ff004a1cf415d40578f2a1e3a013c00309be009401380570dce1e543cb93eb0106068c15380bd829e562a041c24d0bc1015e02b802700062174012873d010602f49f5823f02fe0a942718512847f08fc342802700061a4442e80ab004a1cf426f8083017a4fac6279083097e015c3cf887d064a168c1ea838b292a17841768f151f7e3fa417c90291112018c0ff8b6523550e2e348881f229a210c2ba4325804a1cf43cf86850eb604e48528c3d292902f6012873d000621740138083017a0a942718027004a1cf426f800310ba020c05e82a5047e1d6c2308325095604fc55640bd804e000c42e80250e7a020c05e8323229a0e2c36f40bd847e1a1401380030d22)) (q (ReplayFast.packedGroup 6 0xa2c0a4889907a6059c055402b805610820b3cb3b04c6002c839814517d2220418890688293006c0358bbd009200c43e28155051601344e095cf0fd504d60188049003601ac5de80030f861c9409a825f044622d401c9393065602ac6bc8c4f126a195c40041358f8604b64e2815e81c3000c4e089c504460122018c0490036000c37987bf006201a64b6815e80c70b2c02682908063012400182e3063e00c403184db17f1018e0188003062a01243c587bf0f7a1bcc495801b00d62ef402690d901560b2c3fa8ed302f60a2c282805f028a34cca11851f1612290c0059167199d00c600180490f161ef400d806b177a00c40b388990516017c69994232306290a018c003063e01243de86f30e7a24ac3aa804d227e30f4310864f0cca00c2024c01b00d62ef400180e127d6018c0248051049a15e45e78bbb29fe01a442c404981c2006c0358bbd00061cf4379879f12da04b41458bcb00921372096c73d0d8e04b44e5406380d603849f5800310f2018c0a440698dda1b1c9de8d470e6201a4411864b0269038600d806b177a03840d58229035e08c42ff84a1280508c60018229177a06ac143922d103e2294118828b00be00e461442318dda1b1c38f873084532ef40d58003063e08a426d85fe8453000c39e8c4b027d06ae348800314a221740b681ab0c4a258491790ff179624fc30f828b00be522a0d5c85d14a2000c39e831f027e22343638bcb105634dc14540e181c22aa20c1c4c916f10386001801b00d602ac0708183006e130a0c1c003063e060c00186f30e7a1e6c18f806b1492006c05580e1177a31841148bcb0516017c01c81551a664e4c09c882326f21e4a070cbbd0dda1b1c3988c390c9631840d581af0d6e42443a18c4f1af20cac26f80e110460f9c25291870c6a102c52182b926f506ae36386ed0e7a04b43cd418389b655ea096c6f326ba060c15b406b80d604b40d7801b000609d40d587c50ba608c461f826505e63ddc86d42658da609943b2873f293109d6035812d035e006c0018231187e526c13a84c106220bcc11e800d007a09ac94b82778d561d9213ac6a30da609ac17980152195098e59d800b17be2f742768be084a317d4716423189be01ac09681af0036098c3e285d304a20bcc3a18231066e00ca118c25105e602ac7598d430b0a09d41658301046109d6210887510de4d0a128c6d321ea08f401e82930596226412882718e9e0092131c30500d506ae37687c30355092e9ea82f282b71bb4398864b04f501ae096801b0006137c0ad857900a2092c126806b0bfd093661190fe80d7000c348862500d6224417a8237035e48bc9168c4b02ee221486d88a50cd209dc131828b26ce0efa125c4df00362f2c048957b02b604b42bc80510e8606bc0948003189634e412490c50842213443a886f0c3223620adc003025a137c125862906220bcc3698961003604a40ad424b89be006c5e580912af604b40d781290006312c124842105261ffc5fb82f30e860c4401290c51d822134310827e8493312c0d786ed0e62192c13d874305e6056c8c388d4846f1d0c369893684633b341448eae82b70bcc055823d217e003401e8da5006e0a4c073412d8036000c379812d0f7e056c4b6831511b60bca096c0030036092c379873d05e61b4c0968231046e04fcabd82fd012108de379879f12da545a118c24b0499068e21080250fde35720c1c5cb23ea192c09c86610e1d04b6001801b0e7a136c024c6f32cae0c7c59f402b825a2132013c9952061006e013801b00060124015829d064d00ae0248027003624ac3d3826f025208c43e282a90ba6175436990df09be00ac0c1874327d61d94af981a28307000c00d892b004e0124062823105521f142d785d30baa257c02184df046e09bc3d381290da6437c01584d300a20d744968909030600cca1d83a512f6222c9128a428307000c3a78c3f05b2095c3ef88090ef241d483990710306415a11bc6d3052a48dc40287650fa61aac0bb8955170a17dc4de42318036088e3e1815e83e739841648e4a828b3e840a2902a809302ac013801b1256000c26f81f305320a7404b82d30f8a1d0c2e9926509a601243b286a70d9e312c599803304463ddc38e422384a60c441ca83c1071231fa024c4d301560b4c3a18003046201240eec7550d6e00943fa81dc83e7006c01384df015624ac3d3826f0252056c94b87c30baa0aa486886d30056039c3a187650462068c3b341dd8ef20c0477241a38da61d0c3b290d10006095c18887df004a0cf43bc907320e2415c834883d0337220467a40e780560144004806701b220f426789170d7a1c2438185230dba3a2a033c0671dc9036682e8edb06b63ffa033d07306b64032013c01b0f7a03641548093004e1e2c4e98611082900fe78e82e92021009e00d87bf0f7a000c379873d125600fc7e0802709be00cc4f19237189643148fe884d1b26039c77887cb0fe2240c6f38621055219bc033930c804f000c01f801b0f7a1bcc39e892b009a009416c87670de624ac86c87f501561cf43de8025009a1d643df80270a0a3dd452b819b13a60aa476989e102f63c4c049883d1631066e379895f26723c4c4cf403f80361efc3de80030de61cf449582e304aa0c5418f84d7007e2fe44f18c4b218a21346c9862101ce0aa417980390e8e290a073c29912be) (q (ReplayFast.packedGroup 6 0x1ac018801b007e1d640558061035e30fc034c4df00d21ba416c805127d6040a030c03f0e9e1d643aa804500060a6414e806b0062006c37989d30f7e04e486c886101060184458814c80c302ac3ac80e501ae03a40304083904e17b4055805f09ae067c28d87d105e635e443a865c807f01ac0188003007e137cabd885d21fe526437a8168807f01140018299053a01ac018801b0e7a1bcc4e9879d2386184417685e101064fac01f80ab1e2a27847858fe9107a03c41568ba281070a6439e812080d7000c022805f0062006c035896d13924ef4357813480d7000c022805f0062006c14e8299182203840d7806b0e9e51240ad812d0cc6029a035c003008a006c01880e100d6020c2bc406b8006011402f8031053a304414c801b00d630142ab927104d901ae022800300620a7400d80e1245e039c0d78c4b05320bcc05d874300d6431498c40e78036137c13c40e180be0a74608842105321cf437989d3181a49c4009809c81871a8c13b403f807e40ba053d0ad05e501ae8fe85df0bba1d4c2b985ad0de61e74012914d093a040202ec537244100c6018801b000601ac05384df01862ef45e5828b02ce038402f8039236e511c32680e70bfe00cc26c949b291605b402e81b1078e0e02073c031014e030c5de806b09be2f2c145801b137204ba061c003003601ac26f80ed014e0b8c133805f01ce56a42ff803317f21a44a4d862504d61a8c37a84c111160c44336867105e6030c4c6803d0042511c0d8864d2915039e00d806b09be03b413380a7025e1d6407380ab05961ba41a280cf1d9904beabd88db035503b607282ed01ce219a070c22f1bb5029e03580310036000c05384df0bfe00cc26c80e1053203b445a80ab1da6278441e908881db000c018806b04a6029c26f82e30bfe2fe401980e105321f14ad4801b05e61d0c188930f24321a9c36787570bb20f04055809916ce075a070c01b1175029e001806b0062006c053829901c21d6407380ab01da135c07286e9019e26e426b80bb1d66294c76687bf269e0d240cd8eea81db0c4405640e18006029c14c825700d6006c26f957b01c20bcc07681af21fe209462940edaaf61cf409f8e230d4e314a070c3150622474a053c00300d600c400d80a701c2039c42d80e481cf1e2c0d78c3e81c326e43a7875904ce02ac3d3825704de0aa450f84d7035e1f1418887df0a6e039a053c06b0036029cabd82ed0266099c2be85db0f3203b2053c06b0036294442d85c280d700c4001806b014e0554070805f2306193c940826a81c3000c00d803100d6029c070812f0292113a0b3ce191bba0a246c4415b9896431469e41558292000c00d803100d6029c09780e1012104be097805f2b5a207c188829f05e6364c8db41498006006c018806b014e017c0a491b723063b0413541498006006c018806b014e0e7c09781af05e61d0c09acc4b004a43145e2412f80be0c546999183236e263417940e18006029c02f806b0062006c4e0826b0dea364c14f91b70495029e035801b0062029c03580310036099c1498a9e814f2ef4145812e80d700c400d8003008a01ac05387c52bba0382096d23f1a7a155a070c003003600c4022806b014e06bc625829905e61d0c862923f1a7a198c86540a788420a6412a87bf062a04e493682f3247e34f4590406b8062000c02291fd0842312c14c82570036137c03581af02ee0244012886110ea1fbc848874306a602ac07682f3051e313c32e406b98961cf409f81a30121011626f885b0036301a018c01b00061bb4363803100d61ef43e181af09be029c3998069008a04cc5de88b5138a150429a832b12c20f9c1f4803321b202ac2f68d790c69029e03587bd035e00c436380030dda006c39280a700be028c4e2809f118200f401c82f30e860c4435b87cb1361029e00d806b0f8604cc26f8c0680d700c400186ed12661b1c398801b014e03840d78355012209e4022806b02663d8402f88b5007227148db828f06560f9c460827d09f2376a070c6ed12661b1c39e813f0a8a056c04840a78062000c37689330d8e1cc400d89c1056a36944e2800d0032029c1aa812d026615845778e5110c2038410e887c825b000c36386ed006224cc4e08da50032029c1aa89c5003604b457782670afa31543ae412d93823694070857d2801038605389c50dda24cc1338248814f369400c86ed12661b1c398864b0e7a029c9d190c52b5500c600d8003053a137c01887bd0f861c9c0d7813300d3219c61f80e48063137c001829d003601a401882ed0bfe099c099806b8afa03b2018c1af00060a7436386ed00361cac1aa82790062099a034c4df00060a7436386ed00361cf409f85452af6024413c827b187a04cc3428ab2809307cc7364031800a04ca00dc01b00d62ef4024803101c24fac02880690f8a05541458bce80d3006c070800300921f0c376806881c300c4024892b003601ac5de813501c21f140aa828b00c630fc5fa40e18092000c3e180e1293604b2070c1350d8e006c02480310c261f0c00186ed125601ac5de806301c200cc3ac90d901561fd40968f13085a08b47c18fa71dee3e8c1a1858d16120ae44b88cd8826b00c4024892b003601ac5de8135187e1364a4d94812b761f140aa828b0b162cec0058be6826b00c4024801b00d62ef400181350f8a174c2ea81550da2) (ReplayFast.packedGroup 6 0x1e244b48122808b000c00d8025000a00dc26f80ab188600c44f78c3f05b20c0476182f71d9900de00280a7000a0094001801b00ca137cabd885d006e43fca4c8846806f137c001829b003649cc1da4009908e43fa002c0250006006c03280050e4e002414c8c1100a2192c01b814f0aad00de001801b0012009414c8027a15e0bca004c0050e4e006c1548009006e1f140338026806f002400287270552006c17d8044801300240028727055248dc62584df0036000c01b815112be1f143f986f308f6291c77840519df62e22013c03709be009a022c037000a1c9c154801b000649cc22e811f11463bec5628bd7172e046201bc003003600143938c430012312c26f87a7004a09bc032812900621f144f785d30baa437c2698045006e1d9432386ab1df609b201bcc4b0eca1aac0bb874b12a900c6001801b24e60582004c005246e1c9c1548003003601940128c1109be09bc3ac874f07960f4c922829500ba03e43f7886f10ea489c0558c4300221bcc12d928123fe00ac1bc86190012009e12784d317e62a32004c7c527f6003c3d381290b9a011426993f90aba19cc0ff81db004e03640048523193e31dc1fd8b0a805709447364005804a000c00d8065000a0a7414c8c110056137c018809100d2221491685570db60bca018c003000a0a74015802501c200dc00d8065182239f2015c003000a0a7400d815309890016012800300360194625802b09be00c4a438005012242bc179930b28e2587c4f4886300ad0016012801b0062521c93882a90056137c6258051229a1c1c0e98279215e0bcc72b800502c62b5c205850509a6051c0368cd080a3009400d8031290e00ac00183e100a248bc42e84a90e7a13ec08e951880a3009400d8031290e49c4154802b09be1c1c13c90af05e600148e284d302c650bc6688073162100c6001801b004a00ac26f8065053610840188091047e014440f826d109a191c5089465095251c4127403180060a6c01584df0796006c001824f09a609e4561922f24e605fa015c0250036137c015948700624714ae28a428063009400d802b290e000c12d82a909be1c1c625801b09c20bcc016c15103a100ae0128003053600ac40f884d17ae00b4018805198965312018cc4b118a00dc5398176805b000c14d83cb245e1cf4379879f0b2a0622015c00300360194012829b1822108426f809103a600c43ff80370056014412d8cad00c200b41ab406199e22c4463e849307f64152028c29b084209b4411884d216e5192015c0030536108426f809110ea0f2c09480250036014437a825b109a12d4325810f03fe058401585730bad0146001829b004a00c401b8a7301221ffc3f787fd079609bc00d806504da303484892710e8645746818627008900c639e8918804b006c001831306420c7412b802500620a7414c803705e6135c6ce80390162408c028806118390146ad6842100a2018690087c480a3024453987ef10de21d484891f88063006c0018321063a00c40288c1d004a095c189806105521b1c3e18ad7031a02a2030cc1d04de000c369829b00c200ccad484c080c31b4c60e87a70036474c3ac874f0a76262c07286e901561adc3ef80cf0f8e489c7618ee91dca3bac9a782270e760cea028c00300360c7419095ad00620094189805105520bcc3958727000a09e425e942f1d0e051c8164051804a006c0018321053601443e2806100cf010c29e40618006006c18e8031004a093c25e8ac080bb09c4009829480a3000c14d842100360c8401b831d2b5a00c40128257012229cc3fe83cb0fde424402e82f08063000c018801a804b000c00d8313007e0444079831d004a0634369946e804b000c00d8313007e0094018811101e6095c18e8321006655ec3aa87590e9e2184055805105521f1434c87ed0baa12f40ee40518006006c0188313007e00940198257022203ccabd90d90fea02ac3ac8253063a2b8c3948a07028a12f43bc403f829e0a6417940258006006c18e83212b5a00c4086803f004a0aa4210809121da491c521404580ce40aa012c00300360c7419095ad00620444079810d04ae00fc01b82a9084209c401283cb0ffe1d4c8ae8d03090647fc2eb80a4807f094c18e832106262b8c39382f302a2058c25e8ce680630c7426d401b807e0114018801b000601844b68d610de61bdc0358083287600cc02886252a6a568c51295a68107000c022803100c225b437a805f277a358400d8c3480d7000c022803100c225b43798d61007e006ca7f806b118e0a44494805106724fac5ac406b92da1bd402f93bd18222f0a030c03f008a00c4001806100d6137ca1d803300a23ddc14e82992ae21bd4447406b80c206bc0418045000600c400d8299053a017c03582f3180a303c096406b80be0a74608874302b601aa030c083008a000c14c829d007e00c400d89d30f7e018426f8867287600cc05d87890c224fac10a80990b7240b480782e91e3501860018045053a00c414c873d00360182041c03f0106029e26f85fe8107000c00d8031008a00fc034829d00be304426f80910af648b444280510e7e01ae33182c680d30a6414e873d0de6274c3ce8061289a17fa030c9d3230649c451d8663058e0bca01fc003008a017c018801b00d600fc4b693bd0d5e1bcc12680610eb201a40554061806e0a5c11b83a6807f))))) (q (q (q (ReplayFast.packedGroup 6 0x1f403980ad2ad62cba056c0ad00fa01cc5b48b2d09464554ae28b49040e02645af40ad80e62dec0398284814f043405395ef0cb501f6039807d15b9029624595c880fb01cc5be807316d201f403980a510aa079c0d38691087229445a482ad091610dc4ad88fb03fa03bc07e8b750b9a1e24a89945502ba196c31286610cda5392052c28516f501f62128073815601f4593807d00e6029459280ad2ad62b82056cb0510aa079421c8a5115e60ab4245843712ae256c4a288fb015a530457e40ad9e4e450c82f8aeb01de03f458e85cd0f1251543e2855905d50296266807d80fa0292053c4a10cb223f2052c20d2ad62eda03ec451014a01f433f80730872079442a80ad0162239c4fb932f10da4bd40bc817d0fa6029c00340b192a602c4632820d161a2ed4ae28cae816308041068bb4815b21540f280a501aa19fc21c820d09ba11c4250849d09462a1c5cc82ad174a06a4204881712b2256c4a99127123e23bc4fb836105c24cbc43680a984563b2a053d2d925b63a4a052c07300fa0294106956b1769029622886431e4e215410680a50ba63e4426e8471093a128c5cc8a870352102440b8b0d055a255c4ce89452266006c003824506de212c5d59309175e1a24284897d0ece36ea052d56b175901f603e855f0ec501f603e8427198901f6039885500fa347c97a95c51f0a32bc077810d021e31940b98d0f066a2c34242876f29be256203ec07d10aa228453984c92642571496d8f852aea065c0868d15177644cc3028b0c80fb22846814075875a5192039c07300ea2bc2039c0a500e6157c074807d01aa2c140e091552b8a128c5798061014e2bf203ec0a5164e029459180a5086501ce0398af100ea01ce0528a85014a01cc58d80cb160a070425191552b8a3e1403e8af300c22bf425d80a7855a121476240a580e608645678abd0382128c8aa95c51562018455c8099855a020e2048485200101f63c4835f251501d610c8aaa80e739f40398433164d01ce10c813c80db3d74003406b8f322582034d1a720bd019e15695b480cb203ca7f406191921f3a02ec1e70fed015e33e80d524164cba002c4ed0c72033400285b5026201f44bf405190aa07944b14049903257fa021c0d5008501161ef8ba4808716c4017897f0ad100fe276817d0902429c99740398aa216c42b3403788c62e02018c0cf0bed00b6253818c8057215c21b4027804e38a47194027828e04dc0a08e26804b4bfc0de401b902e46d2004c3ad07dd001633a919e8007000c00d8065000a3a84004802522024ef44e486a3005a009c015875e804f000c00d8005001200940168065277a3a84013802b8f8a054c3b8839705e5009e001800500363a84012824d0012137c016957b0056009a016d1010d464f3a012c0090006006c0028ea100ca0c4c18e84df004a0bcc6ce80390162053c811871b22a219340158c1d256e00cca4d92a30c66522a015c14f0e36408c01c8d9d005606dc60f91828057053c38d8ec12991009600288db0013000c002801b004a01949de8008804b137c001801b000a3a84189831d004a2ef40158961005a00cc5ca809105161c945c280310156012403a8c06806300c4019402d8006006c0028ea1005625841308025177a0c7426f802d059630744c590d901563c4c216822d1f063e9c7cf8343110233b2016c02b004a006c26f802d0eb203a4018c10d185500b60168003000a00945de84df00362f2c18980ab09f201243b989e0805b001401284df0006006c750802c805700140128bbd0006006c26f80651b4a0a2c5e54025804a137c001801b000a3a844b0831305e6098401880331046024418e8b95006e4a845c58293170a0374866806d067a02ac0158077161e193c36640378036000c002831321ea0bca018c6d309be00c435a86b30026262c14a8d5c8063001401890d91e2643d2018c4df000a55ec5e586d305261cc4325918721e9009600d8003000a01946d2800989be00141498bca800b000c00d8025000a00c414c84df0012310c179803f017a02b401995a926124c7a004c29909be01942ff957b10ba42bc1798f6313d211740044031800a0094001801b00ca00c40218045006e310c1799471261602b401987892c3e456201bc04500620094001801b00ca00dc02b9470808b010c0188005004a006c00184df18860bcc0588151008a00ccad480510f8a1b1c17f405180ca014422e40458062006c001804309be310c17980ab0e9e1d643aa82a909a61bb43948a5d0d6e58b43fa87790289010e00280250006006c0328037008651c402e85ff2af621744f4804480bb00dc001801b00ca009402194710062015eaa594868087001426f80430bfd011622e88508087000c00284df2af621740b6801b004a00c415494870dda1b1c39695c5225e290a01bc031004a009c00d4031800a0094001801b00ca0a6c0188043006e011429d853d2616137c9818032808b02c403281510f8a137c22e804500660146ae28789024d01163ac9338806f00c400d80b100060a6c85e801b02a21312018c005008a00c426f824f10cd00c6022803700060a6c3698005004a006c03284df006600c43e285d30eca1aac39f949904d9011601b8005004a000c00d80650eb202ac26f804500a2015c42e8c3f29321abc136405785b2039408186e880a349cc22e811f01ca) (ReplayFast.packedGroup 6 0x396c6868769021e03ac31881b922a604541a9930d0fe60ee42b840eb821e38bc52282030cde07a42d484f7261a171c11a80ea81c357a457940b18936144447a40a591820eec609409188e21edc1e8407d93260572039c091006f00dc25c846a80bb200c9444037806e11ac0398fb71e5e43047b283bb00ba2e7c5b48a5b139e0754058844480bb00dc235807314a2263c00380a521822bfc7db87d3044210e403e8b7d16be2cb45a48677090e017203ec67903ca01f412c81e50872082c10784870fee2ac203ec439176e2e6403e8b90814b00dc23580731f6e29441dd90c103aa02947978f650163338c59c40a58852273a032c855160e21b201bc0a508d600dc07094812ad610a40588645093a0ebc03240b188d655ac1b4846b006e0384a40956b01620294a0387eb01e22b7457e8af315c2091410782ad065e3ebc5428c5f06e63c0407e8b1c81e31fac01b94810162207c69e8c09150e0ab4073c32f01cb3f9c0e681c91cba4d8479a40e181ca03841b440e588d65304235843901c2501c5288a8701ca2b745938afd0cfe079424280e70fa61fda072c0f914a22a1c01b8c09000e501c21c867710aa039c3e9886d13ee254c072806b1731039e01b8421139600dc91688651d1d0386ab5846a816323244fd40a581c25304058406b83ce0292016c02d00d603ca070c0b1006e03c40738369006e0384078842101ce1f4c055843902022b745938afd15c22bcc33f81e510aa121c3a44101806e038407884210772039c40187f3020211ecab887c50d561d942e981c1084a2cb2080c81f109a18644e98691087503c601b87270e421c5407889cb245903e62068b7c81e342ec5e48a7281632c3c07c80b119d203c440f884d0c4210841dc83af0776475452e8fad1c5e4c3415440f1961e03c407ccba7041a2dba078c0b119d21c8452e830d0e4e339c38a83551f5a03c43f983da81e3207c45b861d1b861cf4076c5430f3d039e40f963c81cb21544a980e516922cb424881e72b9103964a98b0d2bc5038640f9285094203cc3c840dd81ba33aa058c82f016103760058b7c81b3178c33b89a881af23245228633111d02ee33d886c816311ac039c0730155021e3e987d9016101ce0398d2500e6021c5be40ada462024c1db948722b2057c0ab80150ba6259a043c073006e332453d80872ad22edc1078ad1298229446588c67055a02b491880930e460eb41dd83b7244a4564842871d04ba11ec93d40ad98ce3004203832f048a3ef446f8fe6810f01cc53d80371a4202b42889321176e02ec65880d718ce0cd406c92310126319c65881ad19920edca4391592c36057c00a808712ce171c67e88711a2103666338cb11802101c1228de51a8e3ef206bccc90a2229ec9908bb7090e348425080d9180248c40c580d681b30d1c203902081af042404994f52bde057a05dc073006e144453d9321176e3484664849d29964e1441581b7001233f41b692310dfa300439a8347206a122c0fd8c6702123c32056ca7b04b255a45db407380e62dec0398cc7015a01cc05d8036819b193497e8095010e53b44c940bb83ca29e4ab48bb5041e2b3c28894c109ba2944657847118ca57244ad88fb20be03bc07e8d0f0b9a1e24a89880102b902b60398cc710aa01cc01b8a79015a2b3c2889321176a530405d8cae817b10e40bc83b703ea03141d040bb890e347c21c8a51177605cc19a8b0d12b2256c48f892311f60b7c2c9905f018a341407780fd2c36343c5ff85c7048a1dd4a8740ad80e629e401b820f2ad22ed2039c03700e602b45b48a392ad22cb40f380bb298213745288b5f08e22d24ae4895712b6251447d914320be2cec07780fd01262a8205dca392ad22cb4a608a8f16be02ec034c48703ce03c403495c8817729445a440ad850a01ce039843500e600dc056956b2982294442a869117322e4458689571356267405d80070bd20654324807f235a4b3c425823b0a62026205dcb990fb244d40bc924d24622eac9ba884a815b55ac05640b1881e001a056d4c110aa01cc21c8a951732032c5288b91055a0ccc586808392b2247c16f407d890a1fda039c03700e601f422284dd08e22944a608c99189a06b40568179032a020c00340ad989a326491881d517b63584aaf408383c610e489a8999134623cc47881fd265e03bc07e8cbf2a26330203ec07303ee00dc348807d1e4e530452880830bd20654324807f249a4b3c2c5823b0b7e50e416080991892101c16880df0f610266156832f1ede3f9c1398fae810701cc01b807d09ba11c452894c110aa1a340fb867f0872001c2f1863b0fb2020c0d68817013205e492692310b16029c62c937513d601444d291190a9e141ca7e8c5c814f2c34891914281331f6442a867f088244d2041c0070fb2215433f8439189208145d2407d90aa01cc01b94c114a2082c03e8007032a280c8d68631041e2ac4586895b11f6417c07780fd15921c2c26e407d90aa19fc21c87d9041e2ac41028b0c80e701cc4508cc480e700dc0398a5110aa22845dd94c1195a2c344ab899d128a450c5fe923100fe05e489a800680e7083c09e4037815601cc03e80ad15be00dc598808309462db48aa95c5169a081c04c8b628107128c5b68a3d1d064c840538b4d040e0ab40418b63241e14041d6808b811629a2053ca3d014e4c82056c07315ba)) (q (ReplayFast.packedGroup 6 0x8340248b9f147e07940578b99096e20640d480e7000e20143238b8b246e1084317881d0b1608ec37d87190e4a533c300840517562ebc06c912700ee2eb41b085b1078a05e447140e7973e079451f843902fa039c3e987f310063d7430089a301b223c49978bac81cf05f431e85e3173206a45cf81e5087248dc210858b0e4a10145d5803f00ee2eb40e7865711ba44645d740af841a2e7c23e92a12b962ec45c882ad2c26255c4ce87671eba1f4c91b80e7170d0126028805909ba11c40558853006e1a4c4a4955107a2032402480070bd220143238b8b246e454c96788130476291405796130132448450488832bfe1da41678bf0809313741e89551129211c433f88530872012464c8819015e1f4c3f98f5d1332267450289fd110602ec3b480d9197d02be64c923708422f6c6a38126809305f42f884dd07a255444a4843903ca0ab4b09895712b644844ce88ef14123d740fa87d3018a48dc2109153025a1c9452280e5065e2f640248bf080a3016426e80ab0cfe214c01b8439145e28cc5188b0503ca04bc5708051000e201423e8b8b08422bf425b862f103a1bec38c8725299e180458b8b1d01b2142458d80d50aa216c4784893d12fe261430485e50bce23cc30789ff1842417c05d86c109de03da028c05910a602ac0978ae1160a079451984dd08e219fc34580370872178c0578afd096e04c43e987f31006180406c8b1b017627dc028802f0a9e16f458e41319466108438c872525762c5c0818b1d0b9a0fdca67861d1091040e0d688190bc61a2c08191dc815f016442980ab025e2c1433f84390792572c543961312a627dc8ec8853160a02acb098959123e0ab402c8439246e2bac19780af0b262c6a057c0ab00b248dc575832f0842214c582961312a627dc15681290cfe002c41787a706fe157c2e98767015e3f9c211894f0f7a265c7f987770b8104be58284dd08e255441e88afd2c2620648908a09110657fc3f2412d8b9a1b9203ec5d300f9049e202955c813f0ee41db842122a64f74459405b942e306408f805b0322027a091c0c92c1104860ea83b7290d047e6c98421077646b208ac64f244a4f7c0ea4101836e062c1b6944e81ff06dc912800903a903ee0db83b7075646b41f840f9939209a407c86a31bb103e676f82690de61f1203ad42b00ea48c2078c1b312de47ec0ea40eb87d60fcc1d691ac81b3174c3e2870d15f5023e857808f057d03466a380c7948a28aa057c2ad10aa016421c87671fde0cbc57591d9246d0296aa8846a80e725cc845842080cb1e344f985bc80b30164664805901ba00dc1ac8059006e01945938073196234a469080ab16fa01140528bb7041e2b4402c8065164e57dc4c78d190bc6193c0398cb1006e34a42448d2101562df402280a5176e06b4633881903ca29ec28881190212137467e8639018e02bc91581152461031e345843905561d3418c802b12ae25f428385090da902be32780af0c6606d40f880eb109902be72183bb2882108441095b10e61029653d8b8306b101ce02c8065164e00dc052835880cb01645be840d00b200dc6948d2101562df40328cb1008a252463340458912206442b876d0089019602c8b7d2aa2103202cc03700e6332c01b8073018e00dc1ac8073006e2dfc33f8c4100b2215453e8a810872263c0528d1b196603445dc946b041e2b4c28881192bee33fcab98109015e01944368821244a1f4c21095b1167102be08c81ad0d1a178c32781e50cfe215421c89f7140227e4479895324b623bc4d0905f2b8e10dc057836705560ac406c923103b246b40da81f11b2603ae6d291090651036631c85e30cfe10e40bc83bb0bf64cbca2087e1102611a44bb40d1983258243d58b8302f22bbc23887b680b300dc0398059018f33b402ec00b16fd0166039803716522dfc217803706b201cc01b8b2916fe19fc6208d2310aa036421c886d0fa6554465981a922a610840f28a7f14fa0dfc4a486a118d21c1452283352b92255c4ac9121123e0b7c16e859303de031c06886c301d609bc02e82331fce36d40788db111fe241c3af81cd00f222ac39c88d1048e03ec287805881e30d940b540eb9966396c21f8d47080a3ec206cc03716fe31044fb89532aa225246598b0d18d101ce039803706b2225c0758183164633145d981e7091e2de461d8a6f14e2214c34580370872193c4c780a51a2a32b42f18819035a083c56685112bee03e408c8cf90c7203c45048a0b141e448406c897d11f601ac01585090a16143482f82af056203fc46688cf12f21f5405d40f199f230ec6628bb3195a083c56688191a2a178c327867f091e29cc429868b11061da4ab98109020225fc0818d0d2a2203c208cd24d225e04561dd9152820706b42f181e70c7214244be947b11ee163c82f41018ed232b40f3848f10a61a2c21c88f312a6258c82f802b0b1e0aac6868329289618c491582b481f330ec1078acd103234542f1867f03ce123c429868b13ee28044798953140a258c4c3905f00d6220c0778c630ed2163c686951105b603c62818d030b5e0354313856a81d7225c5e0889701d6331461d8b7901e2225468f40f194e63064b0487ab02f2024456640eb80e6225c59180371cfa0d646628b7903ca30ec5398853006e10e44a48c63055a12340158957224225145049551195a20644df95ff1106) (q (ReplayFast.packedGroup 6 0xcc67680350072349c00d8bb916fe19fc6658855188210e4634809f00d6346c4a987d903bd00e601a8033006e006c5dc8ced16fe2a0402c820f15a601b40504035806600dc31b801b806600dc67680351a4e006c01c83511a361f644a481b316fe310456980cb19962a046348705148a0ccc02486a101b101260d9849b043603fca32896f075e3b1a01cc033006e33b400d8c4515a5006e0198037006a349c665885516fe310402c894918d2006c05891a106a232cc0568cff1a362c3460187d912ae26ac9ba401b806e00cc4a4870518d200d46938b7f1996079442a8c4108722ca4aa88cb3255a1a8420481a9161a449c4ac895b12a60d8448f88ef13ee006c68480d501764cbc05482e08037252401980372aa22ca465986a1006a349c2048ccb16fe31a442a8c41161a255c4a2801b133a44cc003895d03524ab4321870506de1d9c67f8fe71b7e36ec17789a71e0614240878d12806b00cc01b8b7f1996310402c803515a60244622403580b21a4c01b803318822a044a495512c1231a43828cb3165200d400385e9100a191c91b9153259e031c6014035806600dc6658b7f196621546208c69161a256c4778957133a1c1402c867f03ca10e40be8f5d265e07d43e98d09018a1d4491b8adb058228ac6014033806a00dc0248032806b012401b88951282028c5da8035041e24a201ac8950092028c5da8cc7006e25040f2867f14ea29dc055885300b210e497a84dd01a2126465780df0996341467d80d501ca343c01c85510a1216c40038f09127a20e44bf89831312261430485e50bce01bc479860f12e623c44ff852d0a52417c0fa80bb0d7600d407b40e5a58216f4a6781110f1a024c3a682b50651037e288848f14f2174c32b80cd1a1e33ec070800701be280c0ae81b10211038631c810281a313740248895198e079433f80ab10a600dc21c88c702e612dcb09895912b6247c47780d11a0a035499782df02f20cbc9188bfe81a3016426e8cc703ca10e42e9876701a205e41db81f5018a52dca61808117fe03e404c40d180b21374663923103aa2ffc04080f901f60262051c049112a331c05580371282214c02c80d11252032c05181b3129229144638173091a0ccc06cc7b702f207544b78ebc8147225405140d181562524463848d2c2644845049551195e206444195ff0c2d030e1088bb4815f2c142258b6881474bcc592409f806e4624ab94079836657dc22a4049809211aa034ca390016297202dcca100162d7a024c04900b2016c5b48a5b00d20b8c5c18b9f088a01b6327851109ba57dc305811f022a3b7c38c806c80d3016c52d805900922cd45b48c2d006e31340348abd06664cec5b4932d013e2cd450b81b3023e27144b7872713222f6a034c64f09ba451425b405b81460164024806900f2016c4c78007013e2cd432780372bee047c08a80ab0e4e1c944e295a70b16311c8af81ed1aea02bc1a289910196050c0678b71165a3da45b9863901ce17145ba40af8e4a1c649408a95158a0fb431c80e70d621e045648559015e0ca41a9928f0b36188caaa40af8ab21ac457d87c30e7e1a1c2cf40a380b20124034807900b62cd4041c0a316bd016e02d92d280f3193c28884dd2bee182c08f81151dbe1c6403c85bd02221e343a6832880f303cc036c02102120fb43c082bc80d302ac02480a100b22cd403c808316be2d240348b2d18320eec036408380b20124050807910a610e40658091041e2e4419982ad0106584a051c20b1731024660c81b300b605e4048820880f3263c00386770bc62cd4429868b08722a3c5588ab903ca584c24682ad1032255c4ad912100f223bc47d8a090a9e57fc4418ac90ed24954562863901462a540d6905f290a25f2051ca8f0872306402d8179251e4cbc56340a180b22cd401b84dd024612da038d64d1f6901260388037009222e2038c04900b22b740508a8f01b22d7c03883b901a225245a18b4906662d0c5b48b49055a2d7c0578b3b0e4e55c44e987c50ece030c2e28ff30eee2dd2038ca8f15ba2d0c91b842116761c94202834500e2028c73540d9951e2b74aa880d184262cb2050c04914722b745b4805910a600dc21c80d1165a079c07080a10fa61fcc4018805000e178c33b95730c0203645b980bb13ee496c017854f0b7a2dd2050c04901c22d7c56e80d1165a016401b923708422cec392840501ca028440c81a716d210e4247885303ce48dc59d8405224e0d84210872516e201dc32087190df628e45ba80e7000e191c11d8b8b07da0f1440e878102f20364471943d16e5039e24788530cee040a050c5cd299e0444960865b0a320282072cb3b16be12dc5a48d471fa503860248add01a22cb402c8b69168610e423e800701c21f4c07295cb1691039633b8853040a01aa070d2a108fa2b745b48b43246e2cecae58b49055a0cbc07290af057e4fac17240d180b228e45b48b43129255445a48b5f055a01b43f98803077202bc59d87272ae2274c35580d90ec902be202832f0ece3f9a036cb4316d22d241568b5f246e10848a980d1167501463b48777059e336a024c46b00b202ac024805110a60704975894901c202bc10c8abd2c26255c4ce8945137e2a7c91b87d3100a01b2057c85308722c1454282ad2c26032c199808280a30124aa881c0809301640558853006e10e426e847100a2) (ReplayFast.packedGroup 6 0x337c33c8cb71942122442b81e518622f34b0980a712b62f8c4779231012602f409093eb02ad001600d8463001601c43018cdf0cf2178c02f8ced196e215c0f28c31087206cc028808719aa0014667864d2146336c01788e718364cba002c01b08c6002c02f807100a2013c0438cd5158206cc3018cdf00d2001466d878d02364984101866f03d216b430e8519004206440ec404f80be01c4028800b0036118c0398ce90c06337c33c806923422c0403a804f199e335466d861517c501460d9800b0036118c0398ce900a233b2039c01b08c601a48b8407180be002c00d846319da010c6508819196e12240f28c310872290c7d68b0f035201c4674845300e62f3403a810d19b6072c473897f00f2337c4058683010e335433e80d5265e05e4303857f09d60c0c2b44079801605f4997875919a901ce42b800b0152584a038c01b08c6002c65081a919da32dc24481e5186201a421c87ff0eb2491466a8be3080a01c4086892f0396333c473803f265e45ac66f407199da32dc650848918622f34257877f040e0ab4038405f8036118cabd801b08c6002c039860319be19e46768043194232dc6188bc1008a2f34244885700d21ffc32795f700be2e9c59581190c16333c0708cdb022201e466a85bb184d01e634289930aaa171c03f405fabee193c00d84631782002c61880690366582491181d9158225bc0c883b701960d34089807900be02144c88be280e7006c2318bc1001633b40218ca114863eb4abd801b08c6002c65b8c31008a2f340868b0f1032122442b81e50872028c66f90d5270205e4275807319aa035499788e711da28144c288830f5a15aa039c01b270213ac86a818f08c61ffc5878819196e122442b836f199e19040528cdb0ed616dc284888300e6282a052c5c727da0572051c01b08c6002c65b8c31008a2f3408688570d16079421c85e30cf205f40518cd5007e4cbc66788e712c600bc2a794c6814710e400d8463001630c465b8489103219e40be80a50c7a178c3ff81a9008a2f3442b868b03ca01a40518ccf0c96113466d876b110628245058a0d135225f44ec85890eb61d4c8629184814b215c0f287af1106282447491210ab607d2051c00b0c7a178c0d4881900361ffc231806908421bec3ad8753218a212430e854319b61dac2db911913aa1eea021c01b08c6002c65b8ced10ae07946188069014633a440a80a5015a180c0db8cdf0bc619e4058805d165601f48978cdb199e021c66a8779008502c600d8463001630c465b8ced014633a440a80a5015a180c66f86790bc606dc42b868b03ca2f34b09895b224226b4504854f2bfe336c0288b2b0966173407f80eb26fe0ec2028c00b179a205465b88571862584c8908a092bfe336c2468883055a29140289261158203c452640ad90ae002c5218fad28462f34b09848d015301441ef40a58036118cabd80a38036118c0058cb703ca30c403484391046028c950875924fe1a546678cd519be00fc58740a38036503400d84631782208c0058cb719da215c0f28c310872290c7d68b0f037e508c23e8bcd148a337c19a96130eda0ab4246867902fa255c4ac895b230e267449188ef0c96120418481f509d61de412180c50b2a0fc43d083ad1e790286889801a813f52cc47e40919bbe23647f540898e4a45fa043c759003501fe0ac8089022d01960868693299e16f43c6878500ca187431786230e9a0ca425295aa80fb1a3c32b94cf0b9a16f408886230cc219b40ae865b29c901d63c682ce80db0824319942680d71df43ac8b7280bb06cc00d8f13094a03ac13090d880b3213c87f404990ba0e348e94037836638bc10181e92256006c8a2861d0c3e43fc0ea819107760eb40109085286a1bcc84840358616249c2cb403383c2583a00dc01b01ba006c019803516fa2b441078949176d00d600d8cc9006e34a402c803312922edc247885716fa29ec1068b27006a32c40728d11007233f40248d190cf20382024c01b00b200cc53d8b7d12922edc1068b2700da349401c8cfd0c7e00d465881ad006e34a440a85111992123c0f2885708720654501807f0362300408484070e02072c89389eb06c220fc3e983c2807303342654035803601640198a7b16fa25245db820d164e01b469285110932532c8c480ff00ca040403a8cfd1a3202046888109180219e430a807d1a0d00ce00d80ab1992319c15680371a52215c5be961312b2247c0198ad1066610e406582de8067016400d80371a52332442b80ab16fa319cb0991211412256c24681e50d1600cc5db820d164e2cdc6928815110657fc3b48d1109ba173425b87c5299646243638d190bc619e44d6854f26fe1694399861d285500ce00d80371a52332442b80ab16fa319cb099121141201640198819014a32c2019c48d10ae220caff8769059e344200dc03700660174019803716fe006c5dc81eb006600dc01c8d2719da00d45bf8c4100b2012403580e51a26021c68484cb01aa154467f83a90c7e14242d880071e1201fc41c8983180601bc4b99500810f00dc019805919da012401a806b196600e46938b7f0cfe332c42a8a810872021c2e980cd076633fc6019375050627b2035c049006e00cc67680350a22016401c8d27150212648c480ff2996040403a80651a36020467f81091806344c3ec87010a4e01f46844049806e)))) (q (q (ReplayFast.packedGroup 6 0x96000801b15ba118c5b78bc10636000400d8b4308c62f045b7834b004221745b4922f23c627a44648bcd00b60ab42008fe68043000400d846316de2bb4000801b004a180c5bb802100522da42318b6f16fe11e40028b73248a503459d808900b612c41ff8b7114264182012c01b0042118c52140218052006c000846316de00145b98b43004a2a3c07480cf0056008402d8aed0002006c3018b77000a2dcc2318b6f248a2cec04483ff16e2284c23f40218056008400d8463005201a402e402b803600942318fac8043000400d800516e62d0c0128a8f019e03a45b4846316de2dfc23c8bcd00420ab40d9802b095e023c762402b8042006c231800116de50345764025803600042318b6f00d2009400d800108c62dbc576800100362b74231802d00b606a45bf8819005600a400280690ffe4914497806516e22dd40358b770d06191c9a290b2805b508c015c01b0002118c5b7806900420096b048aec8043006c0008b4316d2118c5e682ad16de0cc40148b7f08f210e456e8aed248a2cec012805b095e26fc1228943128e4484491802100660c1a012c00100362b742318b6f248a2cec20b8b4316d22f34156800516e611f49508b7716e2284c27680771cfe400c58182be800b021c0024009805248a45bd846316262f02002c0290036118c5e0800116de009400d84631486000400d8add005200242318b6f16862f041a58b690956478c5bd841b000a016c2399020800b002400280298036118c0008b6f00a62f02004c01b08c600045b78b4317820d2c3428d4b16d22f3423a82ad113e2dfc42e8009151e02447d6802916be12a410b8b2c8053000400d846316de2d0c5b48bcd113e2dfc9148b7b10ba0ab41a58d4b08063f9c6eb88d88013006c000846316de2f0444f8b7f00120096914831a8013000400d8add08c62dbc5a18b69179a227c5bf82ad1486035c004805b0036118c0008b6f0802000400d846316de2d0c5b48bcd055a0d2c7f34021891a00aa002c4ab01410006005801b08c6001442e80210c0600040149175285a2cac0438633225e33543bc80248053001400d800100422174231800b196e30c45e68759006a0ab466a80d5005a44bcafc8ac1165603a45528028805b006c231800b18620014000875919aa035465b8bcd055a00843018779004a2b0459580e9066600a606b8ebc804b002c00d8463199e30c406a80010042180c66f8005245233a431d867909fe336c18186150ad22f8c4c19231133a53aa000c021000a006c2318069000200a40168b2b036612ac0838024805b00a4000801b08c62f0400580210c06337c33c8005245233a442e8cb703ca30c421c85ab225e025466d8633111a43fc3b4832302be055c2d785d1018a33542a880570ada05e44c0923113ae2f8c1a386ff0f7500a6000801b08c62f040058005004248a46748c31199e1bf40148ac116560d34a178a1b013e177461b40298036118c5e0800b000a00849148ce9199e1bf4000860319be18ec33c85e3186230945d3802919aa1de406a85bb0d7e17dc4c1883112e626740fc852f0bf2336c03781790f320162014c01b08c630945d3922919d21bf43018cdf0c76178ca8e875b19b600b42db8ca1102e06b44ba806f0036075491283bb075a24e487f40018036118c0058005004221740008b2b005e00d48978028806b18ccaf8888c8053006c2318c31196e2f341568bc1066a48a46748ccf1f861bf4014402f9eee12b40304029805e4014918883707764052000c01b08c6002c6188cb7179a0ab45e083350042180c66f8679000a079421c80d70002335406a8593124223bc4c381f50d7e05e4667919101d23af2000c01b08c6002c6188cb7179a0ab400280d7000200840d98bc1066a21743488685005219348978ac10196224c75e40298036118c0058c31196e2f34156800501ae00045e08335004221743488ccf00522b040658ebd2bca03c2017c7351fe100a600d8463001632dc010800512ca32842428c31055a0cd403491450c3a150c66d876f0a1216dc01a80ef006d0086002801b08c6002c65b81e5186201a421c8a431f5a2c3c010896922fa1d645e680d719aa0ab40148cdf007e333c37191e719d21dfcb2784531f6100a600d846300d2202c6048ce9187e3a0422986ca8043006c2318fad1486001401084ab021a01b2010c01b08c62f040058b0f196e07946188439179a0cd415680210052335433e80d50b26248447781f502f205f42bf8cde8053008400d8463001632dc5e6800514863eb458780d718620ab40048ca10abe0dbc66f802f0036118c7d6809704de178c28e800b000a290c5878009194204a41bf8a6907760edc34f8ce908a636fc8048e5f1ee61f740148e99120a1a5c46184f100f6120402a83d7133100be6188cb7179a0ab45e0833517c610147f340218016006c2318bc1000a290c7d680d7161e30c465b8bcd055a00240108cdf181233a422983351fcd0086005801b08c6333c5878c31196e2f341568bc1066a079421c803f19aa008467484531fcd008600d885d0ffe48bc45b84210ea6187460b80ec8013006c2318069105612a40df891b0a9a0024045883a800b006c231800b196e01a4676885700863284244805f00e2180c66f8679000a2e9c59584b1004201f466d803901c2333a010c00b0036118c0398ce90c06) (q (ReplayFast.packedGroup 6 0x1f2011c00101561d8c439887b10ee0234011874326da42643a690cb0ec2401c48793451365008e3b1802900d2014c43b80ab1182194c02d808d10f621cc00084dd004612641bd946d07ca0b44010807f27ee0e741cd82ad1e4501a6000865306ee1d8c014887710f621cc029802381560234295800100c2008c07482b90c5a44bc78840538002014a02dc0ab011a21dc43d887300021a4454983770046014e2a4960721dd008e055852b00c2008c36c402981561d8c04688770ca6000402990f500522a4c02d402989ba014c32f80ab0ec621dc034806f1266000487a808d00d60f8401484f480df1084625960321d501a6000805321ea020202dc37700d5014e04a876310ee21ec43986530002014c06d837b06ee05d420e805b00de01c202dc0090d3643ac30d90e080a71d8c055808d10ee21cc000809b083a572c0298b6916920ab44e1854900d201c2029c0ab0ec6014c046887710f6000402d409b80a602ac3b1808d10ee21ec000809b00b70354035800100b5026e00080ab16d2026c56e409da696405a04ac763015602343298001012a2da456e955106ee026e5af836307f6232c80b4095aaa2014c05580d50ec6023443b887b0ca600041bb809500b7257c2a4805b000e060471c409580020206329837701561d8c046887700d702ac295909500c101a647c852a80c7023443b806195ea2bda02dc54929c1014e5b9876310ee21cc0298d0319521074684889b1a0a2304aa88b1b041a2eb2029cb730ec6194c00083c906ee340c055808d00a60d8c65f4053997e02ac046887700a62944684938d0aa6226c58d87af1a0a312c8a986c9030e390a029c0ab0ece2c5462d402180424b1c7c7405180a602aa005c00b18f50036040800d03a900c69188093001a004c8ac826d0d46420200fc581013d006e00a8c7a803302ac04684de802b002c5aa400d801200540064013854e548415040099c460024079868f0d6a17ac35480b10d06004c00d885d08f61fec035928c802702c426f80090d0603cc34784e5002613a42f5800110ee46f4b15953b0c0d002605586af0d6a1aa43598c2f0032002407984e909ce29e453580f514e61644a7e89bb25163d3c5108a6114ca16bc018401d807e016a00cce23003a01a4ab58018803b28e4711801b000e013405587591152002453c80ab14b611240f289e50009006e004898a8033294421440098012006435986a90ec100260348019001203cc00986b3003e1abc2e3813915ae02543ce80b10d0a049200cc4e701e60024a678f27019200647268a3e8033014427380f30012533c79380c9003228d459b8a5e8033014427380f30012533c5278f270192173434784e9146628fc52e9409092e013452c80ad14f628e40d6885303c61c5a004c00900c60064516800b1445006600480191432002c50e40198432002410f8a368013388c0318009056601ca004c0f309d2139c0048f07023a1efc2d6400980361acc00e82c30176018c00986af0d52002412080190e4e0184938921a8033293c03180f300261abc00c809b04d2393c05e85c90f86027205ec0190d5e09a4009806301362b5c94d8707013b17f4187401b8176004c03186af0d52006424d826d00361efc94d809d27e208f43838a268037004c00e80e30156018c079868f09d217ac354801915ae06bc92a85c503fe02749f8823d017a46f400e801a817b1acc3548764817703cc35a86a916a202ec23d8be5085102ee0798b51103e018c34785eb003e007405d956b10ba470c0f68f0722522acc0e140bb8d661aa43af406380d202c462380131832443c03140b180ca01a2056ca5910322a02054c683036e2e6a053c499001210aa052c3991f1d028e6978b7c814302845a7841316c102861fc840716ad01be290820d00dd027e340962a812b0444069407f80fe331a048cea719261f8c68b4087810e2df2047c377030a1f34424408b8e2a548a042c085276902260f58bb8810f09645db407fa57e332a03ecc95098e324a03dd38d157101e60618b7a80e701cc223842515b901de0c18b2280eb083c566407383822cb2038cb7b16fe226c5bc406f976a4ff45dc406d80a6137a035c0f31e9e0f740d74063803e13949c081a0806b0dfc031400d801a005c01a4065807e137a031c0ab000b014c0024061a46e1c9cab886d70482277c006826d27e1017e0058c310072017622b800280b7000c22d80aa80b3018c27a4057800211ba02ac8572c25014e000841880a3002c51c404f903a2be2024c0011d3d010e0008466807f000423640398002119201bc85f09f5008e0008022806b266c0cc403380022a72017c001149500b61cd8930805712740dd402984de0a02012c37f1299008696189b48037432c169400980021352002c4490005000600d8463000200145b98021004a180c5bb800900522cb4015885d293a016c0d6942d102618cc5b793b1225e13fc5b8877d16e900ae5b48b6f165a11dc42e8b43179a012401a8331055a1da43c48b7501fa0c2c9d88925225e22f49208b708053008400d8009000200949148b7b16d22d0c2318b6f12d245f402d8bcd08060cc4156917d00510026000801b00120096000801b15ba118c5b793d300022b74012801b08c600844b4805b00022dbc200917d003600045a18b6908c62f341568b6f06620084014c0d71fcd) (ReplayFast.packedGroup 6 0x17400b85170116023c01b8045005500a6034800c803b2b4400e8a8e803f025c4e1809b003e0b3480e8385204d007e04b8ee1012e38e41c28ed8801b003400f803e801b01343a180ab003e1d9436786d300ea136c0e38bc7000621ac043800d0145007e014804d0e860b1405f80c1001e137c000801b1c8a005c877876709ba126401a804f0e22059400f80672379013626f804d005201d405582d100a601bc01f800d015621dc3a78065004220dc03c4053809a006c0008075015600fc43b806b09ba018424d8e78809b00a4029804d00df01bc039404d815600a403680530a92006c01f804d09ba02bc24d83d1055a434c4e1407589be011c01f4015a0122b547ce400b802a00640058b5280131a3c004406d90ee00fa033c06707360e0c6fd40679b320e1c6c0403b9c160e446c2401f871202ac04e86c9003e426406080b500ce36148de803f0711007e364838901560274295837f00760b4416480b3016e36144a883bd237a11ac006801f01d1019e16b80ac80c7036c04e40598f9a51b2028c0511e5a3eac1ce8f9880a301447af839b1ea501461cc83a320cd013e00088ac8087010c989401b8002014400d4035a1960c4400790ef054500ce21e94f716dd0096662802516f200d45e04025804a2f045bc80331a46128c0274033978233140128b79192202ac02c8cad00664e341fe8b231a3e003456680cb041e2ecc24f83d118321d9c156833300da3af202ccbc10936013e5d9820d1646003403a4033998a215c43f81e508e22f040558c9108ae32b445f8f8b10320d8c893800d17660694566849f07a22914a82402589ba2f0200bc00121ea00cc026800d004a005c055808d0216013c2b78076809f0fe42088afc8067009400b80ab011a1f6c055822d01060fe47c08345065e2a3c54a8ab114a20222012c0170156023400080250fb601cc11683f50a2e137403c849908263e041a29452804b01340118017001a042c00080ab15260234ae58a87004a42fc881859500650096055832f045a3e042088b2916462c143b68f6f11923e3200bc025008e005c26e4047808e008a00bc3d1004a0004881804f0156023400b869300b217bc0f4896b009a018c033837710be12fa033c8770d91018e0558335065e2ff202cd10301560dd4033806d071e0cbc1998a9e802f0004055808d002e302c1ba800d08b221dc295402b8056008a027c001093625243f4403b80c63dc47be83871ee5009600090f51c6202ac046800110ee0084aa880250252016411683451d5204ac065813b1dea391c03e804f28c6004401d83751e4a0e4c57b407d8156000405082d080b302ac0109351009e2ffc41b82d0809f306403e804e804b55ac0128059153e00340404025aaa202ac046807f004a2ae41fc82d0804b0094040407faaa202acab5808d012601341968adb27ee026403f409381562b3c20982d080b3016454f407d8156126c27e806080db25ac02091fb24ae06640598a9a8013002419f406980121a72033c0091325019600483e2809f00243d54045801230ca018c00924dd00be00480b88057002484840298046137a006c00d003301b4055400d80ca137c1bf8029009a006404992310026008c26e800d0c9a00ac12d9365292a0aa2015c01924620dfc026802309ba024c0098031063a586c2be815e801b002400c800d012648c4009942b245600c40d8831d1326586a014c04d0032024c9188013044a48943278517213a137442694411d8206c446a87fd1dfe4cd41888028803302c4012806500322f6428b91c309e90066055802501622ff400c8bcf066a2cec0158007079200bc5ed8005055a0d8c1bf921f17fe2954327808f1fc900be01280b117fa02ac601804517b5006601280b100ca2ff459d95cb14a2137c5ec8c030032008c5ed85530ed21daca888bf0805700240328025016200640e2802b005e064c00480ab08ae17a4001802309ea1ff4027938100fa454c2108431212100be0558a51238613445c38bdb179e2f640338bfe80572cec012c4df016209bc0558001005e137401f808d10ee009428b94cb2b9600ac39a85bf07c21b2419793f6804b02c4137802f09ba00fc43b80bd00461a1443980ab011a08b401280bb0eb6000400680690d5a09ac2df872f0c9e023c01b4069801202ac0348377132612fc0b7852a817b09bc316807d05aa0f6205dc76727fe4d0a019c23927f200ca058c06f09bd0226044820f1f162af204ec09d1b0638241c88de8813b02744a58d96813b0e0c1cd8df8812f270c04e809a81230004048406985a20084030839d073641fc04b80691e4902b60568ee107223b5a056c38307363b6204ec39d0726027204dc9db1c71025e83f83791e723cfc008839b21de3c8a04acaa72882067203ec61b0c562122031c06320120e0c7fe406387360e447fb402981560b4c000807d093a29440148c4b00b600c4040402981560b4c00080952a62018c05582d3000217cc014880d00c1025615182a10d8e025c3968fc319c501f605582d305a2000403e83590b6621dc035802100c220dc73c83e109361c8c97a407d81560b4c03e864f01261c8cb0d942b063a521a03ec07d010302ac1698001011a4bdc0ce806a80fb02ac01f82d280df013401f406b85a221dc010802d073a0412034c2cd1d39016e0048ce30ebe1cf41aa40298002))) (q (ReplayFast.packedGroup 4 0x11c014801b002e1d642be8051004a1ee40198f81005a005200bc039007e004c0238049000201044398581005e00d40b7801c802700e401f84dd002e00a400d800105a201ac006875b10ee1d6403080211cf251b402c83e1106e126c35680950546004c97a8b3900f10076014801b00c2007404e84be806b066404f81a0805300e40008035007e00a487890ca80531d0c00d887b10ee137401493430a36013c00e403590e600fa00cc019004900ce019839d07363c92019c0a51e9500be00081712c56117a015c7590019005e00b803e8053006c0008062803b019c01d8dea8033052c5b7801900be006a00cc003001700cc055400983aa3eb2002cad317f62b040048a8f06fe02ac0028abc801302ac0048003001601742218a8a8013002400d8a85151e00641069551152900665428a8f00f62af2004c01d003219242f480ab10fe24a42e1860311ca002c5478acf00ba205400b8085157a13740f2885708e200a40db91390152572c0bc8ab1174a256c89088ef141253bcaff8883158e2b243b4928f0eae00bc0044029951e2af40f280ab0016115c55c92b907fa4b7c8938a95034a2524522922312de0b4200cc01d159621fc5478acf12520064055915700ba266400b8953157a015490f8ab1014e2ae200ec0ab0c9e2a3c00e8029156a) (q (ReplayFast.packedGroup 3 0x6c00080ab004601b44af936521de003c008803d007e007c26e887b10e6036c737849b093207b489d93f909e6009c002400980260024055806d0052006c0008a93001a4d9400e400d8002257c0094009800e004c36980170002004c055915d26ca001c02b90ef007a0044369895f0052006c00f942521fe434c90e837b00860f3c2ca8008800f001c0158038800f008400980ab00da000487a90ef26ca257c014801b0072003491b804b002a024400381811e7e3a941668f4a804311ac00986d3000202ac036936512be00a400d8031003b434c00f401780b617fa00ac07100562502009c0ab007e21dc01c803f0026) (ReplayFast.packedGroup 0 0x30016000426f40038006000600380090032002400380130052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37542 : (runProg 6 (evenMask 217) (s37542,get4 s37542 0) p37542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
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
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6409 := (m.poolC false [20, 27] [40] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6571 := (m.poolC false [29, 30] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  intro h16 h48 h64 h78 h81 h86 h88 h92 h93 h112 h118
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37542 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2986,(R Z7589 u92 92),(R u1 Z3 1)⟩,⟨Z767,Z3878,Z767,Z767⟩,⟨Z1419,(R (R Z5410 u48 48) u112 112),Z1419,Z1419⟩,⟨Z2203,(R Z6538 u92 92),Z2203,Z2203⟩⟩,⟨⟨Z172,(R u64 Z3220 64),Z172,Z172⟩,⟨Z998,(R (R Z4708 u48 48) u112 112),Z998,Z998⟩,⟨Z1581,Z5615,Z1581,Z1581⟩,⟨(R u109 Z2360 109),(R Z6842 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z328,Z3489,Z328,Z328⟩,⟨Z1164,(R Z5002 u93 93),Z1164,Z1164⟩,⟨Z1780,(R (R Z5823 u48 48) u112 112),Z1780,Z1780⟩,⟨Z2648,(R Z7095 u88 88),Z2648,Z2648⟩⟩,⟨⟨Z478,Z3672,Z478,Z478⟩,⟨Z1308,(R Z5190 u78 78),Z1308,Z1308⟩,⟨(R u118 Z1988 118),Z6308,(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨Z2817,(R (R Z7424 u88 88) u92 92),Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u107 Z3033 107),(R (R Z7644 u88 88) u92 92),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R u16 Z802 16) u48 48),(R (R Z4032 u48 48) u112 112),(R (R u16 Z802 16) u48 48),(R (R u16 Z802 16) u48 48)⟩,⟨Z1435,(R Z5440 u86 86),Z1435,Z1435⟩,⟨(R u107 Z2230 107),Z6642,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z191,(R u64 Z3275 64),Z191,Z191⟩,⟨(R (R Z1036 u88 88) u92 92),Z4795,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1607,(R (R Z5667 u48 48) u112 112),Z1607,Z1607⟩,⟨(R u49 Z2505 49),(R Z6907 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z349,Z3533,Z349,Z349⟩,⟨Z1193,Z5044,Z1193,Z1193⟩,⟨Z1850,(R (R Z5864 u48 48) u112 112),Z1850,Z1850⟩,⟨Z2669,Z7188,Z2669,Z2669⟩⟩,⟨⟨(R Z510 u78 78),Z3713,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1325,(R Z5264 u93 93),Z1325,Z1325⟩,⟨Z2038,Z6358,Z2038,Z2038⟩,⟨Z2837,Z7454,Z2837,Z2837⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3080,(R Z7689 u92 92),(R u65 Z66 65)⟩,⟨(R (R Z934 u81 81) u86 86),Z4276,(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨Z1523,(R (R (R Z5502 u48 48) u86 86) u112 112),Z1523,Z1523⟩,⟨(R u43 Z2251 43),Z6755,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u65 Z239 65),Z3351,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R Z4863 u48 48) u112 112),(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R (R Z1090 u81 81) u86 86) u93 93)⟩,⟨(R u16 Z1631 16),(R (R (R Z5733 u48 48) u93 93) u112 112),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2530 49),(R Z6961 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3572,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1211,(R (R Z5090 u78 78) u86 86),Z1211,Z1211⟩,⟨Z1883,Z6034,Z1883,Z1883⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z7227 u88 88),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u107 Z558 107),Z3769,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1355 u92 92),(R Z5324 u86 86),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2073 u48 48),Z6414,(R Z2073 u48 48),(R Z2073 u48 48)⟩,⟨Z2872,(R Z7505 u88 88),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u109 Z3139 109),(R Z7741 u92 92),(R u65 Z118 65)⟩,⟨Z980,(R (R Z4604 u48 48) u112 112),Z980,Z980⟩,⟨Z1545,(R (R Z5572 u48 48) u112 112),Z1545,Z1545⟩,⟨(R u109 Z2315 109),Z6809,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z286,Z3434,Z286,Z286⟩,⟨(R Z1120 u54 54),(R (R Z4932 u48 48) u112 112),(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5775,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2588 49),(R Z6999 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3601,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1254,(R Z5135 u78 78),Z1254,Z1254⟩,⟨Z1950,Z6160,Z1950,Z1950⟩,⟨(R u118 (R Z2783 u86 86) 118),Z7398,(R u118 (R Z2783 u86 86) 118),(R u118 (R Z2783 u86 86) 118)⟩⟩,⟨⟨Z618,Z3845,Z618,Z618⟩,⟨Z1397,Z5376,Z1397,Z1397⟩,⟨Z2102,(R Z6466 u88 88),Z2102,Z2102⟩,⟨Z2963,Z7536,Z2963,Z2963⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2990,(R Z7595 u92 92),(R u1 Z14 1)⟩,⟨(R Z775 u80 80),Z3882,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1423,(R Z5418 u86 86),Z1423,Z1423⟩,⟨(R u43 Z2210 43),(R Z6562 u92 92),(R u43 Z2210 43),(R u43 Z2210 43)⟩⟩,⟨⟨Z178,Z3255,Z178,Z178⟩,⟨Z1002,(R Z4754 u78 78),Z1002,Z1002⟩,⟨Z1585,(R (R Z5627 u48 48) u112 112),Z1585,Z1585⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6851,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z332,Z3498,Z332,Z332⟩,⟨Z1170,(R Z5010 u93 93),Z1170,Z1170⟩,⟨(R u43 Z1789 43),(R (R Z5831 u48 48) u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2653,Z7104,Z2653,Z2653⟩⟩,⟨⟨Z485,Z3679,Z485,Z485⟩,⟨Z1312,Z5206,Z1312,Z1312⟩,⟨Z1997,Z6316,Z1997,Z1997⟩,⟨Z2821,(R Z7428 u88 88),Z2821,Z2821⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u107 Z3042 107),(R Z7652 u88 88),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4064 u86 86),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1467,(R Z5451 u86 86),Z1467,Z1467⟩,⟨(R u107 Z2235 107),(R Z6719 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨(R u1 Z200 1),(R u64 (R Z3290 u48 48) 64),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4803 u86 86),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1617,(R (R Z5682 u48 48) u112 112),Z1617,Z1617⟩,⟨(R u113 Z2509 113),(R Z6934 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z353,Z3545,Z353,Z353⟩,⟨(R Z1197 u88 88),(R (R Z5050 u48 48) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1859,(R (R Z5868 u48 48) u112 112),Z1859,Z1859⟩,⟨Z2673,(R Z7192 u92 92),Z2673,Z2673⟩⟩,⟨⟨(R u43 Z522 43),Z3719,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1333,Z5273,Z1333,Z1333⟩,⟨Z2046,Z6368,Z2046,Z2046⟩,⟨(R u64 Z2845 64),Z7459,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3101 u92 92) u128 128),(R Z7695 u92 92),(R u65 Z70 65)⟩,⟨Z954,(R (R Z4328 u86 86) u93 93),Z954,Z954⟩,⟨Z1527,(R (R Z5527 u48 48) u112 112),Z1527,Z1527⟩,⟨(R u107 Z2272 107),(R Z6783 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z256,Z3375,Z256,Z256⟩,⟨Z1096,(R (R Z4884 u48 48) u112 112),Z1096,Z1096⟩,⟨(R u16 Z1637 16),(R (R (R Z5745 u48 48) u93 93) u112 112),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2550 113),(R Z6971 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3578,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1215,(R (R (R Z5110 u48 48) u78 78) u112 112),Z1215,Z1215⟩,⟨Z1887,Z6066,Z1887,Z1887⟩,⟨(R u113 Z2720 113),(R Z7231 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z577 16),Z3795,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1360,Z5330,Z1360,Z1360⟩,⟨Z2081,Z6426,Z2081,Z2081⟩,⟨(R u49 Z2902 49),(R Z7512 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3158,Z7769,(R u65 Z128 65)⟩,⟨(R Z985 u81 81),(R (R Z4656 u48 48) u112 112),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5580 u48 48) u112 112),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 Z2323 109),(R Z6818 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3452,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1151,Z4946,Z1151,Z1151⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5780 u48 48) u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2603 113),Z7004,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3633,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1276,(R (R (R (R Z5143 u48 48) u78 78) u93 93) u112 112),Z1276,Z1276⟩,⟨Z1965,Z6182,Z1965,Z1965⟩,⟨Z2787,Z7405,Z2787,Z2787⟩⟩,⟨⟨(R u109 Z657 109),Z3854,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1404,Z5381,Z1404,Z1404⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6494 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2970,(R Z7569 u88 88),Z2970,Z2970⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2997,Z7600,(R u65 Z21 65)⟩,⟨(R u16 Z780 16),Z3887,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1427,(R (R (R Z5426 u48 48) u86 86) u112 112),Z1427,Z1427⟩,⟨(R u43 Z2218 43),Z6571,(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z182,(R Z3262 u128 128),Z182,Z182⟩,⟨Z1006,(R Z4764 u78 78),Z1006,Z1006⟩,⟨Z1589,(R (R Z5643 u48 48) u112 112),Z1589,Z1589⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6863,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z336,Z3505,Z336,Z336⟩,⟨Z1185,Z5017,Z1185,Z1185⟩,⟨(R u107 Z1815 107),(R (R Z5845 u48 48) u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2661,Z7125,Z2661,Z2661⟩⟩,⟨⟨Z499,Z3684,Z499,Z499⟩,⟨Z1316,(R (R Z5230 u48 48) u112 112),Z1316,Z1316⟩,⟨Z2017,Z6330,Z2017,Z2017⟩,⟨Z2828,(R Z7434 u92 92),Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 Z3053 64),(R Z7657 u88 88),(R u1 Z42 1)⟩,⟨Z905,(R (R Z4103 u48 48) u112 112),Z905,Z905⟩,⟨Z1487,(R (R (R Z5468 u48 48) u86 86) u112 112),Z1487,Z1487⟩,⟨(R u107 Z2239 107),Z6735,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3320,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1051,(R (R Z4821 u48 48) u112 112),Z1051,Z1051⟩,⟨(R Z1621 u93 93),(R (R Z5700 u48 48) u112 112),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2515 113),Z6938,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3555,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1203,(R Z5071 u78 78),Z1203,Z1203⟩,⟨Z1866,Z5978,Z1866,Z1866⟩,⟨Z2677,(R Z7203 u88 88),Z2677,Z2677⟩⟩,⟨⟨(R u107 Z542 107),Z3733,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1341,(R (R Z5298 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2050,(R Z6401 u88 88),Z2050,Z2050⟩,⟨Z2850,(R Z7491 u92 92),Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3105,Z7703,(R u1 Z89 1)⟩,⟨Z960,Z4420,Z960,Z960⟩,⟨Z1532,(R (R Z5546 u48 48) u112 112),Z1532,Z1532⟩,⟨(R Z2294 u112 112),(R Z6794 u88 88),(R Z2294 u112 112),(R Z2294 u112 112)⟩⟩,⟨⟨Z264,Z3403,Z264,Z264⟩,⟨Z1101,(R (R Z4896 u48 48) u112 112),Z1101,Z1101⟩,⟨(R u64 (R u16 Z1644 16) 64),Z5757,(R u64 (R u16 Z1644 16) 64),(R u64 (R u16 Z1644 16) 64)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6975 u88 88),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z383,Z3587,Z383,Z383⟩,⟨Z1219,(R (R Z5116 u78 78) u93 93),Z1219,Z1219⟩,⟨(R u45 Z1892 45),Z6118,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u118 Z2763 118),(R Z7248 u92 92),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z593,Z3823,Z593,Z593⟩,⟨Z1368,Z5336,Z1368,Z1368⟩,⟨Z2088,Z6440,Z2088,Z2088⟩,⟨Z2942,(R Z7522 u92 92),Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z158,Z3191,Z7777,Z158⟩,⟨Z990,(R (R Z4695 u48 48) u112 112),Z990,Z990⟩,⟨Z1572,Z5597,Z1572,Z1572⟩,⟨(R u109 Z2327 109),(R Z6822 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z308,Z3458,Z308,Z308⟩,⟨Z1155,(R (R (R Z4961 u48 48) u86 86) u112 112),Z1155,Z1155⟩,⟨Z1754,Z5785,Z1754,Z1754⟩,⟨(R u113 Z2613 113),(R Z7041 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3653,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1290,(R (R (R Z5160 u48 48) u78 78) u112 112),Z1290,Z1290⟩,⟨(R Z1969 u54 54),Z6222,(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨Z2801,Z7412,Z2801,Z2801⟩⟩,⟨⟨(R u16 Z685 16),Z3861,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R Z1410 u92 92),(R (R Z5398 u48 48) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2155,Z6499,Z2155,Z2155⟩,⟨Z2975,(R Z7573 u88 88),Z2975,Z2975⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u43 Z3018 43),(R Z7634 u88 88),(R u65 Z27 65)⟩,⟨(R u16 Z788 16),(R Z3980 u78 78),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1431,(R (R Z5432 u86 86) u93 93),Z1431,Z1431⟩,⟨(R u107 Z2226 107),Z6584,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z187,(R u64 Z3268 64),Z187,Z187⟩,⟨Z1018,Z4787,Z1018,Z1018⟩,⟨Z1603,(R (R (R Z5658 u48 48) u93 93) u112 112),Z1603,Z1603⟩,⟨(R u49 Z2495 49),(R Z6889 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z345,Z3521,Z345,Z345⟩,⟨Z1189,Z5026,Z1189,Z1189⟩,⟨(R u107 Z1828 107),(R (R Z5855 u48 48) u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2665,Z7138,Z2665,Z2665⟩⟩,⟨⟨(R Z506 u78 78),Z3707,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1321,(R (R Z5253 u48 48) u112 112),Z1321,Z1321⟩,⟨Z2025,Z6344,Z2025,Z2025⟩,⟨Z2833,(R Z7447 u92 92),Z2833,Z2833⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3067,(R Z7668 u88 88),(R u65 Z62 65)⟩,⟨(R (R Z930 u81 81) u86 86),(R (R (R Z4172 u48 48) u78 78) u112 112),(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,⟨Z1519,(R (R (R Z5494 u48 48) u86 86) u112 112),Z1519,Z1519⟩,⟨(R u43 Z2244 43),Z6743,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u65 Z231 65),Z3326,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1064,(R (R Z4844 u48 48) u112 112),Z1064,Z1064⟩,⟨Z1625,(R Z5713 u93 93),Z1625,Z1625⟩,⟨Z2522,(R Z6949 u92 92),Z2522,Z2522⟩⟩,⟨⟨Z363,Z3564,Z363,Z363⟩,⟨Z1207,(R Z5082 u78 78),Z1207,Z1207⟩,⟨Z1876,Z5996,Z1876,Z1876⟩,⟨Z2681,(R Z7217 u92 92),Z2681,Z2681⟩⟩,⟨⟨(R u107 Z551 107),Z3756,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1351,(R (R Z5306 u48 48) u112 112),Z1351,Z1351⟩,⟨Z2056,Z6406,Z2056,Z2056⟩,⟨(R u64 Z2860 64),Z7498,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩⟩,⟨⟨⟨Z113,(R u45 Z3124 45),(R Z7735 u92 92),Z113⟩,⟨Z970,(R (R Z4496 u48 48) u112 112),Z970,Z970⟩,⟨Z1538,(R (R Z5554 u48 48) u112 112),Z1538,Z1538⟩,⟨(R u45 Z2309 45),Z6800,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z269,Z3417,Z269,Z269⟩,⟨Z1109,(R Z4908 u78 78),Z1109,Z1109⟩,⟨(R (R (R Z1674 u80 80) u92 92) u128 128),Z5768,(R (R (R Z1674 u80 80) u92 92) u128 128),(R (R (R Z1674 u80 80) u92 92) u128 128)⟩,⟨(R u113 Z2558 113),Z6990,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3594,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1223,(R Z5128 u78 78),Z1223,Z1223⟩,⟨(R u109 Z1930 109),(R Z6130 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u118 Z2774 118),Z7258,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3829,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1382,(R (R Z5358 u48 48) u112 112),Z1382,Z1382⟩,⟨(R Z2097 u112 112),(R (R Z6456 u88 88) u92 92),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2958,Z7531,Z2958,Z2958⟩⟩⟩,⟨⟨⟨Z162,Z3203,Z7784,Z162⟩,⟨Z994,(R (R Z4700 u48 48) u112 112),Z994,Z994⟩,⟨Z1576,Z5611,Z1576,Z1576⟩,⟨(R u45 Z2336 45),Z6833,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z318,Z3464,Z318,Z318⟩,⟨Z1159,(R (R Z4986 u48 48) u112 112),Z1159,Z1159⟩,⟨Z1772,(R (R Z5807 u48 48) u112 112),Z1772,Z1772⟩,⟨Z2626,Z7082,Z2626,Z2626⟩⟩,⟨⟨Z459,Z3663,Z459,Z459⟩,⟨(R Z1304 u81 81),(R (R (R Z5183 u48 48) u78 78) u112 112),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u118 Z1981 118),Z6300,(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨Z2809,Z7417,Z2809,Z2809⟩⟩,⟨⟨(R u16 Z729 16),Z3874,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1415,Z5405,Z1415,Z1415⟩,⟨Z2177,Z6526,Z2177,Z2177⟩,⟨Z2982,Z7579,Z2982,Z2982⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2987,(R Z7590 u92 92),(R u1 Z8 1)⟩,⟨(R Z772 u80 80),Z3879,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1420,(R (R Z5411 u48 48) u112 112),Z1420,Z1420⟩,⟨Z2204,(R Z6542 u92 92),Z2204,Z2204⟩⟩,⟨⟨Z173,Z3237,Z173,Z173⟩,⟨Z999,Z4716,Z999,Z999⟩,⟨Z1582,Z5616,Z1582,Z1582⟩,⟨(R u109 Z2361 109),(R Z6843 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z329,Z3493,Z329,Z329⟩,⟨Z1166,(R Z5006 u93 93),Z1166,Z1166⟩,⟨Z1781,(R (R Z5828 u48 48) u112 112),Z1781,Z1781⟩,⟨Z2650,(R Z7097 u92 92),Z2650,Z2650⟩⟩,⟨⟨Z480,Z3674,Z480,Z480⟩,⟨Z1309,Z5194,Z1309,Z1309⟩,⟨(R u118 Z1989 118),(R Z6310 u92 92),(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨Z2818,(R Z7425 u88 88),Z2818,Z2818⟩⟩⟩,⟨⟨⟨Z35,(R u107 Z3035 107),(R (R Z7646 u88 88) u92 92),Z35⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4052 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1436,(R (R Z5443 u86 86) u93 93),Z1436,Z1436⟩,⟨(R u107 Z2232 107),Z6664,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z192,(R u64 Z3277 64),Z192,Z192⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4799 u86 86),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1608,Z5669,Z1608,Z1608⟩,⟨(R u113 Z2506 113),Z6908,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z350,Z3540,Z350,Z350⟩,⟨Z1194,(R (R Z5047 u48 48) u112 112),Z1194,Z1194⟩,⟨Z1853,(R (R Z5865 u48 48) u112 112),Z1853,Z1853⟩,⟨Z2670,Z7189,Z2670,Z2670⟩⟩,⟨⟨(R Z511 u78 78),Z3715,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1327,(R Z5265 u93 93),Z1327,Z1327⟩,⟨Z2041,(R Z6362 u92 92),Z2041,Z2041⟩,⟨Z2838,Z7455,Z2838,Z2838⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3092,(R Z7691 u92 92),(R u65 Z67 65)⟩,⟨Z936,Z4280,Z936,Z936⟩,⟨Z1524,(R Z5510 u93 93),Z1524,Z1524⟩,⟨(R u43 Z2252 43),Z6758,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z244,Z3357,Z244,Z244⟩,⟨(R (R Z1091 u81 81) u86 86),Z4864,(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨(R u16 Z1633 16),(R (R (R Z5738 u48 48) u93 93) u112 112),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2531 49),Z6962,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3574,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1212,(R (R (R (R Z5097 u48 48) u78 78) u86 86) u112 112),Z1212,Z1212⟩,⟨Z1884,Z6044,Z1884,Z1884⟩,⟨(R u118 (R u113 Z2714 113) 118),(R (R Z7228 u88 88) u92 92),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z559,Z3773,Z559,Z559⟩,⟨(R Z1356 u92 92),Z5327,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2076,Z6416,Z2076,Z2076⟩,⟨(R u118 Z2878 118),(R Z7506 u88 88),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u109 Z3143 109),(R Z7745 u92 92),(R u65 Z125 65)⟩,⟨Z982,Z4608,Z982,Z982⟩,⟨Z1558,(R (R Z5577 u48 48) u112 112),Z1558,Z1558⟩,⟨(R u109 Z2316 109),Z6810,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3436,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1148,Z4938,Z1148,Z1148⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5776,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2590 49),Z7001,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z406,Z3613,Z406,Z406⟩,⟨Z1255,(R Z5136 u78 78),Z1255,Z1255⟩,⟨Z1956,Z6162,Z1956,Z1956⟩,⟨(R u118 (R Z2784 u86 86) 118),(R Z7399 u88 88),(R u118 (R Z2784 u86 86) 118),(R u118 (R Z2784 u86 86) 118)⟩⟩,⟨⟨(R u45 Z622 45),Z3847,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1398,(R (R Z5377 u48 48) u112 112),Z1398,Z1398⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6470 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2965,Z7552,Z2965,Z2965⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2991,Z7597,(R u1 Z18 1)⟩,⟨Z776,Z3883,Z776,Z776⟩,⟨Z1424,(R Z5419 u86 86),Z1424,Z1424⟩,⟨(R u43 Z2213 43),(R Z6564 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z179,(R Z3258 u128 128),Z179,Z179⟩,⟨Z1003,(R (R Z4757 u78 78) u93 93),Z1003,Z1003⟩,⟨Z1586,(R (R Z5633 u48 48) u112 112),Z1586,Z1586⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6853,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z333,Z3500,Z333,Z333⟩,⟨Z1172,Z5012,Z1172,Z1172⟩,⟨(R u43 Z1792 43),(R (R Z5838 u48 48) u112 112),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2654,(R Z7109 u88 88),Z2654,Z2654⟩⟩,⟨⟨Z488,Z3680,Z488,Z488⟩,⟨Z1313,(R Z5208 u86 86),Z1313,Z1313⟩,⟨Z1999,Z6318,Z1999,Z1999⟩,⟨Z2822,(R Z7429 u88 88),Z2822,Z2822⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u107 Z3044 107),(R Z7653 u88 88),(R u1 Z39 1)⟩,⟨Z883,Z4076,Z883,Z883⟩,⟨Z1468,(R Z5453 u86 86),Z1468,Z1468⟩,⟨(R u107 Z2236 107),(R Z6721 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨(R u1 Z201 1),Z3317,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1042,(R (R (R Z4808 u48 48) u86 86) u112 112),Z1042,Z1042⟩,⟨Z1618,(R (R Z5693 u48 48) u112 112),Z1618,Z1618⟩,⟨(R u113 Z2511 113),Z6935,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3546,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1198 u88 88),(R Z5063 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1861,Z5903,Z1861,Z1861⟩,⟨Z2674,Z7193,Z2674,Z2674⟩⟩,⟨⟨(R u43 Z528 43),Z3721,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1338,(R (R Z5280 u48 48) u112 112),Z1338,Z1338⟩,⟨Z2047,Z6370,Z2047,Z2047⟩,⟨Z2847,Z7477,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3102 u92 92),Z7697,(R u65 Z71 65)⟩,⟨Z957,(R (R (R Z4352 u48 48) u86 86) u112 112),Z957,Z957⟩,⟨Z1528,Z5529,Z1528,Z1528⟩,⟨(R u107 Z2276 107),Z6784,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z261,Z3378,Z261,Z261⟩,⟨Z1097,(R (R Z4889 u48 48) u112 112),Z1097,Z1097⟩,⟨(R u16 Z1639 16),(R (R (R Z5746 u48 48) u93 93) u112 112),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2551 113),(R (R Z6972 u88 88) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z372,Z3581,Z372,Z372⟩,⟨Z1216,(R Z5111 u78 78),Z1216,Z1216⟩,⟨Z1888,Z6068,Z1888,Z1888⟩,⟨(R u113 Z2725 113),(R Z7236 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z579,Z3799,Z579,Z579⟩,⟨Z1361,Z5331,Z1361,Z1361⟩,⟨Z2082,Z6428,Z2082,Z2082⟩,⟨(R u113 Z2928 113),Z7513,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u64 Z3171 64),Z7770,(R u65 Z130 65)⟩,⟨(R Z986 u81 81),(R (R Z4676 u48 48) u112 112),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),Z5583,(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u109 Z2324 109),(R (R Z6819 u88 88) u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3454,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1152,(R (R Z4947 u48 48) u112 112),Z1152,Z1152⟩,⟨Z1731,(R (R Z5781 u48 48) u112 112),Z1731,Z1731⟩,⟨(R u113 Z2604 113),Z7006,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z429,Z3637,Z429,Z429⟩,⟨Z1278,(R (R Z5145 u78 78) u93 93),Z1278,Z1278⟩,⟨(R Z1966 u54 54),(R Z6186 u88 88),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨Z2795,Z7406,Z2795,Z2795⟩⟩,⟨⟨(R u109 Z659 109),Z3858,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1407 u92 92),(R (R Z5385 u48 48) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6496 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2971,(R Z7570 u88 88),Z2971,Z2971⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2999,Z7602,(R u65 Z23 65)⟩,⟨(R u16 Z782 16),Z3889,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1428,(R Z5427 u86 86),Z1428,Z1428⟩,⟨(R u43 Z2223 43),Z6578,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z184,Z3263,Z184,Z184⟩,⟨Z1007,Z4774,Z1007,Z1007⟩,⟨Z1590,(R (R Z5644 u48 48) u112 112),Z1590,Z1590⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6869,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z340,Z3506,Z340,Z340⟩,⟨Z1186,Z5018,Z1186,Z1186⟩,⟨(R u107 Z1818 107),(R (R Z5846 u48 48) u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2662,(R Z7132 u92 92),Z2662,Z2662⟩⟩,⟨⟨Z500,Z3686,Z500,Z500⟩,⟨Z1317,Z5231,Z1317,Z1317⟩,⟨Z2018,Z6332,Z2018,Z2018⟩,⟨Z2829,Z7435,Z2829,Z2829⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3056,(R Z7658 u88 88),(R u1 Z43 1)⟩,⟨Z907,(R (R Z4104 u48 48) u112 112),Z907,Z907⟩,⟨Z1488,(R (R (R Z5476 u48 48) u86 86) u112 112),Z1488,Z1488⟩,⟨(R u107 Z2240 107),(R Z6736 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3322,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1056,Z4822,Z1056,Z1056⟩,⟨(R Z1622 u93 93),(R (R Z5701 u48 48) u112 112),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u113 Z2516 113),Z6941,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z359,Z3557,Z359,Z359⟩,⟨Z1204,(R Z5074 u78 78),Z1204,Z1204⟩,⟨Z1870,(R Z5984 u88 88),Z1870,Z1870⟩,⟨Z2678,Z7206,Z2678,Z2678⟩⟩,⟨⟨(R u107 Z545 107),Z3735,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1342,(R (R Z5303 u48 48) u112 112),Z1342,Z1342⟩,⟨Z2052,(R Z6402 u88 88),Z2052,Z2052⟩,⟨(R u64 Z2857 64),Z7492,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u45 Z3108 45),Z7725,(R u1 Z91 1)⟩,⟨Z967,Z4448,Z967,Z967⟩,⟨Z1533,Z5547,Z1533,Z1533⟩,⟨(R u45 Z2299 45),(R Z6796 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z265,Z3405,Z265,Z265⟩,⟨Z1103,(R (R Z4897 u48 48) u112 112),Z1103,Z1103⟩,⟨(R u64 (R u16 Z1645 16) 64),Z5758,(R u64 (R u16 Z1645 16) 64),(R u64 (R u16 Z1645 16) 64)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6977 u88 88),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z386,Z3589,Z386,Z386⟩,⟨Z1220,(R Z5117 u78 78),Z1220,Z1220⟩,⟨Z1913,Z6120,Z1913,Z1913⟩,⟨(R u118 Z2768 118),(R Z7251 u92 92),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z606,Z3825,Z606,Z606⟩,⟨Z1369,Z5339,Z1369,Z1369⟩,⟨Z2091,Z6442,Z2091,Z2091⟩,⟨Z2946,(R Z7523 u92 92),Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z159,(R u118 Z3193 118),Z7779,Z159⟩,⟨Z991,(R (R Z4696 u48 48) u112 112),Z991,Z991⟩,⟨Z1573,(R (R (R Z5603 u48 48) u93 93) u112 112),Z1573,Z1573⟩,⟨(R u109 Z2328 109),(R Z6823 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z309,Z3460,Z309,Z309⟩,⟨Z1156,(R (R Z4974 u48 48) u112 112),Z1156,Z1156⟩,⟨Z1755,Z5786,Z1755,Z1755⟩,⟨(R u113 Z2614 113),Z7044,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3654,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1296,(R (R (R Z5167 u48 48) u78 78) u112 112),Z1296,Z1296⟩,⟨(R u118 Z1972 118),Z6294,(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨Z2802,(R Z7413 u92 92),Z2802,Z2802⟩⟩,⟨⟨Z688,Z3866,Z688,Z688⟩,⟨(R Z1411 u92 92),Z5402,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2169,Z6502,Z2169,Z2169⟩,⟨Z2976,(R Z7575 u88 88),Z2976,Z2976⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u43 Z3019 43),(R Z7635 u88 88),(R u65 Z28 65)⟩,⟨(R u16 Z789 16),Z3988,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1432,(R Z5433 u86 86),Z1432,Z1432⟩,⟨(R u107 Z2227 107),Z6590,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z188,(R u64 Z3269 64),Z188,Z188⟩,⟨Z1019,Z4789,Z1019,Z1019⟩,⟨Z1604,(R Z5660 u93 93),Z1604,Z1604⟩,⟨(R u49 Z2496 49),Z6892,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z346,Z3527,Z346,Z346⟩,⟨Z1190,(R (R Z5031 u48 48) u112 112),Z1190,Z1190⟩,⟨Z1833,(R (R Z5856 u48 48) u112 112),Z1833,Z1833⟩,⟨Z2666,Z7139,Z2666,Z2666⟩⟩,⟨⟨(R Z507 u78 78),Z3708,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1322,Z5257,Z1322,Z1322⟩,⟨Z2026,Z6350,Z2026,Z2026⟩,⟨Z2834,(R Z7448 u92 92),Z2834,Z2834⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3068,(R Z7673 u88 88),(R u65 Z63 65)⟩,⟨(R (R Z931 u81 81) u86 86),(R Z4176 u78 78),(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,⟨Z1520,(R (R (R Z5499 u48 48) u86 86) u112 112),Z1520,Z1520⟩,⟨(R u43 Z2245 43),Z6749,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨(R u65 Z232 65),Z3328,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1065,Z4846,Z1065,Z1065⟩,⟨Z1627,(R Z5715 u93 93),Z1627,Z1627⟩,⟨(R u49 Z2524 49),Z6950,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3566,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1208,(R (R (R Z5083 u48 48) u78 78) u112 112),Z1208,Z1208⟩,⟨Z1877,Z6006,Z1877,Z1877⟩,⟨(R u49 Z2694 49),Z7218,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3763,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1352,Z5309,Z1352,Z1352⟩,⟨Z2061,(R Z6409 u92 92),Z2061,Z2061⟩,⟨(R Z2863 u54 54),(R Z7501 u88 88),(R Z2863 u54 54),(R Z2863 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u45 Z3125 45),(R Z7736 u92 92),(R u65 Z115 65)⟩,⟨Z971,(R (R (R Z4536 u48 48) u93 93) u112 112),Z971,Z971⟩,⟨Z1539,(R (R Z5561 u48 48) u112 112),Z1539,Z1539⟩,⟨(R u45 Z2311 45),Z6801,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z270,Z3418,Z270,Z270⟩,⟨Z1112,(R (R Z4910 u78 78) u93 93),Z1112,Z1112⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R Z5769 u48 48) u112 112),(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,⟨Z2575,(R Z6992 u92 92),Z2575,Z2575⟩⟩,⟨⟨(R Z402 u88 88),Z3595,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1224,(R Z5129 u78 78),Z1224,Z1224⟩,⟨(R u109 Z1931 109),Z6136,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u118 Z2777 118),Z7260,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R Z615 u92 92),Z3830,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1383,(R (R (R Z5368 u48 48) u93 93) u112 112),Z1383,Z1383⟩,⟨(R Z2099 u112 112),(R Z6458 u88 88),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2959,Z7532,Z2959,Z2959⟩⟩⟩,⟨⟨⟨Z164,(R u118 Z3204 118),Z7788,Z164⟩,⟨Z995,(R (R Z4704 u48 48) u112 112),Z995,Z995⟩,⟨Z1577,(R (R Z5612 u48 48) u112 112),Z1577,Z1577⟩,⟨(R u45 Z2337 45),(R Z6839 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z319,Z3465,Z319,Z319⟩,⟨Z1160,Z4988,Z1160,Z1160⟩,⟨Z1775,(R (R Z5808 u48 48) u112 112),Z1775,Z1775⟩,⟨Z2628,(R Z7083 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z471,Z3665,Z471,Z471⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R (R Z5184 u48 48) u78 78) u112 112),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z1982,(R Z6302 u88 88),Z1982,Z1982⟩,⟨Z2813,Z7418,Z2813,Z2813⟩⟩,⟨⟨(R u16 Z732 16),Z3875,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1416,Z5407,Z1416,Z1416⟩,⟨Z2178,Z6528,Z2178,Z2178⟩,⟨Z2983,Z7585,Z2983,Z2983⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2988,(R Z7592 u92 92),(R u1 Z9 1)⟩,⟨(R Z773 u80 80),Z3880,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1421,Z5412,Z1421,Z1421⟩,⟨Z2205,(R Z6550 u92 92),Z2205,Z2205⟩⟩,⟨⟨Z175,Z3250,Z175,Z175⟩,⟨Z1000,(R (R Z4746 u48 48) u112 112),Z1000,Z1000⟩,⟨Z1583,(R (R Z5620 u48 48) u112 112),Z1583,Z1583⟩,⟨(R u109 Z2363 109),Z6849,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z330,Z3495,Z330,Z330⟩,⟨Z1167,(R (R (R Z5007 u48 48) u93 93) u112 112),Z1167,Z1167⟩,⟨Z1782,(R (R Z5829 u48 48) u112 112),Z1782,Z1782⟩,⟨Z2651,Z7098,Z2651,Z2651⟩⟩,⟨⟨Z483,Z3675,Z483,Z483⟩,⟨Z1310,Z5201,Z1310,Z1310⟩,⟨Z1991,(R Z6312 u92 92),Z1991,Z1991⟩,⟨Z2819,(R Z7426 u88 88),Z2819,Z2819⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u107 Z3037 107),(R (R Z7647 u88 88) u92 92),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4056,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1437,(R (R (R Z5449 u48 48) u86 86) u112 112),Z1437,Z1437⟩,⟨(R u107 Z2233 107),Z6702,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z193,(R u64 Z3279 64),Z193,Z193⟩,⟨(R Z1038 u88 88),(R Z4800 u86 86),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1615,Z5670,Z1615,Z1615⟩,⟨(R u113 Z2507 113),Z6915,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z351,Z3542,Z351,Z351⟩,⟨(R Z1195 u88 88),(R (R Z5048 u48 48) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1856,(R (R Z5866 u48 48) u112 112),Z1856,Z1856⟩,⟨Z2671,(R Z7190 u88 88),Z2671,Z2671⟩⟩,⟨⟨Z512,Z3716,Z512,Z512⟩,⟨Z1328,(R Z5267 u93 93),Z1328,Z1328⟩,⟨Z2043,(R Z6364 u92 92),Z2043,Z2043⟩,⟨Z2839,Z7456,Z2839,Z2839⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3099 u128 128),(R Z7692 u92 92),(R u65 Z68 65)⟩,⟨Z941,(R (R Z4296 u48 48) u112 112),Z941,Z941⟩,⟨Z1525,(R (R Z5516 u48 48) u112 112),Z1525,Z1525⟩,⟨(R u107 Z2270 107),Z6779,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z247,Z3372,Z247,Z247⟩,⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R Z4871 u48 48) u112 112),(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨(R u64 Z1634 64),(R (R (R Z5743 u48 48) u93 93) u112 112),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2532 49),Z6963,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z369,Z3575,Z369,Z369⟩,⟨Z1213,(R (R Z5099 u78 78) u86 86),Z1213,Z1213⟩,⟨Z1885,Z6050,Z1885,Z1885⟩,⟨(R u113 Z2718 113),(R Z7229 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z565,Z3793,Z565,Z565⟩,⟨(R Z1357 u92 92),Z5328,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2078,Z6418,Z2078,Z2078⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z7507 u88 88),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u109 Z3145 109),(R Z7754 u92 92),(R u65 Z126 65)⟩,⟨(R Z983 u81 81),(R (R Z4632 u48 48) u112 112),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R Z5578 u48 48) u112 112),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u109 Z2317 109),Z6812,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3437,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1149,Z4939,Z1149,Z1149⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5777,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2591 49),Z7002,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3620,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1266,(R (R Z5138 u78 78) u93 93),Z1266,Z1266⟩,⟨Z1961,Z6174,Z1961,Z1961⟩,⟨(R u118 (R Z2785 u86 86) 118),(R Z7401 u92 92),(R u118 (R Z2785 u86 86) 118),(R u118 (R Z2785 u86 86) 118)⟩⟩,⟨⟨(R u45 Z628 45),Z3848,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1399,Z5378,Z1399,Z1399⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6476 u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2966,(R Z7567 u88 88),Z2966,Z2966⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2994,Z7598,(R u65 Z19 65)⟩,⟨(R u16 Z778 16),Z3884,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1425,(R (R Z5420 u86 86) u93 93),Z1425,Z1425⟩,⟨(R u43 Z2214 43),Z6569,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z180,(R Z3260 u128 128),Z180,Z180⟩,⟨Z1004,(R Z4758 u78 78),Z1004,Z1004⟩,⟨Z1587,(R (R Z5638 u48 48) u112 112),Z1587,Z1587⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6857,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z334,Z3501,Z334,Z334⟩,⟨Z1173,Z5015,Z1173,Z1173⟩,⟨(R u43 Z1793 43),(R (R Z5843 u48 48) u112 112),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2659,(R Z7113 u88 88),Z2659,Z2659⟩⟩,⟨⟨Z489,Z3682,Z489,Z489⟩,⟨Z1314,(R Z5210 u86 86),Z1314,Z1314⟩,⟨Z2006,Z6322,Z2006,Z2006⟩,⟨Z2823,(R Z7431 u88 88),Z2823,Z2823⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u107 Z3045 107),(R Z7654 u88 88),(R u1 Z40 1)⟩,⟨Z894,Z4084,Z894,Z894⟩,⟨Z1471,(R (R (R (R Z5459 u48 48) u86 86) u93 93) u112 112),Z1471,Z1471⟩,⟨(R u107 Z2237 107),Z6722,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3318,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1044,(R Z4809 u86 86),Z1044,Z1044⟩,⟨(R Z1619 u93 93),(R (R Z5698 u48 48) u112 112),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u113 Z2512 113),(R Z6936 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z356,Z3547,Z356,Z356⟩,⟨(R Z1199 u88 88),(R (R (R Z5068 u48 48) u78 78) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1862,Z5970,Z1862,Z1862⟩,⟨Z2675,Z7196,Z2675,Z2675⟩⟩,⟨⟨(R u43 Z531 43),Z3722,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1339,(R (R Z5287 u48 48) u112 112),Z1339,Z1339⟩,⟨Z2048,Z6382,Z2048,Z2048⟩,⟨(R u64 Z2848 64),Z7481,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩,⟨⟨⟨Z87,(R (R Z3103 u92 92) u128 128),Z7699,Z87⟩,⟨Z958,(R Z4380 u93 93),Z958,Z958⟩,⟨Z1529,(R (R (R Z5537 u48 48) u93 93) u112 112),Z1529,Z1529⟩,⟨(R u107 Z2277 107),Z6788,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z262,Z3384,Z262,Z262⟩,⟨Z1098,(R (R Z4894 u48 48) u112 112),Z1098,Z1098⟩,⟨(R u16 Z1642 16),(R Z5749 u93 93),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2552 113),(R Z6973 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3585,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1217,(R Z5113 u78 78),Z1217,Z1217⟩,⟨Z1889,Z6110,Z1889,Z1889⟩,⟨(R u113 Z2726 113),(R Z7238 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 Z582 16),Z3800,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1362,Z5333,Z1362,Z1362⟩,⟨Z2085,Z6430,Z2085,Z2085⟩,⟨(R u113 Z2934 113),Z7514,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z139,(R Z3183 u54 54),Z7773,Z139⟩,⟨(R Z988 u81 81),Z4680,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R Z5593 u48 48) u112 112),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u109 Z2325 109),(R Z6820 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3455,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1153,(R Z4953 u86 86),Z1153,Z1153⟩,⟨Z1742,(R (R Z5782 u48 48) u112 112),Z1742,Z1742⟩,⟨(R u113 Z2605 113),Z7007,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3639,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1283,(R (R Z5146 u78 78) u93 93),Z1283,Z1283⟩,⟨(R Z1967 u54 54),(R Z6194 u92 92),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨Z2796,Z7409,Z2796,Z2796⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z3859,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1408 u92 92),Z5391,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6497,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2972,(R Z7571 u88 88),Z2972,Z2972⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u43 Z3005 43),Z7625,(R u65 Z24 65)⟩,⟨(R u16 Z783 16),Z3891,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1429,(R Z5428 u86 86),Z1429,Z1429⟩,⟨(R u43 Z2224 43),Z6580,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z185,(R u64 Z3265 64),Z185,Z185⟩,⟨Z1008,(R (R Z4779 u48 48) u112 112),Z1008,Z1008⟩,⟨Z1591,(R (R Z5645 u48 48) u112 112),Z1591,Z1591⟩,⟨(R u49 Z2490 49),Z6871,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z341,Z3517,Z341,Z341⟩,⟨Z1187,Z5019,Z1187,Z1187⟩,⟨(R u107 Z1819 107),(R (R Z5853 u48 48) u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2663,(R Z7134 u92 92),Z2663,Z2663⟩⟩,⟨⟨Z501,Z3688,Z501,Z501⟩,⟨Z1318,(R (R Z5242 u48 48) u112 112),Z1318,Z1318⟩,⟨Z2020,Z6338,Z2020,Z2020⟩,⟨Z2830,Z7442,Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 Z3063 64),(R Z7662 u88 88),(R u1 Z44 1)⟩,⟨Z923,Z4120,Z923,Z923⟩,⟨Z1489,(R (R (R Z5483 u48 48) u86 86) u112 112),Z1489,Z1489⟩,⟨(R u107 Z2241 107),Z6739,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u65 Z226 65),Z3324,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1057,(R (R Z4833 u48 48) u112 112),Z1057,Z1057⟩,⟨Z1623,(R Z5708 u93 93),Z1623,Z1623⟩,⟨(R u113 Z2518 113),Z6944,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z360,Z3559,Z360,Z360⟩,⟨Z1205,(R Z5076 u78 78),Z1205,Z1205⟩,⟨Z1873,(R Z5990 u92 92),Z1873,Z1873⟩,⟨Z2679,(R Z7215 u88 88),Z2679,Z2679⟩⟩,⟨⟨(R u107 Z547 107),Z3737,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1343,(R (R Z5304 u48 48) u112 112),Z1343,Z1343⟩,⟨Z2053,(R Z6403 u88 88),Z2053,Z2053⟩,⟨(R u64 Z2858 64),Z7493,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u45 Z3115 45),(R Z7733 u92 92),(R u1 Z92 1)⟩,⟨Z968,(R (R Z4452 u48 48) u112 112),Z968,Z968⟩,⟨Z1535,Z5549,Z1535,Z1535⟩,⟨(R u45 Z2300 45),Z6797,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z267,Z3412,Z267,Z267⟩,⟨Z1106,(R Z4905 u78 78),Z1106,Z1106⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R Z5763 u48 48) u112 112),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2556 113),(R Z6980 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z392,Z3591,Z392,Z392⟩,⟨Z1221,(R (R (R Z5122 u48 48) u78 78) u112 112),Z1221,Z1221⟩,⟨(R u109 Z1918 109),(R Z6124 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u118 Z2771 118),(R Z7255 u92 92),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3826,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1371,(R (R Z5347 u48 48) u112 112),Z1371,Z1371⟩,⟨Z2094,(R Z6450 u88 88),Z2094,Z2094⟩,⟨Z2952,(R Z7525 u92 92),Z2952,Z2952⟩⟩⟩,⟨⟨⟨Z160,(R u118 Z3201 118),Z7780,Z160⟩,⟨Z992,(R (R Z4697 u48 48) u112 112),Z992,Z992⟩,⟨Z1574,(R Z5605 u93 93),Z1574,Z1574⟩,⟨(R u45 Z2334 45),(R Z6824 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z310,Z3462,Z310,Z310⟩,⟨Z1157,Z4982,Z1157,Z1157⟩,⟨Z1756,Z5787,Z1756,Z1756⟩,⟨(R u113 Z2616 113),(R Z7070 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3656,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1301 u81 81) u93 93),(R (R (R Z5173 u48 48) u78 78) u112 112),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨(R u118 Z1975 118),Z6296,(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨Z2804,Z7414,Z2804,Z2804⟩⟩,⟨⟨Z696,Z3868,Z696,Z696⟩,⟨Z1412,(R (R Z5403 u48 48) u112 112),Z1412,Z1412⟩,⟨Z2175,Z6511,Z2175,Z2175⟩,⟨Z2978,(R Z7576 u88 88),Z2978,Z2978⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u107 Z3028 107),(R Z7641 u88 88),(R u65 Z30 65)⟩,⟨(R u16 Z791 16),Z4012,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1433,(R (R (R Z5438 u48 48) u86 86) u112 112),Z1433,Z1433⟩,⟨(R u107 Z2228 107),Z6592,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z189,(R u64 Z3271 64),Z189,Z189⟩,⟨Z1025,Z4790,Z1025,Z1025⟩,⟨Z1605,(R Z5662 u93 93),Z1605,Z1605⟩,⟨(R u49 Z2497 49),Z6902,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z347,Z3528,Z347,Z347⟩,⟨Z1191,(R (R Z5037 u48 48) u112 112),Z1191,Z1191⟩,⟨Z1837,Z5862,Z1837,Z1837⟩,⟨Z2667,Z7140,Z2667,Z2667⟩⟩,⟨⟨(R Z508 u78 78),Z3710,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1323,(R Z5262 u93 93),Z1323,Z1323⟩,⟨Z2032,Z6352,Z2032,Z2032⟩,⟨Z2835,(R Z7451 u92 92),Z2835,Z2835⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u64 Z3070 64),(R Z7680 u88 88),(R u65 Z64 65)⟩,⟨(R (R Z932 u81 81) u86 86),(R Z4184 u78 78),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨Z1521,(R (R (R Z5500 u48 48) u86 86) u112 112),Z1521,Z1521⟩,⟨(R u43 Z2246 43),Z6751,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u65 Z233 65),Z3337,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1084,(R (R (R Z4854 u48 48) u93 93) u112 112),Z1084,Z1084⟩,⟨(R u16 Z1628 16),(R Z5716 u93 93),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2525 49),(R Z6959 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z365,Z3569,Z365,Z365⟩,⟨Z1209,(R Z5084 u78 78),Z1209,Z1209⟩,⟨Z1879,Z6008,Z1879,Z1879⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7224,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R u107 Z556 107),Z3765,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1353,(R Z5321 u86 86),Z1353,Z1353⟩,⟨Z2065,(R Z6410 u92 92),Z2065,Z2065⟩,⟨(R u118 Z2867 118),(R (R Z7502 u88 88) u92 92),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u109 Z3134 109),(R Z7738 u92 92),(R u65 Z116 65)⟩,⟨Z972,(R (R Z4572 u48 48) u112 112),Z972,Z972⟩,⟨Z1540,(R (R Z5567 u48 48) u112 112),Z1540,Z1540⟩,⟨(R u45 Z2312 45),(R Z6806 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z272,Z3432,Z272,Z272⟩,⟨(R Z1117 u54 54),(R (R (R Z4916 u48 48) u78 78) u112 112),(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128),Z5770,(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128),(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2576 49),(R Z6994 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3596,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1226,(R Z5132 u78 78),Z1226,Z1226⟩,⟨Z1939,Z6148,Z1939,Z1939⟩,⟨(R u118 Z2781 118),Z7269,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z3842,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1385,Z5373,Z1385,Z1385⟩,⟨(R Z2100 u112 112),(R Z6460 u88 88),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2960,Z7533,Z2960,Z2960⟩⟩⟩,⟨⟨⟨Z166,(R Z3207 u128 128),Z7789,Z166⟩,⟨Z996,(R (R Z4705 u48 48) u112 112),Z996,Z996⟩,⟨Z1578,Z5613,Z1578,Z1578⟩,⟨(R u45 Z2338 45),(R Z6840 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z320,Z3473,Z320,Z320⟩,⟨Z1161,(R (R Z4997 u48 48) u112 112),Z1161,Z1161⟩,⟨Z1778,(R (R Z5809 u48 48) u112 112),Z1778,Z1778⟩,⟨Z2645,Z7086,Z2645,Z2645⟩⟩,⟨⟨Z472,Z3670,Z472,Z472⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R (R Z5185 u48 48) u78 78) u112 112),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R u118 Z1985 118),(R Z6304 u88 88),(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨Z2815,Z7421,Z2815,Z2815⟩⟩,⟨⟨Z750,Z3876,Z750,Z750⟩,⟨Z1417,(R (R Z5408 u48 48) u112 112),Z1417,Z1417⟩,⟨Z2201,(R Z6534 u92 92),Z2201,Z2201⟩,⟨Z2984,Z7586,Z2984,Z2984⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z2989,(R Z7594 u92 92),(R u1 Z12 1)⟩,⟨(R Z774 u80 80),Z3881,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1422,Z5417,Z1422,Z1422⟩,⟨Z2206,(R Z6552 u92 92),Z2206,Z2206⟩⟩,⟨⟨Z176,Z3252,Z176,Z176⟩,⟨Z1001,(R (R Z4753 u78 78) u86 86),Z1001,Z1001⟩,⟨Z1584,Z5622,Z1584,Z1584⟩,⟨(R (R Z2381 u78 78) u112 112),Z6850,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩⟩,⟨⟨Z331,Z3496,Z331,Z331⟩,⟨Z1169,(R Z5009 u93 93),Z1169,Z1169⟩,⟨Z1784,(R (R Z5830 u48 48) u112 112),Z1784,Z1784⟩,⟨Z2652,Z7102,Z2652,Z2652⟩⟩,⟨⟨Z484,Z3677,Z484,Z484⟩,⟨Z1311,(R (R Z5203 u48 48) u112 112),Z1311,Z1311⟩,⟨Z1996,Z6314,Z1996,Z1996⟩,⟨Z2820,(R Z7427 u88 88),Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u107 Z3041 107),(R (R Z7650 u88 88) u92 92),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4060,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1439,(R Z5450 u86 86),Z1439,Z1439⟩,⟨(R u107 Z2234 107),Z6713,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z194,(R u64 Z3282 64),Z194,Z194⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z4801 u86 86),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1616,Z5671,Z1616,Z1616⟩,⟨(R u113 Z2508 113),Z6933,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z352,Z3543,Z352,Z352⟩,⟨(R Z1196 u88 88),(R (R Z5049 u48 48) u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1858,(R (R Z5867 u48 48) u112 112),Z1858,Z1858⟩,⟨Z2672,Z7191,Z2672,Z2672⟩⟩,⟨⟨(R u43 Z519 43),Z3718,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1330,(R (R Z5272 u48 48) u112 112),Z1330,Z1330⟩,⟨Z2044,Z6366,Z2044,Z2044⟩,⟨Z2840,Z7458,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3100 u92 92) u128 128),(R Z7694 u92 92),(R u65 Z69 65)⟩,⟨Z953,(R Z4319 u86 86),Z953,Z953⟩,⟨Z1526,(R Z5521 u93 93),Z1526,Z1526⟩,⟨(R u107 Z2271 107),(R Z6781 u88 88),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z255,Z3373,Z255,Z255⟩,⟨(R (R Z1094 u81 81) u93 93),(R (R Z4878 u48 48) u112 112),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1636,(R (R (R Z5744 u48 48) u93 93) u112 112),Z1636,Z1636⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6969,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R u16 Z370 16),Z3577,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1214,(R Z5105 u78 78),Z1214,Z1214⟩,⟨Z1886,(R Z6056 u88 88),Z1886,Z1886⟩,⟨(R u113 Z2719 113),(R Z7230 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3794,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1359 u92 92),(R Z5329 u93 93),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2079,Z6422,Z2079,Z2079⟩,⟨Z2893,(R Z7509 u88 88),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3153 u93 93),(R Z7757 u92 92),(R u65 Z127 65)⟩,⟨(R Z984 u81 81),Z4636,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1567 u86 86) u93 93),(R (R Z5579 u48 48) u112 112),(R (R Z1567 u86 86) u93 93),(R (R Z1567 u86 86) u93 93)⟩,⟨(R u109 Z2322 109),Z6815,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z296 u86 86),Z3451,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1150,Z4943,Z1150,Z1150⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5779 u48 48) u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2602 113),Z7003,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3632,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1267,(R (R Z5142 u78 78) u93 93),Z1267,Z1267⟩,⟨(R Z1964 u54 54),Z6176,(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u118 (R Z2786 u86 86) 118),Z7402,(R u118 (R Z2786 u86 86) 118),(R u118 (R Z2786 u86 86) 118)⟩⟩,⟨⟨(R u45 Z634 45),Z3849,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1403,Z5380,Z1403,Z1403⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6484 u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2968,(R (R Z7568 u88 88) u92 92),Z2968,Z2968⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2996,Z7599,(R u65 Z20 65)⟩,⟨(R u16 Z779 16),Z3885,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1426,(R Z5421 u86 86),Z1426,Z1426⟩,⟨(R u43 Z2216 43),Z6570,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z181,(R Z3261 u128 128),Z181,Z181⟩,⟨Z1005,(R (R (R Z4763 u48 48) u78 78) u112 112),Z1005,Z1005⟩,⟨Z1588,Z5640,Z1588,Z1588⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6860,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z335,Z3503,Z335,Z335⟩,⟨Z1174,(R (R Z5016 u48 48) u112 112),Z1174,Z1174⟩,⟨(R u43 Z1802 43),(R (R Z5844 u48 48) u112 112),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2660,Z7119,Z2660,Z2660⟩⟩,⟨⟨Z495,Z3683,Z495,Z495⟩,⟨Z1315,(R (R (R Z5217 u48 48) u86 86) u112 112),Z1315,Z1315⟩,⟨Z2012,Z6326,Z2012,Z2012⟩,⟨Z2827,(R Z7432 u88 88),Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3052,(R Z7655 u88 88),(R u1 Z41 1)⟩,⟨Z904,(R (R Z4101 u48 48) u112 112),Z904,Z904⟩,⟨Z1477,(R (R Z5461 u86 86) u93 93),Z1477,Z1477⟩,⟨(R u107 Z2238 107),Z6725,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R u1 Z207 1),Z3319,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1050,Z4816,Z1050,Z1050⟩,⟨(R Z1620 u93 93),(R (R Z5699 u48 48) u112 112),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u113 Z2513 113),Z6937,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z357,Z3553,Z357,Z357⟩,⟨Z1202,(R Z5070 u78 78),Z1202,Z1202⟩,⟨Z1863,Z5972,Z1863,Z1863⟩,⟨Z2676,Z7200,Z2676,Z2676⟩⟩,⟨⟨(R u43 Z532 43),Z3724,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1340,(R (R Z5293 u48 48) u112 112),Z1340,Z1340⟩,⟨Z2049,Z6394,Z2049,Z2049⟩,⟨(R u64 Z2849 64),(R Z7489 u88 88),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3104 u92 92) u128 128),Z7702,Z88⟩,⟨Z959,(R (R Z4404 u48 48) u112 112),Z959,Z959⟩,⟨Z1531,(R Z5539 u93 93),Z1531,Z1531⟩,⟨(R u107 Z2278 107),Z6793,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z263,Z3388,Z263,Z263⟩,⟨Z1100,(R (R Z4895 u48 48) u112 112),Z1100,Z1100⟩,⟨(R u64 Z1643 64),(R (R Z5756 u48 48) u112 112),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6974 u88 88),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z380,Z3586,Z380,Z380⟩,⟨Z1218,(R Z5115 u78 78),Z1218,Z1218⟩,⟨Z1890,Z6114,Z1890,Z1890⟩,⟨(R u118 Z2762 118),Z7246,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨Z589,Z3818,Z589,Z589⟩,⟨Z1365,(R (R Z5335 u48 48) u112 112),Z1365,Z1365⟩,⟨Z2087,Z6438,Z2087,Z2087⟩,⟨(R u113 Z2937 113),Z7516,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨Z141,(R u118 Z3189 118),Z7776,Z141⟩,⟨Z989,(R (R Z4693 u48 48) u112 112),Z989,Z989⟩,⟨(R (R Z1571 u78 78) u86 86),Z5595,(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u109 Z2326 109),(R Z6821 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z300,Z3456,Z300,Z300⟩,⟨Z1154,(R Z4954 u86 86),Z1154,Z1154⟩,⟨Z1744,Z5783,Z1744,Z1744⟩,⟨(R u113 Z2612 113),Z7029,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3652,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1284,(R (R (R Z5152 u48 48) u78 78) u112 112),Z1284,Z1284⟩,⟨(R Z1968 u54 54),Z6202,(R Z1968 u54 54),(R Z1968 u54 54)⟩,⟨Z2797,(R Z7411 u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u16 Z682 16),Z3860,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1409 u92 92),(R (R Z5392 u48 48) u112 112),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6498,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2973,(R Z7572 u88 88),Z2973,Z2973⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u43 Z3009 43),(R (R Z7633 u88 88) u92 92),(R u65 Z25 65)⟩,⟨(R u16 Z785 16),Z3976,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1430,(R Z5431 u86 86),Z1430,Z1430⟩,⟨(R u43 Z2225 43),Z6582,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z186,(R u64 Z3266 64),Z186,Z186⟩,⟨Z1009,Z4785,Z1009,Z1009⟩,⟨Z1592,(R (R Z5646 u48 48) u112 112),Z1592,Z1592⟩,⟨(R u49 Z2491 49),Z6872,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z343,Z3519,Z343,Z343⟩,⟨Z1188,(R (R Z5024 u48 48) u112 112),Z1188,Z1188⟩,⟨(R u107 Z1827 107),(R (R Z5854 u48 48) u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2664,Z7137,Z2664,Z2664⟩⟩,⟨⟨Z505,Z3694,Z505,Z505⟩,⟨Z1320,(R Z5247 u93 93),Z1320,Z1320⟩,⟨Z2021,Z6342,Z2021,Z2021⟩,⟨Z2831,(R Z7444 u92 92),Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 Z3065 64),(R Z7664 u88 88),(R u1 Z45 1)⟩,⟨Z924,(R Z4152 u78 78),Z924,Z924⟩,⟨Z1490,(R (R (R Z5489 u48 48) u86 86) u112 112),Z1490,Z1490⟩,⟨Z2242,Z6742,Z2242,Z2242⟩⟩,⟨⟨(R u65 Z227 65),Z3325,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1063,(R Z4838 u93 93),Z1063,Z1063⟩,⟨(R Z1624 u93 93),(R (R (R Z5712 u48 48) u93 93) u112 112),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z6947 u88 88),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3563,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1206,(R (R Z5077 u78 78) u93 93),Z1206,Z1206⟩,⟨Z1875,(R Z5992 u92 92),Z1875,Z1875⟩,⟨Z2680,Z7216,Z2680,Z2680⟩⟩,⟨⟨(R u107 Z548 107),Z3739,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1350,(R (R Z5305 u48 48) u112 112),Z1350,Z1350⟩,⟨Z2055,(R Z6404 u88 88),Z2055,Z2055⟩,⟨Z2859,Z7494,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u45 Z3121 45),(R Z7734 u92 92),(R u1 Z100 1)⟩,⟨Z969,Z4460,Z969,Z969⟩,⟨Z1536,Z5550,Z1536,Z1536⟩,⟨(R u45 Z2307 45),Z6798,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z268,Z3415,Z268,Z268⟩,⟨Z1107,(R (R Z4906 u78 78) u86 86),Z1107,Z1107⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),Z5764,(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2557 113),(R Z6982 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3593,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1222,(R Z5124 u78 78),Z1222,Z1222⟩,⟨(R u109 Z1925 109),Z6126,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u118 Z2772 118),Z7257,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R Z613 u80 80),Z3827,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1381,Z5356,Z1381,Z1381⟩,⟨(R Z2096 u112 112),(R (R Z6454 u88 88) u92 92),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2956,(R Z7526 u92 92),Z2956,Z2956⟩⟩⟩,⟨⟨⟨Z161,(R u118 Z3202 118),Z7782,Z161⟩,⟨Z993,(R (R Z4699 u48 48) u112 112),Z993,Z993⟩,⟨Z1575,Z5608,Z1575,Z1575⟩,⟨(R u45 Z2335 45),(R Z6826 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z315,Z3463,Z315,Z315⟩,⟨Z1158,Z4985,Z1158,Z1158⟩,⟨Z1768,(R (R Z5802 u48 48) u112 112),Z1768,Z1768⟩,⟨(R u113 Z2617 113),Z7073,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z455,Z3661,Z455,Z455⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R (R Z5178 u48 48) u78 78) u112 112),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨(R u118 Z1979 118),Z6298,(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨Z2807,Z7415,Z2807,Z2807⟩⟩,⟨⟨Z724,Z3873,Z724,Z724⟩,⟨Z1414,Z5404,Z1414,Z1414⟩,⟨Z2176,Z6522,Z2176,Z2176⟩,⟨Z2979,(R Z7578 u92 92),Z2979,Z2979⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u107 Z3031 107),(R (R Z7643 u88 88) u92 92),(R u65 Z32 65)⟩,⟨(R u16 Z794 16),Z4020,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1434,(R Z5439 u86 86),Z1434,Z1434⟩,⟨(R u107 Z2229 107),Z6594,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z190,(R u64 Z3273 64),Z190,Z190⟩,⟨Z1031,(R (R Z4794 u48 48) u112 112),Z1031,Z1031⟩,⟨Z1606,Z5663,Z1606,Z1606⟩,⟨(R u49 Z2499 49),Z6906,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z348,Z3531,Z348,Z348⟩,⟨Z1192,(R (R Z5042 u48 48) u112 112),Z1192,Z1192⟩,⟨Z1849,(R (R Z5863 u48 48) u112 112),Z1849,Z1849⟩,⟨Z2668,Z7142,Z2668,Z2668⟩⟩,⟨⟨Z509,Z3712,Z509,Z509⟩,⟨Z1324,(R (R (R Z5263 u48 48) u93 93) u112 112),Z1324,Z1324⟩,⟨Z2035,(R Z6356 u88 88),Z2035,Z2035⟩,⟨Z2836,Z7453,Z2836,Z2836⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3076,(R Z7688 u92 92),(R u65 Z65 65)⟩,⟨(R Z933 u81 81),(R (R Z4236 u48 48) u112 112),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1522,(R (R (R Z5501 u48 48) u86 86) u112 112),Z1522,Z1522⟩,⟨(R u43 Z2250 43),(R Z6754 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨(R u65 Z237 65),Z3342,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1089 u81 81) u86 86) u93 93),Z4860,(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R (R Z1089 u81 81) u86 86) u93 93)⟩,⟨Z1630,(R (R (R Z5727 u48 48) u93 93) u112 112),Z1630,Z1630⟩,⟨(R u49 Z2526 49),Z6960,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z366,Z3570,Z366,Z366⟩,⟨Z1210,(R (R Z5088 u78 78) u86 86),Z1210,Z1210⟩,⟨Z1882,Z6010,Z1882,Z1882⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7225,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R u107 Z557 107),Z3767,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1354 u92 92),(R (R (R Z5322 u48 48) u86 86) u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2068,(R Z6411 u92 92),Z2068,Z2068⟩,⟨(R u118 Z2869 118),(R Z7503 u88 88),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u109 Z3137 109),(R Z7739 u92 92),(R u65 Z117 65)⟩,⟨Z979,Z4588,Z979,Z979⟩,⟨Z1541,Z5568,Z1541,Z1541⟩,⟨(R u109 Z2314 109),(R Z6808 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z277,Z3433,Z277,Z277⟩,⟨(R Z1119 u54 54),(R Z4919 u78 78),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128),(R (R Z5774 u48 48) u112 112),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2579 49),(R Z6996 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3598,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1227,(R (R (R Z5133 u48 48) u78 78) u112 112),Z1227,Z1227⟩,⟨Z1943,Z6150,Z1943,Z1943⟩,⟨(R u118 (R Z2782 u86 86) 118),Z7281,(R u118 (R Z2782 u86 86) 118),(R u118 (R Z2782 u86 86) 118)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3843,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1386,Z5374,Z1386,Z1386⟩,⟨(R Z2101 u112 112),(R Z6462 u88 88),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2962,Z7534,Z2962,Z2962⟩⟩⟩,⟨⟨⟨Z167,Z3211,Z167,Z167⟩,⟨Z997,(R (R Z4707 u48 48) u112 112),Z997,Z997⟩,⟨Z1579,Z5614,Z1579,Z1579⟩,⟨(R u45 Z2339 45),(R Z6841 u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z323,Z3488,Z323,Z323⟩,⟨Z1163,Z4999,Z1163,Z1163⟩,⟨Z1779,(R (R Z5810 u48 48) u112 112),Z1779,Z1779⟩,⟨Z2646,Z7092,Z2646,Z2646⟩⟩,⟨⟨Z475,Z3671,Z475,Z475⟩,⟨Z1307,(R (R (R Z5186 u48 48) u78 78) u112 112),Z1307,Z1307⟩,⟨(R u118 Z1986 118),Z6306,(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨Z2816,(R Z7423 u88 88),Z2816,Z2816⟩⟩,⟨⟨Z764,Z3877,Z764,Z764⟩,⟨Z1418,(R (R Z5409 u48 48) u112 112),Z1418,Z1418⟩,⟨Z2202,(R Z6536 u92 92),Z2202,Z2202⟩,⟨Z2985,(R Z7588 u92 92),Z2985,Z2985⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37542 ok37542)
