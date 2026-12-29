import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s26451 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 205107) (lf 3589) (lf 3589)) (node (lf 30107054224) (lf 65075320) (lf 30107054224) (lf 30107054224)) (lf 17062196783) (lf 120549)) (node (node (lf 38081157) (lf 213369) (lf 38081157) (lf 38081157)) (node (lf 8245948290520738) (lf 12112902512648) (lf 8245948290520738) (lf 8245948290520738)) (lf 5912387943877872648) (lf 120427)) (node (node (lf 7259959083474570) (lf 37812240) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 32123999911) (lf 8315213211259918) (lf 32123999911) (lf 32123999911)) (lf 13040390673) (lf 16271074901)) (node (node (lf 14433815) (lf 12392892229678) (lf 14433815) (lf 14433815)) (node (lf 32930883221) (lf 15968461967422) (lf 32930883221) (lf 32930883221)) (lf 48733) (lf 17557085600958))) (node (node (node (lf 75399) (lf 216393) (lf 75399) (lf 75399)) (node (lf 60119717) (lf 55394384) (lf 60119717) (lf 60119717)) (lf 13150432353438) (lf 30724709)) (node (node (lf 53287563) (lf 42807320) (lf 53287563) (lf 53287563)) (node (lf 12868109) (lf 5991532539160588) (lf 12868109) (lf 12868109)) (lf 54367883) (lf 16805829165)) (node (node (lf 9575653213215752) (lf 34131213336) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 40815057964) (lf 12253580518420) (lf 40815057964) (lf 40815057964)) (lf 7755433910044820) (lf 17075377129652)) (node (node (lf 21649239689) (lf 27696077876) (lf 21649239689) (lf 21649239689)) (node (lf 50163367) (lf 6908253586874404) (lf 50163367) (lf 50163367)) (lf 128735) (lf 206089))) (node (node (node (lf 37032581) (lf 210263) (lf 37032581) (lf 37032581)) (node (lf 8104935922943110) (lf 5990982246471688) (lf 8104935922943110) (lf 8104935922943110)) (lf 30789702341) (lf 64342693)) (node (node (lf 27552717445) (lf 51213370) (lf 27552717445) (lf 27552717445)) (node (lf 16241060825228) (lf 6204150601765900) (lf 16241060825228) (lf 16241060825228)) (lf 29715958413) (lf 62772943)) (node (node (lf 75283) (lf 28486707228) (lf 75283) (lf 75283)) (node (lf 5516420955310679586) (lf 13488902670356) (lf 5516420955310679586) (lf 5516420955310679586)) (lf 114393) (lf 64868023)) (node (node (lf 49102491) (lf 27429214266) (lf 49102491) (lf 49102491)) (node (lf 15492651) (lf 6908254392180778) (lf 15492651) (lf 15492651)) (lf 24422941) (lf 212253))) (node (node (node (lf 52236935) (lf 199017) (lf 52236935) (lf 52236935)) (node (lf 119473) (lf 16239307053064) (lf 119473) (lf 119473)) (lf 54366919) (lf 12674634408839240)) (node (node (lf 27821153931) (lf 66684542) (lf 27821153931) (lf 27821153931)) (node (lf 14910510607) (lf 16236615344140) (lf 14910510607) (lf 14910510607)) (lf 32132404879) (lf 62511336)) (node (node (lf 28628560531) (lf 23398997036) (lf 28628560531) (lf 28628560531)) (node (lf 92725) (lf 12117486886954) (lf 92725) (lf 92725)) (lf 25473609) (lf 32831093)) (node (node (lf 25677872791) (lf 30118297676) (lf 25677872791) (lf 25677872791)) (node (lf 32798261) (lf 15966568226864) (lf 32798261) (lf 32798261)) (lf 115297) (lf 200999)))) (node (node (node (node (lf 5639) (lf 198973) (lf 5639) (lf 5639)) (node (lf 84643) (lf 28355633160) (lf 84643) (lf 84643)) (lf 17062194719) (lf 120551)) (node (node (lf 40182409) (lf 199555) (lf 40182409) (lf 40182409)) (node (lf 88621) (lf 12250341467144) (lf 88621) (lf 88621)) (lf 15971962424516) (lf 62773995)) (node (node (lf 2285640201) (lf 23125317656) (lf 2285640201) (lf 2285640201)) (node (lf 25681546895) (lf 8597100506931214) (lf 25681546895) (lf 25681546895)) (lf 124627) (lf 16807930421)) (node (node (lf 41758355) (lf 26889195566) (lf 41758355) (lf 41758355)) (node (lf 32930876053) (lf 31717382224) (lf 32930876053) (lf 32930876053)) (lf 42571) (lf 33356409))) (node (node (node (lf 99979) (lf 215373) (lf 99979) (lf 99979)) (node (lf 24338844293) (lf 14522669618212) (lf 24338844293) (lf 24338844293)) (lf 17480430476446) (lf 28625445)) (node (node (lf 53302923) (lf 51181596) (lf 53302923) (lf 53302923)) (node (lf 28596773) (lf 11703822603276) (lf 28596773) (lf 28596773)) (lf 14651005509) (lf 12815647311435820)) (node (node (lf 23794622093) (lf 47212572) (lf 23794622093) (lf 23794622093)) (node (lf 23802501777) (lf 6274108103346196) (lf 23802501777) (lf 23802501777)) (lf 45651) (lf 17075373451444)) (node (node (lf 42283669) (lf 47249460) (lf 42283669) (lf 42283669)) (node (lf 65367733) (lf 8597103459721252) (lf 65367733) (lf 65367733)) (lf 108187) (lf 215313))) (node (node (node (lf 39131781) (lf 210267) (lf 39131781) (lf 39131781)) (node (lf 61165221) (lf 8594625800443912) (lf 61165221) (lf 61165221)) (lf 30788651653) (lf 27577895)) (node (node (lf 14038137640068) (lf 53577292) (lf 14038137640068) (lf 14038137640068)) (node (lf 6589011471) (lf 8596687921632268) (lf 6589011471) (lf 6589011471)) (lf 15145852569740) (lf 62770863)) (node (node (lf 47003283) (lf 24469072926) (lf 47003283) (lf 47003283)) (node (lf 32662973107) (lf 11704364717092) (lf 32662973107) (lf 32662973107)) (lf 108231) (lf 13237654830239832)) (node (node (lf 7612941) (lf 33334816826) (lf 7612941) (lf 7612941)) (node (lf 33738815155) (lf 8597104265027626) (lf 33738815155) (lf 33738815155)) (lf 59095765) (lf 213279))) (node (node (node (lf 52252295) (lf 209257) (lf 52252295) (lf 52252295)) (node (lf 5370334616419582986) (lf 6907425195051016) (lf 5370334616419582986) (lf 5370334616419582986)) (lf 54365831) (lf 61198025)) (node (node (lf 23529857679) (lf 23123220496) (lf 23529857679) (lf 23529857679)) (node (lf 14914706959) (lf 11015017736206) (lf 14914706959) (lf 14914706959)) (lf 16385086166158) (lf 62509232)) (node (node (lf 28635902613) (lf 24472742956) (lf 28635902613) (lf 28635902613)) (node (lf 7126927893) (lf 16240655521834) (lf 7126927893) (lf 7126927893)) (lf 23368217) (lf 64109)) (node (node (lf 7824008820896918) (lf 28508203086) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 13916701) (lf 13494539814974) (lf 13916701) (lf 13916701)) (lf 15491736383648) (lf 197931)))) (node (node (node (node (lf 34323) (lf 222127) (lf 34323) (lf 34323)) (node (lf 84517) (lf 14523468636172) (lf 84517) (lf 84517)) (lf 34275686071) (lf 124651)) (node (node (lf 7047339141565572) (lf 211867) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14642600491) (lf 13487292057608) (lf 14642600491) (lf 14642600491)) (lf 15971962424456) (lf 65920747)) (node (node (lf 10876100105) (lf 25004373016) (lf 10876100105) (lf 10876100105)) (node (lf 6697148857535630) (lf 8387368662370318) (lf 6697148857535630) (lf 6697148857535630)) (lf 6128983214411523140) (lf 33484564181)) (node (node (lf 78361) (lf 30110433326) (lf 78361) (lf 78361)) (node (lf 10911423350197270) (lf 16799269709932) (lf 10911423350197270) (lf 10911423350197270)) (lf 63003) (lf 51572174944))) (node (node (node (lf 5509637) (lf 215375) (lf 5509637) (lf 5509637)) (node (lf 10347922430116870) (lf 16247770109988) (lf 10347922430116870) (lf 10347922430116870)) (lf 104131) (lf 62247653)) (node (node (lf 10342375949) (lf 45696558) (lf 10342375949) (lf 10342375949)) (node (lf 23264578189) (lf 16239308101644) (lf 23264578189) (lf 23264578189)) (lf 5984022775292528652) (lf 62245549)) (node (node (lf 21647137417) (lf 52465692) (lf 21647137417) (lf 21647137417)) (node (lf 46489233) (lf 8596276678510612) (lf 46489233) (lf 46489233)) (lf 42567) (lf 65400563)) (node (node (lf 56967833) (lf 27428165686) (lf 56967833) (lf 56967833)) (node (lf 92825) (lf 13491050154020) (lf 92825) (lf 92825)) (lf 8811378329097370) (lf 205077))) (node (node (node (lf 51718789) (lf 211297) (lf 51718789) (lf 51718789)) (node (lf 119463) (lf 6905913366551560) (lf 119463) (lf 119463)) (lf 30791797381) (lf 64872167)) (node (node (lf 14041896524420) (lf 55674452) (lf 14041896524420) (lf 14041896524420)) (node (lf 14911036967) (lf 8174887770284044) (lf 14911036967) (lf 14911036967)) (lf 106063) (lf 34288293551)) (node (node (lf 11416121877) (lf 27690310686) (lf 11416121877) (lf 11416121877)) (node (lf 25146779283) (lf 13491071125540) (lf 25146779283) (lf 25146779283)) (lf 102039) (lf 32831035)) (node (node (lf 10069198377858070) (lf 27701320776) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 33737762475) (lf 16240641876010) (lf 33737762475) (lf 33737762475)) (lf 49759) (lf 220447))) (node (node (node (lf 9293624183622660) (lf 201071) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 5372024291182003210) (lf 6203875186985992) (lf 5372024291182003210) (lf 5372024291182003210)) (lf 9816541705) (lf 65393381)) (node (node (lf 27824823947) (lf 24465402896) (lf 27824823947) (lf 27824823947)) (node (lf 32124526251) (lf 11703823127566) (lf 32124526251) (lf 32124526251)) (lf 13040393805) (lf 64875251)) (node (node (lf 14592728181394) (lf 27693980716) (lf 14592728181394) (lf 14592728181394)) (node (lf 30698021) (lf 15966582919216) (lf 30698021) (lf 30698021)) (lf 65385173) (lf 33355375)) (node (node (lf 21650813585) (lf 34145369166) (lf 21650813585) (lf 21650813585)) (node (lf 21723152930844) (lf 16793084141630) (lf 21723152930844) (lf 21723152930844)) (lf 52837) (lf 208171)))) (node (node (node (node (lf 75397) (lf 206149) (lf 75397) (lf 75397)) (node (lf 10280715586651140) (lf 19080716302) (lf 10280715586651140) (lf 10280715586651140)) (lf 25683648159) (lf 100003)) (node (node (lf 11279883) (lf 221567) (lf 11279883) (lf 11279883)) (node (lf 28596779) (lf 16785836384264) (lf 28596779) (lf 28596779)) (lf 54368971) (lf 61707947)) (node (node (lf 10884489741) (lf 28494047256) (lf 10884489741) (lf 10884489741)) (node (lf 8386960926002318) (lf 8319473818849294) (lf 8386960926002318) (lf 8386960926002318)) (lf 29181184661) (lf 33484556981)) (node (node (lf 19253271211028) (lf 24474840116) (lf 19253271211028) (lf 19253271211028)) (node (lf 50163379) (lf 8174478674646052) (lf 50163379) (lf 50163379)) (lf 113355) (lf 203659))) (node (node (node (lf 9705989) (lf 212309) (lf 9705989) (lf 9705989)) (node (lf 5299825684776764422) (lf 16247773255728) (lf 5299825684776764422) (lf 5299825684776764422)) (lf 5840188786643076100) (lf 64346853)) (node (node (lf 23257750155) (lf 14044992935988) (lf 23257750155) (lf 23257750155)) (node (lf 31855037069) (lf 11288805656588) (lf 31855037069) (lf 31855037069)) (lf 31863445189) (lf 17074789935)) (node (node (lf 12114126772360) (lf 58769436) (lf 12114126772360) (lf 12114126772360)) (node (lf 90769) (lf 6908388878345236) (lf 90769) (lf 90769)) (lf 36375) (lf 66973427)) (node (node (lf 15481371) (lf 33333768246) (lf 15481371) (lf 15481371)) (node (lf 33333799064) (lf 16239836569636) (lf 33333799064) (lf 33333799064)) (lf 32817757) (lf 214297))) (node (node (node (lf 10228231) (lf 220075) (lf 10228231) (lf 10228231)) (node (lf 84617) (lf 11703821554696) (lf 84617) (lf 84617)) (lf 8036632260609156) (lf 8671741968485542)) (node (node (lf 10615529999) (lf 65111672) (lf 10615529999) (lf 10615529999)) (node (lf 8468059687) (lf 13075512065036) (lf 8468059687) (lf 8468059687)) (lf 6020121941324106766) (lf 62773993)) (node (node (lf 4973805503337735172) (lf 41482270) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 8527424343074466) (lf 12116950016038) (lf 8527424343074466) (lf 8527424343074466)) (lf 25473621) (lf 65922747)) (node (node (lf 21650814615) (lf 52492360) (lf 21650814615) (lf 21650814615)) (node (lf 17205419660442) (lf 8598067143015472) (lf 17205419660442) (lf 17205419660442)) (lf 115423) (lf 204069))) (node (node (node (lf 27015844487) (lf 199029) (lf 27015844487) (lf 27015844487)) (node (lf 31590275755) (lf 11700585649160) (lf 31590275755) (lf 31590275755)) (lf 14112033289) (lf 65393353)) (node (node (lf 27829026447) (lf 27686640656) (lf 27829026447) (lf 27829026447)) (node (lf 25682075279) (lf 16376747580430) (lf 25682075279) (lf 25682075279)) (lf 13040393745) (lf 64874163)) (node (node (lf 77335) (lf 45152300) (lf 77335) (lf 77335)) (node (lf 47539861) (lf 23932739634) (lf 47539861) (lf 47539861)) (lf 59093657) (lf 6885977045520137278)) (node (node (lf 21650550928) (lf 34146942036) (lf 21650550928) (lf 21650550928)) (lf 8471211567) (lf 58987) (lf 204081))))) (node (node (node (node (node (lf 5637) (lf 210231) (lf 5637) (lf 5637)) (node (lf 18979) (lf 34156379256) (lf 18979) (lf 18979)) (lf 17062196767) (lf 124645)) (node (node (lf 27015844485) (lf 214393) (lf 27015844485) (lf 27015844485)) (node (lf 8245123388097674) (lf 8174887233413128) (lf 8245123388097674) (lf 8245123388097674)) (lf 31325523653) (lf 29153899)) (node (node (lf 7259959083474566) (lf 34129116176) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 25681548943) (lf 6908250634084366) (lf 25681548943) (lf 25681548943)) (lf 43603) (lf 16808995413)) (node (node (lf 40185491) (lf 24473267246) (lf 40185491) (lf 40185491)) (node (lf 47532693) (lf 26348658756) (lf 47532693) (lf 47532693)) (lf 47691) (lf 17557083503806))) (node (node (node (lf 99975) (lf 221513) (lf 99975) (lf 99975)) (node (lf 47532677) (lf 58540112) (lf 47532677) (lf 47532677)) (lf 17480431529134) (lf 27576901)) (node (node (lf 44899979) (lf 51195928) (lf 44899979) (lf 44899979)) (node (lf 28598829) (lf 6202638773266444) (lf 28598829) (lf 28598829)) (lf 8247326714725514) (lf 12815647313020972)) (node (node (lf 9575653213214728) (lf 41434140) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 20897309677584) (lf 21513674772) (lf 20897309677584) (lf 20897309677584)) (lf 8600134121530516) (lf 17075377121460)) (node (node (lf 42283671) (lf 28501387316) (lf 42283671) (lf 42283671)) (node (lf 8668436843023510) (lf 12116660609060) (lf 8668436843023510) (lf 8668436843023510)) (lf 114331) (lf 198925))) (node (node (node (lf 39129733) (lf 213335) (lf 39129733) (lf 39129733)) (node (lf 46485157) (lf 6202088480577544) (lf 46485157) (lf 46485157)) (lf 27567426181) (lf 60132005)) (node (node (lf 27560059533) (lf 52512328) (lf 27560059533) (lf 27560059533)) (node (lf 16241464264844) (lf 6696731814679564) (lf 16241464264844) (lf 16241464264844)) (lf 31863442061) (lf 62772911)) (node (node (lf 13380115) (lf 23126890526) (lf 13380115) (lf 13380115)) (node (lf 5516420955041973266) (lf 8598475701782548) (lf 5516420955041973266) (lf 5516420955041973266)) (lf 111303) (lf 8953906156129462)) (node (node (lf 49100435) (lf 27697650746) (lf 49100435) (lf 49100435)) (node (lf 8471209515) (lf 12117465915434) (lf 8471209515) (lf 8471209515)) (lf 32815693) (lf 215325))) (node (node (node (lf 43851399) (lf 201065) (lf 43851399) (lf 43851399)) (node (lf 119433) (lf 16789062871048) (lf 119433) (lf 119433)) (lf 60658375) (lf 24755145329736)) (node (node (lf 21378702983) (lf 20438855696) (lf 21378702983) (lf 21378702983)) (node (lf 8468057615) (lf 16786373255180) (lf 8468057615) (lf 8468057615)) (lf 32132402831) (lf 32005804208)) (node (node (lf 28635900563) (lf 8948810818018348) (lf 28635900563) (lf 28635900563)) (node (lf 13919781) (lf 13491876431914) (lf 13919781) (lf 13919781)) (lf 31769177) (lf 32831085)) (node (node (lf 25677872783) (lf 33339535436) (lf 25677872783) (lf 25677872783)) (node (lf 15489565) (lf 16241447182384) (lf 15489565) (lf 15489565)) (lf 12391577405141072) (lf 202023)))) (node (node (node (node (lf 9735) (lf 203069) (lf 9735) (lf 9735)) (node (lf 85667) (lf 29966245896) (lf 85667) (lf 85667)) (lf 17062190623) (lf 124647)) (node (node (lf 27017945737) (lf 201607) (lf 27017945737) (lf 27017945737)) (node (lf 6588487205) (lf 6909211901459464) (lf 6588487205) (lf 6588487205)) (lf 14870436743304) (lf 65919723)) (node (node (lf 6581132813) (lf 23393754136) (lf 6581132813) (lf 6581132813)) (node (lf 32128196263) (lf 13075780500494) (lf 32128196263) (lf 32128196263)) (lf 108179) (lf 6705727369736931380)) (node (node (lf 41758343) (lf 27426068526) (lf 41758343) (lf 41758343)) (node (lf 16791892478100) (lf 31985818704) (lf 16791892478100) (lf 16791892478100)) (lf 42523) (lf 33356385))) (node (node (node (lf 99987) (lf 216397) (lf 99987) (lf 99987)) (node (lf 30783396517) (lf 14523474927652) (lf 30783396517) (lf 30783396517)) (lf 35395) (lf 30722629)) (node (node (lf 7118946179815563) (lf 34142485532) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 28596749) (lf 12116139466764) (lf 28596749) (lf 28596749)) (lf 10891856397) (lf 62248653)) (node (node (lf 21647138441) (lf 47737884) (lf 21647138441) (lf 21647138441)) (node (lf 46489261) (lf 6907426805663764) (lf 46489261) (lf 46489261)) (lf 48729) (lf 33354359)) (node (node (lf 40184457) (lf 34138553396) (lf 40184457) (lf 40184457)) (node (lf 93849) (lf 8597240898675748) (lf 93849) (lf 93849)) (lf 128715) (lf 216337))) (node (node (node (lf 43326085) (lf 212315) (lf 43326085) (lf 43326085)) (node (lf 90791) (lf 11014210853896) (lf 90791) (lf 90791)) (lf 30791801541) (lf 29150759)) (node (node (lf 7189451020506244) (lf 54085198) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 14911036971) (lf 6697144131543052) (lf 14911036971) (lf 14911036971)) (lf 16245364197516) (lf 66969295)) (node (node (lf 7400970914441363) (lf 25005945886) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 25146254995) (lf 12116681580580) (lf 25146254995) (lf 25146254995)) (lf 126675) (lf 65399529)) (node (node (lf 9998687764228108) (lf 48822330) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 25684694683) (lf 13491855460394) (lf 25684694683) (lf 25684694683)) (lf 59095757) (lf 215327))) (node (node (node (lf 6977933276680327) (lf 199021) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 5372024291182269986) (lf 11288268785672) (lf 5372024291182269986) (lf 5372024291182269986)) (lf 8106588688450694) (lf 119527)) (node (node (lf 27824824975) (lf 7189451003418640) (lf 27824824975) (lf 27824824975)) (node (lf 23802500775) (lf 6202639041701902) (lf 23802500775) (lf 23802500775)) (lf 16385086164110) (lf 61984944)) (node (node (lf 28635900549) (lf 25009615916) (lf 28635900549) (lf 28635900549)) (node (lf 15717393957) (lf 12255731147824) (lf 15717393957) (lf 15717393957)) (lf 31765017) (lf 64093)) (node (node (lf 7824008820896910) (lf 30118821966) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 32795181) (lf 8176268870715454) (lf 32795181) (lf 32795181)) (lf 15491736383648) (lf 199979)))) (node (node (node (node (lf 4650039322884967428) (lf 198981) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 10277415978025988) (lf 15348102357004) (lf 10277415978025988) (lf 10277415978025988)) (lf 25684696735) (lf 120483)) (node (node (lf 71179) (lf 213375) (lf 71179) (lf 71179)) (node (lf 11818533) (lf 15961199517704) (lf 11818533) (lf 11818533)) (lf 15971962423432) (lf 62772939)) (node (node (lf 10884489743) (lf 26883428376) (lf 10884489743) (lf 10884489743)) (node (lf 8386960926004390) (lf 15962004824078) (lf 8386960926004390) (lf 8386960926004390)) (lf 6128138514200037396) (lf 33484564149)) (node (node (lf 3361483273) (lf 33331671086) (lf 3361483273) (lf 3361483273)) (node (lf 10915272581735462) (lf 6204153822991396) (lf 10915272581735462) (lf 10915272581735462)) (lf 6237280849675981850) (lf 199555))) (node (node (node (lf 9703941) (lf 216399) (lf 9703941) (lf 9703941)) (node (lf 10351222040579618) (lf 16246161070122) (lf 10351222040579618) (lf 10351222040579618)) (lf 100933) (lf 64344805)) (node (node (lf 10346570253) (lf 51207214) (lf 10346570253) (lf 10346570253)) (node (lf 31855040165) (lf 5992632050796556) (lf 31855040165) (lf 31855040165)) (lf 5984585725245949964) (lf 62233261)) (node (node (lf 23794621065) (lf 53516316) (lf 23794621065) (lf 23794621065)) (node (lf 46488209) (lf 6204151675507732) (lf 46488209) (lf 46488209)) (lf 42519) (lf 66974455)) (node (node (lf 7610840062175368) (lf 27696602166) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 127669) (lf 8176265381054500) (lf 127669) (lf 127669)) (lf 113245) (lf 206101))) (node (node (node (lf 51726981) (lf 213345) (lf 51726981) (lf 51726981)) (node (lf 90789) (lf 9776440286216) (lf 90789) (lf 90789)) (lf 8036632798268098) (lf 62770887)) (node (node (lf 73231) (lf 58803808) (lf 73231) (lf 73231)) (node (lf 8468585999) (lf 8315625259687948) (lf 8468585999) (lf 8468585999)) (lf 10892381711) (lf 34288291503)) (node (node (lf 11415071237) (lf 28495620126) (lf 11415071237) (lf 11415071237)) (node (lf 32664022707) (lf 22053691428) (lf 32664022707) (lf 32664022707)) (lf 126615) (lf 66975475)) (node (node (lf 10069198377858062) (lf 28506630216) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 13081846043802) (lf 8319477576945706) (lf 13081846043802) (lf 13081846043802)) (lf 48719) (lf 198949))) (node (node (node (lf 9293625257364484) (lf 203119) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 25144679083) (lf 11425707740168) (lf 25144679083) (lf 25144679083)) (lf 14112034313) (lf 61197001)) (node (node (lf 23529856647) (lf 25002275856) (lf 23529856647) (lf 23529856647)) (node (lf 25682075303) (lf 12116139991054) (lf 25682075303) (lf 25682075303)) (lf 10892384785) (lf 65923827)) (node (node (lf 7471476828873860) (lf 28499290156) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 30698005) (lf 16241460828208) (lf 30698005) (lf 30698005)) (lf 56994457) (lf 33353327)) (node (node (lf 30241275545) (lf 30120394836) (lf 30241275545) (lf 30241275545)) (lf 21732012877868) (lf 54885) (lf 198961)))) (node (node (node (node (lf 83589) (lf 211273) (lf 83589) (lf 83589)) (node (lf 5263726381305709572) (lf 16247764342798) (lf 5263726381305709572) (lf 5263726381305709572)) (lf 34275684015) (lf 8530729332999330)) (node (node (lf 37558923) (lf 203137) (lf 37558923) (lf 37558923)) (node (lf 12868133) (lf 11014211902476) (lf 12868133) (lf 12868133)) (lf 61709003) (lf 8812479994762410)) (node (node (lf 10884489737) (lf 30104666136) (lf 10884489737) (lf 10884489737)) (node (lf 90673) (lf 8389842563551246) (lf 90673) (lf 90673)) (lf 32940337813) (lf 33484548789)) (node (node (lf 9857674860046344) (lf 25011713076) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 48064167) (lf 8315216164049956) (lf 48064167) (lf 48064167)) (lf 128733) (lf 209815))) (node (node (node (lf 9710085) (lf 214357) (lf 9710085) (lf 9710085)) (node (lf 48062119) (lf 25523167294) (lf 48062119) (lf 48062119)) (lf 5840189336398889988) (lf 62245573)) (node (node (lf 27552717451) (lf 47793718) (lf 27552717451) (lf 27552717451)) (node (lf 12117892221068) (lf 8174063136557068) (lf 12117892221068) (lf 12117892221068)) (lf 27567950477) (lf 12886153764588590)) (node (node (lf 12116140825740) (lf 65073180) (lf 12116140825740) (lf 12116140825740)) (node (lf 91699) (lf 8597238751192084) (lf 91699) (lf 91699)) (lf 60951) (lf 64874167)) (node (node (lf 15482395) (lf 47773750) (lf 15482395) (lf 15482395)) (node (lf 95803) (lf 8319476771639332) (lf 95803) (lf 95803)) (lf 25475613) (lf 217369))) (node (node (node (lf 10231303) (lf 197987) (lf 10231303) (lf 10231303)) (node (lf 119461) (lf 12116138418184) (lf 119461) (lf 119461)) (lf 8036632797480068) (lf 119401)) (node (node (lf 10615537167) (lf 83580) (lf 10615537167) (lf 10615537167)) (node (lf 6319525391) (lf 8316587332369420) (lf 6319525391) (lf 6319525391)) (lf 6020685853485732878) (lf 62773937)) (node (node (lf 4974933052512019460) (lf 34132786206) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 8527149196461202) (lf 13079022697510) (lf 8527149196461202) (lf 8527149196461202)) (lf 23374409) (lf 65918651)) (node (node (lf 21650814607) (lf 34143796296) (lf 21650814607) (lf 21650814607)) (node (lf 17205014647962) (lf 13492660766768) (lf 17205014647962) (lf 17205014647962)) (lf 114383) (lf 207141))) (node (node (node (lf 27017941639) (lf 205173) (lf 27017941639) (lf 27017941639)) (node (lf 31590276779) (lf 8174474916549640) (lf 31590276779) (lf 31590276779)) (lf 14114132489) (lf 127721)) (node (node (lf 6132957785691270) (lf 28491950096) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 32124526223) (lf 5992632319232014) (lf 32124526223) (lf 32124526223)) (lf 13040392777) (lf 65922739)) (node (node (lf 8139287) (lf 34136456236) (lf 8139287) (lf 8139287)) (node (lf 64318131) (lf 16241729263666) (lf 64318131) (lf 64318131)) (lf 65385161) (lf 34291441343)) (node (node (lf 30107057304) (lf 33344778336) (lf 30107057304) (lf 30107057304)) (lf 8471211551) (lf 54851) (lf 197939))))) (node (node (node (node (node (lf 9733) (lf 213303) (lf 9733) (lf 9733)) (node (lf 20003) (lf 66649212) (lf 20003) (lf 20003)) (lf 8470158879) (lf 117443)) (node (node (lf 40178309) (lf 215971) (lf 40178309) (lf 40178309)) (node (lf 8245948021818506) (lf 8315624722817032) (lf 8245948021818506) (lf 8245948021818506)) (lf 31329718981) (lf 28628523)) (node (node (lf 7259959083209862) (lf 39860248) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 32128196267) (lf 12113707819022) (lf 32128196267) (lf 32128196267)) (lf 109267) (lf 16808995381)) (node (node (lf 41759383) (lf 7471617203530798) (lf 41759383) (lf 41759383)) (node (lf 64318117) (lf 16244145182788) (lf 64318117) (lf 64318117)) (lf 47643) (lf 17556546632894))) (node (node (node (lf 75403) (lf 211277) (lf 75403) (lf 75403)) (node (lf 60123813) (lf 31730778220) (lf 60123813) (lf 60123813)) (lf 17480431529118) (lf 27576869)) (node (node (lf 53288587) (lf 83484) (lf 53288587) (lf 53288587)) (node (lf 14642600461) (lf 10189294020620) (lf 14642600461) (lf 14642600461)) (lf 105037) (lf 12814616116631596)) (node (node (lf 19499129481) (lf 45111324) (lf 19499129481) (lf 19499129481)) (node (lf 40815056912) (lf 16239310198804) (lf 40815056912) (lf 40815056912)) (lf 8599858840176788) (lf 8742593090398388)) (node (node (lf 40185481) (lf 30112006196) (lf 40185481) (lf 40185481)) (node (lf 93877) (lf 8174890991509540) (lf 93877) (lf 93877)) (lf 108235) (lf 203021))) (node (node (node (lf 43324037) (lf 214359) (lf 43324037) (lf 43324037)) (node (lf 85669) (lf 6905775927597064) (lf 85669) (lf 85669)) (lf 30791799493) (lf 8601235784829092)) (node (node (lf 27560057477) (lf 52528712) (lf 27560057477) (lf 27560057477)) (node (lf 89647) (lf 6907838048785420) (lf 89647) (lf 89647)) (lf 31867640461) (lf 66969319)) (node (node (lf 47000211) (lf 23395327006) (lf 47000211) (lf 47000211)) (node (lf 5516420955310408722) (lf 16375128563732) (lf 5516420955310408722) (lf 5516420955310408722)) (lf 126681) (lf 127609)) (node (node (lf 49100427) (lf 28502960186) (lf 49100427) (lf 49100427)) (node (lf 25684698795) (lf 8174891796815914) (lf 25684698795) (lf 25684698795)) (lf 24418845) (lf 220445))) (node (node (node (lf 52240007) (lf 202089) (lf 52240007) (lf 52240007)) (node (lf 15966584522888) (lf 5992631513925640) (lf 15966584522888) (lf 15966584522888)) (lf 52792967) (lf 24755145328712)) (node (node (lf 23526186631) (lf 37763088) (lf 23526186631) (lf 23526186631)) (node (lf 14914706983) (lf 8319473550413836) (lf 14914706983) (lf 14914706983)) (lf 16385086166214) (lf 32005804208)) (node (node (lf 24333593221) (lf 24204306476) (lf 24333593221) (lf 24333593221)) (node (lf 13919765) (lf 22858997802) (lf 13919765) (lf 13919765)) (lf 25473561) (lf 32828013)) (node (node (lf 25677344399) (lf 53540940) (lf 25677344399) (lf 25677344399)) (node (lf 32798253) (lf 16378886660144) (lf 32798253) (lf 32798253)) (lf 30257033889) (lf 204071)))) (node (node (node (node (lf 9739) (lf 205117) (lf 9739) (lf 9739)) (node (lf 87715) (lf 14521858017292) (lf 87715) (lf 87715)) (lf 25684700847) (lf 118467)) (node (node (lf 52765321) (lf 213919) (lf 52765321) (lf 52765321)) (node (lf 12868139) (lf 13074975194120) (lf 12868139) (lf 12868139)) (lf 15969948371080) (lf 62248651)) (node (node (lf 10876100109) (lf 24199063576) (lf 10876100109) (lf 10876100109)) (node (lf 32123997839) (lf 13488097363982) (lf 32123997839) (lf 32123997839)) (lf 109141) (lf 6705727163172169780)) (node (node (lf 48053911) (lf 27694505006) (lf 48053911) (lf 48053911)) (node (lf 93751) (lf 32791128144) (lf 93751) (lf 93751)) (lf 63051) (lf 33354337))) (node (node (node (lf 6836920372497540) (lf 210255) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 8034429470852228) (lf 15348108648484) (lf 8034429470852228) (lf 8034429470852228)) (lf 101059) (lf 30722597)) (node (node (lf 72205) (lf 51199006) (lf 72205) (lf 72205)) (node (lf 23801976461) (lf 13490529011724) (lf 23801976461) (lf 23801976461)) (lf 14649952781) (lf 62248621)) (node (node (lf 23794622089) (lf 48788508) (lf 23794622089) (lf 23794622089)) (node (lf 46489233) (lf 11289879398420) (lf 46489233) (lf 46489233)) (lf 45639) (lf 31780407)) (node (node (lf 56963733) (lf 25012237366) (lf 56963733) (lf 56963733)) (node (lf 127671) (lf 8316590553594916) (lf 127671) (lf 127671)) (lf 104091) (lf 220433))) (node (node (node (lf 51714693) (lf 215387) (lf 51714693) (lf 51714693)) (node (lf 61170343) (lf 5991119685426184) (lf 61170343) (lf 61170343)) (lf 28642216581) (lf 62771943)) (node (node (lf 14041896524426) (lf 54101582) (lf 14041896524426) (lf 14041896524426)) (node (lf 8468586023) (lf 6908250365648908) (lf 8468586023) (lf 8468586023)) (lf 16247378252940) (lf 66969263)) (node (node (lf 76309) (lf 26885001246) (lf 76309) (lf 76309)) (node (lf 32664021683) (lf 12254120535076) (lf 32664021683) (lf 32664021683)) (lf 108183) (lf 17144231350488)) (node (node (lf 81439) (lf 34140126266) (lf 81439) (lf 81439)) (node (lf 33738815147) (lf 8176266186360874) (lf 33738815147) (lf 33738815147)) (lf 58043085) (lf 217375))) (node (node (node (lf 70153) (lf 203117) (lf 70153) (lf 70153)) (node (lf 5372023466279846922) (lf 8174062599686152) (lf 5372023466279846922) (lf 5372023466279846922)) (lf 102985) (lf 33481412297)) (node (node (lf 27829019279) (lf 23391656976) (lf 27829019279) (lf 27829019279)) (node (lf 25682075307) (lf 10189562456078) (lf 25682075307) (lf 25682075307)) (lf 8389164117101710) (lf 124531)) (node (node (lf 12389946041476) (lf 26888671276) (lf 12389946041476) (lf 12389946041476)) (node (lf 15717393941) (lf 13080364874800) (lf 15717393941) (lf 15717393941)) (lf 59093717) (lf 32828013)) (node (node (lf 7824008820894862) (lf 33340059726) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 32795165) (lf 8598481338927166) (lf 32795165) (lf 32795165)) (lf 30257297568) (lf 203051)))) (node (node (node (node (lf 69253) (lf 200005) (lf 69253) (lf 69253)) (node (lf 10280715588487714) (lf 28356681740) (lf 10280715588487714) (lf 10280715588487714)) (lf 34275686063) (lf 124611)) (node (node (lf 3938827) (lf 217471) (lf 3938827) (lf 3938827)) (node (lf 14641550885) (lf 16236078473224) (lf 14641550885) (lf 14641550885)) (lf 104011) (lf 62772907)) (node (node (lf 6581131785) (lf 27420301336) (lf 6581131785) (lf 6581131785)) (node (lf 8385998717799566) (lf 16236883779598) (lf 8385998717799566) (lf 8385998717799566)) (lf 6128983214411523092) (lf 32947153589)) (node (node (lf 19244814706696) (lf 45676590) (lf 19244814706696) (lf 19244814706696)) (node (lf 10915272581735446) (lf 6696735035905060) (lf 10915272581735446) (lf 10915272581735446)) (lf 114397) (lf 199939))) (node (node (node (lf 18092549) (lf 221519) (lf 18092549) (lf 18092549)) (node (lf 10351220965000198) (lf 23644119088) (lf 10351220965000198) (lf 10351220965000198)) (lf 11428729413) (lf 61196997)) (node (node (lf 10346576397) (lf 47269428) (lf 10346576397) (lf 10346576397)) (node (lf 31855040141) (lf 6203738284902412) (lf 31855040141) (lf 31855040141)) (lf 5984586550283113484) (lf 16317982808236)) (node (node (lf 23798817421) (lf 54041628) (lf 23798817421) (lf 23798817421)) (node (lf 90797) (lf 6274932737073172) (lf 90797) (lf 90797)) (lf 48711) (lf 65400551)) (node (node (lf 79387) (lf 28501911606) (lf 79387) (lf 79387)) (node (lf 65366681) (lf 8317002870458404) (lf 65366681) (lf 65366681)) (lf 25475669) (lf 211225))) (node (node (node (lf 6907426824589445) (lf 215393) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 46484105) (lf 8383657005292552) (lf 46484105) (lf 46484105)) (lf 7473132551373956) (lf 62770855)) (node (node (lf 6316368399) (lf 58820192) (lf 6316368399) (lf 6316368399)) (node (lf 14914708015) (lf 8385994004389900) (lf 14914708015) (lf 14914708015)) (lf 14918915655) (lf 34288279215)) (node (node (lf 11422413333) (lf 30106239006) (lf 11422413333) (lf 11422413333)) (node (lf 32664020627) (lf 15964972306468) (lf 32664020627) (lf 32664020627)) (lf 8670640303869078) (lf 66975467)) (node (node (lf 10069198377856014) (lf 30117249096) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 17205419664554) (lf 13080343903280) (lf 17205419664554) (lf 17205419664554)) (lf 65119) (lf 199973))) (node (node (node (lf 20573393543) (lf 205711) (lf 20573393543) (lf 20573393543)) (node (lf 31587130027) (lf 6204150064894984) (lf 31587130027) (lf 31587130027)) (lf 14114132549) (lf 119525)) (node (node (lf 27824823943) (lf 26881331216) (lf 27824823943) (lf 27824823943)) (node (lf 23802498703) (lf 12253578945550) (lf 23802498703) (lf 23802498703)) (lf 13040393801) (lf 64349875)) (node (node (lf 14592727393412) (lf 30109909036) (lf 14592727393412) (lf 14592727393412)) (node (lf 15717386773) (lf 16378899782704) (lf 15717386773) (lf 15717386773)) (lf 59093705) (lf 33353279)) (node (node (lf 30241275537) (lf 33341632596) (lf 30241275537) (lf 30241275537)) (lf 11126790593468444) (lf 58981) (lf 201009)))) (node (node (node (node (lf 99973) (lf 213321) (lf 99973) (lf 99973)) (node (lf 47536805) (lf 28363014180) (lf 47536805) (lf 47536805)) (lf 34275683999) (lf 117349)) (node (node (lf 40704651) (lf 205185) (lf 40704651) (lf 40704651)) (node (lf 6588484109) (lf 6202226456402956) (lf 6588484109) (lf 6588484109)) (lf 53843595) (lf 121453)) (node (node (lf 9575649051678728) (lf 33325903896) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 6589012497) (lf 11291507836948) (lf 6589012497) (lf 6589012497)) (lf 32939281045) (lf 32943483573)) (node (node (lf 19253271211016) (lf 26890768436) (lf 19253271211016) (lf 19253271211016)) (node (lf 48064151) (lf 6274934884556836) (lf 48064151) (lf 48064151)) (lf 113307) (lf 222127))) (node (node (node (lf 18098693) (lf 217429) (lf 18098693) (lf 18098693)) (node (lf 45960839) (lf 5005819820644360) (lf 45960839) (lf 45960839)) (lf 5840189336935760900) (lf 62245541)) (node (node (lf 27560057483) (lf 51211318) (lf 27560057483) (lf 27560057483)) (node (lf 16241464267940) (lf 8314800625960972) (lf 16241464267940) (lf 16241464267940)) (lf 31863445133) (lf 12885122300288046)) (node (node (lf 12116140825736) (lf 63516) (lf 12116140825736) (lf 12116140825736)) (node (lf 7933291059) (lf 13076585806868) (lf 7933291059) (lf 7933291059)) (lf 6165082517612825622) (lf 66973415)) (node (node (lf 41760403) (lf 34139077686) (lf 41760403) (lf 41760403)) (node (lf 16545331) (lf 12116929044518) (lf 16545331) (lf 16545331)) (lf 24422989) (lf 220441))) (node (node (node (lf 37556871) (lf 200035) (lf 37556871) (lf 37556871)) (node (lf 61164169) (lf 13078211099656) (lf 61164169) (lf 61164169)) (lf 101959) (lf 24755145329764)) (node (node (lf 21378702987) (lf 99964) (lf 21378702987) (lf 21378702987)) (node (lf 14910510631) (lf 8598062311177228) (lf 14910510631) (lf 14910510631)) (lf 6020685853485730830) (lf 62771889)) (node (node (lf 4974933053048890372) (lf 6345167264046124) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 8527424074368146) (lf 22322126886) (lf 8527424074368146) (lf 8527424074368146)) (lf 31765077) (lf 17488499299514)) (node (node (lf 25677872795) (lf 27702369356) (lf 25677872795) (lf 25677872795)) (node (lf 8809174868251802) (lf 8176266991667248) (lf 8809174868251802) (lf 8809174868251802)) (lf 130783) (lf 208165))) (node (node (node (lf 52761223) (lf 203659) (lf 52761223) (lf 52761223)) (node (lf 31590274699) (lf 8315212405953544) (lf 31590274699) (lf 31590274699)) (lf 5912387943877872708) (lf 119497)) (node (node (lf 7258857692533894) (lf 30102568976) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 25681548967) (lf 8314800894396430) (lf 25681548967) (lf 25681548967)) (lf 10891858449) (lf 8813030826419378)) (node (node (lf 14430743) (lf 6556686083450926) (lf 14430743) (lf 14430743)) (node (lf 24340417173) (lf 13494560786494) (lf 24340417173) (lf 24340417173)) (lf 56988313) (lf 34290392767)) (node (node (lf 30107057296) (lf 58783840) (lf 30107057296) (lf 30107057296)) (lf 17062196791) (lf 6381115388755739682) (lf 199987))))) (node (node (node (node (node (lf 34309) (lf 214327) (lf 34309) (lf 34309)) (node (lf 22051) (lf 8953903038656608) (lf 22051) (lf 22051)) (lf 17062194735) (lf 117411)) (node (node (lf 52761221) (lf 221561) (lf 52761221) (lf 52761221)) (node (lf 8245948290253962) (lf 8597099701624840) (lf 8245948290253962) (lf 8245948290253962)) (lf 31325522569) (lf 29152811)) (node (node (lf 74257) (lf 21246262296) (lf 74257) (lf 74257)) (node (lf 32123999887) (lf 8174888038719502) (lf 32123999887) (lf 32123999887)) (lf 108227) (lf 16271059509)) (node (node (lf 48050839) (lf 25010140206) (lf 48050839) (lf 48050839)) (node (lf 64318101) (lf 31180509264) (lf 64318101) (lf 64318101)) (lf 48667) (lf 8989227831901374))) (node (node (node (lf 83595) (lf 212301) (lf 83595) (lf 83595)) (node (lf 60115589) (lf 31733923948) (lf 60115589) (lf 60115589)) (lf 17480431525022) (lf 28625477)) (node (node (lf 44906123) (lf 99868) (lf 44906123) (lf 44906123)) (node (lf 11815437) (lf 11291505739788) (lf 11815437) (lf 11815437)) (lf 10354461197) (lf 6561611424266754092)) (node (node (lf 21647138445) (lf 45636636) (lf 21647138445) (lf 21647138445)) (node (lf 46489261) (lf 6203739358644244) (lf 46489261) (lf 46489261)) (lf 8600133718083732) (lf 16868812368052)) (node (node (lf 21649238665) (lf 33333243956) (lf 21649238665) (lf 21649238665)) (node (lf 48065177) (lf 8315628480913444) (lf 48065177) (lf 48065177)) (lf 128723) (lf 211217))) (node (node (node (lf 51712645) (lf 221527) (lf 51712645) (lf 51712645)) (node (lf 43862665) (lf 9639001331720) (lf 43862665) (lf 43862665)) (lf 28641168005) (lf 29151847)) (node (node (lf 11839114384516) (lf 53560908) (lf 11839114384516) (lf 11839114384516)) (node (lf 6589011495) (lf 8315212942824460) (lf 6589011495) (lf 6589011495)) (lf 16247378252996) (lf 62770895)) (node (node (lf 47001235) (lf 24200636446) (lf 47001235) (lf 47001235)) (node (lf 25146780339) (lf 16787446997012) (lf 25146780339) (lf 25146780339)) (lf 111255) (lf 31779433)) (node (node (lf 3899402765) (lf 30113579066) (lf 3899402765) (lf 3899402765)) (node (lf 25684698779) (lf 8315629286219818) (lf 25684698779) (lf 25684698779)) (lf 32815645) (lf 210207))) (node (node (node (lf 43855495) (lf 207209) (lf 43855495) (lf 43855495)) (node (lf 87595) (lf 6203737748031496) (lf 87595) (lf 87595)) (lf 60661447) (lf 65393383)) (node (node (lf 27821153927) (lf 21244165136) (lf 27821153927) (lf 27821153927)) (node (lf 14910508559) (lf 8601223407130636) (lf 14910508559) (lf 14910508559)) (lf 15283559959694) (lf 62511280)) (node (node (lf 28628560517) (lf 12392623794220) (lf 28628560517) (lf 28628560517)) (node (lf 30698035) (lf 15965777612842) (lf 30698035) (lf 30698035)) (lf 31765065) (lf 64117)) (node (node (lf 7821947101064334) (lf 34144844876) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 32798237) (lf 16791205093424) (lf 32798237) (lf 32798237)) (lf 30257297624) (lf 208167)))) (node (node (node (node (lf 34315) (lf 209815) (lf 34315) (lf 34315)) (node (lf 91811) (lf 15346491738124) (lf 91811) (lf 91811)) (lf 25684700831) (lf 118435)) (node (node (lf 52769417) (lf 210303) (lf 52769417) (lf 52769417)) (node (lf 6588487181) (lf 8175849306094600) (lf 6588487181) (lf 6588487181)) (lf 8177644761352328) (lf 62248619)) (node (node (lf 6581132809) (lf 24467500056) (lf 6581132809) (lf 6581132809)) (node (lf 32128196239) (lf 8176262428264462) (lf 32128196239) (lf 32128196239)) (lf 15725791765) (lf 6705727369733253172)) (node (node (lf 6414433838244998) (lf 28499814446) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8470160935) (lf 16248977021032) (lf 8470160935) (lf 8470160935)) (lf 38427) (lf 32830049))) (node (node (node (lf 68101) (lf 213327) (lf 68101) (lf 68101)) (node (lf 85543) (lf 16246159497252) (lf 85543) (lf 85543)) (lf 102083) (lf 26511909)) (node (node (lf 6047408653) (lf 14041901471788) (lf 6047408653) (lf 6047408653)) (node (lf 31856089771) (lf 21511577612) (lf 31856089771) (lf 31856089771)) (lf 5984586550283113540) (lf 62245581)) (node (node (lf 23798817423) (lf 14593515615260) (lf 23798817423) (lf 23798817423)) (node (lf 90799) (lf 8174064210298900) (lf 90799) (lf 90799)) (lf 45591) (lf 33353271)) (node (node (lf 42283657) (lf 26891292726) (lf 42283657) (lf 42283657)) (node (lf 65367705) (lf 8598065532402724) (lf 65367705) (lf 65367705)) (lf 128667) (lf 198933))) (node (node (node (lf 43330181) (lf 207763) (lf 43330181) (lf 43330181)) (node (lf 85641) (lf 6202225919532040) (lf 85641) (lf 85641)) (lf 30789700229) (lf 61197991)) (node (node (lf 14041895736452) (lf 55658068) (lf 14041895736452) (lf 14041895736452)) (node (lf 6589009423) (lf 12113439383564) (lf 6589009423) (lf 6589009423)) (lf 16247378249868) (lf 62758575)) (node (node (lf 7121154581) (lf 27421874206) (lf 7121154581) (lf 7121154581)) (node (lf 32662447763) (lf 13078754262052) (lf 32662447763) (lf 32662447763)) (lf 126663) (lf 33356411)) (node (node (lf 10069194215795726) (lf 27432884296) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 25145726619) (lf 15965762920490) (lf 25145726619) (lf 25145726619)) (lf 30122813644) (lf 218399))) (node (node (node (lf 9804456457) (lf 209261) (lf 9804456457) (lf 9804456457)) (node (lf 5372024290913567754) (lf 8314800089090056) (lf 5372024290913567754) (lf 5372024290913567754)) (lf 14112034373) (lf 61198025)) (node (node (lf 23529856651) (lf 24196966416) (lf 23529856651) (lf 23529856651)) (node (lf 23802500751) (lf 11428945218574) (lf 23802500751) (lf 23802500751)) (lf 10892384841) (lf 30729779)) (node (node (lf 14588969297028) (lf 27425544236) (lf 14588969297028) (lf 14588969297028)) (node (lf 13912597) (lf 23664304176) (lf 13912597) (lf 13912597)) (lf 56994505) (lf 130687)) (node (node (lf 7824008685366414) (lf 54065230) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 32791069) (lf 15968447275070) (lf 32791069) (lf 32791069)) (lf 30257295520) (lf 204075)))) (node (node (node (node (lf 71301) (lf 204101) (lf 71301) (lf 71301)) (node (lf 10280714512909316) (lf 15346492262414) (lf 10280714512909316) (lf 10280714512909316)) (lf 34275686047) (lf 124579)) (node (node (lf 11278859) (lf 219519) (lf 11278859) (lf 11278859)) (node (lf 11818509) (lf 16373517950984) (lf 11818509) (lf 11818509)) (lf 20748875) (lf 65918635)) (node (node (lf 10876099081) (lf 27688737816) (lf 10876099081) (lf 10876099081)) (node (lf 8386960926004366) (lf 16786641690638) (lf 8386960926004366) (lf 8386960926004366)) (lf 6128982939130169364) (lf 33484557013)) (node (node (lf 9857674860046344) (lf 34136980526) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 10915272581729302) (lf 11704343745572) (lf 10915272581729302) (lf 10915272581729302)) (lf 113363) (lf 201607))) (node (node (node (lf 5511685) (lf 211285) (lf 5511685) (lf 5511685)) (node (lf 10351222038742022) (lf 16246162642992) (lf 10351222038742022) (lf 10351222038742022)) (lf 13578312261) (lf 61196965)) (node (node (lf 4830535840238408708) (lf 51210292) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 31856089741) (lf 6696319497816076) (lf 31856089741) (lf 31856089741)) (lf 5984586550283110412) (lf 122479)) (node (node (lf 23798817417) (lf 55617564) (lf 23798817417) (lf 23798817417)) (node (lf 46488209) (lf 8597101312237588) (lf 46488209) (lf 46488209)) (lf 60999) (lf 65400503)) (node (node (lf 8141339) (lf 30112530486) (lf 8141339) (lf 8141339)) (node (lf 127641) (lf 15964957614116) (lf 127641) (lf 127641)) (lf 25475661) (lf 213273))) (node (node (node (lf 69127) (lf 217441) (lf 69127) (lf 69127)) (node (lf 61170341) (lf 10188757149704) (lf 61170341) (lf 61170341)) (lf 8036082504795268) (lf 60657319)) (node (node (lf 10611335695) (lf 65095288) (lf 10611335695) (lf 10611335695)) (node (lf 14911036943) (lf 8597100238495756) (lf 14911036943) (lf 14911036943)) (lf 6020685853485732934) (lf 8953285932850350)) (node (node (lf 11422415381) (lf 33327476766) (lf 11422415381) (lf 11422415381)) (node (lf 6556824359486610) (lf 16239850215460) (lf 6556824359486610) (lf 6556824359486610)) (lf 111193) (lf 66975419)) (node (node (lf 5155429569463331854) (lf 33338486856) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17205419664538) (lf 8316592164207664) (lf 17205419664538) (lf 17205419664538)) (lf 48671) (lf 202021))) (node (node (node (lf 38081159) (lf 218023) (lf 38081159) (lf 38081159)) (node (lf 25144153739) (lf 6907837511914504) (lf 25144153739) (lf 25144153739)) (lf 10890807817) (lf 61197001)) (node (node (lf 27829018247) (lf 27418204176) (lf 27829018247) (lf 27829018247)) (node (lf 32124526247) (lf 21512101902) (lf 32124526247) (lf 32124526247)) (lf 10892382737) (lf 65924851)) (node (node (lf 14592728181380) (lf 33331146796) (lf 14592728181380) (lf 14592728181380)) (node (lf 47539877) (lf 16791216646192) (lf 47539877) (lf 47539877)) (lf 65389273) (lf 33349183)) (node (node (lf 30241272465) (lf 55638100) (lf 30241272465) (lf 30241272465)) (lf 97855) (lf 54887) (lf 203057)))) (node (node (node (node (lf 71303) (lf 214345) (lf 71303) (lf 71303)) (node (lf 45435525) (lf 29973626916) (lf 45435525) (lf 45435525)) (lf 34275679903) (lf 28627557)) (node (node (lf 44898955) (lf 51191824) (lf 44898955) (lf 44898955)) (node (lf 14642600485) (lf 9776977157132) (lf 14642600485) (lf 14642600485)) (lf 61710027) (lf 14657821229)) (node (node (lf 9575653213215756) (lf 39909400) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 20897309677584) (lf 12116141563924) (lf 20897309677584) (lf 20897309677584)) (lf 8600134121530564) (lf 17075377129684)) (node (node (lf 19253271209992) (lf 27427641396) (lf 19253271209992) (lf 19253271209992)) (node (lf 64843443) (lf 6697147352768548) (lf 64843443) (lf 64843443)) (lf 114379) (lf 201993))) (node (node (node (lf 18106885) (lf 221525) (lf 18106885) (lf 18106885)) (node (lf 60645031) (lf 11013942417416) (lf 60645031) (lf 60645031)) (lf 28642218693) (lf 64342725)) (node (node (lf 23257750149) (lf 48842298) (lf 23257750149) (lf 23257750149)) (node (lf 16241464267916) (lf 8596275604768780) (lf 16241464267916) (lf 16241464267916)) (lf 31867640517) (lf 66969323)) (node (node (lf 12116140824712) (lf 66649116) (lf 12116140824712) (lf 12116140824712)) (node (lf 15450532403) (lf 8598063384919060) (lf 15450532403) (lf 15450532403)) (lf 111315) (lf 66973367)) (node (node (lf 41760395) (lf 26892341306) (lf 41760395) (lf 41760395)) (node (lf 16545323) (lf 6697148158074922) (lf 16545323) (lf 16545323)) (lf 32815701) (lf 211229))) (node (node (node (lf 39654023) (lf 202083) (lf 39654023) (lf 39654023)) (node (lf 90761) (lf 21510529032) (lf 90761) (lf 90761)) (lf 20746823) (lf 24753131276360)) (node (node (lf 23526186635) (lf 66668158) (lf 23526186635) (lf 23526186635)) (node (lf 14914706987) (lf 13487828928524) (lf 14914706987) (lf 14914706987)) (lf 6020685853350202382) (lf 62247601)) (node (node (lf 24333593235) (lf 6556273498151980) (lf 24333593235) (lf 24333593235)) (node (lf 8527424342803602) (lf 16377557605414) (lf 8527424342803602) (lf 8527424342803602)) (lf 23374361) (lf 64123)) (node (node (lf 21650812559) (lf 28507678796) (lf 21650812559) (lf 21650812559)) (node (lf 15493661) (lf 8317004481071152) (lf 15493661) (lf 15493661)) (lf 114335) (lf 197927))) (node (node (node (lf 20573393541) (lf 211321) (lf 20573393541) (lf 20573393541)) (node (lf 6556273527833738) (lf 6908249828777992) (lf 6556273527833738) (lf 6556273527833738)) (lf 5911824443228325896) (lf 65393353)) (node (node (lf 7259957204161670) (lf 33323806736) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 23533014671) (lf 11701390955534) (lf 23533014671) (lf 23533014671)) (lf 13040392721) (lf 125557)) (node (node (lf 8138247) (lf 24204830766) (lf 8138247) (lf 8138247)) (node (lf 32930883237) (lf 25543352382) (lf 32930883237) (lf 32930883237)) (lf 65385113) (lf 17557085609182)) (node (node (lf 15414813339792) (lf 34150087776) (lf 15414813339792) (lf 15414813339792)) (lf 8471207455) (lf 118501) (lf 202035))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19f867a1b694ae027845a31e8c8654a9522215854a53c986634284662fe8fc244590b9152c6c25fc809e635844e1dd8412142813e152868934fd8d6113841234f94f23549512638c7761b0877e54687321ac86ae37a828a54c86e652b4d5334f94f263587821134d3f10f8512635844e159856254a948e1f08d3e54486ca63886ce19e94ae54c848a12d98e65399526324846630f8fce3548f373cd90dd34fd8d611387761b084a6540841263b828a52b86e654c8dea12284b61ac94e6549871a1cc8d3d63bd8d611387761b084a654084121ab871a12284b61cc94e65498d3f5468c921668d3e19058eb4448fbd635c40a12294e5457d8b613744cf265895a4b7444f11384ce159915d475c46a02d94a5457c4b61298dd5133d8ea11394f26328fd23c984ce12990276359501113c44e544902602786ca52b502711395121b084121168c821b3953134fcfee1198cbb3cc8fc51a2c4121168c865488c7a54a84a6540948e265895a45791d5133c6c2129950210485121a284ce53c468b1a284b61298dd11a2c6c2152851212294e663a844e544841234a8506183860a529951a02d871e1188fbe3f08f263cb90264308f2a3fe90ba1a2845a0178096029809e523952252b812a2158286009468b12d952612294e6324844e5448c3a31e8c86320952a54895322158dde32e8bfa1a28e0e34f800a21e454b14484a6540841200b813e116948e31e854a54a58eb12998e21229865639c94a256984254858e316284a6540841212284b653985a2167952e5298d2a05198df141856637550d70d494bd147c85e03289c632988d5113c6c2104844e52b809e435845a30197ee0a286c214758d334284d5633c73254650d711394ae1b084a610490d653c848a12d98c65399866549871a6328c925fb8fd237a8f2654c90c23108cba3a294be0d48771346cd163468b61632c51212998ce54058c753c851212998d254050d711394ae0a2809e1b08412435851e1ab50d7144828a02784a654084121e284ee54690d630a805a02b848a12d94e6549859a324989711a86423ef91123f950d70a2809e1b084125fb851f1d582d9113c6c2129950211394f214785121598562110952a52383921b9953212284b637a94e65498c9230f925a1e2951a16686423fb8f324328f4732e8e8a390451f1478c821b99531147c4121b0845a14780965238392492451f025948e1298542540444f1b084a65408412435844e133c51e148948e54a809631e8459113c6c2632871a43584b654984ce129848a61994e654084123d18c0631e8c8611398961ad952a548894a0128d0a25684d65238fd20658f260838fe61914f471b098c654c8c4232484121168032017809602986b6523952230888563d1894a2568d6a54a58c71048c8237a845a00c86b5435c4ce1b084a6144844212284b653998665498c92631952a3428c3e1358fd23c990c24358cba5ff8e8a382953237a8e41631c512129950215c948e63198db3f48f26635cfe619058cb13384a654098ca14498d312284b653998665498c921198fc23cb8fd6633d8c6135948e342857254a58cb1b084ce1299502104848a12d94e6619952632484663f08f2e3f598c652380961168c7a54a8d0a14884d5631c12e14784d1626cdb654a501316c94f216285ca17198991f8c39204b852e1f884d262d9011630c85a0298c8622b58bf2868a1e54898bb21680a632188b162dd1123f458b33f091163fe499f09a94bd265c99e2cc899562bc93a26642e701088ca0b98afa24858ab37a86b9629d0fa3eb58a3314807610d589f34c8152142515f051863632d915e1168c0231e85061838dc93d1c12e3d18f263ef8fd211984d21c6867a1dd86ae5444f473d1902605b82ae21e589b529952e0518d2a141589730e8c7a54a8d0a1358d4a3f4911243551d75238636529827208591d5624cb922b68bd1623c40e02d85b611a588b3d398874488f8d081ca7a3e5910a4224203080803e0814e4b37a86fe392588353586de52b587f02c8c9211a587b0548b6161dc146347850d61cccaa3448dad61bcbb23bf8b5627252bf14687824af586b29c8335410d0ee4105867539950216394f1618cbb22ba8bd1608cbb2608585f2ed981d242c13e156818d241c90a2418aa9616cd2e14158571ed98533ad8eb230d584f5fe83de612c37e016584723188ca1204927324846d246c9262a18919610c85a28e8c7e22d583f3108e8e330583b3498d222d84ccb4469071331ccca2f88cc560dcb8228998330e5982f41d982b4428f85609c92e258581b2ba8bb26068b322f3582324c89cd607c8c2275581b2308bb227358173ab8f05604cbb22e58bcd603c932263580b34a850d601c33a600cf8e4488f691eacf9e42c912d1e9c7aa2d787a55ffcd0a35157fb0c4837a0f7461b18684812c0c3820f44a572818a562c08a295fdc3020e8414304e81422d857f33098c02027845916fc40e16f877e13557ef0a286b55fac40610b57e70248191) (ReplayFast.packedGroup 6 0x3186be5298c221648f31166c58a3048caa143952e16594f1118d50210794e6118858a1679866168859a529952e546814634a878a143446354084624448fa62414bf72fa9525241c01a535840614d8f2e54c86f6241952a314842a10b9882017807e0a28c4254849071078dea2fd86f600694d610194125058c7234f842610b98823178c4a5fb9522549873e21680a228e890622c4d3f31c801a535805e01f807601c952252b948e2168a3a34f4f2f1018c5a1b88429118d4e6540846242e86c21bc8f2d409d52a3b697fd351d8d654a952e3418d453cbc01a5358406540853652b807640944633ef801a53584061c68f2e1188be200098963f9842d625c01a14d94d542ed502107801a53590ba1ab86b637a953214d801a5358c5a1dd84061b8842a3eb90fa405989562fc7764beceda1f950bb540828a42e52bf2528d49432c97e22d50bb00694d614d801a53594ae01d840662090271098fe73ea91163fa86413d1c40614584d13ccc50e53c4f2f00694d6101871a1cd8466539444f04b801a535951a101844e1df84d1113cfa600694d601c840611384252fdc6f61ce828e1ad444f11394e63f58f2e3f08fa600694d601c951a2fd952a35ecc525fa4bf71b0801a535840635e953231c97ea2f88c4a11995261c78bf65444f2b36f95253c9cade2aa4d7b00686e25354c4328e82e92fdcdea2face9639047e33568c35113c44e1289525113cfa600694d601c840631284361b0841600694d662086c61b8951254c873637a97ed006c48a006428743e90c9009c38a0e18059006cc4242e94f253984a661984b65498c92006806e3c99025006c01a1bb8c4211392ca42e94f2343952e342952a2fd801a53984b65498c9212998661038572523812e0a187e2546861e52980b66238fc26338f2e0a0828a3ca80251f8c43e00686ee53984b65498c924be90ba129986653c840e11384121df98ca63187e23f5871a52b8f2e0a297ee3f08c2a11a80ae016428700686ee42e84a6619844e4bf401b53984b65498c9242e84a661994f2103844e544801a3f58fda3cb8f323f08ffe11a80160a18bf21e086850a1d5120a1843a11090ba129986653c840e53984b65498c92544801a3f58f2e3f0846a0058fda3cc8ffe3f48f26430844e1e086862fa8dda3d142870068fda3cc8ffe42e84a66198c421138d7a4ae92be1dd828535ed4e642e94f210384a661984b65498c920068fd63cb8fc2119871e546988e529846a02b90e23f48f263f992fa3109502187952e1918d7a08389a240b81f9006d4e612d952632490ba129986653c8c42113878210384d61348bf2004801a11a98b21a1406f1038fbe3f4846a00484d9009c02601b94ad4bed8be4be9512636804a00b90ba129986653994f2103841212d86ee549845a3248c06119871a1ad58bf4be9512636812600b90ba129986653c840e31084123f08f2e3f584da342952a31e86ee11652fb04990ba129986653c840e31092fa3f08f2e3f5878213452fb04998be63692fa00b90ba129986653994f21038c421138412119846a623871a1c78016529951a077861e54b8d0e1368fd63f68f2e3cc90e23ff8d763b7884a1dd86860a18dde1168c8254c58db42e84a661998e654498da42e94f2103878263258cf10e90ba53c840e1048fc23cb8fd663358bf63794e54bed2fa62f98e710e804a42e84a661994f2103841263998cf63287761df98ce1ab58e742e84a661998db31098da54052fb53984b65498c9262f843a110812601490ba129986653c840e310844e10495121e092fa134838a6158fd23f58fda3058f263cb8f324308fc23ff846a00586862fa8f473778f4654c58e3343952d62fd4e662f98df32484b654958d73b6952962fc12642e94f21038c42129986662f87761348fd63cb8fc211392ba539988e52981361c194ae52390ba53c840e11387e162fd0ba12998664afcc4211392ba42e94f212995021bb92be54458973b387e545cd48e54a885a548899625691715fcc3861eb50f337a953142ec4b61298dd212d952612294e6324840a31084a654090ba52980b6167989542ecd2a12d84a6104814618398dd40bc3c652f428712294e6102844e1c2870654c94ae37782861a14ff70c887713d7c40a162846611a871e02d951a18194a5310c4a65408c4214484a65408412150948e025845a3d7870a54c4f5f14484a6540854654a851a53c8d1e10485425238096116813e14287763de952240b844e315848a12d86ee1c194e6246951252b840a62f8dde0a186863fd8f263d790f20ae87de386502f01e870652b4f7b02589860674f3b2868a1e5488d532168d3f26188b525fc97e25c8b61310cc7a15195291b6cf3a3de468b0328aa919fc85a22d467b40b90ea43d454b4458fe9113cd3e635844e1dd86c2104854a320845a00c809e62a94ae1b29511152c4b65498d3e635844e104953219e951263886e653c854a52b467b12d9526310848a5398c9234f98d611386c21298412)) (q (ReplayFast.packedGroup 6 0x10786f637a86b504ac28200780ce107801a535840637d87a21e486b653c951a1b086f21bd852652b953201d8c5a10d8fa64448fd216f863d003c282033841e00694d65049416003894a25f82b2548948e317807e04a88761f9887600694d601f8c5e215828210185d217284362868fb621e909e40c4877006854e53547e700694d6101816e3d290fa3eb85d210d412b049812e04a94f2529855e34786eb1778505172c39252b94be1bc83520b8400f007877603385ca00345d3107801a53586c21b890f21ad45cb15794f215b948e04b801a5358072144840636f8db6549952e16a8d0e4578fa5003c01e033841e00694d6505800e1e28d1e54685ca141813e051948e529854e36d952e60585d23bb92c5172c65e03342b763a8fa5003c01a53594f2149800e01794f20078776033801a535840636f8db6549952e16a8d0e3e991123f484d616e82b50a4cc063088d69003c29204994f20078776033841e00694d6101852636f8db6549952e3128d0e32384de3f690fa3eb90be16a800e01d8bfa52b8dda1bc97ed16ac01a5358c4a5fa449726781a10a4d4f20338292523899e065429300694d6149801e1dd80ce101807204b8dbe36d952654b8c4a34384de3f690fa3eb842d0a0c04a00c82920a08512007801a5359412505854e149855252394f254a87a206782b325e898a2d84283006828a52b801e1aa86960a48282015803201280ce107988216a952a17282b254c8c720aec01a53580761018e423938e9628695260ae8c4a3d984364278fb50acc01a53580761018c5a10d8fb243a8f620ae82b22868a1e12583225488d161dc8c7622c8c362bd84c22318921172c39252f948e09a856e06345ab0a2801a62094d610194ae6288fae43e9016007859b1dd8ed21f9449750494162868a1e5488c76432446316c82b712594e5007c0ce00694d6007841e17286b237a95321ab828a52b86ea118859a3a28406316807610d8fb243a8f620a4828216a87720e483225238c420ad45cb1cd94e61cc951a1c6846200780ce107801a5358f2e54c8dea62a804a0a294ae620807621d8bf600694d61018c4a324843617291123e94f2f007801a53586e2494801a53586e24cd87ce4d44e170a28cc302482d9172c01a53584063ef8fd21198d0216285ca53c980a54b49073bb8d7521dc01a53584063008c3a31984365498fa632491123ef887611985b253c45ab118801e033841e00694d610186b21ab8c0630a8dea00c82820a2953252b8c5a01d86ea10d8faa3ec911643a90c63d882ba0ac8a1a2878322548877222c8e8a130849623695265398c92330446300694d61078462033401f033841e00694d600784631538526154948e53c952a04f8d1e16a401f00694d61bd953231686f252b80761b080ce107840610d8fa64448fbe3f4846200789061af871a1cc873654694e634094f2156813e16a84fe4048d2a380c5de54b94a63258d4702d8471340c5b21df84d61348bee0048471241c01a535840631686c201d84363eb90fa436804a00c94be09a890a063819253c856e2414c43015803201294125058a1a28795223408c4253c4d0315685aa6278c0234b88b62608b61310ca1e548801a5358406316807610d8fae43e90da3108c764094c432879522286805600c801a5358c5a22d8f3a241c94a54a8eda3428d4d007c01e5234877107801a535840621d850e01281461af94a61c680b611b487700694d6101858a17791d518fcdb654b401f1bc94ae0e4846200694d610186f654c8c5a1b0807610d8fb243a8f623eb90fa3d28faa44590c63e9911242d80ce10784c2125874a54994e61af8c9200c80560a082ba2868a1e548863e3008d0222d88b225288da05b8cc20078e022fe463f28795222868c920e4801a5358406316807610d8fae43e8f4a3ea91164318fa64448fbe18f816e25288aa236983d18fc01a5358406049801204b846a53c858a14345ab1568509118c0ce1b086f252b86f654c859a00694d61018c5a01d84363eb90fa43684623a39525169c8ca016459b376801a5358406316807610d8fb243a90f63b38e15118c01a5358c5a36e8dbe351435b2158a1e21d40cf540846216680ce1628f2d033c7761cd841e00694d6033835a12084a232a952654b8c4a16994f21e2951a14d85aa31045a7107801a5358406145859634384d63f690fa3eb842a10b86c201d97ee52b435b1dd8736107801a535802a00f804203186b652986c21bd95322418fa63ea8fae444911643e8fd23fa90160d694f216481323d1435b00694d614d878a54685a662f863e54a820e085948e15a818d033c7761cd841e50494163058c221aa8df237a869a120953200a803e03480ce0318aaa529835a53c85061e2851254685a6310435b00694d63168406164851604c84d23f690fa3eb842a1ba94ae0d682d916fcd0e16f459b54084621cd859a3cbc01a5358536310cfe6241459b107858a166803e012848230586bd166c58a107859a1208042) (ReplayFast.packedGroup 6 0x3148c4a0b9cf2a54a42bb2fb82e654b82ba62642e70019512007951a1de858a00694d6101812e5398bee0019512007951a1c78d0e53c85de52980b611c8fc24458ffa2fc86c61a0412f17585ee63894f1049c12604b952e17b94e63248dba549412f3258c8e539849a5494127049952a0ae812e54b42bb007951a1628006544801a535840617885ee17d94f253994a60b9871e02d8fda32e847104bc12654a801e546858a001951200694d610182ba4458fd60b994f217785d652994e602d871e04b84710b9c4061e1852a63442bb007951a16290e2241412736f952634f81250adc252063412f3f18eee43e90e635d4127007951a001951200694d610186c6049852653c85de17594a653980b61c789260ad8431049c006544801a53586c6007951a1de858a10184363e991123ef8fd2135812e53c94e6177871e35194a501bc47200484e1007c006544801a535840600794e617985fa185861254094f254b94a61458d0e0498fda3f890fa4078fae43780761b086d21b594ae54c806e30e8c5e31295225498a3a3a58e5101bc006544801a53580761b595321b494ae101842e017807e34f952254a92be610401f0ae94f2001951200694d61b185260ae94f200694d601d806e3e994a6444861e007952d0aec006544801a53585da182950254b8c963d78fbe4448fa614d8006544801a53586c601dc01a5358406109842a017807e01d80723148c5a54894ae523952a54c89866104283347813e15a8509068c54a3ea419b0538b6105bc19a00b81a104bc58a175828253c412b31f8e41007cd0e007412734385c204c84d901bc0b616d8406049846a2f88bee10a812a01b41271018fbe3f091124458fa63f5842a2f9806d033ca862a2986d02bd0ea406406f04c85b6136401f16e8c9601b40172e48a45003c1461ba400700187365398732546801e1a886a61a3871a033841e00694d6049816e53c800e1448876154948e54a813e347865e141400f05b94f2006988252b8776535840604b8fa63eb911243e8fbe405800e54c801640492ba1788e01005c55e156952a5238eda0e487e9003d4ae00694d6101800e5498c92119846e40480ae005855e15684ee5239172016839202a8c7e0ae412f00694d652b8076620840604b416f00694d652b8076620840614984624448fa604bc43616a8c5a549800e54c412700187365398732546871a033801a535840604b8126144855e15b94f252385b21189112113412704b801e00694d6504941605b95220b994f2149941650480ce007812e05b95220b994f200187365398732546871a00694d610184624448fa604985aa1309525049c01a5358072523898604942e731d879e1e88d1e25f8d6905bc12e00187365398732546871a033801a535840601f816e53c85260b98fa644484633ef8fd234042e716a8f290a0c01a535852610185be134952e04c85f6529416f10780061cd94e61cc812e00780ce50494161e787a205b887652382b2049416f546901219792c104bc00600786a21a3801a535952a154812e523816e0a084ce5484283137801a535952a1548a3a54c86e21bd416f00694d6107801e001868e1ce87321a88736539952a1188fa64448fbe04b948e01c84061c685523f4951a34094f23ed909e40c8c521cf941250584ee12585c6529816e2868282548885a0288a321a2805905bc01a5358406001871a15484623e991123f4873653987325468fbe34094f200784ee107868e1a8812e5238fae43e8f4a43685ca05b894a256952221680a222d88aa0168c6a0b9416f00694d601c840605b801211b801a5358c522fb8d49125c01a5358406001871a54a85521188fa64448fd21cd94e61cc951a3ef8d0253c801e139868e1a8812e5238fb6427903212584de54889962569315174cbee11c44df02882e9125c01a535807254a8c5228682825488a3a54c86e23b69301118c01a5358552314800600786a21a3840604b948e01c842d0a0c856256887904bc09243582d9049c092125400f3198be9001c01a535800e54a855200694d6001948e01c800e54a828218f9532316801e1dd841e10185d23b684363eb8fb243e90ea40590f61fa839217294ae28686f25fb8dda3864007003952a00694d60a0863e54c8c5a0078776033840604b855a53c85d23b68d0a00184363e98fae44490fa3f490da63484de353858a118812604c894a54694a6094819200a902e07d4007003952a033812e15694f2342828218f9532174801a5358c5a007877610180061378fda43e8fae10a412f003952a0a0863e54c801a535812e01d94ae1bc85d21bdceda4b3412f0a085d2003952a00694d60a0863e54c8c5a007877610184363eb90fa40592f904ad8b63e9400f00694d60a0863e54c8c5a0078776033840604a800e0e2879e0e0878e53c951a174852611886f610d8fa64448fd216f84d254b812e04c948e529856e09485f606387e700a81f51bdc01a535805e01f8072548948e261856e067463f))) (q (q (ReplayFast.packedGroup 6 0x2c9508f4258b2529ed08e29e508b4228a79421d08629e51d70c083a32eb83a145ccaca2f1cba22f1515f1e2850230884fe01286b9187cade2e6861d0b9cbbe0b9400f106800d447c41a61d4e4b3208e49444c41661150f7106985943ccbba60550e71069809116c41211648a721688a522cc85a22c4dfb2848df90a5ca160a54483105848113fc41a13f4bdb2ec8bd92f4cbb22f44a4f2828a4d290ca0a2904a4b2828a49251c86225148ab21688a922bc85a22b49cf2ed89cd235c85e235450f106850d140c41a140450b1068509141c41a14149d32ed89d1272cbb627249d72ed89d5276cbb62764f0f2ee8f0d3bfcbba3bf4f072ee8f051aec41e1ae46bf10786bd1adc41e1ad46af10786ad1acc41e1ac50e310797ed0f6cbbe0f643cf2ef83cd0f4cbbe0f443d72ef83d53c0cbba3c04f0b2ee8f09437caea21e4d4f2078d4d1b4ce721b442831068281436c41a62750d72ba9811432cbbe5fe50bf0c688320f7cbbe0f7503340c833128ccbba28c50bb2318aa942dc39e2c789b142cc2fa109caca2e8833a1e18425420c932266507733c8e9941cc83a16e50670be872d3e7c2aa3e7505b3c792f140fcb922f9503b2ed88c22aa501b3c592f516cd2862ef85b13e3c2fa11c4ddf0bd836e1f683324b28f6a1d491224b48f8e3774a3b4b992f233c901a48492f22e38a3a0be92d21d4901528ec2a2289cabe2bd8a0611c8a3a37f8f6e3a6911a2a7907224488662894ddf2eb8f5e5fd92f61fb8ddd21ecbb221e4bdf2ec8af62f750330be92d140bd0724468f6e0ca50272e390523b4896d408cbb22f7449b22f982623f849a413501b1da90171f692c9404c4ce23e4c5b3168e91403c1ba071805932ecad62e38cb9401c30a26750034bb92f23c792e93ffc3e613844332ec83e610c4ffb2eb82f60e84fdf442903d3f6c7860ca4f8b4088f89386c83e3864f5b3d691d13f5cbb20fa8bd93f4cbba3658efe3c18a9e39f884207689d51a1cbbe2308685002cbbe20e80093f2cbbe36581d63bf8a9e2754fc73ce90353edcbbe3ed4fbf06080593edc1f26074faf2818a253e8c2f60a78b823e7ce0e11c4bcf2ec8bcd3e0c2a211c4f7322f89013d9cf3a3d34d472e28d453d8c15a09c4f5f2eb88125fd40772ee80753d6d2de05b816227f955d28cc9f227f92e228c92dd3d2cbae20297f51bac8c21ba4f474088f593ced12241645ab020818d0cfc41a16a432b0cf8a5e0ca4bd72ec83e62f54e1b2ee8e193ccca062ae82ae3838b8228a461f282861d3cbc162279823d04cca0a04c4f2b2208995386cd9a3c14e032ee8ddf3998f01376c1d21004da72af8a39256ca0a2564da32e281623dc982a0e54cbb28182a232e4d770b582c60164d4f2ef831a0e083dd351c1620e54d3f24c8b61343cb820a882f611c4d032cd8b3a1eb4cbb3818a29138cbbe1384c9707282792cacbb22f545bb2ce8b2a16e4c5b3329101310c0fe03a805930eca0621a8a212fed1224014bd72bc8bd52fdcda22fa4bf322f8bef448908229e4beb39c8e7a30d4be72ec8aea2f34be344a8b0343b9065291c2a2381847128fc0de0ce4a3b0a8833128ccd962308932272499f2ef882e2c0495b0b48a45145d85214549272848b61145c81a1eb87b21a98515241cac22808bc5005ca0a00548b74088fa121ecb962f44877442900d1fac3321e1d0aa1ded10a3dc473b38484711c7ce6a3988c351bdca7a3da912242046eb36589c916fcba20dd8bc642891220bd87fe16f45c31708f8d1b5ceaa3a98c351b4ca123a98df91a2cbba3ab882e3c3468707589cd1a0ca0a2e68a4518fca0a291461f21f8a3d17eca0a28f45f7600833117bcbba20f8d9a3c24467338846517acda23698c35179ce2638c8c35176c68e1e945d31a387ad172cd7e171cd8a30d45c344890a116fcf8e0e845bb0c683d116cc37e06e83cd11ccabe281847116acd1e141456f448911d152ccf2375452b0848395145c4f630d44e3207831a2c044df33c8dd101dc82201d44d72308921134c162037947d133d072126d11a40e4497442907511cca2a0cc846f41c911a3db44673998bba3338c363aa8d7e3bf446342c8f9d113d11a3e044373e391223df44330c28b0110bcbb262444272b28bc50b9c37e0f442bb01f842d04ccb9a21f8a4101dceae002ce7e3c0400700694d6002950214d800a540858a0018fe601d412f3148d49049c4ea30d4007001951200686c6535406f04f818d008caa2245401f54680061de9511002c01e5468006544877a00195120499532377801a5358c5a1b5858a10182ba53c806e53985ee17a812e54b94a604c84e23f690fa3eb8ffe42f8686002802210d8bfa14a8c8e0b9406f0ae94f200195120499532377801a53586d6007951a16284061c7868240090ea3f28fde10994a617d952e3438c9601b442704c80b617484e10aec006544812654c8dde00694d61b5801e546858a10185de17585e252994e654b871e02d8c961a098b211c412700694d60ae8126) (ReplayFast.packedGroup 6 0x4bc8a3228e843610b92e510dd24a48484364748a3a44192da03792ea4bb97f60be82f64b492861f392d54baca3228e984d441ca3228e8fdb2ba90213d6c44e0e54a334ba92f254a921249292ea2b28a324c090aa1de8fda49292ea28e843648491063d652df05892dd63bc83a0f458e72198961638c8063fe58df02688ad28cc43628c91d14b5c4e24b558db0bd81ae0cb98d71de8fd154bd52e28a58d32df82aa3848a29633c8660a68a410cec33a23f58cb20b98c73ab8f0162fcf023bf87ee35b83aa26d989b2c08f99535c2aa11c548f023808226552f7263809a22c52df2e2844e41383962c78961434c092063469339d869237e4a3b626843647492124bc924a0fc94d64b7816e05897ee4b982a25238a3a4bb8f1243492f5523d2e64b7843647492124b680de27e886a523954a56f808622a50d32e38aea2f990d22cd92e600282a23818f8e4b458b730d98b324f8d8227254d7492843647492122e598924bb8f122f38be64bd8ada4b692e603797f60be92d21f394d562aca06248891a22e88664218cca28858a30e083dd627cc1638f44cf1338a213f4cf964188fd1626c436100433b29c8339625cbea3bf583b2198995270d83a2708945406c8c22734a3328092da28c90194b8c93a26451170be83393d8c8be26c4ddf02388a91fac9362d845b32a889cd10dd89a4b787ea377921210d842e4b992f219c8f624b689de4b8984e4bb924a32e906e621911609e827603681025fd819e0bc82f616c4f6319c811a33e827e09e891a02681360674ddf19c84360fa9286492836e48482f64bc98962e492e63778f624bb4ddf10d924a48483ea4a192f26258b924b982a22af8b362ec8ddd626c4362e58bda10d8b960fa928649292f2625c43662492ee19c836e48482f62f38ada4b98f6332e97f661b906e03698863d8839d624caee2f358832a18bcd61bcb8e0a8983232e511706981d64a190030bd836e0e7443710d9001192d0a2621839d10dd2f21fa92ea4848b726248436036811a4b689ea27d92e24b78932620924a2b2911606981d64a182f60db832e600839d10dc7ea19c8cf6484827e09e815a069864a4b8986e07592da4a189f60bd92de49291060db839610d839d33fc11a33f58934ba8b7219292e21fa8cf661b92da27d92de24c83f6075911533fcaf633f84d5620d24a441c2a24b98b9a44158773638dd161bc11a2bd84d5192d2122b287ea27a89e24b692de04692c64b088664b9864a3eb907e1b68fd9192c11a4b0864961acbe226b586721a8fae616c95e611d05641e50132de886a4048fad4aec3120164e5324c89c91fad8461fa92ba10b984e59192ee4b992f2381971a1c38e473948c06391584f2bb9021611c7ea4ae842e192d2e648482a249241a35fa81a2192584324b89b160fcb1e26c52bb40092ba4ba58370c4829560ac4ce23f581f2fb906d605ccaa120580b20c905952bcb8a0a894ad5ffce7e3c057fb33e89195fdcad60a88cba54bc46e0cb505b11d86311fad2f249292121fa92ee54b92e641697ef2e48ada2f34f630698f6154bcb8e0a88cba3818cca11c90a60bd93024a183ea4ba552b3c792ed416d2ea1fa9059549c0a63218459544ccd6132505b41692ed539c92e26b53032dd91714aed24a4ae92122dd8aca45c90aa1de8fd940cc5fa18f82d622b4fdb484875a40c47eb4848fda4ba8aca1fa4fdb4468fd91fad2124c087e951fc0a222b47eb4928fda484947e45c87ea4aed2120a792b951fcae22dd90d24ba52fb24c89cd4b0c87e4b151072b8829a0a7910618f4fdb4be924a48492e60a88b822af8fda4b792c204692da21a8fae41e907e41086da61a88fd3f6d47e4be924a48492e60a88b823f691714bed2e603692fa4b092dd52bc86a3eb907e1b68da54b0d24a48482a22e08abe52b8fae41b907e33298863e290a62f192ea0fa92860db82f60e8839e0e581a6056827219692c220288161ff92d24bd94d701d92d552bc86621a92c64b652fb4be947f4ba94172bb98114bed2fa4b954130be8da54bed2124be93030be875a4b452fb49292124b3cb8245c90aa4b2c77a36952c733f89194afcd3a37152bb1d992c944ecc6a22951232308911446cae243451172748d96406510b2cc89cd441ce364b250fb021808e29040c30308aa943bc89617e50eb31c8c763a68a9e24450d32e48bcd42dc95e26b8f3a4124fd32e990b53f2cfca3f44f7b15c8f79427cbbe6134907281983516fcaca16f48732e889050aecc5e0ae461b0f992450e9cbae0e944db105861911ac40a11a440f10384d9215c85621c4a2f2818a2d10ac40610a49b32e989b128aca0628a4a232818a210ebcbae0eb439f2eb839d0eacbae0ea4ef32ea8ef126fcba626f49bb2e989b926bcba626b49b72e989b53cfd0fa3cf502b44590293ead1163ea505743b90553d5d0ee3d5508b4429089426d10a441508f446908d413d11a41350934489091407d01e4344f434278f41425d0ea44e4b274268b25424d092)) (q (ReplayFast.packedGroup 6 0x6bfcf164f759bf5018d724f6544f04f99bd50fd44e154943d61fc41e10687b5102c40a61f5afb1a38851509c25e17c8201507dafa50985365075afb15385425164ffb0dd8ff9455cf164555af73c593f56bcd1ba3c591a96bbd2a621a92996acdab24ad5aeb20193596b9cfde3dc5ae31bb87ad6b7cc9e32a8dd16b6d29620593996b5d2063c591f96b4d31a06b91d96b3c8124c15acb4cb8f124c95ac74c88f164cb47ab1ea8ef16afcbba2ec9abe4ff93fa1d98f124fd5abf2ee9abe5028bba6af87663c794056afcf166af5ac32b093a56afcf1a1d994016aed2b63c592a96adc8121fe92956acc7f64e65aaf02e8209341c74a214412f341812d6aac20e0645aa720092896a8c7fe4cb40b702d8c9211a5a9f05190e5658cab26585a9b32f87274078fcd1c8c72629d87216a5c0d203189cd67ecd1e157800d323cc8e31299fa6a4c0725fa5a8f183850521ecaf20fb88796a2c1f23535a3b020824a68e5a8736388ce2725a832e689323578896263490f2438c6a02388b164dc9e664d582f28a982e351510f2ad910d69fc502143813e1615a7b0238c6a24388ad69dc562025819d69cc5e21415a6f00d804e063578b5d4854e56b47e704f87e6064574b5d2851a14d97315d2d74a149978969acd2a66055a369a95a214d957569ac54e1509749699da6614b854e5cd5a67563852655e5a6300b804a0b7573f5df85265cf57af5eb853615197595ebd73e15497ad474cab24745a5f0588245696d552149954d695d2ea0e75a5334a8501693c04a0ba5a4b05080920634c5b3838c59136ccaa1365a4726d8b062f15a4333e84d52c4cb1242241eb07a81e20165a3f0269a3b04d819168dc13e064409f02780a62905a333e68b023e58bae06b88be4229a2f2c489b13d6cf5a3e45a2b2b68b926898dea4389a29390cdea31c8e4168ace4231f8a41689c63e17e828a02882d9688cb362ce87b1687cd9a3c28f062a28e7a2cd8a4218f8c7e1b55a1b00a8191685c9420165a132d683dd04ccade04c586b2b78921612c50634a8d1e37356bf16796bd024c0920268a41403cd7222f892e61a8ef10c5d9de40399de0f683d60c59849683cbea3c25a0b06f81ca016410304080ee01659c702599c5681c13607f4bf73c08bf63c148e328088e1680cd9637459ff3b6896967eccbe4078fb967dcb56263569b0e083d5073c8d207389cd590c11a5fe510359086ca440564359086de5a659f31709171677c37a0c483d160dc37a60d50cf0a799dd3d0cc4a06840e332f80e23d090cd67bc37a2d859eb04f808206459e724b89b543fc2aa43f59e313987a5677cb8211c52bb0c592b9676c58644785752fccba62fc59d73668dc5674cfde3a388f9665cb962f659230468aea2484c5b2ae8c5a28a4f832e082fa3e058db0db8ff95e4cad603791151cec2aa1ce563b66583ad443cb7a21a9921440c6c658e50ff2df8471295c8be6364a2f28b8536149854e5604a2f28b956a14b972528bc51a1509565239d5ae14b9791237c09e32084590cdca06237906e41f8cca2fb86da44083362398e9117dc2f617d8ff9238c0de10948df2818a5628b88e20cd8f6a1b68bee44388dd238c8e223c8bee43f8e91636c0de63659cf0bd85f5672d04e25a59c731e857211643330be8331670c86a3eb530b20488164c2473b2df8739647c86a64759bf15a833d66ec4e61ec59b713c8c3565dd9762444d4b3cd8d4966ccd9a3c259af0a783314bccd9639442ef0bd99ae4bc42e30bb80320b859af4b28f9566acaf633c89111cec2fa1ce4f8b00b812114ac2f60db8abe0a88b8254b8a2a41b907e6218f8a14a839d619cab6619580350498023d759a7025818d668c146016599f07c89d9666cd9e374599762689b9664c9ca663cb322f3598b33e8dd5661c2aa0cc598304f850565fcd9e274597b1728efd65dc08e19f59732188b6165bc1b60e7596b36690f1237c8de3a45967056886626459632da8bc5657cd96272595b62190a221c59572a189c9654caa60f7594f20281aa0ea594b1b58efd651c376650c7fe0e94cef0258459337ccde33b8c3564fcc723448c3564eceae1eb4a3306b8a3226d593706b8239638c1ae0e752f30dd98e110dc4364bc593331d88ad64bce5a3a4592b21a82ae24159272bc9811646cefe3c08d6e1fb991a26e4f5f0db8f5d299c8b6299839d0e8c36e0e85923288984625b591f2de98266118a21646d06a22d83a5441d1060e755bf21a95bd492cc7e229501733e892110dc4364928762405591704d818d644ceae3c3590f2a78921642c8c2272590724b9091640c09a22a58ff2d6899963ec09a31f88b1539c8be53958f7073805963cc8b231d899954ac3de077c1de0798059136c0c613652ef09389cd4bac5c22f152e73998efd4b5cbbe2a78a924b552db1a98df94b5cf0e0ee8b614b4cc8619f528727f8bc542bcb0242b51d34748a29484cfae474ccca4298bc5441ca7226c491f219891d28ec7f60dd91d528ccb1e0e74437) (ReplayFast.packedGroup 6 0x6218a31691cf9a6918b0229689b943bce2e2b890ed6c9c3ea6c9414b2d6814943acaf643a4b6b2ac8b694b6ce764b659c32ad99c16e5cd326e543372b4833560bcb8260b5a4b2829a4968cc9ee68c500f277900d52bcabe52b592b2ad992954bcabe54b449b277849929bca6e3bc4d3724d8d35730c6fe393cdea3935cbf1eb87b6181885170cc1ae70c89b572eceae4b95ca727c9ca5336ccda2318911474c2aa47459132bd8cf27078e9920ac82a6445cb736692e572cc4e6194857d54fd53e08a96096f7cdaa6f75caf3c5923d682c6626825b076c19405682da0a09c5cab011805221781f62735ca73ce988606b983f0ea83a629c983d728c2f60ea5c9f31a8dc93a1cca23a158f702598f5726c7fe4d65c9724e815565cca0e65c5c933598999723c4ba3755bdf0769bdd2dacb6a2885c8b35b8dd16f7c93227451072828bb624c9a866f74d3f2ed8d3d2c6cf3a6218b222c69105721c9326d15c832ed89326a1980e3578d562495c7f24c997d28cc1ae28c8a7226e59430dd994171ec9326425c7720a8bf542bcbb66a189252c2cefe3c08d6e1fb9a460e98b0a2c78bc642b89b571cc9f22db8bc642898863ce9c694a1cb6e4a15bdf6a09bdd220c9326a18bb623098b22498d5e220980d249cc36614892571bcb0a2f15c6b24b9c6706b9105718ccb664b5a473e698862c090a2691594306a9941717c9321015c5b23389d5475c6a20a54c971f1938d196c65a3254307202836e47542bf0c182be0d95c570a88a29253c94e23e5b2f6cb8f01714c9320735c4f31d867d10acc5210a5c4b2a189cd027cafa0b3809d1d1c41e10587456ffc68e6ff5c47107841a1e95c431d08f0170fc1da36789d5199cd661995c3b2ed89326a09a866148b62073802523fc8be27788fd172cefe6cc85c970dcc7631c85f970cd06a22d839d70bc43a199c6661615c2b2cd9c273c08efe3668841708c43a1398579707ca9e2a29baf33e9bad706c8164c45c1727881b667958e724b98e5704c3020eb489b2268991601c2f6601839d703c16221a8905702c36e2415c07234982163cd8f2264588b62283a5700c82a6785bff20699e16eac11a09f50fb03181f5223c86a6ea94e5024c092064409f22390fa024809e02a40cf0338d962cc8b362728a9e3bf54e727794e56cdcb966cd8e516fec0262d850ff131970d18fc2f643f412b290812a18f491f22e891d6fdc4e66885beb2789841208cd962085aeb2049ae96eadbaa6fa5bf321a9be96fbcf4641f5bdb24b9bd96facaba2de8a21251c9462d85a430479a4142ece8242e58f715898f5208ce7e20899116f9cc76229587b11d84c9251ceae61e87b234c89456f8c9e66095bdf6148b616f6c9e626c4a67417906a299908d6f5ca963bf596b20a9969005cada0055bd32ba88c224545a721785a56f3c9fa091423f3d3823d65dc8c22ba99766d95bcb31d8c62244483739f883666c5bc71978d9e372588b622823d033cd960338bcd6f0ce7e3bf5bbf33e8dc96eecd9a18a5bb724b88f96ecc47a1325afb1ed9afa1ec5baf04689216eacb0241e4c1b3068c2a3a19b556e9c1366e8c0ba07d52d302992d16e7c13607d5b9b37c8e856e5c1521434b07347850925bc4121068575259c9662c1896d6e4c28a1bc86b56e3ce7e3c24a832a08b616e2cd7206c99e56e1cd1e1405b832cc99096dfcc7a11658f704f8195070c1c263d5b7b31c8e3d625cd966255b7736781da2744f272ed88c23c958971019a022d5893e33998953fec7fe3fe5b7336b8dd161ecbba3ab987a1ec5b6f43e83656dac02a00b81f56d9caea1355b6324b81ae0e7989a26c5b5f3358cea1b556035d385265e34e0b5808e0a3819345580d35238393ed57ed5fa14996016d6c50a30084596d5c85e2838aa95efc17205f8059551d5ae28795455d0d74215497bd6d4c9222459b4f31a867d6d2cafa047836523eca062de908d133cace2e1886a38184ce23e5b4736799096d0c8265a65b3f39f8e721ad43d70f683d62a38b3a2f45b3b0c688320f65b372a18bd16c9cbd22a18a8e2738b5a0f359c32de99c143fce1243f59af0be99ad052cb3205250132ad901143acc6243a592f2b5992d6b3c8166b351d32da91d1653c30265351172b5911569dcbba6c95a7334a9a7163bc13e69d58d30c698ed1bacabe63444072ee86e90aec4060ae52132ac8b6a4845a8f2b69a8d237c7122375b331a686d1291cb8e2915a1727589d22349a156cbce7a39c86d61728f053c9ca0a3c949c32d8814b05289c142dc92e42d5b2b46e8f1e46c5b27283885e2bf8e662aa5b2306b962d6c7cada2e485f9108c4221549a656c6c7962d8510f27e910d66ada7e15e595f218885e6574e6f216885e66a430f2bf8a0e2178e6e0c38aa96c5c82e0fd5b13464886a468494307089422735b0f35b8cb63715a8f2e48a4151cc82a63154630518d2a6a3545b51685361549471516d45a1519461354c09a31d8d516c2cd923618c356c1cf165005b031f793f9)))) (q (q (q (ReplayFast.packedGroup 6 0x651c1b66515dff2e58fd577ec3ea10b5d036a388de6c75c7320e9d0160fc83a002831a71a4a7742882d915bc56e29d8ef13f3cac227a992d108c4361088fcd294cb6e24b89f22e9837606b983e71c8a5242343a34ba83a1766c3e67665df745387ce46e5da3412906e2579d9f3b28a21766cb962ca5a77058955965cc30a69d42db2789da1015c85a00e80566a382da6c7431f01d98ca0c742d338d82d12b9cbbe0e099711c3da8e1c39b1d0b4cae60b45b572ec8aee6d55cc37669d9d2d0cb4e2d08aa9594c1ae3d38f2d503d6526c1940d1f8cd621f85a1b3209cc1681cba624b909268c4fc704d9a1a68148ff22f886a24b88fe3f189b1415d0562585df30dc8ad221a816277bc2a22415deb3598dcd779c672778ccf63755c7f07c9c7d777cb5a2635ddb4b484c90b4c2d22925c3338d801564dc9e664d5a33412896960acb822b4982a758508b3a7900f397880e4034b1768c908a2c598e1298cb8a0db8baa24b89e66d898e270c8a623e48ee24235d370db9d363515b8f20e9b8d635cbee41b9bf128fc1ae27b88be0bd98d628f5dcf2e1892e27982c2058904a7735dd71fb9cd1774ca9e39898b56fbc2a203799c26fb9a5d773ced225a59ef28599ed1c0cdea1c0593f375993e3745ce304d97e5674cb6e738592f2dd836e4ba8f492f1d9d24184a5f32d8dfe64b42db38d82d90c7c046015831e6d543ab20283a90e7c39e4288a5e2f15dcb0fa984d771c86a1265dc30dd85f576fc0a222a5dbb0fb984d734c36e2af9cd1441cb9a4414c5b0ab8b823165db72059dad58ec36e58e5db340a961976bc36e17d4a7b2e98a79658cd72757478727a82aa65887860cc5da32db8bc573bdcee0805a9b75a9351623c9ce36b47273248cbe1c9988d313c532768440b32488f23139a9a1025da3768969212985465b05dab0489da700f818d768cd3a76642b704d82b5767d69214c96ad766c55214996d1765c08e64c5d932a78e99763c52e1539691762c51a5545d87144816d760c1de4275d7f0fa84e175ec2d20054577193857575dcaea663990960fd05e3e4983d757dd5e67058d36348b5e0025d7303789ee08e5d6f22f89ee26e5d6b3c59355759c82610c5d630a88fad757d06e3ce94e5756ce6663154af0bd94ad40ccb922b68e366c7963640c5c572e09c5564dc1620b08f4e64d5d5702081223b6c03e06449673b689650e5cb820a88395754cd723bc5d4f2e281626f85d4b39998c9751c3ee19e5d43236886a27e955e6409705647cace381991d74fc1aa74e495b38d895974ec8160e95d370b08f7d74cd94227f92e96d0c2aa17d57970749b4158dcc6a3a652cb4b28f85589ca9e24556232bd8921586c3823ab882e1ec54a7529962552ad63658888f252a54a752988f258654f35e588f253c5d2f2e6887e2634b133e68b023e58bae22f81b62c489bd74aca2e15d8435749d0da347819a1425d23107841a1ee5d1f0c283cd746cc221af4e0b38294024fa8e124d35d17105841a18a5d134c3928a1fd9305743cd964b95d0b2af836e0ab85f50dfc37e0f35d07360990958ec8be27b81ae58e5a670f89005654cafe399830a2ef83e62ca8b2e2cd8b3a2aa92e614783cd509c3e619e43630f194250d1c3620d18aa929ec8be2b58a7a1b68a3d021c0860ba57573e48f9a4238b0229889bd0ebcbae418906a42288b60eb47eb1fa8c3541cc3e62bc90722f456eb1198ea64b956bf6548f0d2a6ca9a2858b4a0f7898e266809a07756b32bb8e663a656773578c35376c3d237683dd315ce663c2435b3158359387cc6a22c467b2bc90210d6ca1e0d6867a38756633598995594d3fe3c7940957cdb2a46a53234ca93223c7932516bc5ae5ba96be57c45af59485ae17396b1594d5e616895dd559d5661b786e21b19675559d5661b286e65d5556759486ce5984fe308695553f3da661558532559440f3788df21c540133f38fe211a80121035a3f68f9a3a2455d030c69ca671acb5e0f743ab06d83020ea4a3f2b48a3d4b8cb6e27f9171438d08e4498ef10dec37a0f3423f06b8a3208f502f0aa902e1ba42c33ce98860db9c69027c1162be8b9a21f813202789160b085a605d92e11c0c7024385cff010804a07f5cfb35b99e56dbc1461435a570db8ac62dd9a5540ac82e0e098c643c8aa651883dd3f0c14613f42cf2b982ce6db4857311840a215902a3f0557b02e812200b81fd55ad57a55a494720b83823ab8bba2515cf727099513a4ce063a45cf30fa8fd9256cae62564d2f34b850973bc9ca27488d207d557b14d855215395a555ad57a151855655a557b5d3854255e5ceb34b8501739c92e27981b226d8f663cb5ce327f92ea65349ab29889aa4235ca739f8f0d6c9c1d66c983ea2cc8b3a2738aa20f343af2c583ad2c8c3aa0e98a7229d8b1e2c889be2f88ef171bc9f27299a464289c6d737ceae3bf5cdb1e290e5735cd321415cd30a885f5733cf164dd5ccb4fb8f164fc5cc74ec8f164ed5c6f0ea83a62979c6d28ccf3a) (ReplayFast.packedGroup 6 0x782851a5d1574f5d3852614d96c15d3d69614696915cdc85e21889ca015572710d9603580972614685465cd57275d385325c9560314d85525804f1b3c684357a3c69a1dc57f31a597f17a2ccd63745e873648cd237456d304f96d17a0c13e1425e7f79e89c9764ca867645e7b5188d9e05489cd79dccd630d5e731069b0a6944c3b2de8c3979bcdce3268dd579ac85e27380556c2cd9e0159b094b2c36e0bd92ca0e55bb72e99bb5564c9f60e848e723985421469591563c27258e8dcd3c6cf1a1468546150958d0bac04200a82e95b4c0820674c4f31396d1799c1d62745e6301280320635a4f00b9a4d320cc8233b521321a89f648446b31ac86ae308804a1424e1f0268e1d797c63608d821e54f571f5c7970a23a9711627cbfe6275e5b1398435795c2f62b283a1224c8922465e533999e4f7898f01792c69a37e5d132cd8efd73dccca7155c9b3ab9b2d503cd665988186199857e62e9b965034da30a88da23694b6b2198b69192d2e20bd86496c7c50605485020e28b6151fdd1251f87f2202929551fdc9a4a44a972a59cf541dcaf639990753f7db1e51f80150cecad23f7877a0ce524b20b924952dc14607f549752d822608d949552dd4b608895e5791d6de52f822a5575e4336e89211a7c69e37e5a0f2d58b366558bd13aacea63aa85ea68345c73a98eaa17145c31709e1578fc75e4cc5e3b0ab829e48c5e3348d8f1e48e5e2b3c793e9789de2a78987ce78c5e375fb934578cde2678a8eae1f6933578bcae27878e2e3a65e2b4949e263ab87c31f092590aac2aa49b5e2749e93523ab9e231ef9395787cc6a31985f916cc5b20f75e1b2a78f09785cb7621c52bf18d92bd171c5c6683412b2b68129329cca62355e030c283e60f45df728b8435758d7ee0b852f724c92f64205c4f162864132ac74a1af45671598435185ccaa18584816f5cb4e6f55af7115843564ec43a10d445311484355e3ca9229f8921569c08e71355833128c9232f43630d885f101ac8f201a546736d8efd514d4665178532514546715485265194a8329f8a81503cb9a2664f1b3c6855614c95813c6d5a614b978d0d8ce8a5038f1a0d84c3b2ad8c3917cd4066bd94010d1c25e0f183f20d185f10d8cf124fe43470f1825e0d88bb60fe993a2bc8bce2cc8b363be8efe2718345170c5c265055bf27e95bd3beca9e3be89c9741ce7a39c87e1736cb3227241f705181f5548c9fa54845f30f185f21d58851735d3ea72ad3ee3c493f171dd3ca3c493cd6fcd3b221a93ed6c6d3c64f08f1e4f2593b2cb825e0f183f20fe8af22f356371e69b19566c28a0b755475519599492c38264e4a6b229924a58d435b3819bf101ec07a0d649ab3ab9c75215ca6a26a406b01a88553a4caba3a443332b58331295cad22955a932af9d6114ec53a6a45c6f06b9c6d6e9c24a6e95c572af9c5524fc93e7415c231829cd92d2c862708414b2d28149054c15273550ef2e690ed657d95e015463b18e8435172ceae1725b632799b61619cb7a61946670618665708dcaa015465b03b86596cac35e13243a32dd83a16a7c08264552db3ac92d964cd56a635c58610d586b0268d52261986a64c563b1839a9d306d2b24a98e064ab468b2678aa61a2438f1939c21015c0563a29b2a46e80560e3914e30691aa5fb9146468919b3818d0d306d1aa466838e4538af275191ba44f9dce60491912b9caba2818ba622f98d5295c9ee29544d32bc83f10e3ddf60e391aa015915a3068ae658e405300e804604880520649146464914e44f84d24625b572a998c92b9c2f245191ba4538a464688b922b98eae3ff563b4568052011963a20b899e62883ea07f90f2183961958ede020154fff3c491c1306d15a2ef80563a2830a77d963a6d58af23ff8c196d5c38e46a563b4569df60e3882e10c91a9455ce5a0be8bed290c5fa1c48a41293c6fa1bf8a4d2c9d9e26fd8702290496303682390e3c0563a29b290c7d4e6417904e2e2892e2e9886a75788fa0e38961015c05645691b24558aee2ec919a77d8b264708e667569cde6d5831e1fb8d6e39b82f276e914e462963a44f4b274559e1a2e491a22818b66453836e4668ba646e8e9e2e5919224b8b2612591b239b9e164629dba6c48ab67589145786d1b26249155785d19a44f915646c94164649dce4535e130db83a51eac81239787aa3d7555b31396e5015de1246c9156216803a01480465058e6e064913e464918a453816255683e6451805604880de6c49489556d13e4648162216842e6c49559455d15646a5e1345591b277291a929dcac25398f3a29d515746c915677dddf64605d3b06d9d39455d15665b9e0f3999471455d96e4559e0e2f08a0e2178bba39983460fd51570149e0e011820a4668e6e455915a57b81b6459515746689ea46251534559151783dd4a65bd1ba3c591c128cc2f60db996d0e7cb760db89f206b9a4628c839d4bac9ea4ba5e0b5e185365cb56630619661781c66e10d5d2f3599d2d780d1c23c491b9)) (q (ReplayFast.packedGroup 6 0x5fad7ee4b4558349e92763c4927d3c6c57e3c650fb49c927a3c5927d431c3c60ff50c348091fe407cf1e47e4d4b6b1932922bc8da22b4d2f17f90f9312c41a6148d2d178c5e234a855a6604013342858e352801111ac35e10040033128c9256090c243198ea3ea846a00097e932fc58e3248cbe4078011331cc7663742870a18cc5706d29a70693b57d7ccca30e4f0720f8d9a3c1419714481957d6d25a49f87fa4955f5706c92697d4d25a49387f2495591b0c299196dddb760768d9e27598832cc98816b4df526b481aa06d91f17d4d1ce4a881b24a25f4f3479b96066850d7d2d25a201927d7d1d24e496880249f5f4349d8e0649b5f3f24b908d7cecb8a2e393c96bbdaee4a75c674e293923819395423cbae4238f924179c657cdd1ce058929d76ac08276a5f334cf886a4ce5f03057816a47b45bb2059d090f6d8527c042cf20c830a16e82ce0f6583b05698397cbc1b23d8443b10e866a132444311084352c4cace2c45ebb65a8361195c6567ae5f2b01581d679a5c9b1449db1692c16e2e69a49630c02e7264bc72238bc653946831a098c17c9c66e061827d7c8c93236b5f1f2e08b8a4ef5f1b1d883f1224c1062245f173329dbf2198b3d377cdde76f9eb511fc47e7a55f130fa9b55700dc0210d55bf05895bd726c93a63c467720b86767265f0f19d84357c2c29a0369eb5646d91a2f543db0c283d97c1de763e643db20c83d9639d8e66a35f0366d87b174dc9e674d5b630db9b6174ccb6e74c5a175cd9a1562bc17662b5e4b19c99890b0c9e60b0599f217999d1eeceae1ee5a9f3ac9e496a4c24a6a74b3f2e09a9114ecc4a14e414b2cf81497bfcd8a35f8d960158c35774cd9643c9e66750cb563f24a9b2cb8a992c9dbfe2c95b432869d4139ace6a774591f2af9b41455cad6455431f277831d62dc9de64740932e48ada161857a04f80913a0ce8262d45a7169892162dca9e39d98b50e2c38a24e892579dcb023d843af0eb8f6175bce727095a1f20f8bf5077c83e3669a1e0778f05091c0de27b8245748c69660d4f673d99d71741cd7275b5ae33659cde7418dcd3d8c92e3d8599f3028c2a6674eab20f8d9a0748f05276dd226b88cea79d41df0b582c6077486321788622764bf73aa8bf57bece663388e363888e66789997972dde2672d5eb30fc842d1fac0261fa59bb66e80267ac4e2f0fb842d338cae238b8ce23a64f632778f61663db3217ac5ea20a597f07c998e65f5ebf73f90c943bc3e610b47eb28290ee2e698521fa5c9335984350f3c1d23f583ea2ce90222a383cd598d91a2f448ff2ad89de23f50df59890de7af5bef2e59c91690c9fa6fb59072e9990524ac92a2634afb2be9a417bdcd562655ef339a8e621f85cb33599cb1667db0a218999e0155eef19a84357bad66210d5c0733c8af64485ae70cb822e0e552f72e592f566ec1ee70145776b98f51139c43a13985753d7c38220999b9081ce5e2ea8f5e0c08205376c3822098dd9610c8be2778f3a6105c0f2ad9c0d7b9c3e6401501322f89de4045ee30fa98d1793cb96420467719a8675369c83a39f874a793446f2e08da611b9a917b7d0ca1ad5e2b002877171ac4026d550f320b90f13c2c83e18c4f073c28f062a99c69780d8ca20b8aa662847bb20b83821ee5a332799a315c9c57a5c95ddb19c9bae590811a4449dd936ac1b627a8b0917acdaa01585e9739de26002464f1938435646cb3a0f352fb07592f929cc92e06d991a29c98bd601dbb63e44a5f20f872b2f58b3a78046773588cea375463b7b793ea4c7863a4a99ec672a9e2a48c82f60db8ad603380764f4936a28c81b62028e5a3e585f6601909a21d829a0aa80da1cb872a4d1845e19d8a5e10d9cd71f793ed297c66a10e84ca297871518ede2a7359ede4c793ea468919e48c80ce4f49ec620b9b5601d90f26319c9a0fa936a35b8a8a47d981206c93be68b9ce64e986367b5863968bcba62b5979227b88be3da8f3a68b91557b7dcd665a9ec77b1938978ade2a4f95d6f06c9d6d5e5c3ea5e55a3768d85797b6c8c636b5ed73588ce63754edb00a8ed968cc1622e2892e0b09a317b4cb562d687ad6cbc1ae22f89ee6464e1f375898e3878999171c5c66cb43db67781de0f65ecf2cd8b56264490f35996622438dd57b2c83a17180097b1c7ce4fb5ec378992e5656d95a74f56773559675276c9da0155ebf62e86657aecd663715cb30619cb13efc1763ef5ae36b884c978ade2a4fb5b576d5899d2a5ceae0e08bbe20b98ca2a590f1247dbda247982555ddeba154855655d5ebb572854e5dd4a436308a417adcaf20f9830a0d95eb32e58d3d78ed17e46d87ce4525c5b3639c590aade3a0aa92097abdea67aac7d21f592797a9d3364d487ce4945ea379a8672040827972bd24272b92357a7dcca4f95e933e092795e2cb3a1ed57535d485365e257535d4854255f5e0b59386e65d440e378285267a440b302c8c920385e9b14994e979ac86279a407b3a380797a5db0a1895e93) (ReplayFast.packedGroup 6 0x1fa44e30b9866a138877119ac6f618782e613899aa2f09ad61d1877a42a87d278592e210d9f626b18cf23598669138cbc218784020b984e21fc46f72f0861e10082e61bd87eb6d587f11bdc2e66a6461f0b9861e7899e2a0b9861e39998ca1fc461f22882e62ef8b762f09cae0d8996e6e787f22b289ba6bf86f673287461de90aa45c82da27a9ac61879f611d1caca6a6874666b9ccd1bdcbc272b9a9a1fa8a062f09cae6a683623c586f64dd88be3e09f6237f991126ec2e66a68bc272b87f222889ba6b18a962b28bc20d88b763c5937666b877a42a917233f89f67d849bb0e09b9e65b8bc244192fa7a788ba28186f61fad40a1ce93791bdcaca2e88f164dd82fa66b8e5e1bd461f4b0861e21f80f20418e2233687e9228c2e62f0831a66a88a23768d4e13881a607582560978bc20d88d4a6a69afe26e9f6233c854a3748d1258849bb27a88be4c090a23ce89ba35c8a971f69409228c2e61fcdea61f69e211d1d35666b9379109ce5e2039d510b9d99e0b98bc21009dea6349b561d98b7657c90c27fe9e3a2e79db22b18f1e0be93962388372801874618e81de4c887f20309b1a4a189fe42884262fe80da33e9e1a41940c3359861e74b8e2a38e8b566e59efe03047470be8bc25048da23db9b1a35990e519ac66a37542e76679dea657866e3aa87461d99c2e7749ff62f09b1a2a5863a0b9883a3e342e7657877620b924a58698ca7809b5613b87ba1a58aa6071824e09585c60b98d7611588a202a4f8f2f09f964c090a23ce8bfa4c8969a78ea0067fe85c61fb8b9e3c790667fb93dd2e7d3921f394011d1c31a01d8e7e5a687452a5cbc270b9b1a7748eaa19b995e2dd8a1a0a88b9e2a5969a78e9eca7fe82fa3e38ece4b389e24f75c2f359818670b60074df87ce4ec60034f287ce4e05fff3c593797fed35a1f393756e7db9e46f5ff77fd923a3c7923d7fdd9aa7529db348887ce48f599f77a9db26675deb2f09ae31d9836166acbc272b599f10d983b1f787c64e5569b300845635899a9589cece3e050e7332844e0e5983a2cf468b1a2969a58650572e390552f1c9de2f1460b18290e542dc66e77a453f27790b504bc53e04b4cdb2bd8cd9184c5fe589437b3988379031c6120314cc72618cc5247c9e6247438b01383892a6c66e6b84a0f2838a99077d99e077540f19b940d6d0c94a6d050df10b90dd243c66e243412b2e481297fcca2e2c195697fbcf621738a757fac74e4de5fcf0978dcd6b0c9f24ee46631988dce3748cce59d598f2ac9ac117ace6617a8e2666347bb107841a1ee917d3bec9323be42e7427805a06e84020b9483b2b78839786c45e10e483b0469bae33e911210e474720e87467b24efb3659e1a3be9cdd786cd9678692f16cbcb366cb58434ec92027f3923d2f1c86a2ad88be2f150b721a8b7a42d4f5721a89de5c1424306c89e64458f6a3dd8bfa3ce8f5641999e6168824141ed84241250573a89fe92c7d07a2c790557fac3724245fe71da83f17b7cd4e7b75fe344e9be6375495f24b88be2778bee412895d771cab67715fdf6138aee33c835e1355fdb5fb93e97e3ca1a0a89f8d42dc8be42d5bcf0379bcd74ed7ee7f0589b741989a74e4fd30dd92592c5c8be2b38bae0c08e5a2c58fd17f5cf1249054d70be94d54a0c63a4a05fd3490923a3c4923d7f3d3de28f92b1433c2fa433582b22f80de27b98297f2d25629ec2fa3968a797f1c00a4dd5bef2df9fc56add90641b432f2af82a20cb495b2e48959571c36e4a549af22e89ad54cd5c654c822a5f35aa72019aa518fd1ce47d91c6477863e4805ab36ad9ab24de5aeb4ac88124dd5ab76ba9ab55a6d4625a65ab76ad9291419ce5a419417b24e817a6fb5dc72de9dc5524c23252454c75c696ee08d94c57f1cb864ef547b089823251e553b08b95397f0c63a49b5fbf47f93ae27e93c566fd9be4c95c4339f9c417eec36257c85c57edcc7a15c8d6905bc57205b5f977e589f627893a17ecc3ba0fd5faf27989fe4f545b72848ea64398f0101ac5b601a5fab12c82717e9c4b209f50e72ee8ef6439428f0a386ad6e7cf1646d437b2b88e223a643130c483793e2cc626e7403f00f8f897e8d1a646b8f1e46d5f974ea89de4f55b9f2fa9f95031c24e03183c66e75da700a9da57e7c4c63755f9b04f856266955932b095917e5db5e3bf50e72d8963605390e534dc76e10040c33bf8d362fa40bf02f80c1695c302695418f144818d777cb3a7775f932b88af662e5f8f0aa921963fcb3a63f5edb0c283dd588caf658884d67b65f8b0fe9cc1589c0c652d45832a29625108c582108580f2e5980d7e1df422235f837d092797dfc9de49a5f7b66584d2604450314485017ddc3520ff5f734fe936e4d2873a4f95aff6bf93e16b5dad64804def3288dad2d0cdee2d05f6f4808f1247f588f58e8d2a6e5988d7dace527d9ca86604594b2a18a8a32c994934bc14634b591b0f999197d8dcc64ea5ac74f293ce3c593c1660d27649c98df3c79279))) (q (ReplayFast.packedGroup 6 0x1bc51201b43db0f68435614d9e210d457b15e8435612d9da10d49bb26e843560cdc2e10d44e3138843519ac66a10d468b1448689030c0c210d582f1449da942dd0b610d483b20e843516ac51216a417b05e84355b4c5125b457ff1449a6d5efc51276950d314490d1312c51231257a71449a4910ec43a10d57837c98435195c65610d44e71398435024c09210d467719d84352a6ca9a10d51ab46a84353d7cf5e10d50df43784355dfdcb210d433f144833d5ddded610d490f24384355cec51279e57371449e715ccc51279f56eb1449d01320c51232056db14499a55abc5126c7569b1449a91503d40e10d56771449e611acc5121ac56671449d252c1c5122c14b272c984351f8c7e210d42b714482b5549c5125494cef1448ced40ac51240a56031449ce93f0c5123f041531448151199c66610d55f76fd84350e3c38e10d55f36ff8435573c5126df55cb1449b85453d14e10d558b1449b5955cc51269a555b1449a51518c512518554f1449915551c51261248df14488dd457c512457400f144800d436c51243650f714490f515cc57210d443f10f8435116c5121164563158843515ac56a10d418b0628435157c55e10d455b156843513ac4ea10d44f313c843513fc51213f4d5b3568435194c65210d4d6b1448d69067c512067450b1448509141c5121414d63358843505cc17210d417f05f843513bc4ee10d554367f9c55061c18610d412704984350c9c9de21a8b7a2819dc6609904a4148bf21258326670552b0b09a3206b8f4e1518f2d0dfc37e01655235738e8e572551f1b29739520d5561519561404d012150851a5205013521852e53a4a1f239901228795451bfcd2a30d403b00e86fd4a1c03a4a143db00e83d9049c03a04941eb00e81e91d1c03a1d1466300e8661030c03a0304f8b00e8f894bcc03a6524c4b00e8c490b3c03a0b34e8300e8e814aec03a687438b00e838919dc03a19d49db00e89d92a6c03a2a651c300e9ef946ec03a66e51b300e9d8146ac03a7bc4fbf00e8fbd468c03a59d471f00e871d464c03a54a45c700e85c52fdc03a2fd47e300e87e139ac03a39a518b00e993d070c03a070518300e92b926ac03a26a517b00e96e9337c03a337516f00e9c8145ac03a682488300e8881249c03a24950af00e90ad441c03a44145cb00e85c9459c03a65e515b00e9895454c03a6d7514f00e97bd009c03a009431700e8315179c03a1794c4300e8c4135dc03a35d451700e8515119c03a1194beb00e8be91b5c03a1b5514700e9851427c03a427513f00e985530dc03a30d405b00e8059431c03a2e68a0a70e4d4324b8c3a21a8d426164fff655902139bce6e5dd85265e94e6f15485325cc496f25b8552155957130cc51a5324c2b10d842269c9569302daa66a892b52fecc723934b4b1f6920125bd77215395c1218d1b645a87da452485f0b99149216c41a104896e77d40572cd99f5011c03a10699a100ed1ba0118056033803a3ff91b10b4c7ee5ff947d00ec03a6579e6a7ca81a60119dba50597ee4649146470915a45391ba4688baa0db90023a780532538f91011daf265791c100ec05246a913e0b4803a0118e6e0488b4a21694165fb918a4649b122fe405365b8bc20b48e6e0158c2a30c885e30292f27bf886231590c60144b4b0b4914517ac8ea54742d30b48b4a46e984e1b0805646a8f16470830f7899d0d0b4cb4a0158bb60c3885a217913e45e914e45b91ba0b491a261391aa2ac8f1647085ea4bc919117ac2e64568c3230287ce674918217a91652d2cb4a65c83e645491a92d2cb4a0158d9e5cd51530b991514bec84a6ac96d94b8c24e04d90d26698715346c936346898d4b3dada4c352c30be99854a1c41a66d50e7493927e2059245430c53257d50ab42a8552153956142ad54e15596ad287c51a5508a1e5625013150852e5998a1e5e04c4f556851a31341030959e6a0404f8f3e3853615496e53e3d69615196ad3d6c52e5df4eab55585365534e3b054879e2a04e23051815243d8b61387d5262658dd633a8ced1bfca0a2e681826fe406f55a806e58045871bf8585383dd8e696494f332844e0e5894e2cf4df30db8f5a6364ddb0db9c11359cb166364cff2e08f320ab9831336caba38382ae60b4bfb037952115bc0de15b43db614802601687ae1aa83d92e8ce9e3bc456f2e082a2715952e15b906d2c5c2f63e5877a0cb4a970699919292c2fa3968e062b9457b0138036104841a25b8192359857926ed0d63598b963878dce79b8d267c847eb06b8b151d1cbea63146fb37c9b911a0caca76b45871be8682292457f38a9b31115c98e5138991049c58615f845604946f70a88f923e5844e1de9ae51adc816734461f3b38d0d0b9c2e608386f61fa882e01d996a63290f239c8d967af861e1ad92490b9c7460b98bc21bd87ea69990c1228d3923c793951facbc20d887471db82e51bdc61e1fc466f7579b0e404466b19b8549187c7620b944e368d85850b9c4e22f0861e10082e6) (ReplayFast.packedGroup 5 0x48f60e8b4d094d38e1f393f9055c71e3a640d705580d67819c920619c8e09c40d719c9dfe0358445040cc6e37240d704080d63738102035815605d8d7e36685065868dd612e8cf609e83ea60e9981035c18205d81561048bbe31e898a25e80d63629efe17186d628486862d880420ee9ea1035c4124608252035915237440d705584121a1804203b80d64b59ea1094c492374410305582720408d9a1238f09040c15609c8bbe04082521a7899604698b91a7d02a57242530548a0a2e6899a35595ca3ab96ad040c412055827609c84ba0228f1a31e8d565738bea123811a03b81020ee9c9601688d60948b5625c869e35d8a4e60d469f3c68c7a104869d235c4123c68c7a3558bea2cd8b9a1a7c7121a783b37bf8dd1094c41201698f21a188d63bd92f1040c0ee432909e04083b2725415710481562e5825231e9c9224383c61718445243c252055898a19c9fa5094c1562e6890e094824e09789963c698ba5189bbd094c1562e6825226098ba2d0c6726ea425324389960948dce5188c4d243c1562e69eea79298b9226c90e5e0444743e82e66c04157055867237381ba0718412111815619c9e6e055889a2d0844219c81d6074841236b8dd617184ba0f197812d0c672387489b06e81c63498d221a1415719c81562269f921d98b412d3d25a1f292792d0c1d206e9c920cf99c65738992022952e2d6827e0f187b27ab489b7248c7a19c84122d099c6573808a2264b4306e81c610484471118b41226c27e0fa83c67ee415712c81551c4c7126869835055c1c6104815606e81d27248d5614186722d386862d6897a2264b4f104815606e81d27248d5614186722ce898a226c27e0f187b2226805a1119ead226dc9231e80321c184591a1cbbe67b84120168fbe431415719c8d5631e84122d581561a1811a5908cfa6eb898623182721b581d26dc415754b8b5619c84120558db212e8cd6799889a460817606e8271055d52e19c8412055918205d81ba7ea41577248c7a54b845a10481561b5889a6c99ae1055d52e2d78b562d38b3619c8bbe3058bb605d81ba05583de58d9736374552f2d58b3602590c702989912edc4121168b431c18059235c41235d858660d47071c186ee60d489b46888d62d041cf0bd952d00ecb9a6a089320739a862ed9146431803a22645131449e8130ac51230a429314482914b8c5124b84e231448e214a1c5127fc4e3b1448e3910dd28610d4e1f1448e1d))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,3699313057222181),(1,23523794952),(2,34291150495),(3,16104158993965),(4,1007188544331615065639),(5,32808217236),(6,22181617672),(7,13074975192584),(8,14870436195976),(9,12872326122628),(14,7508523750343825),(15,13764334261897),(17,11770663865476),(20,2649308844377951712281),(21,33750620868),(22,11152187264132),(26,1894190603199847945),(27,8315628490393645),(29,66942647),(30,2237909211937007637),(33,14592727393417),(36,2180776548676054097964),(39,7508385767961233),(43,204605),(44,1895035233745506820),(45,20217631100431),(47,8670640303837831),(48,1206171731412168992179244),(49,13147876695693),(51,66962127),(53,27557969553),(56,12117487951917),(64,16386970968229),(73,1144993554347298556287020),(74,8742384646318228),(75,12814753951932965),(76,28642218644),(80,8811378329066123),(82,32131618447),(84,27291899437),(85,4494186327206637730),(91,16313939730573),(92,19498604076),(94,30252799532),(95,19498601004),(97,27552717356),(98,27551664684),(99,9914565593133),(101,7187526471714861),(102,4511425704497862283),(103,14037734197293),(104,3521810378530820),(112,7294317211491972),(115,2092913034654918664),(119,8986676470563999),(122,7294318956584580),(125,6133853018201734),(128,14179607584911),(129,2290930479854796317),(143,1984404021099373068),(144,572136380112040783782408),(145,4902700982944932364),(148,30113579037),(160,31858448013),(161,53315949128),(163,12806297577111),(164,32677140525),(165,12252775786643),(170,28494031381),(172,4511953607518925965),(173,12182577547309),(174,39209687077),(175,7612284111496840),(176,14536584854256145),(179,3843517670305644185),(180,8989219762027583),(182,24202298039885),(184,28501422229),(185,41730589),(186,28501420679),(187,4474264337791513),(193,19661164658205),(195,34290900660),(196,21516592782),(197,6696184768701060),(199,2201632750865519133),(201,1089946163528518087180),(202,37587527688),(203,9857469239274504),(204,19257708261908),(205,572496795310984970644500),(206,14818128023269896),(207,16309914768429),(209,25682068111),(214,11971292707461705),(216,66711776),(222,33484034261),(223,1497074178374707514500),(226,2162420405603340220043),(227,16242942762540),(229,9998206727893516),(231,3876957330356753),(232,1750498386051349014),(233,19662099985422),(234,19664387989023),(235,285722791715617888622357518),(236,8988676194394274),(243,30244945553),(244,13078217176214),(245,15487425658510),(246,1088250649210766782695468),(247,13078081645710),(257,34279888073),(258,3842321375841801),(259,17006373193876),(264,31720032396),(265,13449173906779695),(266,20080730593317),(267,59091616),(268,15487432736409),(269,8530454175897132),(270,15967255597100),(271,43321900),(272,60115500),(273,34150104621),(275,213789),(276,24336730668),(277,7754676515724459),(278,15692243208237),(280,219935),(281,17556950340258),(282,30107050121),(283,5850289943062),(284,4087720769235988),(287,2236225394091751199906),(288,15829952974470),(291,95277),(293,215893),(294,850138279326084241416),(307,1155104911853104697926),(308,15491049798800),(309,15971963998856),(310,32125832847),(311,33482707632),(312,4258587776821299244),(313,12874881505324),(314,31587128876),(315,25143612972),(316,31590274604),(319,12805221454893),(320,16105367754285),(321,16103756338221),(322,16105366950957),(323,16105367754378),(324,16105366952493),(325,4151346569167062170),(327,32130567823),(330,4087232486191633),(334,20080192932365),(335,3877714062514761),(338,33482183344),(342,23801436716),(343,31856088620),(344,22994557484),(345,31854512684),(346,31854500396),(347,307644358788761714766918161),(348,31852927532),(349,4921596025857937928),(350,23665123372),(351,17556137408181),(352,33204570248),(353,7614488510817957),(358,21740481964076),(361,2143720505839333216388),(362,9914565595693),(363,8385997507206191),(364,7297071899817102),(365,2356399977687253867691),(366,2290822930780404249),(367,1750639123141246489),(368,1749969175347739153),(369,34285386914),(370,4602343773654837922),(372,8809174869568154),(374,13081847360170),(376,32124524173),(377,8777776389253794),(378,2143249838917807275016),(379,34290097823),(380,34156429432),(381,3100489518952980),(382,16797136956100),(386,4602095831370792619),(388,14179207291023),(389,16449638321798),(390,15483531443228),(391,8601351240217),(398,17070924277789),(399,7471477634965520),(402,1750107985870594574),(403,46489132),(404,23802487340),(405,16386427805228),(406,23530119815),(408,4494116229702567057),(409,27557700140),(410,17142877856300),(411,4257596349504328212),(413,17548607831596),(414,59064473),(415,15696548432516),(416,3417148868538900),(418,8985096723971629),(420,17212682104501),(427,12806297577106),(428,6556824359491117),(429,4474262727178777),(430,16655125145234),(431,16655125669522),(436,34289608370),(437,17557215627426),(438,221977),(442,23381421615641),(445,1356132371398635202817041),(446,33199580821),(447,8531072930371234),(448,32931145365),(449,24336744083),(451,30254926005),(452,8634764027575955),(455,17144362944674),(456,21311373730854),(457,3701240691969551),(458,30248877721),(462,8601357543961),(465,8988125891753634),(478,215833),(481,896255350754026220057),(489,25550480554),(490,4476813809827357),(494,34268331578),(496,24997292572),(504,16661983347756),(505,3681071148952526477),(506,2182562408065416721),(508,48850973),(520,34279880375),(522,17556546614959),(525,66940591),(526,3844151472593379884),(533,7516304312079519258),(534,46220940),(535,42810977),(536,92323),(540,24202299085329),(541,215863),(542,30252806801),(544,3970464951628022938),(547,2183831177381321289),(548,15973707227781),(550,14596085719596),(552,33334805050),(553,15696548434117),(554,14595962014340),(555,15695472822345),(556,15696547383940),(557,221983),(567,32926673453),(568,3419216088935441),(569,8597104271353901),(574,7516303142908367898),(575,2996110820121608),(577,1588262417285523468),(578,12186336434820),(582,31191304328),(583,212109208294624868769002883914764),(585,1107159247668909790020762),(586,16247378249803),(591,61710025),(592,27835048587),(593,4601426640569988767),(595,3848347209169072567321),(598,17141404625561),(599,146338497365299407103660951574),(600,9579574518357004),(601,5985186402595538956),(603,16239844958253),(607,4511953607518947994),(613,31729223820),(615,17548607307414),(618,17554117320354),(619,11765270238502474),(620,11757088458443790),(621,11759150178276366),(622,4583588301218339884),(623,11759150042745870),(624,2310156276534588028047),(626,31998186694),(627,27836124302),(628,31998186638),(629,31998184590),(630,605607884194553321785734280),(643,2180524064659737231002),(647,2254039803252123413037),(648,11970670340647492),(649,1178012700683999658650644),(650,11970670340647444),(651,12117487982637),(652,10068165572442649),(654,38401764895),(655,5438644695569),(656,3970782161138707109),(657,4406372983910934),(658,1155104242937314438681),(660,1127001570016834108945),(661,2784586084132881),(663,17553711513241),(664,2290613471667301393),(665,3092030702627615159310),(666,4494255456309579973),(667,13449173914914366),(668,1206513730503195508882970),(669,7572182309449),(670,2182632776809591313),(672,17209454072986),(677,30240748047),(678,8986264955593260),(697,1118157802722487996950),(702,54366873),(704,217935),(705,16311525381165),(706,1206513731101948720725518),(708,1356437338174791301742102),(709,10103760113381896),(710,14539608926469646),(711,6146152361876272652),(712,5156593958729039374),(713,1158975880639125004836396),(714,30256742553),(719,23376048437785),(720,27019780748),(722,19341261328),(730,23391093441109),(743,33334816797),(744,13449174319684670),(753,4264879594445385),(755,59095256),(756,30256771232),(757,30256742041),(758,59095200),(759,33479299744),(760,196431),(761,59095241),(762,17556679805090),(763,7444104811786046486),(764,7444104398663094806),(765,17554118106786),(766,16868137068723),(770,17478142426683),(774,17070925867550),(778,8425304774218797),(780,3068227336071825416),(781,16661580728482),(782,23380213668425),(784,5710401992201353),(786,8847113520485421),(787,16241463476269),(789,34290916542),(790,4265431901956637),(800,16860474317357),(803,3912690522147341),(805,15418152475165),(809,16451656322694),(810,16655125407378),(814,11971292707437081),(815,979572471141701277223),(816,12389946041485),(817,31862131341),(818,213845),(822,2182738189795734545),(823,16661581501090),(824,33484819157),(827,15692243212845),(831,4263157299426316),(832,29712021170),(833,17480430214302),(835,7982875949593),(838,4241209726856431770),(843,11773486375055),(845,33479017104),(847,8811239547181722),(848,591367381835823487160877),(849,9997656972077073),(850,34150112302),(851,25146769038),(852,31865277069),(854,62248492),(856,62245420),(857,2994936403472904),(858,16317982808109),(861,7506731262612614),(862,20080728492548),(872,1533935066317859857),(873,66940575),(874,1206513731101948584943135),(886,10066998415079950),(887,4060712797184802457),(891,8953836360801454),(892,1659508228144506892),(894,17212950832818),(896,34291184318),(898,33341663349),(899,11704364767277),(901,12393570708109),(902,34291146399),(904,2051559160552165547565),(907,30254903953),(910,2309813824769136088621),(912,17075375794355),(913,33350330548),(914,17075369240229),(915,16866929109171),(916,31998188230),(922,17144361361058),(923,8319477591625773),(928,17004366753442),(929,8953906156134070),(932,13237930111324245),(938,6203740993378828),(950,27418237575),(956,13449173917031486),(958,34279889595),(959,34291182830),(960,34291182782),(961,34271477390),(963,17557085609150),(966,31721608332),(969,16933634019990),(970,16248586211980),(971,4902701257823887886),(972,23380884744733),(973,208749),(974,211791),(975,203529),(976,3697732238974980),(977,221969),(978,19661164658202),(981,6907143474944585),(982,3428939856934361613),(983,17205013855788),(984,22962928652814),(985,6037608085953190924),(988,5912387943879447048),(990,16313000204938),(992,7982882241049),(994,8988401989178018),(995,16241461903405),(999,4263642637021718),(1000,4263157299952153),(1002,201509),(1003,11969020535539732),(1005,16383071313567),(1007,7223948467313286),(1008,12805221457453),(1009,7262022815260301),(1010,17557075358865),(1011,1750181244730883613),(1012,24972638235),(1013,30256742033),(1014,59085472),(1015,8600685085300936),(1016,3176173268814012943),(1017,39338662956),(1021,33333798937),(1022,19661701529113),(1023,16385488819360),(1024,19657938711054),(1025,17548607307417),(1027,2292126543291641391),(1028,6204150624836104),(1029,29043821704),(1030,27836125838),(1031,15412522971664),(1032,59093152),(1033,7570450928404281868),(1034,17548610190893),(1035,8601357005320),(1036,4494256074919088309),(1038,8670227180917398),(1039,59091657),(1040,217929),(1043,213837),(1045,7444351101583259165),(1046,8386961865793166),(1049,10915478740159513),(1052,17553713610393),(1053,34290919625),(1054,22894209176078),(1056,16247378778764),(1057,7498148007314492438),(1058,2292232096407907887),(1059,576978741138353678988305),(1060,7444245549811274778),(1061,204673),(1062,215929),(1063,3428446531646721156),(1066,16239850231853),(1067,2162384094298131743898),(1068,3419217036325384),(1069,31997633068),(1070,4169151857939541654),(1071,12599194104974),(1072,3068227756441749518),(1075,4087235713710617),(1076,10258566419501),(1077,59087561),(1078,27295045165),(1079,15489438917164),(1080,307644377235823756191497242),(1081,17478142426652),(1082,33482459849),(1083,30254907033),(1084,34288006815),(1085,17271987442733),(1086,66699292),(1087,21510803536),(1088,12254120585269),(1089,7508523750343834),(1090,29716483214),(1091,2093475990794936844),(1092,13839371951271),(1093,19257708261896),(1094,65389269),(1095,16311526184591),(1096,15971963998916),(1102,16040145817797),(1103,4151346568494662810),(1105,17279518602914),(1107,5709920820595756),(1108,34291438242),(1109,7444210364093853209),(1110,17551302418594),(1111,6732608645453357),(1113,8989227832952994),(1114,3158229659979681924),(1115,3970464950956934298),(1116,24202299088921),(1118,17556949291682),(1120,11153935504516),(1122,8636832474030242),(1124,1755598917556950869124),(1126,4406372984437273),(1128,16661983369890),(1130,17144363697196),(1132,1755598917556412943492),(1134,1182670669746668278989956),(1136,17556951116450),(1140,4088064381053465),(1141,6592073953781907),(1156,6677217972756),(1170,34274632863),(1184,17070924298324),(1185,6556409884906541),(1198,17554114167967),(1199,32004692529),(1200,9857682921777689),(1201,33473005704),(1202,5845323887116),(1203,8949635728571962),(1204,28507736741),(1206,32812922551),(1207,7514824228755220497),(1208,4401893861375154733),(1209,34291184366),(1210,10104592949878345),(1211,7297072974078605),(1213,4259435575464794824),(1214,4582214045226056752),(1216,24202295917081),(1218,3825468013987003935),(1224,33344805934),(1283,7226565183742508),(1284,19252876425753),(1285,65389261),(1287,15348108695597),(1289,59063961),(1295,16247770136621),(1299,31855302285),(1300,16246161098797),(1302,16247773284397),(1304,32122936877),(1305,17557085608625),(1308,34290103983),(1310,2562979757172204040),(1311,12806295993407),(1312,8315627952429580),(1315,31729193605),(1316,2253029585840840647176),(1317,6203463698522641),(1321,4186246367569547790),(1322,2199348791139014054414),(1323,2995972833294873),(1325,7259960828305030),(1329,8597102928128017),(1333,4087720777116185),(1337,22967089928777),(1340,3536812811076276778),(1348,15897865046152),(1351,3212766661295753237),(1352,4403832709867427852),(1353,26488162861),(1354,2784862842665489),(1355,33742473861),(1356,4401715324812042257),(1358,1625876454459603950601),(1359,3175539949974068233),(1360,421702931247148037258410734092),(1361,12118026687533),(1363,9914834815021),(1366,16448965137965),(1369,16791486146613),(1370,16241461893165),(1372,16447353723437),(1373,8319476780027949),(1374,3718014944998923913),(1376,66711580),(1378,3357023082952329261),(1379,4257954459063490696),(1380,1750110876922034710),(1382,14592593963652),(1384,8174891000975405),(1385,16315023723145),(1391,3535753771460344337),(1393,12803044293147),(1394,16311526184493),(1395,16310718498861),(1404,12875151531564),(1405,15212554837548),(1406,4257390680574286350),(1408,17273598858797),(1414,34274628767),(1416,2347230507766452149384),(1417,8601357531673),(1422,32126883471),(1424,52791441),(1428,7424717049151896081),(1432,7931348643556494),(1433,2310120247737564354093),(1437,19767826989),(1446,19230167597),(1451,2310066204542032762413),(1452,17556950864097),(1455,4602484093718705294),(1460,14041761518125),(1462,11358078047277),(1466,15490522106413),(1479,8319481080240201),(1481,31721608356),(1484,14252095657517),(1486,16451790001709),(1487,3428939870628241453),(1488,4258306301824622637),(1490,8174891812573229),(1491,12117487992877),(1492,8597103466047533),(1493,1356446416869584292819982),(1501,30788640812),(1503,14112637395500),(1506,17209580414122),(1507,31193928328),(1508,9859949053882897),(1509,15487026937489),(1513,4511425430007388717),(1515,8316592178887725),(1519,19364384301),(1529,14038809516682),(1530,30252567205),(1531,115413),(1532,17205419666067),(1533,2256062967762398216),(1534,52791432),(1535,21915310637),(1536,4474263800920601),(1537,10106309994912282),(1538,8386479889661582),(1539,16248049867460),(1540,59093197),(1541,16448428265094),(1542,30253355662),(1543,6147068119103343638),(1544,15489719176334),(1545,5984022775561750540),(1546,1534008464357208593),(1547,7047339142615597),(1548,27562156588),(1550,48781853),(1551,34273574542),(1552,7261745791967356),(1553,174925),(1554,3356882551489501228),(1555,65389216),(1556,13081846046252),(1559,31998186126),(1560,30256763552),(1561,1948551218563944980),(1562,8354665730480776),(1563,2256062967762661900),(1564,8953286329195687),(1565,31199174320),(1566,8175373657131144),(1567,33603536538),(1568,59086535),(1569,211743),(1570,738988346639628114956),(1571,4584082118441262251),(1572,65389276),(1574,2290613198937404433),(1575,33350340308),(1576,13081841052814),(1577,203557),(1578,287725295520453184274290485782),(1579,16247378223755),(1580,61710022),(1581,2256062974486942220),(1582,28506688165),(1583,1206513730503195102030862),(1584,7755157955745931),(1585,34290105531),(1586,34290103967),(1587,15147331783189),(1588,34273575071),(1589,16241461893164),(1590,19662099986969),(1591,31769116),(1592,10068163423644689),(1593,1569904773301517074340364),(1594,199463),(1595,27425327757),(1596,3970640873626081412),(1597,14041767813261),(1598,16864778488461),(1599,31729202828),(1600,14595962014349),(1601,7444245411029359130),(1602,31998186697),(1603,17004905992840),(1606,30240748174),(1607,2994939356787737),(1608,15973170384017),(1609,59087513),(1610,1533938093599765516),(1611,1750498385116020253),(1612,31721605260),(1613,2784860963086856),(1614,47532588),(1616,19661701529105),(1617,19664389037599),(1619,19661164658193),(1620,8989156283858585),(1622,1173118887321046627345),(1624,2290824721524350484),(1625,15145852504589),(1626,66942639),(1629,4187377981426866377),(1631,15490927648415),(1632,65126428),(1634,61969072),(1635,28506636889),(1636,16385491181254),(1637,59087520),(1638,31192866991),(1643,9857678894709273),(1644,34290105519),(1647,8953900635320431),(1648,23376050819604),(1649,31856872077),(1650,7515810423589082124),(1651,19734309122580),(1652,1750498178957590033),(1653,17555202859183),(1655,25543392915),(1657,11759150178277902),(1658,14041762306697),(1660,19735533101081),(1662,31856088719),(1664,34286444208),(1665,577126495305366597022732),(1667,17280591568544),(1668,13975596903566),(1669,8388127270444164),(1670,32939009701),(1672,29712021162),(1673,4403268670215775896),(1674,4475501975794968216),(1675,2182526808952676878),(1676,3805351367162385),(1678,27417975433),(1679,3898301529181986445),(1680,1533938092928676369),(1681,10105486972067342),(1683,28501420683),(1685,2183160608688192014),(1687,4902736442195976712),(1688,28494080651),(1693,3536461238472030737),(1694,31326309001),(1695,4259643996797228708),(1697,60661450),(1698,14250078461599),(1699,30254925972),(1701,27836108423),(1702,34138538548),(1703,16937804199605),(1706,14037734197265),(1707,7259959083209865),(1708,17479759379519),(1709,6147208718346656282),(1710,17484853344798),(1711,114357),(1712,7262012463945745),(1713,34150127692),(1714,17488078764590),(1715,12530331975199),(1716,14179607584783),(1717,34150096912),(1719,60645543),(1720,66699445),(1722,12528184522815),(1723,7473132541086238),(1725,30783392300),(1726,2347246688927687982234),(1727,34145354318),(1729,34156376161),(1730,16662251265698),(1733,8987433730130584),(1734,33344821324),(1736,4400517399367663121),(1737,30253334161),(1738,8174891275731609),(1739,2356399192616176727057),(1741,16385488820896),(1742,12599194369678),(1743,17556665624210),(1744,5635351043645964),(1745,27836125871),(1746,13834129845396),(1747,16040145816196),(1748,3898583210733932676),(1749,34274623647),(1752,1425851493431651345),(1753,15973171958408),(1754,11978433175173),(1755,16105367754383),(1756,4583906338319982766),(1757,30253342353),(1758,17075377134292),(1760,32001859273),(1762,6021283025603812881),(1763,34288004767),(1764,32528492181),(1765,27295046827),(1766,8953906152959155),(1767,66668129),(1768,6132957785691273),(1769,11978432912009),(1772,8174892483678343),(1773,14680278366460442),(1774,8984133043309710),(1776,34291178679),(1777,31736307375),(1778,16317308572358),(1779,4902630614200754700),(1780,15489718126728),(1781,66968787),(1782,11757019469455886),(1783,17551303466641),(1784,5984022706571452940),(1785,16315023724741),(1786,11758256690334734),(1787,28507699805),(1788,14595405158981),(1792,17548612034092),(1793,33474581188),(1794,1588262417554745356),(1795,1533938090377750545),(1797,6020686059509407263),(1798,8950597801250879),(1799,64852625),(1800,16449637537418),(1801,8989227818249374),(1802,8988949584899230),(1804,17141404625556),(1805,16317309628629),(1807,27835063953),(1808,34291150503),(1809,49903267),(1810,29179614350),(1811,40848089644),(1812,27836883591),(1813,23380213643801),(1814,60661390),(1815,34279889609),(1816,13245351814262297),(1817,17070933207610),(1818,8987433185915024),(1819,3876957338484241),(1820,17555458440846),(1821,34144842316),(1822,31998188233),(1823,27836898975),(1825,27836912303),(1826,60907631),(1828,62233132),(1830,34274623021),(1831,16386970978992),(1832,19662099984910),(1833,17557083487415),(1834,34146939476),(1835,34150101016),(1837,34290886831),(1838,34290916539),(1839,2347246688996941182095),(1840,16240656597037),(1841,34143781448),(1844,5849485163033),(1845,28476201501),(1846,32001859270),(1847,34290130107),(1848,14038809517709),(1849,34273585311),(1851,4294546066851831434),(1852,30251761297),(1853,28671613352473),(1854,11768014990776846),(1855,14179604701327),(1857,11760318273576465),(1858,2994939356789273),(1859,34291184335),(1860,34290130141),(1861,16378903742094),(1862,16174089332370),(1863,11016497345166),(1864,12874877315219),(1866,23666968716),(1868,1750498179494460945),(1869,2784860963088401),(1870,33345056852),(1871,10071464107324433),(1872,17551302947985),(1873,59060881),(1874,34290890399),(1875,11686650724760081),(1877,7191376240384649),(1878,34290891963),(1879,3876132708717076),(1880,30246252693),(1881,15487026937497),(1882,17478939099700),(1883,8989227415596190),(1884,4902700979855825932),(1885,32002907849),(1886,16797807241881),(1887,15487029034641),(1889,27418237485),(1890,5992357174729228),(1892,33484296391),(1893,16313948932745),(1894,30252809881),(1895,6129301042529086020),(1896,1946769572873640204342340),(1900,25004358168),(1901,2290928069431800340),(1903,23391085279769),(1904,3100493278360084),(1905,2996110820120584),(1906,33479278225),(1907,4403485692672529),(1909,13136836704793),(1910,2143720895761037745297),(1911,31729223835),(1912,65394864),(1913,65394833),(1915,1588262417285526028),(1916,1533938094405071377),(1918,30254907025),(1920,34274623118),(1921,46473772),(1922,4401716975673565220),(1923,34290890415),(1924,19662099986958),(1927,16042431721685),(1928,24997030429),(1929,66975412),(1931,17144227412181),(1932,17072534911512),(1933,30246217780),(1934,95395),(1935,17135349034036),(1936,8423935365964424),(1937,6203463430086673),(1938,61969041),(1939,16248049867404),(1940,34290891956),(1941,3418389980396057),(1942,25144677932),(1943,9776969032201),(1947,61984432),(1949,29216401035790),(1953,31057076399),(1954,62508720),(1955,8742448257394328),(1956,8536806682137),(1957,2236170012927875173538),(1958,3176524833227033096),(1959,34150131796),(1961,48850996),(1962,27181),(1963,48850989),(1964,15490512138384),(1965,15483263068296),(1966,33344812719),(1968,34290916532),(1969,28502960157),(1971,33742489740),(1972,27296102066),(1974,13078081647246),(1975,4366182344739864206),(1976,17553713610385),(1977,17553714658969),(1978,27566088748),(1979,90668),(1981,31595006092),(1983,17556010027170),(1984,14038112418317),(1985,19733113246222),(1986,15483263003145),(1987,117292),(1988,17553714658961),(1989,28682484988441),(1990,24335694992),(1991,28507683357),(1995,11757019470257681),(1996,7191379982977588),(1997,7188488918678029),(1998,53525021),(1999,576978741138354081641489),(2000,17070917216796),(2001,17479757233692),(2002,17479728119324),(2003,2310120247737564355755),(2004,12806295944732),(2005,14162527789583),(2006,17479759330844),(2007,28671613377097),(2008,34150125640),(2009,59087559),(2010,32002907853),(2011,33323810320),(2012,7895892351827993),(2013,15414813338256),(2014,30252809360),(2015,14167104066076),(2016,33341631004),(2017,600629503328347394642579996),(2018,4259291051949891629),(2019,12389929204245),(2022,22994559117),(2023,61956233),(2024,65126563),(2027,15420832913937),(2028,15418840659608),(2029,16317976496781),(2030,17073090690210),(2031,8739769932640337),(2032,33341648980),(2033,17557062744118),(2034,1680836343484371710481),(2035,16386953126543),(2036,34156392472),(2037,17475181015576),(2038,33345040468),(2039,17141403062937),(2040,14595962014384),(2041,17135485402256),(2042,17479080672310),(2046,25012235293),(2047,17479207535158),(2048,27429214237),(2049,26892341277)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s26451,get4 s26451 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s26451 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x49989fa49849674f289fa4ec47e759e968a3bb940a1f6927d13cc2e249491de4d1933e4ce9f327e389fa5a0434f005834261398922cc8b2e2bb8bb2106973227383be2aa9f0e39a434300597ee03394267f08e464be822e0d094021f692750d0c41a3958f1249e923e1ef87d23fd939631684f24b69eee7c38cb661d8c3508bd3523c4934d07dc55255f40f727289d60f19ed1005df7a033896600597ee72a4017259809200593c644693bd024d276446926d005c09208b8d26259801600080ce7f697ee1d7931e4a993f247d93a6214930a06a81621f940172bc8002033841a6d99fde44883420d380f64fa801607d888a3c9985e3a08de23a14967349822e02492ce33f8fe208b89664f192661f6876a4cf496733f822e03389664ad927e48194064ed836e058992a1da9355259ccfe08b896647291fe2d2876a477496733f8a1a08b80020338966491928a4ab9f364a69aee27e875e21492922039491259ccfe286822e00080ce2599326493931205889fa21a875e2149ace524d7d264095b1259ca1a33f8fe208b800203381aa205896649d926227e886a1d7885258597d26da88a9259c81606a836e0589e123e4844e4138cca35182ae25993ae51ec76a4ce496727e886a2598c393f8c22e00080ce4ac940249e940a4f292024ca9fde05881aa205875e4ec88521f9c9fa58587e656c4cff08b8fe24ac927a4f292020db816233f87624d452cf0d79b653f8ca1a08b8af202480020339bee3c4932e4ad927e4f387da4d58fe241b98860c19fe93f8ce062ae8e8a288835a21991224b34e2b02e8045349c67a08bc00203383f2613842e7f0822e500940647f92ae4f192764c9923a6fb881605882a237c422f08b83f2613842e02480020338d2638a4d2f2cc9c49349deee349814634b9ba210e8e4638294c5349ceaa67a82333498fe254d82325794fe30898fe13aad4965b795ee08794bd38ad2063c4920108bc3f200081525cc81032a19021024c0020248dba5cd84d20518b3273b409300084b604080920519b6a1388db23aa40930248e2a273409312d8102000822e13898d602680920338a86230973635b90220fc8cf61d887563918e0a21492fa51e92b24f29bf26b397d951ecf123a792ae49d87aa4dc52fb502927e1f693554bdc74e1d7934d4b3d3ae46ecf124ed422f36c9735040c10208b513b48087de4724f0b7f9984d086c8ce006947a0864eab73b8e2b2cc84d32f384d22f64dfb1799a9d086c21a5274cb310f98d5326c8ce001821a326949d000cd9e0009735243d87a1dc46af1ab97c5233c90e3c24883220854615494cd220d50a14d94dd1abc5525d1463f24c8d5e42b45ff14d976513dc53653441ef14d9761029c4f61508ea9000c1da17780a6000822e3478d9e07b8c6266644f73aa854e5a5422f55a806e761809a60341ef7da8d6a37341033478c6235a400307c81da000984e1db83f100ccb4a472400313a80a617781f217f81da367841a00081022338cd66a18cb22cc8a8a13d8bd1000de5a07c81ee02985de17f86060768d9e301803208b80ce6ac858a7c6842e4be96fe5ad969e18f9bc613299765c09d9600088ea5be463f33e84c644e94ba5be823623b91e908bcc067249b3671e92f60fc8e2a75e403318f9f6a30180ce6ac81462209a0e10b8e4637e86ae00c819219f822d220c0ce6ac83f22be97ee3739fe2391828208bce0a08b463f2a28a9e66444f76ca83f107bc1f207681ee1d58a860fc902108bd5ba5ec975e5f692ce5f841ef36785de1d29e5a07c81da2728b3207b822e0a08dcd08bd7ee2f38e462bc84c613d8e0a18f95ae543822e5f344f73918e0a18f953208d949107bc5de66641031f88c3633a8dc9029c5de0518d9e0298dce2c18565029cd9e177810207681ee0519e5a13d88820298d6a36785de3734e535708546567410331e8101029c41a3948b9679389322a488ce31e899231280a646e4883106809663d80262e5910622098ba45b5737275988227456375ed8986567553f00987b551ecc9a79780193b2d2760b993f534ccd324368eca0544c9b79794791bfcc9a1bf468b20b868954ed36e0b9925547ed1fa0b991c9521d55e15396a551cd29201d9295296d8864288f9a2c082da2969be90a3c31a0a34ebb37d8eb94bcccf61dc52d72fa9cdd3c3c6d63c352cf08c807231781a1432d3767ff936d431daba4ac421b089821a521490f088890d3c2d53e08d95392eecbba0d84ef7479920620091d9302cc0a4b34ecb2fa94711cdc7361cc8625387c76e0d84cef33b862d349d6de557821657b482b2fa8829348cba65d54cef1d08629101c4062d59d0d14fd4e614f905e3b29f5d325de0e01d92fe653933131bdd6a3ab9d5a4b99d0e1fb8d6e71b93412d3cb4e4d34bb70b9925119ac9f227a89e2477933a4cf9c9219a466f24b986634e866d2d3cf1e4d44a4f76c9209243de5e54f821256748d734a85091a7cc6e12b8cee3c646877dc9235124cc9649c42530949271) (ReplayFast.packedGroup 6 0x480407b00789b20c88b965058e6a2b5812201e927a05e97ee7f082a20bb8fa24e5935276d93761a382f64ca881a4b2846e7b4996505ec3226009d39048cb9601e8fd64ac407b0078f1239a401f0079416048807a5014123007940901ec9b20c8801a007941601e927e48190de0fa92b60bd8a4674e407b00787de49f401b006999501ad3b6010d3b23c493ad006c1e2006892a43585ee505801e7bb97ee7669fc2281848e35389361f7890e4f794024ec8a7a48f401b43585ee766801a010806a2219c7e796807a1458006283a0061f389ee4e1407b4f793b227b8516001406b0069c927e740430069c925c9820e17b857a05e818a0789416766888646080420ee909e11e8621010d0be64e8771006c1e217b848e0e0801a20989ba0f7401b083834e0f085ee5059d9a07890d612383820068d5e062820e2338122010806a5fb88b101aca2e1238b9626496ea2d582de1ed8e4a2398a1e18e9f81006c3c23558d5e17b9d9a435848e062820e2e58bb260b818e0e28cd6346941617b801e76681e2435848e0f08d562e58bb2357820e062818e0e28cd60e097fe18f8cc660b944e05695ce5ba86c2698989e374894a61c801a089807a08896365e197c201a977901ed60e58495d658296063b388f601e4227087823614695fd006c01a161851a0899499161d49e53f94ea54194e231188ea1c943c317b801e435848e0e0818a0838b962ec893a01b899a263841262e9f9a5ef8c865498a0a2b697a616191064518eb61e98cd60f08dc632986a9062c20e2e5802e06289da249893a18487e6266492708385ee76690d606289da29381e2123838200d802e2e58bb23578d560cf88ce025897a2498cd6346dade1324cb37a694cd233c8ce4044a4f00b982e523808a0cf8a2d062dc9206249db07885ee123882662889bb2a3981125cdf56493493b24e8152184490f4de93723c49375177c63a49741e30789eee1778887604801e2b689b91aacdee2aa45df0789c927bb8dce375860e12d9725062c18a32c451729380de079e00649841e308385ee078954e0ed83c65fb8b962ec81e61978bce4358a7e63c8e222d582b1079c20e17b81e255383be0f197ee216851601b8a2e05194620cf8b0607985de46c46271a586a21dc45df2168b964358dd263c8cd67b486aa468451708385ee078954e21683be0ed83c65fb9d9a2e5848e2f390d663c98ba2d59ed226587b238e959a57381e674891b1078c5ee0ed83c614581e254b82b31ec848d078c5ee0ed83c614585de00d820e00b81e200a81fe19786124688a123558d5e505801e7668b962ec8a2e5a6897a0ac89263ae8de64b8890e36c84a218946133c696da5c945df078820e00b802a07f803611fcc162ff865e11f451727685ee0ed81e2083802e00a81fe177861200d97ee2e58bb2145888662e808e227956a4a18d5625c8f89283d26a27b926124dd26a482925649d8a7a498451717b83b60f189da2658d5e1458b9626490da7b4869a24d803630d81e2083802e00a81fe17794627a249db14585ee0ed83c6078820e00b802a07f85de18480362e58bb25a696da0268fe2283898e0158d1a4369ed21a689d93f8cd5e355897a0a08f8b5448925145c5ee0ed81e2083802e00a81fe177946217b9d9a00d802e3748dce3358cea2c185164bc4b131f787d24d441e35fb85ee0789c7e0838b962c480363e2809a45b848d3e2c9322e59082264833e22198ba28b8db67da4b1324c8b9655390d663c49b364989b113dc4f653f49b300794167f4492b7d9982117bc20e7de401f007941649d801e2e594162c498122a284d26328b9d007c01e17b98122c48a8a2e584d2632983917bcfe23e294166048af25fb801e18e8b122a28b962f980ce72484d217b98ca24a93b24f7932a60a81b22199a2e0159fc524ac7ce32e930e4e1937e41b81b227b982a22f8f3a219892a26c4fe3604801e2c48a8a2e584d248098ca1f391e53e2d8122bc801e2c48a8a2e584d26329db13c9c7de48f401f6048af24828b1266598122bc8a8a5fb8b962f980ce50584d24729fc2498926a17b98ca0378a0627b925a3c983c655e801d3c9d83e7f24e873e28dd12c4d8122bc8a8a5fb8b962f98fd629a8e6a3a1920a49e926249182f62c487ca4964b13033926a65a9cde01d924e35b92560ea8e5a2c44e875fb94166048af27f08b962f98a6a3f58a8a1f7923e4ac848e77598c539ad7ee5058b962f98a6a349d4021f7927529adeea62e8665115c4565158546517445714d855251b434f2e58152115834e04f856d1f9c13e2e58152115856f026818d0d3c1522e5899a0cf98122ba8ada630434300597ee03383426138aee50598920f98b322ce82e20d38aa22a788c229a84f20aa87e627483de35b87ee349856e00c4d275a08b4a3169bf221a8cff1f6926d316d2661f693c92d2d2621f693b115bc9663168e1215b87da498456f27e92664f3922a3a7856d1f9c8c20f189c61f98b4a00c4c5b4ef89fa4e94b4b25987da)) (q (ReplayFast.packedGroup 6 0x914a7b6118b3d29cc7ee729947d295c412106972528ecf8234392911abc6ae15185365dc403300c91de407876647f4a2f085809247f8e5a0c08b9247d8a3a28b91e9294c21629491f647e91ca02491fe480892a7b991c632e907e1b6807650491e1294d7ee47e4a4f07a901924ac92a4724a3b38191ca34391c62ba8aba3968b7e0c08bae0478cfa62a4a2f02491fe4808e062e591ee2b980ce47c46232e2816274d82c20a6904a639422308885260d79cc1149c622154852653e4a1f7eb93c1283d3e248189e64f341677c091ca059926527bc75208b49db6ba940926ec01a27993c526cc41a7ee499b2d59a861b5498f148836125edeaa08b46ab1aa8556154956d257c3fa42a493b10090a924dceae0d8492728089f227f9f626bf9c866b1421708592050a3c3de7b7828d1f9c7e6150854e515451711e846734a8d125c940933998aee1458eae72e8d8a35f84661459d5a1fb9d4a024892608b87da4ac92020db9d465fb923e64793ed145c0921fc80922498752145892b47987ce48045173998515024c09249e45177729c2a624409324a9d4a7839d5a01d9cba1fb8d8a35f8091119c5162f38b3a61f85e611996b1024c92600680ce3a291ca495914a49a9266493924675181b64828092062873a4989252179907524ac9263998aee4729dca2f38b36709875224a492724e8926752876624a49270838f0a0339ec235b822e24e893600689261f6926a499926e14f926124ec93600680ce399893a2579cb678992b2259927a4f793ca4ca836e29c495f24e893624980ce1da92b24fb927a4f793b248f82a2295493b24d89260069d4a654923e4e593ee49e93b277c93c924dc20e41d8be62f7903e37f8b364b98d8a35f876e0fc9d4a002893624a923e4dd9e924fb493778e85e524ac22e1f0c7da1f049270068e662e49e2e40c8fde21891c1085cede6b59f6e48091ca1f68766085490f2e19da108acab62818b862fc822a41b9d9d239c4b612c978d233c3f264883f51bfc6fe3d648873448d6921cc6fe56547eb40a95ca2c181463c147e75088536506472732c85361c9473f1c5956608b472730c94cd1bfc54214695851bed44a15494391aad75a15395b519ad6ca14996a518fd6a61549711184d5fa154861114cc63e14c85525cb463f5e885265dc46235328532537461343095f90a4c2926de45ef3478c7a35a419b054960206684fd13ccc4e13c854214d851a5a499c655444f35b0852e14995566719695101c5365ca422f085934a18f82164d29a9a13c921a08b86224bf861210190a26218ffa3259335101c2164d2822e4d48b7213c921a184887245c933a27c84064d044f34d482164d292520b9928e08b86123c5935631b85ed085c22e1888612083925219a9342033984e0d098924d484f20f987ce085933513cc612006933e083822e19a93421aa933a27e97ee4d192520589d627e384f264095491aad7ee2bb801a6068cf223084d67019a3e12f92d2569993119ac01a4cf8612494816208b86224bf820e26889e606c866a2f797ee4d4934628186564a383e60b89f8e5768fc6552466b18892fe18481b2006933e49481624ce8f62417906a4138f4675388667cc934610b9a8e0a69d7274d921a0f9928d08bd25219a928e184822e4d08b4e4d2801a4cf82c274d9936412829a0369d4e2199a8e4d197fa7cc466b2d3934a4d393523c49356739866a646877119ac22e18486224d393523c493560839cfe7a9924a6cf98c908bcb4e4d280ce08b935518fcbb64a3462318f934a49482e64a386224d4463f4948612083801a4cf863e03381e236793565fb928e1349d764d493460db8b324ce8a062ad9c0e7e389ca22e8f120819e3e4d3463f4d0863e006933e18492522f98b362e493524d18a06195928e1f78f5e7a946572e2836e68c8ec6089463f4d0801a4cf92524ce863e195928e7599ea5195c8be1849b620c087564cc463f4ce93424948612006933e058921a0379dc678d462318488622dc9d6a3c78ebe65a8d9a20d934e4cd933245e87ca28e87f61938656621933e4288a5221c93424569339184c6124a391de49482e64d2801a77e9b267729d4673c933e4d193423918e0a0b89f8e4ce89de5a3461349486124d29a9a18886124d29e2672d830e7b08e024bf8b124d08d6e1fb81b619a9a4678446231848b4e4d24613184921a5fb9346494861e4d4461375191dd014c36e01498d917bde263a28e664bd9c2516dc1460cf447711d9145161c20e76145230069d85145cc2e37e43272b4832511fc9ee1fa447b69f972511dcc1e11f43c31068d310eecabe4b0438b0939ce10d3c41a1bf42df1cf86f908dc41e37a8c3508acba625742272799f3d004c522004421f39c85b505ec9e621a817a08a821e41e9825078c1f20784217688875e21441e33679735062df06728417b23f82167714127193847611f9e961f884425c941231f8864e049407b2cd9789007c42e4fb401b006941601e91fe0078f1201e801a) (ReplayFast.packedGroup 6 0x4fe92b22f79d0e35b9c6e4f746cf2bd8afe2b88aae399809208b816601d9d4a3ab9e0e74386831a186824e993b232992251a0c6823ab86ce4f4931e36a92a51b3c7da4828e121ce91d227a93651a0d23e4fe93ee4f787864dd45431a085411afc26a50f46bb43c882e1d196191acc9560e48fad1aad3fa48f9e564ac46a36c581651a0c55639445435f1854257046634ea82e6498465b0fd8e0d193c38220987b1184c26a73043672bc8365172c41e1c545333a99d6d149c216480892a29491ce03391f2472801a47b996a01d91da6b491e228b880a3768be63e69e7647a45033b6981513ecd9a2c744c34ee91ee4a7939e28f9229064c1360648fc6025860e5c942b702582b511acc6608d445b20a8509057c01a17b41332c48762057839a0fc81320338fda1f79841057c15e72683f1057c68a0574133100868a04c815f1f792b104ccf2644e815e11687de4fe8aca01d996a4dd932a64b880a67486824b28ca24f2829a04c9fc1116c15e1169cd62e082a237c87ee2dc445b39987de2c491b638d8ce2172440726e93d90f7c01a7aa822e123885a26a84460d883521798e2636486610d4c3fa02942b346d87de45242235cf851a10141f70ff974d059c7c27a94143025845a30084f204f850656299c63208142301841207d865a016822e1b386e65b5816658f41f7025845a30084f204f850656299c632081423018412151865a016822e1b386e65bd964a059c6a26e441435c885465bb400f0039d8600681f67e28732263961a12340570039d8600681f67e284020c28bbe5149676015809a260818e553813a05083de088873e1e48165088c00e761801a0d4405707d800e761801a5c9805677782b20d1861214c84025c9846a1308222149891a13e8e6d0acc2b207dc00e761801a59d813e434818e1cf809a1af81f61979dde1408f8e100864e7b645030fe8f8d07dc00e55c8dce00395721308dc1059c73e37d8caa1ae400f003801a64c8732130816634995763a381f654844ff6b29329003c42264c865e1cc800e1aa850255684fe3f0960205383625af8a71140c4221cc836240a895d003d932108865e00384fe1cc895e20b836113ec8f647a400f64c865e1088732051800e13e955a2579c720d844fb00384220518d4e257400f012993219784221ac84fa64c865e108850200387320d8924a7dd90a913ec42264c865e051814e00384fa210893a0d49d1d1acc78a7468501003d9321cf8422197873224e895e0c287621d5915e1ac98a20038c0226c842132cc6a67a34ca71ce935d328d3fa4808a024ec47331d989791afc7321e286be3088509325c2f63e7439f0e792ad0d4c352100458f579858e5784c6f19799d5315c94a22b4c473289b99035c3f603584011d1cd2a1d14c330d787711f0c7c27889279307ca8a64345bb4ac940a4fb932a49e85ba48f464f5188dcd04acada2e49e5a6149a2a1a986a2689812a3908cc21934bf36a78c352f7c65e1fb98c651f47fb7d682e654e93fe1fe938d2dccbde2dc8e6631599b27568bf27bb85152fcc4121719af67944bef0b992792f7ce023a98c567568b7278e8bb736287e12dcdd5a1234b4f38c85c517ac5ea54697d223c97dd17ac5ea54588f65f545eb23b85e926bc69601647171c5886114bc9ae150852e5b049af762955521cc8725b98542558487315594811bfc6fe21c479f2d78b462d48b3a1e79665249c08a573458f16395dd200c27e6ab82751bdd3be1ba93c90eecd6e26b42eb1d58e1508ec23a0dc95c508ecfd2491401f4fe8aca49e8b7650292b20bd836e007932a656881674f81aa0d893b279586f619289f24fb93ca4f7887e701401f50292b20bd927a0db801e19787ee204937608e9302428988663890024f781a6367905908ec9fe28089f24f293b272193dd007d27a6368f92113801e4fe8926795401f49e836e0ee927a058839600741fb4d4927a02494025fb93ee3918e0a0ab823a4f787be4e58b4e48088025a382e269382ea7b992b207e9b212d3d27a4d487be4e5809275180763fd923d200c9e60eec01a4f2423b033927a4d487be4e583ba0db92b26c98a5250982390eec01a4f28e8a4d4927a0ee923e08e8fa23fd821675f92b10eedd46336821508ed35208383ba08e9e210eed7ee4fb923e4ac83f23e8984e500423b48f83ba5fb82e24d4829e2008e463828ff659f80766a2801a08e48035058bb50eed7ee4fb8abe28193521fb9d0a4ac881e20b93765028e5e0ee90ce0be8baa3da8e0a2fb8aee61388ba2f383c6442423b5029f3a4f281624ca8b4e48f93520a78b724ac87ee20388024dd939635381a63bb8bb64f789e6679905e41a92de3d1886675c823a4ec80da5fe4bb74f2820e0d09a225fb8be64fb93b22598b052dcc81637c4b4f4ca93ca50287624d494264ac836e20581aa7848f921138d460ab97ee4fb46232798621237d2164888802490464f1088f1a237864d2c7c65e3734b070588b8a70399c221a8b1d15dcad20378576))) (q (q (ReplayFast.packedGroup 6 0x8b46cf149801a7c780921b393ea11f87564da46cf149801a02486e64f1847e4d8839301da0010d6c0ce00680920d64367033801a133809201a8042751863a28183664ab929e4a89aee4838ba622f83922cf837241b915651c4367751801a024836e0d983924f1922a46693c90e4dd4602484c20a8923a48f839262d44c321a89de2ad890619b816a7814367033801a4ee94ae48b42f3033801a133809201a80420bc9d46408863a2a28bda2cd8efe3c08d6e1fb836613093ba4f782ae48b44c3751801a130922a18793c9130d0222a28bda2cd8efe35b9d4602486ce75782a248e43674ab929e4a88c1a22342f3033801a133809201a80420bc835b4ab929e7cd92a24a998b64ac42f314980ce00684ce02480420bc93da4ee93d205889fa21a93de0d6849640942f314984ce0069f1e02480420bc93ea1b993c50bcc04222f84ce149836e0069f1e01a847e28f84c264d9b6274d86e603682f20a6836648c44c314980ce006804213093622ca8e7e6cb46e705882c221a904a6f844cf024806a010927600680ce499926a5fb926e13386cf4088bc62a28bda35b9d11133c01a49997ee49b8b7a033926a27788be02492761b3927a7e084ce350888e32d9e0672246cf49a924647283f211f8756495406b1b386ca033801a024804201a94024f293de2b38ba622f97ee4fb9bf22f18d6e6e3937639686e648f83e66468a5e7518dde3f19a7629446e728182fa6078b3d01ac06a1f386cf1b280ce0068092010927a49d926649a86ce49586e62e49dfa2f58a5248280de4458f6a3ce8f620698f0625c46e749d8e5a7d0926e30e8ae641b82fa3ce920a2a58f611b3c6ca033926a0069266024927649e804241c9b8e5fb8d6e7e19fc11b2c06a1dd816601a877609482e61d99981198d1a276141e70b9998101ac06a0798a524e59f120cd41e701a80424e581e67b983372fb93f9079c20e71a81e601d80ce78081a648f937668b93dd079dd4a500406b010806a0798336479938e0249392496866248880de496809200680ce4e093860589dc674e466301083e600680ce4e0938610b816262d9389113c01a4f141e7079833720b9c460b1dc9a19d41e701a80424e39b264e18ba649680924e483ea77e9d466349fc271992224d682a20be8e5a0cd406b0b9925a0b98bc27529981010c04247a866201a9d46489406b01091ea19881e64a683ea01a842e4e9406b198804247a81e64a683ea0b1984e01a42c71b29261079c6ce4e793b20b1858a498839a11393a61c981e61b982af2eb98da0ab80511c9c2a22af8bae2e383062028f920148cca3b08a291b3c01a19842af3e48ec273d40430ab93b601087661b3444f5fb86610abc2ae4a68662498844e4899ee6801444f498844e4e986cb19880924eb93b232e907e2d286da4ce874a504935d113c66200680ce0ab929a4988a0a2e4894680142af19892620ab93a611386ce25693ae1b293b600680ce4e786224e846e74d7807670646cf2d29339113c2ae4e986620e6820e7ac42af0b181aa49882ae4898abe40082a267342af498836e0b186621b393ae02493b674f8f92113801a4e78d460ab94791b3c6ca4ed866249893b200680ce4e79dce4e846cb3c493b10b1d3124ec92620b193b665a87ce4df42c71b3929a49886ca4ec8f124eba00604986620069226498918620983821d4935e58993a670c90320b582c62a991911b2c6ce4a693b21988a5e4ed8f121b293ad1b3c6e647a93b219886ce4eb80924ed8e9e2bb92622eb8126751981248997ee4e793a60148812201935e4df87de57c46e719886ce4eb839a0838f0a04946cf4ec91ba498996a801466319893ae4ea8f1e4ec466349886e64d786624a693aa1c993120c18f961de86ce4898aca66b933a1d193b11b3c6ce7d846e71b99f611d1d3aa3c787664eb47274ea81e665a9cc51b9c07607946cf1da830d1b2c76a04946a30bd89f267c98e11a3cb8e412906e55046870a88b051a0c68e34045132ce838259944770fd80a5038c0e25d288f61c9437b093974d0a7d93214497250a1d7ee0aa412725e8cf61978dd2049865e33d829e0599e5a74a88621db8d62162822e3a29b0a0de82e235484760a19e0a5938bfa54742870aa8642595965e5968fee23a828511dc6c61b786e211d86423fb98a60ae9672393968511dd66e2fe96690a7c126197972625e829d049c1261979de10a7de5a05941270498aee25e856621891aa0598cf63a697ee2f39a1a01e412725e856615c8d62724876e33d830e08b886243e9ac672b81661f6829e11d93fa0fd92b200782f60858b422d292125649e9e1fb89da0de812511dc82679684763d7430f1b38e660c38cf63a6430f08b8862470873a7949cb60c386e639980920599d4a1d1876e0b886a244086820809ad257a86ca57446831a8897a059822e22692d2590868266386851d1c78a6868bfa5c946e71b9873b01d81651c5ca1e27f9ac11b9ce66024822e7bb86727ab87d64809d4a3ab9cde) (ReplayFast.packedGroup 6 0x9a841a04f800e01698fa03e901509ac39a09a839f28288e662e426b261845609a86f90e6c98625d898234f8b626af952651686be6af9526516865e2ef82026b49436154942d050c4f23e3887205098f50a3c85e46940e30388247246804107ccc0e1048c2e38f85c9008c02250092761d287da4d3409f3329bb63b09c55008d40207c91fe4dc809e0e680224ab83ea66593c60a3809e50093720e681f247f802273c92ad008d4024dc839a48e82464f680224c9927606d880a0e793c61c9818a4fa840740f80410e7d372500801a0e6d23a09193da07c91fe008932649d93f63b28aca4ab992e1f689e24d393c61f79831027d37250082464f681f247f80224c9927646b839a0fb83e24fd92ae06d83063e48a5a33293c63f3804202793ea1f78ece2da9ee90e6d37250082464f681f247f80224c9927646b839a4fd8eca4ab81b60c18a5a4f1839e4fa809e3f380410e7ca1a1f788990e6d37250081f247f887a4f18fda0a3c2464f680224c980420bc908a501424707c91fe0a3824649d83664ab836e2eb9d4648e839a4f1839e3e4894e3af94010e7d27600893260c198da3fe9372205939201d94050e6cb9624c99966048a8627381a609390022649f163e4428f091839a0d992ae008932649d93f62ac992e4dc84060d842470d992ae091828e01042474fa839a0d992ae07c91fe008932649d824648e8e2e4fd8ac264b93720e7840701d8b9d0e7c1f247f824648e8e2e17c42470e683664ab80224c9927609194062059e565fb93f5091cad20e683664ab80224c992765fb93f62dd85be091439b0e683664ab81f247f80224c9927675197ee48e93ea0a88abe2e080ce501881600698da37c93c63e48cca1ac439b0e6804249d93f627d93c62e78efa0d8439b0d9828e4ab436707c91fe6c98ec90a3c28e4fd97ee00893260a393f6033940620594023a7801a4f18bae07c91fe49d93ea0149d4648e428f49d81f247f91ae6c194021f79e0645641f307c93f60d9828e27f8a024f1839e010428f008932607c8eca4ab92760db93f62dd839a0108ac2170995a64b828d0e6c36607c93f60e693c60e7dc5e6c1439b49d81f23b292ae0db93f6008932606a83661928afa48e4367008932607c8eca4ab81aa08383fa4fd93da08089f257b424764b82450a3d406091d39201d937108fd0d601041f307c820e04a927650083f21f687624d341f349d801a4f1816204a80224c983e648e828e07c93da06c892e08f806a40f93ea50087ce1a393923ce9cfa43c423f008932607c93da06c828e08f937200693c650199be2038e5e6798b0244a8ba250041f304a83e648e81f208f812a09192750a3c23e04a927600693c608389e67ef93da091c0ce2ba8be675d981a2cb83c60ef903a3118d022e7423f04a83e648e91ae0c6800a07c8aea2f98b2e08f8406230893e40e8e763a08cde6f29b6612f8dd508fc1f25fb93ea2f98b2e5008aea49d801a4f1816208391ae08f88c2606903a68f8e826f28ed2570423f49d816200893264f699be06c892e67982173ce868d07cd27600693c608380427ef86867f6419306c8f667cb417b0e0881e174400b01a8be62cd800904ad27610b93ea6658fda4f180420589b41008d2762e79eba008927600693c62e281924ab81e24f6979647f81f22f9804205e93ea2b68162209843248e8ad2037849a21985fa50087de2c9812907cc1924ab8b363498f5d064d27600693c665a94060e6819247f97ee13494024fa8b327738a064f68d9e0059b462729a2201088ba2068ab60819371064d2760db801a4f1996a5019d465fb923a6dd93ea07c93da0a884c20108be65008e9e0ab87da1ea87ee4d386824dc402349d996a50181920a39eba197801a4f18022085823e4ab96de5f283ee48e81f32ea8eee3b897ee01493e9008d2767ae801a4f1865e064996a501820e05880225cd93da0d692ae209862e7969d8656a8eee565402349d9eba00693c6058865e0a3819265a940606980224ab836e6228eee5f2402306992767ae801a4f1865e0a3996a501882610c81f248e93da008892e3ce89b63bb97a9008c1623d3904a0918f2e6979d4e01081a603688662ba8022628435b0b096510a3d96a0d8844e49d996a50194023a781922ea894a0a392ae0db97ee4fa8a060d69d466dd923a4f682f6014894e2af8eea3e4908626990010d6d1fe1349fbe6e084050a3c94a06497962949fbe2798fb64f641933498d6e49d8d9e4f68192006977e3b293f60e791fd064d27636793da7968d6e65a94064f1819208f92ae0a389e227793f601094023a787aa4dc881a6888be50a3d27608f92ae0db892e2e2865e65a94062ea828e57c93723978812500946a3a790e10a3d2764d387da500423f5e58ec9064d2764f18d9e4f68d921979e5a35b91ae47f8162279823e4ab8382209864e6148eb245187e25c98f1a0649af60a342f35fb80ce00684ce024806a01082f20d985260fc835a0db86ce4f693ba4f48cda1b9c762)) (q (ReplayFast.packedGroup 6 0x2a189ca2d58a7e052973636f80ce2ec9f4e0579b260938c0a74a86fe64e8165057c0c62f38db22bc989275d97ee0338526010801a053d58218ea00210c9db1031c0ce006814e6d980425fb9be60f080c618d8db65cd99fa052825e0d1852617a815e2f398921348a862bc83b62728b561ec9f4618e83d2237415f5fb9a223029f46509a0027b19a4276c414b4088bda2a19cd9031c14e374814a0318b3205784ca6a58742185415f0318b3a2cd814e0f083de0528dd23638d1200697ee0338c7a0e09fb630d8d6a057884e21181666c98692114871214981ea086415f033839e44f94266c9852608683c66138cb1031c14e0f083de05287ee3748d126d9801a5fb9be60338bce2a18aae2bc815e30180c60e0816e134884e2148eb24b6839e1c2836a2d6838608b89ce070843e0aa87d248285f6491416f0318bda052814e0069b260f1852605b8219031c14e0069b665fb9be63748bce2a183c20f7815e2bc8a7e2f6814a36380420338bb213280c6513988e1e5879a27082720d940c7033801a74a80c62738b562d684121d08845104c39e3539b2614043df1058412132415f3638d12111414b3748d8e344801a0539b665fb9be601085ea052815e2f398922a18af20f79c46111c7e230d973a31e80e10f7c3c20539b66010801a5fb80ce3029f466c9863a2378ef60f4c432800415f0528dd2363815e78e839b12387e1057cb3a2cd814a3748d8e0f0987e68887e2462944e0578399052c01a0539b665fb9be601085ea3748d120f080ce301814a0f48c0a6888d0251380160e086a609c84da13243d32ce8b3628497ee01080ce0068bb25099b2614983de14783be0f48bca2aa8e6239d8c461eb84450efca8e0ef90210f7cb3a2cc85b1052c01a0539b665fb9be601085ea3748d120f08bda2f38a862a38af20f7814a68489cd052db261498c2e30180ce006814a0ed90ae111df468009db27b1843327e86850f7cbce2bc8a866248bda2848c2e301801a0539b665fb9be601085ea3748d8e0f080ce2ec84d230291460f78b5a0e189ce070824e10c8cb21e944333018d120e084ca02a84da1d29d610f7c9c21ec944e09c43c319799990e7c7b61ec86a6214425b1a6953d066c002513414f066814e020801a358852209890220678a86250419b006825a0e78d625fb95a665d804212c819a7bb836774a97ee14980ce006834200587660d99fc256095be71d439f0e7801a22183c10e7c39e0f0c4be374439f31c8c7a0e64353347850616d802e0129a15096c35231e8c72358839a5cd825a374439b36d9d2a56897525ce8e8e76480210e0c01a35a85650d4d7ee0069b267519b7603680ce0e0825609b9736716885a3448d6a0d491aa2bb8e9a179822e16e839a40b8cfd0e6c7da48243836c99d466dd97ee033984e0d4c0227f084fe0ac8352502927e49082f65fd43533c4881649e8d6648f42b34ad8f124ac414f053826b09282624088d2e2f6414f053819b0d78679053d7ee0069976755413b2ff8c0236b97ee0068cea322809a22a88c22ba981a68e9b51035deee66240a3006826a2ce8b522d18b5e0ac839a035898631d8d560e79d2a05385121e796665ab83860d48476310916a02883de1cf40d70e6829e006813a64c95260d899321da80d621c413b09a83c20e6839e04e829e0068432093819a0068e1d066d7262d18b522ce83f67ec83825eb819a235980a1fe44330e7839a3e343c309a813a15b439f0a7801a0f0439b09a839e026813a0e6439f0e798fe09a439f197829e09a801a2618d560e783c36b895250e7cb462d48b5e2ce96ae10c83610a7c3c2104841a0a7839e108429f0f0829e09a8b5e0068db64b99fa10f0c29e09a8b5e0f08c763558bea51943c309a98fe0e7c26a04e809a0a7839b19c818d0a7c29e2958986216429f0a78d7e3558dcd0a7c26a2d78b462d48b3a0e68d5e3218c7e31a889e0a7972600380265ab80ee6ec439b123826a2d78bea3bf9efe0e6839e09a8b5e2fa8efe7bf85c61e386d20e6898674a870a549439f37597261a78cfa15f98b90e6cb5e2d18b522ce96ae0538d9a116426b0f0839a09a95260e79abe25f426b0f0839a09a801a1138db61cc84550e6c7320e643c309a84f219c8f1a111839e32184120069de67928dce62e83622e683c218285c513cc44613c876654944f3006848e133c36204c9981111c26a006993219c895e1119c9a12344572ee897e6f58361113d41e64c87e625f4433111897a1da86590e6c01a24d848d09ac39a09a8986006867210c8c023218c7e225829e5c987a224d873e1db87660b844330e68672260898662b826a10c9726312844e43d4433261839a09a801a54986721d98dd629584310e6c26a006839a104952632184561b59ae1115c9860e684a679b444f3648dcd10cd1520d8439b261809a01b8986026890a0e6887e0069f8a1b284450e6c986026826a242800e3798c7e0068e3e34d9cc109ac98625d809a2608a820e68a922858a0a0e79452) (ReplayFast.packedGroup 6 0x30810a4ba804103cd2b249e8e8a03c9d465fb923e734928103cd27a2e293fa2b180f1043d3ca0439bde4f7410f00693fa49e939603087c6503410b4e599464ca4103365990a2089d4103cc2da42890a64ca8f3a27881b67059bea2c68855030ce8a2f099822f08f1e46d80f20fd883601d848e1fc80c222640f304580761239e0672481865638f19005c01601a40ab0088ac63c780aa36593de0b693ca5909e4a0a79c9102adc1e737401773c801620b80aa49682e64e340ab73c801602a927203c87be08b40f30468cfa73c927220f953a20b87ee1d892361d9802203c900a419845e124843903cdcf21d896422198cca2cf863a20e87ca0cd40ab0b980aa49d80c71d9830d02adcf23c78335005c0aa73c91a617180aa73c92724698016008936e33980c622493e60c583e248d82fa2918335031cade222891a24480f20418aa20c5825642740ab0b98bc20a380166378021005c30e2d39075003c06e138400302a80c6005800e1498002781826a64c4003003852602a80c6005810a000801a5b4815264c973209b8101042d7260998421003d7ee04280422ba88c2083801603180aa0068cfa043891265d8c7e003814d042c8da083810a0c8801603180aa006813a7559eee64c410b083801603180aa006812a04e810a053deee138413b00580c602a852212f993104ac8da0839d5648a993227e81e9033c77611e401704a80425fb80c602a80ce00680162a18aae2bb8af205380227f09932056819a1499b2603d8f124ac927a4f2923e6fc836e77b40f749f92424f392b60a8886a702401704a80f65fb815e03180aa00680161788dba7bb804230a957625b802e23d88ea22a94d21539489005c15e00080f602a80c664c8d8211e813e04e89c62a8812a0108d8e5fb841a033801a2f38b362ce8b6605b85260d080165f99eb66289c221cf85e6066c2aa008416f02a8dd6057800203d80c664c9572360847a05688d22a897ee10680ce0069b264539d4605b97f21a587ee21482961d4829a7f0819a4ac927a37c923d05bdd6247592f104ec0c602a814e64c813a2f390222cc92ed04ec0aa031814e64c801a057800203380f6363988e5ce84ee5f980160d08d822ec8bce4088dd62cb8b3227383be0f18aaa340840e11a813a0d3414f03d815e5ce9eed04ac0f65fb80c602a801a2308aea6f49b52790809a64c40f70578002106816e005812a6248bd6053804224f88c22ba84d661798623379b6e32c80f5053c15e04a97ee624816e0058bd67f0802214980ce00681f104ac15e05b80160d085265fb841a033801a2cc89ca274990a2a188d20518042053984e04a82360aadfc207cc1f2097d27a4f2843248f42377ad82be0b2805907cdfc23c481c349f924210c93cd053cb326428042057816e00585265fb80c602a80ce00683e63708dce18d814e33d9fc207881c1053c14e25981eb25b9eed078cf1200841c349f924269093cd05bc0aa05b8b322749fce05b8b323ff416f02a815e00080c605b81527818dcd066c0223c4927e49093ce0ab92b505bc9ca2748a862f4825e0939931057c0c602a84225c9801a0538612781414f7619eed031c4a6031414b12a8dd5031c0aa12d8dd502ac15e0318db25cd814e0768526000814a02a83c60069d765fb8dbe34e80ce05b819a2cc8b362ce9a860fc857a1f881c21ed875621241c374a815a0108736212869a049802208b8e0a4be8c5a3c4910e4fb419b0318db25cd814a05381da02a83c6134416f12d80c5057c0c636c973605381da000814a02a83c63188dbe033801a35a8d1662c8a862f38b3a7619d2a123897a20686ee72f414f02a80c636c814a5cd83c603388521d580c636c814a02a80ce5cd83c6053815e5fb822e00885ba3c492f9057c0aa0318db205297360f180ce341414f02a80c636c814a5cd83c6033885221398922cc8b362ce987e05381c26be414f333897a3a592da1f840ab07a81e2057816e0318db22cc89ca2349a862ce8b360069d765fb9be605297363188dbe0338cf607c84b605380020668352051911e02a83d9053c04200687b274a824e053852507ac7620578b362ce9d4605b81e27ad80161ec8165070c0c636c89ca2a79a865cd8c620008d1e17981c1078c0c636f801a36c9736052838a216815e2cc89ca2a79a862ce8b3631880ce0789b2675181da75881ea1ec9d2a30286fe64e41e300680c636c9736052838a0578b3a2cd8dbe08d942600587b2078816508dc0c636f801a36c9736052838a216815e2cc89ca2a79a862f28b3a2cd97ee31883f20b8997e07881eb3479b6e070823634041e31ec9d2a1239939070cd1e6db83526a7843505bc4c6031415f03184c62f38a8605781e270f84d1057c0c636c8bce2a189ca2d68b5662c8af2624801a75d97ee6f99736318815e71187b21eb944e0e0862605b80c63188bce2a198b20e098922bc97ee189944e36c801a75d9be65cd9b2607a83421bc80a905bc4d207080aa1bc9d61057c0c636c8bce)))) (q (q (q (ReplayFast.packedGroup 6 0x19c801a7519cf240f93ca48f92b24fb92ca734816a1fb9776171406b0bc811e01a996a03e411f0bc80f24ca8aea49e812a4dd806a4ac83063e68b023e4904e06a820e0068fda33e9f3a4f283f2058811e247412b01a82f201d80fb04a939501ac06a002937501ad42649e923e0be8092008806a2ba820e07e91b643593ca03e93ee28194123688f8211b8f6a2c3837237f8866455939622e813263286ba1609af66f284c632240fb40f8069030c3ee00c40ab00c83ee005404b2f0801500fc5321f8403b13a819d009c77a0ce98ce0ca401701293fa012803a00980aa65a932201d8eae005803200f80c2500937606a8ac66749b1a3be93de11f89f20108b0a33e8c1d012c03a0128f1e008404b01280c300980aa1dd80fa1ee82c5012c03a00980aa65a932201d80c24db880a0c08e5a3b3801600c803e6538f9642688761cb845e66084ce1f686e601240c300e802102ac25200e81e600e80aa228938d02ac0fa005803200e80260dd817602a82f6008998209480c22b587ce2dd932223886a274c80424f79c5e6c641771d8816503ec03a4ac81764ab40c30098836197803200e80226609e3a0948ac67fe8f1e4e592b21fd83020e88ca227c915a4f740ab00e9e3248f406f22f83ad012d36e0308771005c03e00e80260089982012801601b996a4c880aa469936e4aa93fa39683022028ece1f687de08b8a9a4f581b63768f9642688761cb845e1d880c310e9c6248d40ab00e802601b996a4c8804a00599820088f1e2b192b24dd836e3d2992e62190a202a804227d8fce6c68efa4f7406f009804a005803a660802278e82521239ffa14c806e3c78ac64ac93de4e583021fd83a227889ea6c6804242d81867248f2a7bf404b00e80220098076030403f00e802600f804a01d8022030c2523c780c101bc6723659a023f28dce3188999012c03a03e803e19c8026012806e06084c612c8762680867274a885a00584760fd8d62171884213b8801060c03e19c806e12c993101bc03e19c9f9e009803e00e806e3628d9635f8d6e098808201280fa19c944e06084b204680ee010974e3589c920969b1a4698a764654183009803e005806e36280fa12c828219c853251f88420889e3a1f840fb00f8026366806f19c821d012c1121dc403f009803e012996a059404b00f803a0099322012873a1dc404b00f822e00c803a00983560d7834a0598022660900601d87da6d292b24fe937632881aa695403f1d884be009803e366806e01281f600c84b274a818203e94b608c418300c957a08c403f009806e0a384c612f84b2371885a74a818200f806e012802600e81f612f84b274a849e0a3932203e94b616b428f197821f1318dd107dc4c612f9a01060cd1e143833e35892d5012c74a0ff806e00c80da00e802613184be12c885a64c9d2a1fa8d1e19d8d6272492ba17193226e5850e1fb802e012803e2938dd22ed821e2d99b1a1c581820a381f64db923609093d50a3d23e0a593f9060c03a50081f64fd406f13184be12c849e060828e1d8840200e802601b996a6d593226e985ae3659ad2163944e375406f009806e31b8516371406f01b9c9200c80da00e9b1a09489fe07d8b6e48f829742c937507dced63c7937242c923901bc02601b81f60a0974d07dd96a1a2944e07d428f060803a1dc8c32047804208b803a009816665a90064c880226608ace1f692b24fe9376328992d060c02601d874a05941773c792a9031c65e6ee403b03180276b8801e08b93fa1f690f9007c36243e82e600980320aa801e1d9822d007d0fa0d887da007876e72b40270d880260108cf20a5867215284de344811a58840276e782960d888da0a989f628089ea6b1803219c9afe24c9c526a1803a028897a123828e06081763ef8026551869601e916d00eca6a00e940d0a3c0a225e848e2659ef6357828d0aad0fa0b983f90a9cac20a58d4a0d890fa0b990c664b875a432429f6bd8d625c9429707a8361096cc3645182590a3c5e61c78bf109accfa01042670088aba03d8f1239593de48f83264f241eb1d98125067c46674a9726356819e37484a20de8629067d72674a8c223098c121988d5901bd9325c9806e220813e09a85a901bd72664c813e099809a01b81ea067426703682665fe804223b86ad09ac2623e342675d085465d085365da4257246804252988f623a94a108dc5ea09141f30289ecd07ac0a219941cf164859652a416f5ed88f25f0415f00697e9054c27608c803102ccb7e38182f611c82a63968aba0ea880a3e48f96332909a1de88762888e92445872e21b80b1053c2a2073412b43593ca49e92b203c820e188812904ec3120df412b00c87767b1816205987624b29db1045c0fa010410f230804100cc52600c9201042caea01041032f98041030c07603080f249e93de4e593fa0cd810e040804227d87f24ac8e8a1d388364c887fe1aa40f300093dd030c0c27b88335030d27a4e5837220d932a4ac87fe03c93ca00693fa2b18b76) (ReplayFast.packedGroup 6 0x1041e733c8041046c11a01041b33348041064c8ca0104187231804103cc9de19b407b1a58079014c01601481861f380f1014c00206481864e18186003805206c80764f841b306c805106ac02206a93e106ccf121d4802106acf12003419300081864d087da00341870058186079802200381f63c481aa75197ee18e924232e819241b80426219cf228c92b506ac00e00c81fa01081b206a41fb079802207d800e0619dce0ac81623c4819262d9fd643b93f106cc18607981f62ba800e008894a2ec89a2014803206c81622798f1207e94321f3939a35386564ad41fb46f8052162820273f8fc60c6942a42e87ce1f7939a207817a176914652d84ee339802a02e85a507dc05200282f206181f600c89e6058858a26882026b4800e2e2805201d823a50c8ed23af9a0507dc00e079818624b8b8a014858a07e80767518be65fb81f608e8b3618e82d26f083a60ab8d6e3488ea248841fb014800e06d81f71c687ce51c41e70148752078c00e06ac7da08b4187003801a06193ce014875a07841870068392014418306781822f88425014c05200387da1b94113044803105bdd4600c4053005816e000818606a93e24d982fa20381e601080525fb93d1014c0160678baa000801a4ee843201480324a89dca07bc1e200341e7005800200693ba2e2800e5fb8f124f480220a88cf228941ab061801605b801a06a93624f38e5e203819e35c8ef2449912a44b8cca2c0846228c929e0038f120089dca1d980324cf9d0610186f506ac186005816e000801a2e2892e06a937a06480422ba800e5fb93f21c992b673c8032283816206c81761a388663ce8cfa24488ba6f64193277819200c86725fb93f20a8866d064c16206441ab005819e35c81aa07980420c797ee4da41e706a892e061801600397ee4da861e4a49cf200c8162279821606041ab005819e006858a4038426010912a2ba8b0200397ee06081e200c8cf27764187005816e000801a487924248a922e067900e0618041067ce9e0034187000922e35c801a48a800e3a787aa109920e44a9cf22c08032060c9e66e2416f005818245082f23f6800e05b83f21f382c6488416f00582f23f6800e024858a0fa816d060c016024802200082f240f800e18e8cba41b907e62186da05a87ce45d93664d68a320b1929105bccfa04688ce1f7911210e877105ac3225049fc1055c21a052c27200c413310b8015038d7ee0054007001944e038404734785b6051804618197f2142412b000801503ed4f223a88f653b40e75e7979a23b94f5018c91a0108062039816e54040e723a88f653f406324680e601040072468042001806203e88ee541853653640fb17f97b9001c91a010800613d88f607b816d001c8ea23c8005039d7c254188ee5ee40d714d96a101ad6aa14d96e1018d76e14d97c1015d6a614d96dd007c01a005400f007806a502927a46d80162bb80024f7805677280624ca865e049800e4fb80d60108fda33c87520f98dd6374937648f8f8243a8d8637f8155035d27a007801601a8056772940a00093de018932a197812600393ee00693ca00c89e6058866e7719f0a097400f0068aee2e49c3238d8be60b58fde2909c36003406300693ca7728032279816206c9b8a417906a4138f46753886601880426fc8b922f59d7248f406325892c5015c06a00580d6018803275180565fb85ba4d4406349e80d64ca92b20db801e3a280162f0806a3c891363cf801a4f280024f7940a74d9936298989a01882fe0bd80e5035d2b20078e8a0058bc249e8f224258ff200693ca00093de162812601580320d6952a190405749e92b2005806a007940a75197ee48f93ee1d498024dd401f01a940a49e91b6008801e4fe800200693de4f2805619c9d4648f97ee4fb82a203592b20db82ee3e884c24e5822e01080fa2f9815a05a8b3a5dd812a7a19e5a048869a44f412b015927a00793fa01a80024f797ee4fb940a751923e0a880d64ac86b64ca40d75fb93ee00693ca0f39cf24ca9962010405700c805649e801e4fe806a00693ca05880024f7802250292b20db82c264d86223df904a41b80da4fb83967538f322818aba48f88666fc822e2bc874e245937622e8205015d27a00793fa01a801a4f280024f78032279816224b9f3a502812a2cd8b924fb81320108fda0f9923e05d8866060896a34e80563e190620e59b8a0dc932a4e5865e3d79d8615040571259c5637f8cfa03580560528919060d27a4fb82a200890521de84960cc9c564dd874a38241770588a7a6f8413349e801e4fe801a4f280024f789e60589dc60979f0a2c1412b49e801e4fe806a00693ca00093de00c89e60589f3a008940a2f58be648f80422b580de10c849a4fb88666a3829a04785763dc863640d90463ce86da74194e63d883324ca8d6e069980a4dd411f2b680de279892e32d80264188f5241494e625a9bce35b92bd007c06a2f0801d01ac01601a82f103ed27a4ac923e5fb92ca4fb406b01a803249e91b6)) (q (ReplayFast.packedGroup 6 0x14800a13f407f57c80f101cc7de003406b07a8065004c1261978aee0798dd63748d1236485e63a69d92004871d019c0524c6405707b8055017c26e0768275015c00600880162f6801a00090222cd8a8a042800e3c4804601480563bf8d9a4c589de4c640574f389de4f840477df9265004cc7607e400700196a60159706011866a00482ba3ea8fea74a815a5c99c925b78c5e01f8016190842e19e984e40881a27f080520429b4249940570118006004972674a81323544013011800619a9eed001c4a601196ca5b78006110843e12c805652f85725c48d0a12d848a5c396ba30f8cbe32488f20048c565c14047011805e01a865e5b781520158006183806501ac05e197805e01194865a9858a55796de0158fe614e90fd017c046557805e57b8152094821252f84aa011805e054948615781ca5c4405f011955e01796de67e97121559eed017c146011863601580ba01a805e011863601584b218d800655796a664c807236c8f425c3406b011863601580065c580665a9993201a97060ae8faa3fa808619185a2023408718d8046015814602e805d019c56612e8dc9011c13e021808a5b78006019802a05f8046017c12a07f404702296de001856a5c485625a980660178d7a3ea8fea0114067025808a5b7800615a971215896a6314808604f9a3a6aa94be01981a1028d3160149265025c08a5b7800615a971215896a6021894a025842a3ec8fba02b8f3604b97161669639025c6c21b886c61b7971a5bc96460ba8701022c08615699fa0ad863d021d5ee021808a025408704f841a51094465b781be029800602086c215896a61b886c61b7971a5bc96460a282de016808628d80bd025c55a0258486175944e18f4097156813e5ae8096197944d025d71218f84ae12a80965c394be102970609480a206540a702995ee5b781be001856215a96a65c4842a3e998ea12796ba02d90fd029d5ee02296de06f859e023c49e5ae408b162944e15685e218f971612185ce5ae406b01596a6557800631d808e7249a7a22b8c8e5c340577918031011dc4e001c00601180a60228f8d011c006015806a011852e022c98a2f68015011c26a0288246045808a249811a035815207c8045035c13e063406b0158872313809604f806a51881be063811901ac26a3724007015800601a887263b8c4d01ac056001821e14b826a161811a06f824604d8f79001d74e0298f8e04f8d1e35a826a31d8006020819604640570078056035974e3e38d1e35a8cea01a40d7007805609f887205080d6025844a22b427f00780560878c7a14b809622b851a5b188ea23b96ce12e94b1015c056151851a5c4821e5b240d7151971e5c284ba23b94c101acc7601a88ea03541ef6138015072ced200341bf3aa827106cd99600540f303c801505dc08e081416f0428bd103fc25e0749b3903cd7ee0009386006938203c89e624b81b24e680fe4e2925a014843205d81624c3810a219865e003868e3ce816e07981ed05bcdd20ee81f903cc0024e1801a4e0892e06c939a0678baa03f82524968b8a5fb938a28182a203c810a408825e003929608e82f61f688fa64193363db906e0cb8cba036816e00841b35fb81b206f825e03f832202485de008801a000800a4e09386408935a0038a4a04241bf03f832202485de00892960038e064968d0e03f41b3024802203f832249681b200381be1778cba41f86da5048da64d641bf2b68b9245f925a014930e06c883e2fd9e1e70d8c6d06cd25a02480fe0c8929609e842e03f83221779c6614a40ff03f930e014925903fd22200580024e181be4e68092008917e03f8836366865e297935a14c929611f84fa37481b20e641bf005801a4e081be488801603f89e6000938506fd38206f8ede09f884a6ac9476005800206781ca4e1427f4888227509801506fd222005925a014930e006800206793824e181be4e28a0607288321ca41cb488925a2e280fe4a5823a08941bf488801649680524c3917e03f86224a583e60b3416f005925a45f816e4e280524c39c3206f800e2e3829a123826e02480fe488842e052825e056929637c87526ac41bf06f81ca35d416f123925a014930e09b80fe48882a22e08a0600580924e68baa0068002067984e4e09386097892e03c823a42481e641b9dbe09140ff05b801503ac0ea03f830a0748139083d84e00841f70109b4e07d418f083818d065c20e06541ff08381fd09ec20e0fc4203083820100cc27e00c427709d803109cc27a00c41070418031046c11a00c426f1948031093c24e00c426309b8031076c1da00c41d30748031097c3ea00c425b781803103bc0ee00c424b0928031071c1c600c41cb0728031075c1d600c41bb06e803105cc17200c417f05f8031095c26200c40eb03a803103fc0fe00c41bf06f8031094c67200c422b21a822905dcb8a05d42335298245088ccb6095421f17b8565086c8da229421723688b1081c8da22a4043248804107ec91201041f72458041041c106) (ReplayFast.packedGroup 6 0xe813237d80e500dc0f203180aa08b897a05088620fd8036023c05e00f808e2b5828677040f30498021039c1d200e80e603c41433058bfe218814239e9e26459414304980b500bc1ea02d8d9a0a3402b00a802d023c77602340bf1dd80bd04fc77614c413b1dd823904dc77614540f37b780f104ccf5e03c412f1dd848d047c77661240971dd8095022c776022411b1dd8165045de0e03c411358680f1041d8ca03c40ff65a80f103ec77621340f71dd8845039c82603c402f00b81fd00cc14a0f18031038de0203c409b19780e637480e2005809a19f821608f409b035809a64c9c92086826903bc56a1818c9a05240eb2fa8f0d039cc76727408f023803d02ec14602e81fd035c15e00540cb01a89e601f40c7097801502fc56258e8155011c24603e80e5001c00601140b7001958102bc00625c40a70019f81027c00643940970019f51023c0067d2408b0019f45021c0061864083001914901fc00649a407b001927101cc006495406b0019265019c00649b405f0019209014c00649f404f001924d00fc006491403b01380f1006c1866dc40070788016006800500dc83665a803e13e4007014803a00d80161d8827a48a8002001922d016c7e2373405300e805200d832209e8016000805a01a80072798005016c052005803a00d832209e8002058800601689e60db92a1016c0220c8801610b863a61b800d014c03a00d832209e8016029803a00d8016006805228f929d014c016000806500ec0165fb800e005805a030803a18e8022007803638180524a78d0e48a405301f8052005805a030803a18e8a06008801e7c780720178ba600d892e0208cba41b907e41586da03c816a57c937a4a4836e01e408301f803a008801601680c27f5407f014996a0204053005805a030803a18e802200d80524a29216466800d01dc07603c407b2818cba3a79ab500ec01e005805a03080360148092003803a4a292164c5931e4cb82ae1d49acd00ec03a02380da007805e005805a0308036003807a021863a0088e06005805a030803601f87ce03c8f1228e996a490408700d805a00580c2017801e036800e01e8262095885a00e801101ec0524a292164c5931e0db82f60278f6e0cb403b01c807a00e838e020403b096993a01e803a0168086056801e0178016030803607a80165fb863a00889a2003826662d918e3668e8501ec0165fb805201e931d021c016014808601e97ee4c74087139808303c87ce003407b00780524c5801601680c2485803652b9289017c01601680c2017800248b406700693b9017c05e04a806a06a405f005805a0308092008800e01782f60388a4618e405f005803600092a1016c036005805210b81b27c7805a4a2931e003805e0368016014984e0088e060538112485405f014803601681b24c5800e005842e4c781ee008805e05687de05c817e0008252019827262d820a04280ca07d405f0948031016c05a017800e1f7826e09c81b2076815a005842e00d81ee19e90222f6863a2a2810a2cd826620d996a709405b044805e020815a003801610b81b201c87ce05c80f2016816e2f48aae2bb863a03b807a10789ad01ec02200d9c023c480f5016c07200387ce03c9e5a01781720208b362ce807a61f80ee016405f01c826e00c811a09b80320368276069805e06c801610b80360218112005842e02293be4f489de001408b02280962c59001025d22a3d5922d022d2a223f929d021c176081817e00c40370058036097999600d808602b807205f815a025808a005825e094984e2958022003918202d81d204e80ee09c40b70058002014931601998b602940af0058036097808601c825209d8f1a64c8032114870638a40a70429021025c072005825e06e81720948275021c0360228086003408b005825e10b8072014931e467826e074827202280ea2bb8639021c036005825e021820d022c25e09d966205c817e460408700d808601c8016097805202299de0f581a607481d607181ba4589316019805a05f825200c80da23f8105022c0360948f1200d80160978052025808a09c40973c48036005825e014809609d808b07483ca4cb899e02240970058036097824a0c4807215a817e05c805203b805a105916203191bd021c0160979995013c82661440370898766008804e005801a7ce800e02180a6197803602581de7f540970058086025801a197803600381de3c49379025c016006865e00d9f3a00380023c481de4f880964f340a7005801a000805248593164c18066025c1622798ad60058b92040979203788be3dd90420478901013c022021805218e804e48593060be8a46003404f0038072022865e005882679695f60a78102005801a19780364ae8016006819900dc04e00d9aaa216408f197801607983de00440871d4808501fc0721f3807d021c08600580fe008874e20d8002006800e7ce8f1249093e24f38ad6058808e04081c2037863a12688661c3408f0038b3605e808b1f380f1021c016))) (q (q (ReplayFast.packedGroup 5 0x8006004801a02b40130078052020806a005800201f800600b805e00c80b6004875e013818201c4033007802e017822600f8052005800201f806a24b80060328f6241a803222d806602d895a049804e0278d722c8402f0078052020806a005800201f8006009810a5fb800e02d8066079801200b804e417818233280721ba89ed009c01e005800201f806a24b80060328f62037906200c80662b68b9200940333ce886a2ad890e003402f0078006279892e6f689b622e8d6e01081fa5698dc1001c05601280060978079001c03e00b801600880b6007800600380c2017806a000807e03f807601380725fb81b6202806606280b100bc02e01e80c2017402f00b80160078002024806a013809e014807e0678d7224b81b62c88f9a22d8b0244c8a6e26f402f00782f60018116003801600097ee01a8082014807e019801208a8ee614f400704b8016030825e5fb8006000800e0138ea200c4007005825e001802e00d403300c801e0284033017803e04e807e01998063fe402f00b8cf602d402f20d813d001c006127812a00782520229b2a001803a35b800e3a8802e005825e5fb9bee01a804e01f805e00f813a24b8ffa06d8d21001c2520018dd2366801b07a80b5001c01e02280323088c16301825213280ce016944e093817e023801a0918062011877e0138236164874208c80f63658005006c01e3088c0661a88ae064810e00698163a99c41023c01e09480ce51384ca0f7809a61a88ae2a8819212087561d6874a1d0802208b80ea427808e005409b09482460188046073804d022d93a046403300782520f7803601a804e00c87e2372813603580be01880463c6859209382320889632254961d00cc25200c9e6d016c11e052403300d8252016808a02680d615c823600c80f9026c252346405b2ff82520f783b100ec2523744037094802e00d812e00e83de0169b0a0a79af618084c9016c05a00b825200e8dc6007812e026824609483de34e8d5a1f8800e052815a7ed856a132804601a8cee1178cae1df87822e18072275872201f8006402892e672405b007802e094803a0f7812e00d81a607681d20938122364800e0268ea2091806a00f813a01f8b862eb892e2998f6100ec03604b825200e824e2168cd6048403b094803a2958db2745403b33d803a36680b500ec02e04b825200e8c9e18c862a03b8dcd00ec12e094805900dc22e25e80aa00d803a0fd812600897ee007800e6fb80660178c9600f403b) (ReplayFast.packedGroup 3 0x17827a0028072535822e00a809609087ca0369eee09a843a3748042034981500ac01e0388112041802a02e8a9e07d40270078006005800202b801a5fb8066281810a408801202480a60408b662cd800e01f806a24b80820328226021820258b8ed23af989e58a908e0a487e204e8de201d98be0c08071006c01e00580120248022000807e01a800600680ae0138f62009906a01788b6089803e11f994201d8071006c01e005801202480222b3806a000807e00180fe20d8072396801a0178a5e00f81ae0c087f601b401b0058012000807e0018a3e009803e0698f05004c016)) (ReplayFast.packedGroup 2 0x1e001801600080ca01f806a24b801200681025fb800e2cd8b660198a0600280fe3868ea204e908e00f400b0078016006810a408801202497ee02980660408b66003802201a800201f80060138026))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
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
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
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
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z751:=zu 14 1 [15,12,10] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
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
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  intro h16 h30 h32 h64 h78 h84 h92 h96 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u94 := (R u30 (m.sepC 29 (by decide)) 30)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s26451 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 24 3 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R (R Z829 u78 78) u96 96),(R (R (R (zp true [31,59,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,(zu 30 0 [28,22,62] (by decide)),bk113.1.1.1.2.2.1⟩,⟨⟨(R u84 Z179 84),(zb 59 1 (by decide)),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1090,(R (zp false [3,23,39] [] 0 0 (by decide)) u104 104),Z1090,Z1090⟩,(zl 35 0 [34,39,43,51,3] (by decide)),(m.sepC 52 (by decide))⟩,⟨⟨Z350,(R (R (R (zp true [7,31,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),Z350,Z350⟩,⟨Z1187,(zp false [6,20,53] [] 0 0 (by decide)),Z1187,Z1187⟩,(zu 39 0 [35,47,7] (by decide)),(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [22,25,61] [] 0 0 (by decide)) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1343,(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),Z1343,Z1343⟩,bk45.1.2.2.2.2.2,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk65.1.1.2.1.2.2,(zb 35 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u84 Z922 84),(R (R (zp false [15,39] [40] 1 0 (by decide)) u16 16) u104 104),(R u84 Z922 84),(R u84 Z922 84)⟩,(R (zl 30 1 [31,28,26,22,14] (by decide)) u96 96),bk49.1.2.2.1.1⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [11,31] [16] 1 0 (by decide)) u32 32) u96 96),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u30 Z1109 30),(zp false [5,9,20] [] 0 0 (by decide)),(R u30 Z1109 30),(R u30 Z1109 30)⟩,bk109.1.1.2.2.2.1,(zu 53 0 [61,37,21] (by decide))⟩,⟨⟨(R Z378 u16 16),(R (R (zp true [11,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R (R Z1223 u20 20) u32 32) u56 56),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R (R (R Z1223 u20 20) u32 32) u56 56),(R (R (R Z1223 u20 20) u32 32) u56 56)⟩,(zl 41 1 [40,43,45,33,9] (by decide)),(R (zl 57 1 [56,59,61,49,25] (by decide)) u126 126)⟩,⟨⟨Z596,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z596,Z596⟩,⟨(R u92 Z1391 92),(zp false [17,23,33] [] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,bk109.2.1.1.2.2.2,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 42 0 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z988,(zp false [3,5,20] [] 0 0 (by decide)),Z988,Z988⟩,(zu 33 1 [35,37,49] (by decide)),bk113.1.2.2.2.2.2⟩,⟨⟨Z286,(R (R (zp true [28,31] [32] 0 1 (by decide)) u32 32) u96 96),Z286,Z286⟩,⟨(R Z1146 u94 94),(zp false [5,20,23] [] 0 0 (by decide)),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(zu 37 1 [33,45,5] (by decide)),(R u120 (zu 54 1 [55,52,38] (by decide)) 120)⟩,⟨⟨Z406,(R (R (zp true [13,41,61] [] 0 0 (by decide)) u78 78) u126 126),Z406,Z406⟩,⟨Z1276,(R (zp false [9,33,39] [] 0 0 (by decide)) u104 104),Z1276,Z1276⟩,bk107.1.2.2.2.2.2,bk107.2.2.1.2.2.1⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u32 32) u96 96),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u30 Z1471 30),(zp false [20,23,33] [] 0 0 (by decide)),(R u30 Z1471 30),(R u30 Z1471 30)⟩,bk45.2.1.2.1.2.2,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 51 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u92 (R u84 Z1033 84) 92),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,bk107.1.1.2.1.2.2,(R (zl 51 0 [50,49,59,35,19] (by decide)) u20 20)⟩,⟨⟨Z330,(R (R (zp true [31,62] [32] 0 1 (by decide)) u32 32) u96 96),Z330,Z330⟩,⟨Z1164,(R (zp false [5,39,53] [] 0 0 (by decide)) u104 104),Z1164,Z1164⟩,(zu 38 1 [36,54,6] (by decide)),(R (R u120 (R (zl 55 1 [54,53,51,63,39] (by decide)) u104 104) 120) u128 128)⟩,⟨⟨Z489,(R (R (zp true [21,22,31] [] 0 0 (by decide)) u32 32) u96 96),Z489,Z489⟩,⟨Z1307,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z1307,Z1307⟩,bk43.2.1.2.2.2.1,(R u30 (zu 61 0 [60,57,29] (by decide)) 30)⟩,⟨⟨Z756,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u96 96),Z756,Z756⟩,⟨(R u30 Z1526 30),(R (zp false [23,39,51] [] 0 0 (by decide)) u104 104),(R u30 Z1526 30),(R u30 Z1526 30)⟩,(m.sepC 47 (by decide)),(zb 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 29 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp false [3,39] [40] 1 0 (by decide)) u104 104),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,(zu 30 0 [26,14,62] (by decide)),bk113.1.1.2.1.2.2⟩,⟨⟨(R u84 Z184 84),(m.conC 0 (by decide)),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1095,(R (zp false [3,24,39] [] 0 0 (by decide)) u104 104),Z1095,Z1095⟩,(R (zl 35 1 [34,33,39,43,51] (by decide)) u104 104),bk113.2.2.1.2.1⟩,⟨⟨Z354,(R (R (zp true [11,21,31] [] 0 0 (by decide)) u32 32) u96 96),Z354,Z354⟩,⟨Z1191,(zp false [6,23,57] [] 0 0 (by decide)),Z1191,Z1191⟩,(R u109 bk107.1.2.1.2.1.1 109),(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [22,31,35] [] 0 0 (by decide)) u32 32) u96 96),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1353,(R (R (zp false [15,39,53] [] 0 0 (by decide)) u16 16) u104 104),Z1353,Z1353⟩,bk45.1.2.2.1.1,(R u64 (zu 63 0 [62,61,59] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 37 2 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z926,(zp false [17,20] [40] 1 0 (by decide)),Z926,Z926⟩,(R (zl 30 1 [31,26,22,14,62] (by decide)) u96 96),bk49.1.2.2.1.2.1⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [13,61] [32] 0 1 (by decide)) u78 78) u126 126),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u30 Z1113 30),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R u30 Z1113 30),(R u30 Z1113 30)⟩,(zu 37 0 [39,33,53] (by decide)),(R (zl 53 0 [55,49,61,37,21] (by decide)) u56 56)⟩,⟨⟨Z382,(R (R (R (zp true [13,25,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z382,Z382⟩,⟨Z1230,(zp false [9,17,24] [] 0 0 (by decide)),Z1230,Z1230⟩,bk43.1.2.2.2.2.1,(R (zl 57 1 [59,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨(R u92 Z603 92),(R (R (R (zp true [25,31,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u92 Z1443 92),(zp false [17,23,57] [] 0 0 (by decide)),(R u92 Z1443 92),(R u92 Z1443 92)⟩,bk109.1.2.1.2.2.1,(zb 7 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 44 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u84 Z1019 84),(zp false [3,5,57] [] 0 0 (by decide)),(R u84 Z1019 84),(R u84 Z1019 84)⟩,(zu 33 1 [35,49,1] (by decide)),bk49.2.1.1.2.2.2⟩,⟨⟨(R Z295 u78 78),(R (R (zp true [31,37] [32] 0 1 (by decide)) u32 32) u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1151,(zp false [5,20,57] [] 0 0 (by decide)),Z1151,Z1151⟩,(R (zl 37 1 [36,39,33,45,5] (by decide)) u104 104),(R u120 (zu 54 1 [55,50,22] (by decide)) 120)⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [14,26,31] [] 0 0 (by decide)) u32 32) u96 96),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1284,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z1284,Z1284⟩,bk107.1.2.2.1.2.1,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩,⟨⟨(R u30 Z688 30),(R (R (zp true [28,31,59] [] 0 0 (by decide)) u32 32) u96 96),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1505,(zp false [20,23,57] [] 0 0 (by decide)),Z1505,Z1505⟩,bk109.2.2.1.1.1,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 51 5 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1063,(zp false [3,17,33] [] 0 0 (by decide)),Z1063,Z1063⟩,bk107.1.1.2.2.2.1,(R u120 (zu 51 1 [50,55,35] (by decide)) 120)⟩,⟨⟨Z334,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u32 32) u96 96),Z334,Z334⟩,⟨Z1168,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),Z1168,Z1168⟩,(R (zl 38 1 [39,36,46,54,6] (by decide)) u104 104),(R (R u120 (R (zl 55 1 [54,51,63,39,23] (by decide)) u104 104) 120) u128 128)⟩,⟨⟨Z501,(R (R (zp true [21,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z501,Z501⟩,⟨Z1315,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z1315,Z1315⟩,bk43.2.1.1.2.2.1,(R u64 (R u30 (zu 61 0 [63,53,29] (by decide)) 30) 64)⟩,⟨⟨Z773,(R (R (zp true [31,38,41] [] 0 0 (by decide)) u32 32) u96 96),Z773,Z773⟩,⟨(R u30 Z1536 30),(R (zp false [30,33,39] [] 0 0 (by decide)) u104 104),(R u30 Z1536 30),(R u30 Z1536 30)⟩,(R (zl 47 1 [46,45,43,39,15] (by decide)) u104 104),(zb 20 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(m.conC 11 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z883,(zp false [5,23] [40] 1 0 (by decide)),Z883,Z883⟩,(zu 30 1 [28,26,62] (by decide)),bk113.1.2.1.1.1⟩,⟨⟨Z189,(m.conC 6 (by decide)),Z189,Z189⟩,⟨Z1099,(R (zp false [3,33,39] [] 0 0 (by decide)) u104 104),Z1099,Z1099⟩,(R (zl 35 1 [34,39,43,51,3] (by decide)) u104 104),bk113.2.2.2.1.1⟩,⟨⟨Z360,(R (R (zp true [11,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z360,Z360⟩,⟨Z1195,(zp false [6,33,54] [] 0 0 (by decide)),Z1195,Z1195⟩,(zl 41 0 [40,43,45,33,57] (by decide)),(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨Z565,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z565,Z565⟩,⟨(R Z1381 u28 28),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),(R Z1381 u28 28),(R Z1381 u28 28)⟩,bk45.2.1.1.2.2.2,(R u64 (R (R (zl 63 0 [61,59,55,47,31] (by decide)) u32 32) u56 56) 64)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 38 2 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R Z957 u20 20),(zp false [17,53] [46] 0 1 (by decide)),(R Z957 u20 20),(R Z957 u20 20)⟩,(R u113 bk65.2.1.2.2.2.1 113),bk113.1.2.2.1.1⟩,⟨⟨Z262,(R (R (zp true [22,31] [16] 1 0 (by decide)) u32 32) u96 96),Z262,Z262⟩,⟨Z1127,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z1127,Z1127⟩,(zl 37 0 [36,39,33,45,5] (by decide)),(R u120 (zu 53 1 [55,49,21] (by decide)) 120)⟩,⟨⟨Z390,(R (R (R (zp true [13,31,35] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z390,Z390⟩,⟨(R u120 Z1237 120),(zp false [9,17,57] [] 0 0 (by decide)),(R u120 Z1237 120),(R u120 Z1237 120)⟩,bk43.1.2.2.1.2.1,bk107.2.2.2.2.1.1⟩,⟨⟨(R u92 Z610 92),(R (R (zp true [26,31,37] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u92 (R u84 Z1453 84) 92),(R (zp false [17,33,39] [] 0 0 (by decide)) u104 104),(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,(R u109 (zl 44 1 [45,46,40,36,60,12] (by decide)) 109),(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 47 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u92 (R u84 Z1024 84) 92),(zp false [3,6,33] [] 0 0 (by decide)),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,(zu 33 1 [41,49,1] (by decide)),bk113.2.1.1.2.2.1⟩,⟨⟨(R Z299 u78 78),(R (R (zp true [31,41] [32] 0 1 (by decide)) u32 32) u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1155,(zp false [5,23,51] [] 0 0 (by decide)),Z1155,Z1155⟩,(m.sepC 38 (by decide)),(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨Z472,(R (R (zp true [14,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z472,Z472⟩,⟨Z1292,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),Z1292,Z1292⟩,bk107.1.2.1.2.2.1,bk45.2.2.2.1.1⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [31,35,38] [] 0 0 (by decide)) u32 32) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1510,(R (zp false [20,39,53] [] 0 0 (by decide)) u104 104),Z1510,Z1510⟩,(R u45 bk43.2.2.1.2.1.2 45),(zb 14 5 (by decide))⟩⟩,⟨⟨⟨(R Z164 u20 20),(zb 54 1 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1068,(zp false [3,18,23] [] 0 0 (by decide)),Z1068,Z1068⟩,(zu 35 0 [34,33,3] (by decide)),(R u120 (zu 51 1 [49,55,59] (by decide)) 120)⟩,⟨⟨Z341,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z341,Z341⟩,⟨Z1178,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Z1178,Z1178⟩,(zu 39 0 [38,37,47] (by decide)),bk113.2.2.2.1.2.2⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [21,31,38] [] 0 0 (by decide)) u32 32) u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 Z1325 30),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),(R u30 Z1325 30),(R u30 Z1325 30)⟩,bk107.2.1.2.2.1.1,(R u64 (zu 62 0 [63,60,54] (by decide)) 64)⟩,⟨⟨Z808,(R (R (zp true [31,38,62] [] 0 0 (by decide)) u32 32) u96 96),Z808,Z808⟩,⟨(R (R u30 Z1540 30) u32 32),(R (zp false [30,39,57] [] 0 0 (by decide)) u104 104),(R (R u30 Z1540 30) u32 32),(R (R u30 Z1540 30) u32 32)⟩,bk49.1.1.1.1.2.2,(zb 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 33 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z907 u20 20),(R (zp false [6,39] [40] 0 0 (by decide)) u104 104),(R Z907 u20 20),(R Z907 u20 20)⟩,(zu 30 1 [26,22,14] (by decide)),bk113.1.1.1.1.1⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 62 5 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u30 Z1104 30),(R (zp false [3,39,57] [] 0 0 (by decide)) u104 104),(R u30 Z1104 30),(R u30 Z1104 30)⟩,bk109.1.1.2.1.1,bk113.2.1.2.2.2.1⟩,⟨⟨Z369,(R (R (zp true [11,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z369,Z369⟩,⟨Z1199,(zp false [6,51,53] [] 0 0 (by decide)),Z1199,Z1199⟩,(zu 41 1 [43,33,9] (by decide)),(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (zp true [25,26,31] [] 0 0 (by decide)) u32 32) u96 96),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1387 92),(zp false [17,20,51] [] 0 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,bk109.1.2.2.2.1,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 41 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z962,(zp false [23,53] [46] 0 1 (by decide)),Z962,Z962⟩,(zl 33 0 [32,35,37,49,1] (by decide)),bk113.1.2.2.2.2.1⟩,⟨⟨Z276,(zp true [25,37] [32] 0 1 (by decide)),Z276,Z276⟩,⟨Z1140,(R (zp false [5,17,39] [] 0 0 (by decide)) u104 104),Z1140,Z1140⟩,(zu 37 1 [36,33,53] (by decide)),(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨(R Z402 u104 104),(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u120 (R u84 Z1246 84) 120),(zp false [9,24,33] [] 0 0 (by decide)),(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,bk43.1.2.1.2.2.1,bk107.2.2.2.1.1⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [26,31,59] [] 0 0 (by decide)) u32 32) u96 96),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R (R u92 Z1462 92) u96 96),(R (zp false [17,39,53] [] 0 0 (by decide)) u104 104),(R (R u92 Z1462 92) u96 96),(R (R u92 Z1462 92) u96 96)⟩,bk45.2.2.1.1.2.2,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 10 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u92 (R u84 Z1029 84) 92),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,(zl 33 1 [32,35,41,49,1] (by decide)),(zl 50 1 [51,54,58,34,18] (by decide))⟩,⟨⟨Z310,(R (R (zp true [31,59] [32] 0 1 (by decide)) u32 32) u96 96),Z310,Z310⟩,⟨Z1159,(R (zp false [5,30,39] [] 0 0 (by decide)) u104 104),Z1159,Z1159⟩,(zl 38 0 [39,36,34,46,6] (by decide)),(R u120 (zu 55 1 [54,53,51] (by decide)) 120)⟩,⟨⟨Z480,(R (R (R (zp true [14,31,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),Z480,Z480⟩,⟨Z1302,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),Z1302,Z1302⟩,bk43.2.1.2.1.2.2,bk109.2.2.1.2.2.1⟩,⟨⟨Z751,(R (R (R (zp true [31,35,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),Z751,Z751⟩,⟨(R Z1516 u94 94),(zp false [23,30,57] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u109 bk107.2.2.1.2.1.2 109),(zb 17 3 (by decide))⟩⟩,⟨⟨⟨Z174,(zb 57 0 (by decide)),Z174,Z174⟩,⟨Z1077,(R (zp false [3,20,39] [] 0 0 (by decide)) u104 104),Z1077,Z1077⟩,(zu 35 0 [33,51,3] (by decide)),(R u120 (zu 51 1 [55,59,35] (by decide)) 120)⟩,⟨⟨Z346,(R (R (zp true [7,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z346,Z346⟩,⟨Z1182,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Z1182,Z1182⟩,(zu 39 0 [38,47,7] (by decide)),bk113.2.2.2.2.1.2⟩,⟨⟨Z512,(R (R (R (zp true [21,31,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),Z512,Z512⟩,⟨(R u92 Z1336 92),(R (R (zp false [15,24,39] [] 0 0 (by decide)) u16 16) u104 104),(R u92 Z1336 92),(R u92 Z1336 92)⟩,bk107.2.1.2.2.1.2,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R (R (zp true [31,41,62] [] 0 0 (by decide)) u32 32) u96 96),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,(zu 30 0 [28,26,22] (by decide)),bk49.1.1.2.2.2.2,(zb 23 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 26 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [31,59,62] [] 0 0 (by decide)) u32 32) u96 96),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,(zu 30 0 [28,14,62] (by decide)),bk113.1.1.1.2.2.2⟩,⟨⟨Z180,(zb 59 2 (by decide)),Z180,Z180⟩,⟨Z1091,(zp false [3,23,51] [] 0 0 (by decide)),Z1091,Z1091⟩,(zu 35 1 [34,33,51] (by decide)),bk49.2.2.1.1.2.2⟩,⟨⟨Z351,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z351,Z351⟩,⟨Z1188,(zp false [6,23,33] [] 0 0 (by decide)),Z1188,Z1188⟩,(R u45 bk43.1.2.1.1.2.1 45),(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [22,26,31] [] 0 0 (by decide)) u32 32) u96 96),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u92 Z1347 92),(R (R (zp false [15,33,39] [] 0 0 (by decide)) u16 16) u104 104),(R u92 Z1347 92),(R u92 Z1347 92)⟩,bk45.1.2.2.2.1,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 35 5 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u84 Z923 84),(R (R (zp false [15,39] [46] 0 1 (by decide)) u16 16) u104 104),(R u84 Z923 84),(R u84 Z923 84)⟩,(R (zl 30 1 [31,28,26,22,62] (by decide)) u96 96),bk49.1.2.1.2.2.1⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [11,31] [32] 0 1 (by decide)) u32 32) u96 96),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u30 Z1110 30),(zp false [5,9,23] [] 0 0 (by decide)),(R u30 Z1110 30),(R u30 Z1110 30)⟩,(zl 36 1 [37,38,32,52,4] (by decide)),(R (zl 53 0 [52,55,49,61,21] (by decide)) u56 56)⟩,⟨⟨(R Z379 u16 16),(R (R (R (zp true [13,14,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R (zp false [9,15,39] [] 0 0 (by decide)) u16 16) u104 104),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,(zl 41 1 [40,43,45,57,9] (by decide)),(R (zl 57 1 [56,59,61,41,25] (by decide)) u126 126)⟩,⟨⟨(R u92 Z597 92),(R (R (zp true [25,31,41] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1412,(R (zp false [17,23,39] [] 0 0 (by decide)) u104 104),Z1412,Z1412⟩,bk109.2.1.1.1.2,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 42 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u84 Z1016 84),(zp false [3,5,23] [] 0 0 (by decide)),(R u84 Z1016 84),(R u84 Z1016 84)⟩,(zu 33 1 [35,37,1] (by decide)),bk113.1.2.1.2.1⟩,⟨⟨Z289,(R (R (zp true [31,35] [16] 1 0 (by decide)) u32 32) u96 96),Z289,Z289⟩,⟨(R Z1147 u94 94),(zp false [5,20,30] [] 0 0 (by decide)),(R Z1147 u94 94),(R Z1147 u94 94)⟩,(zu 37 1 [33,53,5] (by decide)),(R u120 (zu 54 1 [55,52,22] (by decide)) 120)⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [14,21,31] [] 0 0 (by decide)) u32 32) u96 96),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1279,(zp false [9,33,57] [] 0 0 (by decide)),Z1279,Z1279⟩,bk107.1.2.2.2.1.2,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [28,31,38] [] 0 0 (by decide)) u32 32) u96 96),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1477,(R (zp false [20,23,39] [] 0 0 (by decide)) u104 104),Z1477,Z1477⟩,bk45.2.1.2.1.2.1,(zb 13 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 51 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u92 (R u84 Z1035 84) 92),(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,bk107.1.1.2.2.1.2,(R (R (zl 51 0 [50,55,59,35,19] (by decide)) u20 20) u56 56)⟩,⟨⟨Z331,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u32 32) u96 96),Z331,Z331⟩,⟨Z1165,(R (zp false [5,39,57] [] 0 0 (by decide)) u104 104),Z1165,Z1165⟩,(zu 38 1 [34,54,6] (by decide)),(R (R u120 (zl 55 1 [54,53,51,63,23] (by decide)) 120) u128 128)⟩,⟨⟨Z495,(zp true [21,22,62] [] 0 0 (by decide)),Z495,Z495⟩,⟨(R u30 Z1312 30),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R u30 Z1312 30),(R u30 Z1312 30)⟩,bk43.2.1.2.2.2.2,(R u30 (zu 61 0 [60,53,29] (by decide)) 30)⟩,⟨⟨Z758,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u32 32) u96 96),Z758,Z758⟩,⟨(R u30 Z1527 30),(R (zp false [23,39,53] [] 0 0 (by decide)) u104 104),(R u30 Z1527 30),(R u30 Z1527 30)⟩,(R (zl 47 0 [46,45,43,39,15] (by decide)) u16 16),(zb 18 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 29 2 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp false [3,39] [46] 0 1 (by decide)) u104 104),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,(zu 30 0 [22,14,62] (by decide)),bk113.1.1.2.2.1⟩,⟨⟨Z185,(m.conC 1 (by decide)),Z185,Z185⟩,⟨Z1096,(zp false [3,30,33] [] 0 0 (by decide)),Z1096,Z1096⟩,(R (zl 35 1 [34,33,39,43,3] (by decide)) u104 104),bk113.2.2.1.1.2.2⟩,⟨⟨Z356,(R (R (zp true [11,22,31] [] 0 0 (by decide)) u32 32) u96 96),Z356,Z356⟩,⟨Z1192,(R (zp false [6,30,39] [] 0 0 (by decide)) u104 104),Z1192,Z1192⟩,(R u109 bk107.1.2.1.2.1.2 109),(zl 57 0 [56,59,61,49,25] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u32 32) u96 96),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1358 u94 94),(R (R (zp false [15,39,54] [] 0 0 (by decide)) u16 16) u104 104),(R Z1358 u94 94),(R Z1358 u94 94)⟩,bk45.1.2.1.2.2.2,(R u64 (zu 63 0 [62,61,47] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 37 3 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z927,(zp false [17,23] [40] 1 0 (by decide)),Z927,Z927⟩,(R u49 bk1.2.1.2.2.1.1 49),bk49.1.2.2.2.2.2⟩,⟨⟨Z244,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z244,Z244⟩,⟨(R u30 Z1115 30),(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),(R u30 Z1115 30),(R u30 Z1115 30)⟩,(zu 37 0 [39,33,5] (by decide)),(R u120 (zu 53 1 [52,55,37] (by decide)) 120)⟩,⟨⟨Z384,(R (R (R (zp true [13,26,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z384,Z384⟩,⟨(R u120 Z1231 120),(zp false [9,17,33] [] 0 0 (by decide)),(R u120 Z1231 120),(R u120 Z1231 120)⟩,bk43.1.2.2.2.2.2,bk43.2.2.2.2.1.2⟩,⟨⟨(R u92 Z605 92),(R (R (zp true [25,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 (R u84 Z1447 84) 92),(zp false [17,24,57] [] 0 0 (by decide)),(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,bk109.1.2.1.2.1,(zb 7 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 44 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u92 (R u84 Z1020 84) 92),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,(zu 33 1 [37,41,49] (by decide)),bk49.2.1.1.1.2.1⟩,⟨⟨Z296,(R (R (zp true [31,38] [16] 1 0 (by decide)) u32 32) u96 96),Z296,Z296⟩,⟨Z1152,(zp false [5,23,30] [] 0 0 (by decide)),Z1152,Z1152⟩,(R (zl 37 1 [36,39,33,53,5] (by decide)) u104 104),(R u120 (zu 54 1 [55,62,38] (by decide)) 120)⟩,⟨⟨Z455,(R (R (zp true [14,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z455,Z455⟩,⟨Z1286,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z1286,Z1286⟩,bk107.1.2.2.1.2.2,(R u92 (zu 59 1 [57,51,27] (by decide)) 92)⟩,⟨⟨(R Z693 u16 16),(R (R (R (zp true [28,31,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1506,(R (zp false [20,33,39] [] 0 0 (by decide)) u104 104),Z1506,Z1506⟩,bk109.2.1.2.2.2.2,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 53 0 (by decide)),Z139,Z139⟩,⟨Z1064,(R (zp false [3,17,39] [] 0 0 (by decide)) u104 104),Z1064,Z1064⟩,(zl 34 1 [35,32,38,50,2] (by decide)),(R u120 (R u84 (zu 51 1 [50,55,19] (by decide)) 84) 120)⟩,⟨⟨Z335,(zp true [7,21,37] [] 0 0 (by decide)),Z335,Z335⟩,⟨Z1175,(zp false [6,9,23] [] 0 0 (by decide)),Z1175,Z1175⟩,(R (zl 38 1 [39,34,46,54,6] (by decide)) u104 104),(R (R u120 (R (zl 55 1 [53,51,63,39,23] (by decide)) u104 104) 120) u128 128)⟩,⟨⟨Z505,(R (R (zp true [21,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z505,Z505⟩,⟨Z1316,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z1316,Z1316⟩,bk43.2.2.1.1.1,(R u64 (R u30 (zu 61 0 [63,45,29] (by decide)) 30) 64)⟩,⟨⟨Z774,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u32 32) u96 96),Z774,Z774⟩,⟨(R u30 Z1537 30),(zp false [30,33,51] [] 0 0 (by decide)),(R u30 Z1537 30),(R u30 Z1537 30)⟩,(R (zl 47 1 [46,45,43,63,15] (by decide)) u128 128),(zb 20 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 33 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z904 u20 20),(zp false [5,23] [46] 0 1 (by decide)),(R Z904 u20 20),(R Z904 u20 20)⟩,(zu 30 1 [28,22,14] (by decide)),bk113.1.1.2.2.2.1⟩,⟨⟨Z194,(zb 62 1 (by decide)),Z194,Z194⟩,⟨(R u30 Z1100 30),(R (zp false [3,39,51] [] 0 0 (by decide)) u104 104),(R u30 Z1100 30),(R u30 Z1100 30)⟩,(R (zl 35 1 [33,39,43,51,3] (by decide)) u104 104),bk113.2.2.1.2.2.2⟩,⟨⟨Z363,(R (R (zp true [11,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z363,Z363⟩,⟨Z1196,(R (zp false [6,39,51] [] 0 0 (by decide)) u104 104),Z1196,Z1196⟩,(zl 41 0 [40,43,45,33,9] (by decide)),(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨Z567,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u32 32) u96 96),Z567,Z567⟩,⟨(R Z1382 u28 28),(zp false [17,20,23] [] 0 0 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u45 (zl 44 0 [45,46,40,36,60,12] (by decide)) 45),(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 38 3 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R Z958 u20 20),(zp false [20,53] [40] 1 0 (by decide)),(R Z958 u20 20),(R Z958 u20 20)⟩,(m.sepC 33 (by decide)),bk113.1.2.2.1.2.1⟩,⟨⟨Z263,(R (R (zp true [22,31] [32] 0 1 (by decide)) u32 32) u96 96),Z263,Z263⟩,⟨Z1128,(zp false [5,17,20] [] 0 0 (by decide)),Z1128,Z1128⟩,(zl 37 0 [36,39,33,53,5] (by decide)),(R u120 (zu 53 1 [55,37,21] (by decide)) 120)⟩,⟨⟨Z391,(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z391,Z391⟩,⟨(R u84 Z1239 84),(zp false [9,20,23] [] 0 0 (by decide)),(R u84 Z1239 84),(R u84 Z1239 84)⟩,bk43.1.2.2.1.1,bk107.2.2.2.2.1.2⟩,⟨⟨Z613,(R (R (zp true [26,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z613,Z613⟩,⟨(R u92 (R u84 Z1454 84) 92),(zp false [17,33,51] [] 0 0 (by decide)),(R u92 (R u84 Z1454 84) 92),(R u92 (R u84 Z1454 84) 92)⟩,(m.sepC 45 (by decide)),(zb 9 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 47 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u92 (R u84 Z1026 84) 92),(R (zp false [3,6,39] [] 0 0 (by decide)) u104 104),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,(zl 33 1 [32,35,37,41,49] (by decide)),bk113.2.1.1.2.1⟩,⟨⟨Z300,(R (R (zp true [31,47] [16] 1 0 (by decide)) u32 32) u96 96),Z300,Z300⟩,⟨Z1156,(zp false [5,23,53] [] 0 0 (by decide)),Z1156,Z1156⟩,(zu 38 0 [39,34,6] (by decide)),(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨Z474,(R (R (zp true [14,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z474,Z474⟩,⟨Z1293,(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u104 104),Z1293,Z1293⟩,bk107.2.1.1.2.1.2,bk109.2.2.2.2.2.2⟩,⟨⟨(R Z748 u16 16),(R (R (zp true [31,35,41] [] 0 0 (by decide)) u32 32) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1513 u94 94),(zp false [20,51,53] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u45 bk43.2.2.1.1.2.2 45),(zb 17 0 (by decide))⟩⟩,⟨⟨⟨(R Z165 u20 20),(zb 54 2 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1070,(R (zp false [3,18,39] [] 0 0 (by decide)) u104 104),Z1070,Z1070⟩,(zu 35 0 [34,51,3] (by decide)),(R u120 (zu 51 1 [49,55,35] (by decide)) 120)⟩,⟨⟨Z343,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z343,Z343⟩,⟨Z1179,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z1179,Z1179⟩,(zu 39 0 [38,37,7] (by decide)),bk113.2.2.2.2.1.1⟩,⟨⟨Z509,(R (R (zp true [21,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z509,Z509⟩,⟨(R u30 Z1326 30),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),(R u30 Z1326 30),(R u30 Z1326 30)⟩,bk107.2.1.2.1.1,(R u64 (zu 62 0 [63,58,54] (by decide)) 64)⟩,⟨⟨Z810,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u96 96),Z810,Z810⟩,(R (R u30 (zl 29 0 [28,31,25,21,61] (by decide)) 30) u32 32),bk49.1.1.1.2.1,(zb 23 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 35 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z908,(zp false [6,53] [46] 0 1 (by decide)),Z908,Z908⟩,(zu 30 1 [26,22,62] (by decide)),(R u113 (zl 48 1 [49,50,52,56,32,16] (by decide)) 113)⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 63 2 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u30 Z1106 30),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R u30 Z1106 30),(R u30 Z1106 30)⟩,bk109.1.1.2.2.1,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨Z372,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z372,Z372⟩,⟨Z1201,(zp false [6,51,54] [] 0 0 (by decide)),Z1201,Z1201⟩,(zu 41 1 [43,57,9] (by decide)),(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨(R Z589 u28 28),(R (R (zp true [25,28,31] [] 0 0 (by decide)) u32 32) u96 96),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1388 92),(zp false [17,20,53] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,bk109.2.1.1.1.1,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 41 2 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u84 Z967 84),(R (zp false [30,39] [40] 0 0 (by decide)) u104 104),(R u84 Z967 84),(R u84 Z967 84)⟩,(zl 33 0 [32,35,41,49,1] (by decide)),bk113.1.2.2.2.1⟩,⟨⟨Z277,(R (R (zp true [26,31] [16] 1 0 (by decide)) u32 32) u96 96),Z277,Z277⟩,⟨(R Z1142 u94 94),(zp false [5,17,51] [] 0 0 (by decide)),(R Z1142 u94 94),(R Z1142 u94 94)⟩,(zu 37 1 [36,33,5] (by decide)),(R (zl 54 0 [55,52,50,62,22] (by decide)) u56 56)⟩,⟨⟨(R Z403 u104 104),(R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1254,(zp false [9,24,57] [] 0 0 (by decide)),Z1254,Z1254⟩,bk43.2.1.1.2.1.2,bk107.2.2.1.2.2.2⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (R (zp true [26,31,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1466,(zp false [17,51,53] [] 0 0 (by decide)),Z1466,Z1466⟩,bk45.2.1.2.2.2.2,(zb 11 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 48 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u92 (R u84 Z1030 84) 92),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,(zl 33 1 [32,37,41,49,1] (by decide)),(m.sepC 51 (by decide))⟩,⟨⟨Z320,(R (R (R (zp true [31,61] [16] 1 0 (by decide)) u32 32) u96 96) u126 126),Z320,Z320⟩,⟨Z1160,(zp false [5,30,53] [] 0 0 (by decide)),Z1160,Z1160⟩,(zl 38 0 [39,36,46,54,6] (by decide)),(R u120 (zu 55 1 [54,53,23] (by decide)) 120)⟩,⟨⟨Z483,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z483,Z483⟩,⟨Z1304,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),Z1304,Z1304⟩,bk43.2.1.2.1.2.1,bk109.2.2.1.2.1⟩,⟨⟨Z752,(R (R (zp true [31,35,62] [] 0 0 (by decide)) u32 32) u96 96),Z752,Z752⟩,⟨(R Z1517 u94 94),(R (zp false [23,33,39] [] 0 0 (by decide)) u104 104),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u109 bk107.2.2.1.1.2.2 109),(zb 17 4 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 57 3 (by decide)),Z176,Z176⟩,⟨Z1083,(zp false [3,20,51] [] 0 0 (by decide)),Z1083,Z1083⟩,(zu 35 0 [39,51,3] (by decide)),(R u120 (R u84 (zu 51 1 [55,59,19] (by decide)) 84) 120)⟩,⟨⟨Z347,(R (R (zp true [7,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z347,Z347⟩,⟨Z1184,(zp false [6,17,20] [] 0 0 (by decide)),Z1184,Z1184⟩,(zu 39 0 [37,35,47] (by decide)),bk113.2.2.2.2.2.2⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [21,31,62] [] 0 0 (by decide)) u32 32) u96 96),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u92 Z1337 92),(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),(R u92 Z1337 92),(R u92 Z1337 92)⟩,bk107.2.1.1.2.2.2,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R (R (zp true [31,47,59] [] 0 0 (by decide)) u32 32) u96 96),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,(zu 30 0 [28,26,14] (by decide)),bk49.1.1.2.2.2.1,(zb 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 26 1 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [31,61,62] [] 0 0 (by decide)) u32 32) u96 96) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,(zu 30 0 [26,22,14] (by decide)),bk113.1.1.1.1.2.2⟩,⟨⟨(R u84 Z181 84),(m.conC 8 (by decide)),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1093,(zp false [3,23,53] [] 0 0 (by decide)),Z1093,Z1093⟩,(zu 35 1 [33,43,51] (by decide)),bk49.2.1.2.2.2.2⟩,⟨⟨Z352,(R (R (R (zp true [11,13,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z352,Z352⟩,⟨Z1189,(R (zp false [6,23,39] [] 0 0 (by decide)) u104 104),Z1189,Z1189⟩,(R u109 bk107.1.2.1.1.2.1 109),(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(zp true [22,26,41] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u92 Z1348 92),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),(R u92 Z1348 92),(R u92 Z1348 92)⟩,bk45.1.2.2.1.2.2,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 37 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u84 Z924 84),(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),(R u84 Z924 84),(R u84 Z924 84)⟩,(R (zl 30 1 [31,28,26,14,62] (by decide)) u96 96),bk49.1.2.1.2.1⟩,⟨⟨bk65.2.2.2.1.1,(R (R (R (zp true [13,31] [16] 1 0 (by decide)) u32 32) u78 78) u96 96),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1111,(R (zp false [5,9,39] [] 0 0 (by decide)) u104 104),Z1111,Z1111⟩,(m.sepC 37 (by decide)),(R (zl 53 0 [52,55,49,37,21] (by decide)) u56 56)⟩,⟨⟨Z380,(R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z380,Z380⟩,⟨(R (R (R Z1227 u20 20) u32 32) u56 56),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),(R (R (R Z1227 u20 20) u32 32) u56 56),(R (R (R Z1227 u20 20) u32 32) u56 56)⟩,(zl 41 1 [40,43,33,57,9] (by decide)),(zl 57 1 [56,59,49,41,25] (by decide))⟩,⟨⟨(R u92 Z599 92),(R (R (zp true [25,31,47] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 (R u84 Z1441 84) 92),(zp false [17,23,51] [] 0 0 (by decide)),(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,bk109.1.2.1.2.2.2,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 42 2 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u92 (R u84 Z1017 84) 92),(zp false [3,5,33] [] 0 0 (by decide)),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,(zu 33 1 [35,41,49] (by decide)),(zl 49 1 [51,53,57,33,17] (by decide))⟩,⟨⟨Z292,(R (R (zp true [31,35] [32] 0 1 (by decide)) u32 32) u96 96),Z292,Z292⟩,⟨Z1148,(zp false [5,20,33] [] 0 0 (by decide)),Z1148,Z1148⟩,(zu 37 1 [45,53,5] (by decide)),(R u120 (zu 54 1 [55,50,62] (by decide)) 120)⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u32 32) u96 96),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1280,(R (zp false [9,39,54] [] 0 0 (by decide)) u104 104),Z1280,Z1280⟩,bk107.2.1.1.1.1,(m.sepC 59 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [28,31,41] [] 0 0 (by decide)) u32 32) u96 96),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1503,(zp false [20,23,51] [] 0 0 (by decide)),Z1503,Z1503⟩,bk45.2.1.2.1.1,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 51 2 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u84 Z1038 84),(zp false [3,17,20] [] 0 0 (by decide)),(R u84 Z1038 84),(R u84 Z1038 84)⟩,bk107.1.1.2.2.1.1,(R (R (zl 51 0 [49,55,59,35,19] (by decide)) u20 20) u56 56)⟩,⟨⟨Z332,(R (R (R (zp true [7,13,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z332,Z332⟩,⟨Z1166,(zp false [5,51,53] [] 0 0 (by decide)),Z1166,Z1166⟩,(R (zl 38 1 [39,36,34,46,54] (by decide)) u104 104),(R u120 (R (zl 55 1 [54,53,51,39,23] (by decide)) u104 104) 120)⟩,⟨⟨Z499,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u32 32) u96 96),Z499,Z499⟩,⟨(R u30 Z1313 30),(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u104 104),(R u30 Z1313 30),(R u30 Z1313 30)⟩,bk43.2.1.2.2.1.2,(R u64 (zu 61 0 [63,57,53] (by decide)) 64)⟩,⟨⟨Z767,(R (R (R (zp true [31,37,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),Z767,Z767⟩,⟨(R u30 Z1528 30),(R (zp false [23,39,54] [] 0 0 (by decide)) u104 104),(R u30 Z1528 30),(R u30 Z1528 30)⟩,(zu 47 1 [45,43,15] (by decide)),(zb 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 29 3 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp false [5,17] [40] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,(zu 30 1 [28,26,22] (by decide)),bk113.1.1.2.1.2.1⟩,⟨⟨(R u84 Z186 84),(m.conC 7 (by decide)),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u30 Z1097 30),(R (zp false [3,30,39] [] 0 0 (by decide)) u104 104),(R u30 Z1097 30),(R u30 Z1097 30)⟩,(R (zl 35 1 [34,33,39,51,3] (by decide)) u104 104),bk113.2.2.1.1.2.1⟩,⟨⟨Z357,(R (R (zp true [11,25,31] [] 0 0 (by decide)) u32 32) u96 96),Z357,Z357⟩,⟨Z1193,(R (zp false [6,33,39] [] 0 0 (by decide)) u104 104),Z1193,Z1193⟩,(m.sepC 41 (by decide)),(zl 57 0 [56,61,49,41,25] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u32 32) u96 96),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1360,(R (R (zp false [15,39,57] [] 0 0 (by decide)) u16 16) u104 104),Z1360,Z1360⟩,bk45.1.2.1.2.2.1,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 38 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z934,(zp false [17,23] [46] 0 1 (by decide)),Z934,Z934⟩,(R u113 bk65.2.1.2.2.1.1 113),bk49.1.2.2.2.2.1⟩,⟨⟨Z247,(R (R (zp true [14,31] [32] 0 1 (by decide)) u32 32) u96 96),Z247,Z247⟩,⟨Z1124,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z1124,Z1124⟩,(zu 37 0 [33,53,5] (by decide)),(R u120 (zu 53 1 [52,55,21] (by decide)) 120)⟩,⟨⟨Z385,(R (R (R (zp true [13,28,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z385,Z385⟩,⟨(R u84 Z1233 84),(R (zp false [9,17,39] [] 0 0 (by decide)) u104 104),(R u84 Z1233 84),(R u84 Z1233 84)⟩,bk43.1.2.2.2.1.2,bk43.2.2.2.1.2.1⟩,⟨⟨(R u92 Z607 92),(R (R (zp true [26,28,31] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 (R u84 Z1448 84) 92),(zp false [17,30,53] [] 0 0 (by decide)),(R u92 (R u84 Z1448 84) 92),(R u92 (R u84 Z1448 84) 92)⟩,bk109.1.2.1.1.2,(zb 7 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 44 2 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u84 Z1022 84),(zp false [3,6,20] [] 0 0 (by decide)),(R u84 Z1022 84),(R u84 Z1022 84)⟩,(zu 33 1 [37,41,1] (by decide)),bk113.2.1.2.1.2.2⟩,⟨⟨(R Z297 u78 78),(R (R (zp true [31,38] [32] 0 1 (by decide)) u32 32) u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1153,(zp false [5,23,33] [] 0 0 (by decide)),Z1153,Z1153⟩,(R (zl 37 1 [36,39,45,53,5] (by decide)) u104 104),(R u120 (zu 54 1 [55,62,22] (by decide)) 120)⟩,⟨⟨Z459,(R (R (zp true [14,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z459,Z459⟩,⟨Z1287,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z1287,Z1287⟩,bk107.1.2.2.1.1,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨Z724,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z724,Z724⟩,⟨Z1507,(zp false [20,33,51] [] 0 0 (by decide)),Z1507,Z1507⟩,bk109.2.1.2.2.1,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 53 2 (by decide)),Z141,Z141⟩,⟨Z1065,(zp false [3,17,51] [] 0 0 (by decide)),Z1065,Z1065⟩,(m.sepC 35 (by decide)),(zu 51 1 [50,59,35] (by decide))⟩,⟨⟨Z336,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u32 32) u96 96),Z336,Z336⟩,⟨Z1176,(R (zp false [6,9,39] [] 0 0 (by decide)) u104 104),Z1176,Z1176⟩,(zl 38 1 [36,34,46,54,6] (by decide)),(m.sepC 56 (by decide))⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [21,31,35] [] 0 0 (by decide)) u32 32) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1317,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Z1317,Z1317⟩,bk107.2.1.2.1.2.2,(R u30 (zu 61 0 [57,53,29] (by decide)) 30)⟩,⟨⟨Z775,(R (R (zp true [31,38,59] [] 0 0 (by decide)) u32 32) u96 96),Z775,Z775⟩,⟨(R u30 Z1538 30),(zp false [30,33,57] [] 0 0 (by decide)),(R u30 Z1538 30),(R u30 Z1538 30)⟩,(R (R (zl 47 1 [46,45,39,63,15] (by decide)) u104 104) u128 128),(zb 20 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 33 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z905 u20 20),(R (zp false [5,39] [40] 1 0 (by decide)) u104 104),(R Z905 u20 20),(R Z905 u20 20)⟩,(zu 30 1 [28,22,62] (by decide)),bk113.1.2.1.1.2.2⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 62 3 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1102,(R (zp false [3,39,53] [] 0 0 (by decide)) u104 104),Z1102,Z1102⟩,(m.sepC 36 (by decide)),bk113.2.2.1.2.2.1⟩,⟨⟨Z365,(R (R (zp true [11,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z365,Z365⟩,⟨Z1197,(R (zp false [6,39,53] [] 0 0 (by decide)) u104 104),Z1197,Z1197⟩,(zl 41 0 [40,43,45,57,9] (by decide)),(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (R (zp true [22,31,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1383 u28 28),(zp false [17,20,30] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,bk109.1.2.2.2.2.2,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 38 5 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z959 u20 20),(R (zp false [23,39] [40] 0 0 (by decide)) u104 104),(R Z959 u20 20),(R Z959 u20 20)⟩,(zu 33 0 [35,37,41] (by decide)),bk113.1.2.1.2.2.2⟩,⟨⟨Z267,(R (R (zp true [25,31] [16] 1 0 (by decide)) u32 32) u96 96),Z267,Z267⟩,⟨Z1131,(zp false [5,17,23] [] 0 0 (by decide)),Z1131,Z1131⟩,(zl 37 0 [36,39,45,53,5] (by decide)),(R (zl 53 1 [52,49,61,37,21] (by decide)) u126 126)⟩,⟨⟨Z393,(R (R (R (zp true [13,31,38] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z393,Z393⟩,⟨(R u120 (R u84 Z1240 84) 120),(zp false [9,23,24] [] 0 0 (by decide)),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,bk43.2.1.1.1.2.2,bk107.2.2.2.1.2.2⟩,⟨⟨Z618,(R (R (zp true [26,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z618,Z618⟩,⟨(R u92 Z1455 92),(zp false [17,33,53] [] 0 0 (by decide)),(R u92 Z1455 92),(R u92 Z1455 92)⟩,bk45.2.2.1.1.2.1,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 47 2 (by decide)),Z87,Z87⟩,⟨(R u84 Z1027 84),(zp false [3,6,54] [] 0 0 (by decide)),(R u84 Z1027 84),(R u84 Z1027 84)⟩,(zl 33 1 [32,35,37,41,1] (by decide)),bk113.2.1.1.1.2.2⟩,⟨⟨Z308,(R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u96 96),Z308,Z308⟩,⟨Z1157,(zp false [5,23,54] [] 0 0 (by decide)),Z1157,Z1157⟩,(zu 38 0 [36,34,54] (by decide)),(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z475,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z475,Z475⟩,⟨Z1299,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z1299,Z1299⟩,(R u107 (zl 42 1 [43,40,46,34,58,10] (by decide)) 107),bk109.2.2.2.2.2.1⟩,⟨⟨(R Z749 u16 16),(R (R (zp true [31,35,47] [] 0 0 (by decide)) u32 32) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1514 u94 94),(R (zp false [23,30,39] [] 0 0 (by decide)) u104 104),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u45 bk43.2.2.1.2.1.1 45),(zb 17 1 (by decide))⟩⟩,⟨⟨⟨Z172,(m.conC 3 (by decide)),Z172,Z172⟩,⟨Z1072,(zp false [3,20,23] [] 0 0 (by decide)),Z1072,Z1072⟩,(zu 35 0 [33,39,51] (by decide)),(R u120 (R u84 (zu 51 1 [49,55,19] (by decide)) 84) 120)⟩,⟨⟨Z344,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z344,Z344⟩,⟨Z1180,(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),Z1180,Z1180⟩,(zu 39 0 [38,35,47] (by decide)),bk113.2.2.2.1.2.1⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [21,31,47] [] 0 0 (by decide)) u32 32) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1327,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),Z1327,Z1327⟩,bk107.2.1.2.2.2.1,(R u64 (zu 62 0 [63,58,30] (by decide)) 64)⟩,⟨⟨Z812,(R (R (zp true [31,41,59] [] 0 0 (by decide)) u32 32) u96 96),Z812,Z812⟩,(R u30 (zl 29 0 [28,25,21,13,61] (by decide)) 30),bk49.1.1.1.2.2.1,(zb 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 35 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u84 Z920 84),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R u84 Z920 84),(R u84 Z920 84)⟩,(zu 30 1 [26,14,62] (by decide)),(m.sepC 49 (by decide))⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 63 3 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1107,(zp false [5,6,23] [] 0 0 (by decide)),Z1107,Z1107⟩,bk109.1.1.2.1.2,(m.sepC 53 (by decide))⟩,⟨⟨(R Z375 u16 16),(R (R (zp true [11,31,59] [] 0 0 (by decide)) u32 32) u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1204,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z1204,Z1204⟩,(zu 41 1 [33,57,9] (by decide)),(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (zp true [25,31,35] [] 0 0 (by decide)) u32 32) u96 96),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1389 92),(zp false [17,23,24] [] 0 0 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,bk109.1.2.2.1.2,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 41 3 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u84 Z968 84),(zp false [3,5,6] [] 0 0 (by decide)),(R u84 Z968 84),(R u84 Z968 84)⟩,(zl 33 0 [32,37,41,49,1] (by decide)),bk113.1.2.2.1.2.2⟩,⟨⟨Z283,(R (R (zp true [26,31] [32] 0 1 (by decide)) u32 32) u96 96),Z283,Z283⟩,⟨(R Z1143 u94 94),(zp false [5,17,53] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,(zu 37 1 [36,53,5] (by decide)),(R (zl 54 0 [55,52,50,38,22] (by decide)) u56 56)⟩,⟨⟨(R Z404 u104 104),(R (R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u32 32) u78 78) u96 96) u126 126),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1255,(R (zp false [9,30,39] [] 0 0 (by decide)) u104 104),Z1255,Z1255⟩,(R u43 (zl 42 0 [43,40,46,34,58,10] (by decide)) 43),bk107.2.2.2.2.2.2⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [26,31,62] [] 0 0 (by decide)) u32 32) u96 96),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u30 Z1467 30),(R (zp false [18,23,39] [] 0 0 (by decide)) u104 104),(R u30 Z1467 30),(R u30 Z1467 30)⟩,bk45.2.1.2.2.1,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 48 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u84 Z1031 84),(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),(R u84 Z1031 84),(R u84 Z1031 84)⟩,(m.sepC 34 (by decide)),(R (R (zl 51 0 [50,49,55,59,19] (by decide)) u20 20) u56 56)⟩,⟨⟨Z328,(R (R (R (zp true [31,61] [32] 0 1 (by decide)) u32 32) u96 96) u126 126),Z328,Z328⟩,⟨Z1161,(zp false [5,30,57] [] 0 0 (by decide)),Z1161,Z1161⟩,(zl 38 0 [39,34,46,54,6] (by decide)),(R u120 (zu 55 1 [54,51,23] (by decide)) 120)⟩,⟨⟨Z484,(zp true [21,22,25] [] 0 0 (by decide)),Z484,Z484⟩,⟨Z1305,(R (R (zp false [15,18,39] [] 0 0 (by decide)) u16 16) u104 104),Z1305,Z1305⟩,bk43.2.1.2.2.1.1,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩,⟨⟨Z753,(R (R (zp true [31,37,38] [] 0 0 (by decide)) u32 32) u96 96),Z753,Z753⟩,⟨Z1518,(zp false [23,33,51] [] 0 0 (by decide)),Z1518,Z1518⟩,(R u109 bk107.2.2.1.2.1.1 109),(zb 17 5 (by decide))⟩⟩,⟨⟨⟨(R u84 Z177 84),(m.conC 2 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1088,(zp false [3,20,53] [] 0 0 (by decide)),Z1088,Z1088⟩,(zl 35 0 [34,33,39,43,51] (by decide)),(R u120 (R u84 (zu 51 1 [55,35,19] (by decide)) 84) 120)⟩,⟨⟨Z348,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z348,Z348⟩,⟨Z1185,(zp false [6,17,53] [] 0 0 (by decide)),Z1185,Z1185⟩,(zu 39 0 [37,35,7] (by decide)),(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [22,25,28] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1341,(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),Z1341,Z1341⟩,bk107.2.1.1.2.2.1,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,(zu 30 0 [28,26,62] (by decide)),(R u49 (zl 48 0 [49,50,52,56,32,16] (by decide)) 49),(zb 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 26 2 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [47,59,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,(zu 30 0 [26,22,62] (by decide)),bk113.1.1.1.1.2.1⟩,⟨⟨(R u84 Z183 84),(zb 59 5 (by decide)),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1094,(zp false [3,23,57] [] 0 0 (by decide)),Z1094,Z1094⟩,(zu 35 1 [33,51,3] (by decide)),bk49.2.2.1.2.1⟩,⟨⟨Z353,(R (R (zp true [11,14,31] [] 0 0 (by decide)) u32 32) u96 96),Z353,Z353⟩,⟨Z1190,(zp false [6,23,51] [] 0 0 (by decide)),Z1190,Z1190⟩,(R u109 bk107.1.2.1.1.2.2 109),(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u32 32) u96 96),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u92 Z1349 92),(R (R (zp false [15,39,51] [] 0 0 (by decide)) u16 16) u104 104),(R u92 Z1349 92),(R u92 Z1349 92)⟩,bk45.2.1.1.1.2.1,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 37 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u84 Z925 84),(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),(R u84 Z925 84),(R u84 Z925 84)⟩,(R (zl 30 1 [31,28,22,14,62] (by decide)) u96 96),bk49.1.2.2.1.2.2⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (R (zp true [13,31] [32] 0 1 (by decide)) u32 32) u78 78) u96 96),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u30 Z1112 30),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R u30 Z1112 30),(R u30 Z1112 30)⟩,(zu 37 0 [36,33,5] (by decide)),(zl 53 0 [52,49,61,37,21] (by decide))⟩,⟨⟨Z381,(R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z381,Z381⟩,⟨(R u84 Z1228 84),(zp false [9,17,23] [] 0 0 (by decide)),(R u84 Z1228 84),(R u84 Z1228 84)⟩,(zl 41 1 [40,45,33,57,9] (by decide)),(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨Z602,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u32 32) u96 96),Z602,Z602⟩,⟨(R u92 Z1442 92),(zp false [17,23,53] [] 0 0 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,bk109.1.2.2.1.1,(zb 7 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 42 5 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u84 Z1018 84),(R (zp false [3,5,39] [] 0 0 (by decide)) u104 104),(R u84 Z1018 84),(R u84 Z1018 84)⟩,(zu 33 1 [35,41,1] (by decide)),bk49.2.1.2.1.2.1⟩,⟨⟨(R Z294 u78 78),(R (R (zp true [31,37] [16] 1 0 (by decide)) u32 32) u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1149,(zp false [5,20,53] [] 0 0 (by decide)),Z1149,Z1149⟩,(R (zl 37 1 [36,39,33,45,53] (by decide)) u104 104),(R u120 (zu 54 1 [55,50,38] (by decide)) 120)⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u32 32) u96 96),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1281,(R (zp false [9,39,57] [] 0 0 (by decide)) u104 104),Z1281,Z1281⟩,bk107.1.2.2.2.1.1,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨Z676,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z676,Z676⟩,⟨Z1504,(zp false [20,23,53] [] 0 0 (by decide)),Z1504,Z1504⟩,bk45.2.2.1.2.1,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 51 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1042,(zp false [3,17,23] [] 0 0 (by decide)),Z1042,Z1042⟩,bk107.1.1.2.2.2.2,(R u120 (zu 51 1 [50,55,59] (by decide)) 120)⟩,⟨⟨Z333,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u32 32) u96 96),Z333,Z333⟩,⟨Z1167,(zp false [5,53,57] [] 0 0 (by decide)),Z1167,Z1167⟩,(R (zl 38 1 [39,36,34,46,6] (by decide)) u104 104),(R (R u120 (R (zl 55 1 [54,53,63,39,23] (by decide)) u104 104) 120) u128 128)⟩,⟨⟨Z500,(R (zp true [21,25,61] [] 0 0 (by decide)) u126 126),Z500,Z500⟩,⟨(R u30 Z1314 30),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R u30 Z1314 30),(R u30 Z1314 30)⟩,bk43.2.1.1.2.2.2,(R u64 (R u30 (zu 61 0 [63,57,29] (by decide)) 30) 64)⟩,⟨⟨Z772,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u32 32) u96 96),Z772,Z772⟩,⟨(R u30 Z1529 30),(R (zp false [23,39,57] [] 0 0 (by decide)) u104 104),(R u30 Z1529 30),(R u30 Z1529 30)⟩,(R (R (zl 47 1 [46,45,43,39,63] (by decide)) u104 104) u128 128),(zb 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(m.conC 5 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp false [5,17] [46] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,(zu 30 1 [28,26,14] (by decide)),bk113.1.1.2.1.1⟩,⟨⟨(R u84 Z187 84),(zb 62 0 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1098,(zp false [3,30,51] [] 0 0 (by decide)),Z1098,Z1098⟩,(zl 35 1 [34,33,43,51,3] (by decide)),bk113.2.2.1.1.1⟩,⟨⟨Z359,(R (R (zp true [11,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z359,Z359⟩,⟨Z1194,(zp false [6,33,51] [] 0 0 (by decide)),Z1194,Z1194⟩,(zu 41 0 [33,57,9] (by decide)),(zl 57 0 [59,61,49,41,25] (by decide))⟩,⟨⟨Z559,(R (R (zp true [22,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z559,Z559⟩,⟨Z1371,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Z1371,Z1371⟩,bk45.1.2.1.2.1,(R u64 (zu 63 0 [61,59,47] (by decide)) 64)⟩⟩,⟨⟨⟨Z35,(zb 38 1 (by decide)),Z35,Z35⟩,⟨Z936,(zp false [17,53] [40] 1 0 (by decide)),Z936,Z936⟩,(R u113 bk65.2.1.2.2.1.2 113),bk49.1.2.1.1.2.2⟩,⟨⟨Z261,(zp true [21,37] [16] 1 0 (by decide)),Z261,Z261⟩,⟨Z1125,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u104 104),Z1125,Z1125⟩,(zl 37 0 [36,39,33,45,53] (by decide)),(R u120 (zu 53 1 [55,49,37] (by decide)) 120)⟩,⟨⟨Z387,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z387,Z387⟩,⟨(R u120 (R u84 Z1234 84) 120),(zp false [9,17,51] [] 0 0 (by decide)),(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,bk43.1.2.2.2.1.1,bk43.2.2.2.2.2.1⟩,⟨⟨(R u92 Z608 92),(R (R (zp true [26,31,35] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u92 Z1449 92),(zp false [17,30,57] [] 0 0 (by decide)),(R u92 Z1449 92),(R u92 Z1449 92)⟩,bk109.2.1.2.1.1,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 4 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u92 (R u84 Z1023 84) 92),(zp false [3,6,23] [] 0 0 (by decide)),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,(zu 33 1 [37,49,1] (by decide)),bk113.2.1.2.1.1⟩,⟨⟨(R Z298 u78 78),(R (R (zp true [31,41] [16] 1 0 (by decide)) u32 32) u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1154,(R (zp false [5,23,39] [] 0 0 (by decide)) u104 104),Z1154,Z1154⟩,(R (zl 37 1 [39,33,45,53,5] (by decide)) u104 104),(R u120 (zu 54 1 [55,38,22] (by decide)) 120)⟩,⟨⟨Z471,(R (R (zp true [14,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z471,Z471⟩,⟨Z1290,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),Z1290,Z1290⟩,bk107.1.2.1.2.2.2,bk45.2.2.2.2.1.1⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [31,35,37] [] 0 0 (by decide)) u32 32) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1509,(R (zp false [20,39,51] [] 0 0 (by decide)) u104 104),Z1509,Z1509⟩,(R (R (zl 45 1 [47,41,37,61,13] (by decide)) u78 78) u126 126),(zb 14 4 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 53 5 (by decide)),Z159,Z159⟩,⟨Z1067,(zp false [3,17,53] [] 0 0 (by decide)),Z1067,Z1067⟩,(zu 35 0 [34,33,51] (by decide)),(R u84 (zu 51 1 [50,35,19] (by decide)) 84)⟩,⟨⟨Z340,(R (R (zp true [7,25,31] [] 0 0 (by decide)) u32 32) u96 96),Z340,Z340⟩,⟨Z1177,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),Z1177,Z1177⟩,(zu 39 0 [38,37,35] (by decide)),bk49.2.2.2.1.1⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [21,31,37] [] 0 0 (by decide)) u32 32) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 Z1324 30),(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u104 104),(R u30 Z1324 30),(R u30 Z1324 30)⟩,bk107.2.1.2.1.2.1,(m.sepC 62 (by decide))⟩,⟨⟨Z776,(R (R (R (zp true [31,38,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),Z776,Z776⟩,⟨(R u30 Z1539 30),(R (zp false [30,39,51] [] 0 0 (by decide)) u104 104),(R u30 Z1539 30),(R u30 Z1539 30)⟩,(R (R (zl 47 1 [46,43,39,63,15] (by decide)) u104 104) u128 128),(zb 20 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 33 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z906 u20 20),(zp false [6,17] [46] 0 1 (by decide)),(R Z906 u20 20),(R Z906 u20 20)⟩,(zu 30 1 [28,14,62] (by decide)),bk113.1.2.1.1.2.1⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 62 4 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u30 Z1103 30),(R (zp false [3,39,54] [] 0 0 (by decide)) u104 104),(R u30 Z1103 30),(R u30 Z1103 30)⟩,bk45.1.1.2.2.1,bk113.2.1.2.2.2.2⟩,⟨⟨Z366,(R (R (zp true [11,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z366,Z366⟩,⟨Z1198,(R (zp false [6,39,57] [] 0 0 (by decide)) u104 104),Z1198,Z1198⟩,(zl 41 0 [40,43,33,57,9] (by decide)),(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [22,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1385 u28 28),(R (zp false [17,20,39] [] 0 0 (by decide)) u104 104),(R Z1385 u28 28),(R Z1385 u28 28)⟩,bk109.1.2.2.2.2.1,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 41 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R Z960 u20 20),(zp false [23,53] [40] 1 0 (by decide)),(R Z960 u20 20),(R Z960 u20 20)⟩,(zu 33 0 [37,41,49] (by decide)),bk113.1.2.1.2.2.1⟩,⟨⟨Z272,(R (R (zp true [25,31] [32] 0 1 (by decide)) u32 32) u96 96),Z272,Z272⟩,⟨Z1137,(zp false [5,17,30] [] 0 0 (by decide)),Z1137,Z1137⟩,(zl 37 0 [39,33,45,53,5] (by decide)),(m.sepC 54 (by decide))⟩,⟨⟨Z396,(R (R (R (zp true [13,31,41] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z396,Z396⟩,⟨(R u120 Z1243 120),(zp false [9,23,57] [] 0 0 (by decide)),(R u120 Z1243 120),(R u120 Z1243 120)⟩,bk43.1.2.1.2.2.2,bk107.2.2.2.1.2.1⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u96 96),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u92 (R u84 Z1459 84) 92),(R (zp false [17,39,51] [] 0 0 (by decide)) u104 104),(R u92 (R u84 Z1459 84) 92),(R u92 (R u84 Z1459 84) 92)⟩,bk45.2.2.1.1.1,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 47 3 (by decide)),Z88,Z88⟩,⟨(R u84 Z1028 84),(R (zp false [3,9,39] [] 0 0 (by decide)) u104 104),(R u84 Z1028 84),(R u84 Z1028 84)⟩,(zl 33 1 [32,35,37,49,1] (by decide)),bk113.2.1.1.1.2.1⟩,⟨⟨Z309,(R (R (zp true [31,59] [16] 1 0 (by decide)) u32 32) u96 96),Z309,Z309⟩,⟨Z1158,(zp false [5,23,57] [] 0 0 (by decide)),Z1158,Z1158⟩,(zl 38 0 [39,36,34,46,54] (by decide)),(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨Z478,(R (R (zp true [14,31,59] [] 0 0 (by decide)) u32 32) u96 96),Z478,Z478⟩,⟨Z1301,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z1301,Z1301⟩,(m.sepC 43 (by decide)),bk109.2.2.2.2.1⟩,⟨⟨Z750,(R (R (zp true [31,35,59] [] 0 0 (by decide)) u32 32) u96 96),Z750,Z750⟩,⟨(R Z1515 u94 94),(zp false [23,30,53] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u45 bk43.2.2.1.1.2.1 45),(zb 17 2 (by decide))⟩⟩,⟨⟨⟨(R u84 Z173 84),(m.conC 9 (by decide)),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1076,(zp false [3,20,33] [] 0 0 (by decide)),Z1076,Z1076⟩,(zu 35 0 [33,39,3] (by decide)),(R u84 (zu 51 1 [49,35,19] (by decide)) 84)⟩,⟨⟨Z345,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z345,Z345⟩,⟨Z1181,(R (R (zp false [6,15,39] [] 0 0 (by decide)) u16 16) u104 104),Z1181,Z1181⟩,(zu 39 0 [38,35,7] (by decide)),bk113.2.2.2.2.2.1⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [21,31,59] [] 0 0 (by decide)) u32 32) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1335 92),(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),(R u92 Z1335 92),(R u92 Z1335 92)⟩,bk107.2.1.2.2.2.2,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩,⟨⟨Z821,(R (R (R (zp true [31,41,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),Z821,Z821⟩,(m.sepC 30 (by decide)),bk49.1.1.2.1.2.1,(zb 23 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 35 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u84 Z921 84),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R u84 Z921 84),(R u84 Z921 84)⟩,(zu 30 1 [22,14,62] (by decide)),bk49.1.2.1.2.2.2⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [7,31] [32] 0 1 (by decide)) u32 32) u96 96),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1108,(R (zp false [5,6,39] [] 0 0 (by decide)) u104 104),Z1108,Z1108⟩,bk109.1.1.2.2.2.2,(zu 53 0 [52,37,21] (by decide))⟩,⟨⟨(R Z377 u16 16),(R (R (R (zp true [11,31,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1222 u20 20) u32 32),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,(zl 41 1 [40,43,45,33,57] (by decide)),(R (zl 57 1 [56,59,61,49,41] (by decide)) u126 126)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (zp true [25,31,37] [] 0 0 (by decide)) u32 32) u96 96),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1390 92),(zp false [17,23,30] [] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,bk109.2.1.1.2.1,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 41 5 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u84 Z969 84),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R u84 Z969 84),(R u84 Z969 84)⟩,(zu 33 1 [35,37,41] (by decide)),bk113.2.1.1.1.1⟩,⟨⟨Z285,(R (R (zp true [28,31] [16] 1 0 (by decide)) u32 32) u96 96),Z285,Z285⟩,⟨(R Z1145 u94 94),(zp false [5,17,57] [] 0 0 (by decide)),(R Z1145 u94 94),(R Z1145 u94 94)⟩,(zu 37 1 [33,45,53] (by decide)),(R u120 (zu 54 1 [55,52,62] (by decide)) 120)⟩,⟨⟨(R Z405 u104 104),(R (R (R (zp true [13,31,62] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1261,(zp false [9,30,57] [] 0 0 (by decide)),Z1261,Z1261⟩,bk107.1.2.2.2.2.1,bk107.2.2.2.2.2.1⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [28,31,35] [] 0 0 (by decide)) u32 32) u96 96),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u30 Z1468 30),(zp false [20,23,30] [] 0 0 (by decide)),(R u30 Z1468 30),(R u30 Z1468 30)⟩,bk45.2.1.2.2.2.1,(zb 13 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 48 2 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u92 (R u84 Z1032 84) 92),(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u104 104),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,bk43.1.1.2.1.2.2,(R (R (zl 51 0 [50,49,55,35,19] (by decide)) u20 20) u56 56)⟩,⟨⟨Z329,(R (R (zp true [31,62] [16] 1 0 (by decide)) u32 32) u96 96),Z329,Z329⟩,⟨Z1163,(R (zp false [5,33,39] [] 0 0 (by decide)) u104 104),Z1163,Z1163⟩,(zl 38 0 [36,34,46,54,6] (by decide)),(R u120 (zu 55 1 [53,51,23] (by decide)) 120)⟩,⟨⟨Z488,(zp true [21,22,28] [] 0 0 (by decide)),Z488,Z488⟩,⟨Z1306,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),Z1306,Z1306⟩,bk43.2.1.2.1.1,(R u64 (R u30 (zu 61 0 [60,63,29] (by decide)) 30) 64)⟩,⟨⟨Z755,(R (R (zp true [31,37,41] [] 0 0 (by decide)) u32 32) u96 96),Z755,Z755⟩,⟨(R u30 Z1525 30),(zp false [23,33,53] [] 0 0 (by decide)),(R u30 Z1525 30),(R u30 Z1525 30)⟩,(R u109 bk107.2.2.1.1.2.1 109),(zb 18 0 (by decide))⟩⟩,⟨⟨⟨Z178,(zb 59 0 (by decide)),Z178,Z178⟩,⟨Z1089,(zp false [3,23,33] [] 0 0 (by decide)),Z1089,Z1089⟩,(zl 35 0 [34,33,39,43,3] (by decide)),(R u84 (zu 51 1 [59,35,19] (by decide)) 84)⟩,⟨⟨Z349,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u32 32) u96 96),Z349,Z349⟩,⟨Z1186,(R (zp false [6,20,39] [] 0 0 (by decide)) u104 104),Z1186,Z1186⟩,(zu 39 0 [37,47,7] (by decide)),(m.sepC 57 (by decide))⟩,⟨⟨bk43.1.1.1.2.1.2,(R (R (zp true [22,25,31] [] 0 0 (by decide)) u32 32) u96 96),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1342,(R (R (zp false [15,30,39] [] 0 0 (by decide)) u16 16) u104 104),Z1342,Z1342⟩,bk107.2.2.1.1.1,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩,⟨⟨(R Z828 u96 96),(R (R (zp true [31,47,62] [] 0 0 (by decide)) u32 32) u96 96),(R Z828 u96 96),(R Z828 u96 96)⟩,(zu 30 0 [28,22,14] (by decide)),bk113.1.1.1.2.1,(zb 24 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
