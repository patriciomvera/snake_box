import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s18502 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139646432870446) (lf 57349) (lf 57349)) (node (lf 61026049810447) (lf 6789149494732342476814) (lf 61026049810447) (lf 61026049810447)) (lf 7047258181) (lf 3539279)) (node (node (lf 10403045515) (lf 1080966172667019322) (lf 10403045515) (lf 10403045515)) (node (lf 104465954168998) (lf 801730897652367396) (lf 104465954168998) (lf 104465954168998)) (lf 130307497500845) (lf 4295163920)) (node (node (lf 1532059) (lf 1144026463994871884) (lf 1532059) (lf 1532059)) (node (lf 69823216607263) (lf 8560172052492199690288) (lf 69823216607263) (lf 69823216607263)) (lf 2007282) (lf 94566053412888)) (node (node (lf 1400875) (lf 1062924286098538504) (lf 1400875) (lf 1400875)) (lf 61028331806735) (lf 3522833) (lf 102262634922014))) (node (node (node (lf 1204363) (lf 139646433034286) (lf 1204363) (lf 1204363)) (node (lf 11216124826914795126800) (lf 78070694772750) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 9003074085041038983332) (lf 3342691)) (node (node (lf 1171471) (lf 113254932742208) (lf 1171471) (lf 1171471)) (node (lf 34638710399027) (lf 1062939679261327396) (lf 34638710399027) (lf 34638710399027)) (lf 140203907735759) (lf 8321875984)) (node (node (lf 1351843) (lf 6493884492663606050824) (lf 1351843) (lf 1351843)) (node (lf 11806208975238779568176) (lf 1062950674377441336) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 17114816747) (lf 102258876825624)) (node (node (lf 33538393350187) (lf 738667310071709708) (lf 33538393350187) (lf 33538393350187)) (lf 44535388905489) (lf 3260709) (lf 112158239719454))) (node (node (node (lf 9463472261) (lf 113254932676660) (lf 9463472261) (lf 9463472261)) (node (lf 8929061901273685835922) (lf 6567806583544469602324) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 13282196222757368004680) (lf 3449251)) (node (node (lf 44533509398543) (lf 1144027563506122816) (lf 44533509398543) (lf 44533509398543)) (node (lf 35738222026797) (lf 792726996932493354) (lf 35738222026797) (lf 35738222026797)) (lf 62129722695761) (lf 5637668880)) (node (node (lf 10847144912193109418018) (lf 6494001586253917896712) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 98531217785703672605851654) (lf 107757508788284) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 17114710206) (lf 112158239719448)) (node (node (lf 59927477723173) (lf 792710505600253964) (lf 59927477723173) (lf 59927477723173)) (lf 104576584825608356753915930) (lf 3309873) (lf 94566321864748))) (node (node (node (lf 11208351879) (lf 139646433460276) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864341) (lf 1062930883168305172) (lf 64325255864341) (lf 64325255864341)) (lf 16040943787) (lf 918828892922937388)) (node (node (lf 46732801155093) (lf 131948912214088) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823350956091) (lf 1062942977796046890) (lf 69823350956091) (lf 69823350956091)) (lf 132507124957360) (lf 8053751824)) (node (node (lf 12416589989) (lf 801715505831755784) (lf 12416589989) (lf 12416589989)) (node (lf 15772278987) (lf 1071961172301447230) (lf 15772278987) (lf 15772278987)) (lf 3326211) (lf 94566321848350)) (node (node (lf 1062944631225090188) (lf 1098955282677465100) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 942187) (lf 3195205) (lf 94566053642284)))) (node (node (node (node (lf 548871) (lf 102262634922030) (lf 548871) (lf 548871)) (node (lf 1450033) (lf 8560054940210190172174) (lf 1450033) (lf 1450033)) (lf 7852564517) (lf 3473749)) (node (node (lf 13624500363) (lf 102262635036730) (lf 13624500363) (lf 13624500363)) (node (lf 31339772813337) (lf 8560118002699601379364) (lf 31339772813337) (lf 31339772813337)) (lf 1080994218401956012) (lf 131948911771664)) (node (node (lf 1269901) (lf 113258020143182) (lf 1269901) (lf 1269901)) (node (lf 139650796044470) (lf 8707908134668730171440) (lf 139650796044470) (lf 139650796044470)) (lf 8523817079) (lf 113254932529176)) (node (node (lf 90068884532267570048622626) (lf 6051171644292049518604) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (lf 100949364644899552838074382) (lf 3408153) (lf 112155286831134))) (node (node (node (lf 1597587) (lf 1144027563506122798) (lf 1597587) (lf 1597587)) (node (lf 32439284441139) (lf 855761999895183374) (lf 32439284441139) (lf 32439284441139)) (lf 7047274535) (lf 3342697)) (node (node (lf 43433863667727) (lf 8322089024) (lf 43433863667727) (lf 43433863667727)) (node (lf 94905178124558541550600218) (lf 765703200144965670) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1080995317913796814) (lf 8053489680)) (node (node (lf 1351717) (lf 6272532570977943535624) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 9002866893062316474424) (lf 1663171) (lf 1663171)) (lf 8389615725) (lf 1144016568389681176)) (node (node (lf 24741897609229) (lf 9002749775282748817420) (lf 24741897609229) (lf 24741897609229)) (lf 12544308438262509879364) (lf 3211559) (lf 1144027563506122782))) (node (node (node (lf 11074117765) (lf 139646432968756) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864371) (lf 6789203541226405904404) (lf 64325255864371) (lf 64325255864371)) (lf 16175145189) (lf 3383707)) (node (node (lf 44533509398537) (lf 139646433132608) (lf 44533509398537) (lf 44533509398537)) (node (lf 35738221977645) (lf 8707655929791062081578) (lf 35738221977645) (lf 35738221977645)) (lf 62129722499121) (lf 139646432968720)) (node (node (lf 12282290311) (lf 6494019600652427411464) (lf 12282290311) (lf 12282290311)) (node (lf 44535120437257) (lf 127550328799292) (lf 44535120437257) (lf 44535120437257)) (lf 8523849793) (lf 113258019799064)) (node (node (lf 97318390292621) (lf 9002803818478277361676) (lf 97318390292621) (lf 97318390292621)) (lf 16778870938) (lf 3178809) (lf 94566321913900))) (node (node (node (lf 9739988966106397196292) (lf 927841584031465526) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 64324987297813) (lf 765702100633337892) (lf 64324987297813) (lf 64324987297813)) (lf 1941613) (lf 10939727924)) (node (node (lf 2080579607) (lf 131949449314376) (lf 2080579607) (lf 2080579607)) (node (lf 35738356146207) (lf 8560145027595900534826) (lf 35738356146207) (lf 35738356146207)) (lf 16846332147) (lf 8322482192)) (node (node (lf 15637880997) (lf 882780298319200264) (lf 15637880997) (lf 15637880997)) (node (lf 59928820162573) (lf 1071986461069115472) (lf 59928820162573) (lf 59928820162573)) (lf 3178761) (lf 4832215070)) (node (node (lf 26941189349391) (lf 1044912086343876620) (lf 26941189349391) (lf 26941189349391)) (lf 1990885) (lf 3293511) (lf 927836089292013612)))) (node (node (node (node (lf 1138821) (lf 112155286831150) (lf 1138821) (lf 1138821)) (node (lf 35737416622097) (lf 7010555459613533536270) (lf 35737416622097) (lf 35737416622097)) (lf 15638241477) (lf 3473751)) (node (node (lf 81000834017446539126980612) (lf 927843785873408058) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 66524279136281) (lf 855774093315112996) (lf 66524279136281) (lf 66524279136281)) (lf 62129856700463) (lf 94562295316496)) (node (node (lf 10551960982613777399830) (lf 139646433460308) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356260913) (lf 8781478939281100046386) (lf 35738356260913) (lf 35738356260913)) (lf 8121131113) (lf 100059182432280)) (node (node (lf 129205167022219) (lf 639588118269378572) (lf 129205167022219) (lf 129205167022219)) (lf 130855776895118) (lf 3359007) (lf 8053587998))) (node (node (node (lf 1409359877) (lf 139646433427502) (lf 1409359877) (lf 1409359877)) (node (lf 92487031301390908245950482) (lf 1062927584633421838) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 16040911015) (lf 3342701)) (node (node (lf 13825597578) (lf 1080976068271767616) (lf 13825597578) (lf 13825597578)) (node (lf 105015911211163) (lf 828753594928267302) (lf 105015911211163) (lf 105015911211163)) (lf 62129856946257) (lf 100063880069136)) (node (node (lf 10773348927598900822020) (lf 639585919246123016) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681115941660810297348) (lf 1098979471933440056) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8389500989) (lf 5637668888)) (node (node (lf 59926403964941) (lf 765688906493804556) (lf 59926403964941) (lf 59926403964941)) (lf 679959) (lf 3162411) (lf 131949449314334))) (node (node (node (lf 13221798021) (lf 1080976068271767604) (lf 13221798021) (lf 13221798021)) (node (lf 29140480991253) (lf 7010591491709087449108) (lf 29140480991253) (lf 29140480991253)) (lf 7315742763) (lf 13087244304)) (node (node (lf 10035389090457605750792) (lf 8322482240) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 95509714830349899919687724) (lf 828755793951522858) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 132507192107241) (lf 139646433034256)) (node (node (lf 12416508069) (lf 8707628889501600137224) (lf 12416508069) (lf 12416508069)) (node (lf 12101424440460528091144) (lf 1062977062656868412) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 8389599345) (lf 131949717749784)) (node (node (lf 130303739125901) (lf 8560117989505461846028) (lf 130303739125901) (lf 130303739125901)) (lf 778319) (lf 3244349) (lf 94562832351276))) (node (node (node (lf 1138699) (lf 1144014369366474806) (lf 1138699) (lf 1138699)) (node (lf 34638307680295) (lf 8707628904894762926116) (lf 34638307680295) (lf 34638307680295)) (lf 110016824868412175078228012) (lf 131952334995520)) (node (node (lf 1261021641035644936) (lf 139646433460296) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 34638576148511) (lf 828759093828583472) (lf 34638576148511) (lf 34638576148511)) (lf 68727597867093) (lf 102258473943064)) (node (node (lf 15637815433) (lf 1071931485487333384) (lf 15637815433) (lf 15637815433)) (lf 130305886871749) (lf 3178765) (lf 4295393310)) (node (node (lf 61026184060967) (lf 9003056020057410568204) (lf 61026184060967) (lf 61026184060967)) (lf 1990891) (lf 3457353) (lf 94566322470956)))) (node (node (node (node (lf 1138823) (lf 8322023470) (lf 1138823) (lf 1138823)) (node (lf 62125695672337) (lf 7231952417295469838350) (lf 62125695672337) (lf 62125695672337)) (lf 15906676901) (lf 3318163)) (node (node (lf 11610988677) (lf 1080966173204283450) (lf 11610988677) (lf 11610988677)) (node (lf 66524816023577) (lf 1071946878650122276) (lf 66524816023577) (lf 66524816023577)) (lf 140203907735787) (lf 3490037776)) (node (node (lf 303139) (lf 139646433460344) (lf 303139) (lf 303139)) (node (lf 35738222010417) (lf 1071954575231516722) (lf 35738222010417) (lf 35738222010417)) (lf 2056315) (lf 8321925144)) (node (node (lf 8633913990596238000266) (lf 6493992581253686394892) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 44535523155985) (lf 3522847) (lf 8053653534))) (node (node (node (lf 4630618117) (lf 100063611633716) (lf 4630618117) (lf 4630618117)) (node (lf 837769598262853778) (lf 6789140490831622602772) (lf 837769598262853778) (lf 837769598262853778)) (lf 66527500738633) (lf 3195253)) (node (node (lf 26939175854093) (lf 113255335444544) (lf 26939175854093) (lf 26939175854093)) (node (lf 1126004372998078618) (lf 1062940778772791334) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 62129856913457) (lf 102262903357456)) (node (node (lf 15369281669) (lf 738665109706276872) (lf 15369281669) (lf 15369281669)) (node (lf 1026932878448541828) (lf 104458973855804) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 115457101795695841518534718) (lf 139646432968728)) (node (node (lf 33538393350157) (lf 8707628891700623392780) (lf 33538393350157) (lf 33538393350157)) (lf 680011) (lf 3326251) (lf 139646433460254))) (node (node (node (lf 2617319431) (lf 131949449314356) (lf 2617319431) (lf 2617319431)) (node (lf 33538930286613) (lf 1062930883168141332) (lf 33538930286613) (lf 33538930286613)) (lf 15906726091) (lf 13086752798)) (node (node (lf 12013707411) (lf 112158508154952) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 855777391849996330) (lf 1564735) (lf 1564735)) (lf 132507124990184) (lf 1144026463994478608)) (node (node (lf 11879637129) (lf 7231916385199915925512) (lf 11879637129) (lf 11879637129)) (node (lf 5302231115) (lf 1099008059235991612) (lf 5302231115) (lf 5302231115)) (lf 3187075) (lf 139646433460248)) (node (node (lf 130303739076749) (lf 76971183144972) (lf 130303739076749) (lf 130303739076749)) (lf 876645) (lf 3350935) (lf 1080958476085624876))) (node (node (node (lf 9597722763) (lf 1080963974181027894) (lf 9597722763) (lf 9597722763)) (node (lf 101717107957927) (lf 8560081973902582349860) (lf 101717107957927) (lf 101717107957927)) (lf 130307900154029) (lf 13087244360)) (node (node (lf 1269787) (lf 112158239785036) (lf 1269787) (lf 1269787)) (node (lf 69823216705567) (lf 1071953475719888944) (lf 69823216705567) (lf 69823216705567)) (lf 112434676543674628493180980) (lf 8053309464)) (node (node (lf 1044931881714614408) (lf 8560145008904202862600) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 112713499443340) (lf 3293455) (lf 837769590141796382)) (node (node (lf 34637770743847) (lf 6493992582353198022670) (lf 34637770743847) (lf 34637770743847)) (lf 8929278100447367282850) (lf 3359055) (lf 4832264238))))) (node (node (node (node (node (lf 90117) (lf 100063611633710) (lf 90117) (lf 90117)) (node (lf 34637770711055) (lf 6494019603950962294798) (lf 34637770711055) (lf 34637770711055)) (lf 7047258149) (lf 3375445)) (node (node (lf 11476787339) (lf 102262634971194) (lf 11476787339) (lf 11476787339)) (node (lf 104465887019174) (lf 8781451909986754379812) (lf 104465887019174) (lf 104465887019174)) (lf 1080994218402152652) (lf 8053260304)) (node (node (lf 12550627475) (lf 113258019848270) (lf 12550627475) (lf 12550627475)) (node (lf 96114251527134608856891438) (lf 1044931877553176624) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 16443654372) (lf 94566321848344)) (node (node (lf 32438747504683) (lf 1071931485487497224) (lf 32438747504683) (lf 32438747504683)) (lf 100948774286038799349235726) (lf 3195157) (lf 102262903357470))) (node (node (node (lf 1335435) (lf 112158239719470) (lf 1335435) (lf 1335435)) (node (lf 16174686381) (lf 1062927584633257998) (lf 16174686381) (lf 16174686381)) (lf 1892455) (lf 3178857)) (node (node (lf 25840603766799) (lf 5637734464) (lf 25840603766799) (lf 25840603766799)) (node (lf 34638710399019) (lf 8707908128071660404772) (lf 34638710399019) (lf 34638710399019)) (lf 140203773485263) (lf 139646432821264)) (node (node (lf 1368227) (lf 630578718649188360) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 1071957873766400056) (lf 565315) (lf 565315)) (lf 17114816699) (lf 1080966172666970136)) (node (node (lf 26941055131661) (lf 8560027917512914272268) (lf 26941055131661) (lf 26941055131661)) (lf 62127843385361) (lf 3309861) (lf 112158508154910))) (node (node (node (lf 10000343173) (lf 131948912050228) (lf 10000343173) (lf 10000343173)) (node (lf 33538930286643) (lf 6789167512429386874900) (lf 33538930286643) (lf 33538930286643)) (lf 13282196226605860044872) (lf 3187075)) (node (node (lf 26939175837705) (lf 131948912214080) (lf 26939175837705) (lf 26939175837705)) (node (lf 68723839311931) (lf 7010555475006696325162) (lf 68723839311931) (lf 68723839311931)) (lf 62129722695729) (lf 131948912050192)) (node (node (lf 10847144907794593103878) (lf 747672308961034248) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453701) (lf 1044942872669356092) (lf 44535120453701) (lf 44535120453701)) (lf 140204511707326) (lf 112158508154904)) (node (node (lf 59926403915789) (lf 8560081960708442816524) (lf 59926403915789) (lf 59926403915789)) (lf 2056395) (lf 3162419) (lf 94562295382060))) (node (node (node (lf 91268995678343) (lf 837769590544482358) (lf 91268995678343) (lf 91268995678343)) (node (lf 33538661720085) (lf 747687702123823140) (lf 33538661720085) (lf 33538661720085)) (lf 16846250155) (lf 10939269172)) (node (node (lf 10182836929063844724740) (lf 8053751880) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35738356211759) (lf 1071950177185005610) (lf 35738356211759) (lf 35738356211759)) (lf 132506990739632) (lf 8322187280)) (node (node (lf 11879620745) (lf 828737102253850632) (lf 11879620745) (lf 11879620745)) (node (lf 13893197963) (lf 8707908142365311565886) (lf 13893197963) (lf 13893197963)) (lf 3350935) (lf 3490037790)) (node (node (lf 1062946280693858444) (lf 855760900383555596) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 106994141370981130044981282) (lf 3227973) (lf 94566322077740)))) (node (node (node (node (lf 155659) (lf 102262903357486) (lf 155659) (lf 155659)) (node (lf 35737416622125) (lf 8707628892800135020558) (lf 35737416622125) (lf 35737416622125)) (lf 6778560549) (lf 3539285)) (node (node (lf 1155085) (lf 102262903472186) (lf 1155085) (lf 1155085)) (node (lf 66524279136309) (lf 8707691955289546227748) (lf 66524279136309) (lf 66524279136309)) (lf 1067481769849749676) (lf 8053309456)) (node (node (lf 1220749) (lf 1144027563506466894) (lf 1220749) (lf 1220749)) (node (lf 17047216314) (lf 8781695110963702595632) (lf 17047216314) (lf 17047216314)) (lf 8121147447) (lf 131948911902744)) (node (node (lf 90068884478223274941366282) (lf 6493893502061884063756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 131405532717199) (lf 3424537) (lf 113254932676638))) (node (node (node (lf 7158066364012550996100) (lf 131949449314350) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 63225610018867) (lf 8560145012202737745934) (lf 63225610018867) (lf 63225610018867)) (lf 7449927719) (lf 3178861)) (node (node (lf 81605370723237347941498886) (lf 139646433034304) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015911276715) (lf 6789194543922755797030) (lf 105015911276715) (lf 105015911276715)) (lf 1974385) (lf 8321925136)) (node (node (lf 10773132750418740527108) (lf 6493893499862860808200) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1613893) (lf 882806687403638840) (lf 1613893) (lf 1613893)) (lf 8389566573) (lf 4832362520)) (node (node (lf 59926403964965) (lf 747674507984289804) (lf 59926403964965) (lf 59926403964965)) (lf 12544200348022960848916) (lf 3227943) (lf 131948912214046))) (node (node (node (lf 13221601413) (lf 131948912115764) (lf 13221601413) (lf 13221601413)) (node (lf 33538661834789) (lf 801722101559345172) (lf 33538661834789) (lf 33538661834789)) (lf 131957033582820) (lf 3473791)) (node (node (lf 10035244958226898321416) (lf 131949449314368) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 68723839311925) (lf 8781442906086034505770) (lf 68723839311925) (lf 68723839311925)) (lf 7584161873) (lf 131948912115728)) (node (node (lf 15503646887) (lf 765686707470549000) (lf 15503646887) (lf 15503646887)) (node (lf 57729259970569) (lf 129749620490300) (lf 57729259970569) (lf 57729259970569)) (lf 8523817073) (lf 1144027563506122776)) (node (node (lf 130304007577771) (lf 801717703512834060) (lf 130304007577771) (lf 130304007577771)) (lf 6241820749) (lf 3211577) (lf 819749694476828716))) (node (node (node (lf 9740205138888510980100) (lf 1080963973643763766) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1499191) (lf 7010528450110397169700) (lf 1499191) (lf 1499191)) (lf 68726792233005) (lf 10939760692)) (node (node (lf 3691192343) (lf 131949717749832) (lf 3691192343) (lf 3691192343)) (node (lf 69823350956079) (lf 1062942977796210730) (lf 69823350956079) (lf 69823350956079)) (lf 16443662515) (lf 139646433427472)) (node (node (lf 15637717129) (lf 74772159889416) (lf 15637717129) (lf 15637717129)) (node (lf 59928551661581) (lf 1099008059235991632) (lf 59928551661581) (lf 59928551661581)) (lf 3211529) (lf 8053440542)) (node (node (lf 61026184060971) (lf 1062926485121794060) (lf 61026184060971) (lf 61026184060971)) (lf 1876131) (lf 3375433) (lf 927836089560449068)))) (node (node (node (node (lf 1204357) (lf 113254932676654) (lf 1204357) (lf 1204357)) (node (lf 62126769446959) (lf 7231916388498450808846) (lf 62126769446959) (lf 62126769446959)) (lf 15638241445) (lf 3539287)) (node (node (lf 9887797121270128132100) (lf 927843786141843514) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 35737953542169) (lf 90165322678308) (lf 35737953542169) (lf 35737953542169)) (lf 69826438094895) (lf 918828887084204048)) (node (node (lf 10551960982613777399822) (lf 131949717815408) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592317) (lf 9002839868166017318962) (lf 4362592317) (lf 4362592317)) (lf 8121131065) (lf 4295393304)) (node (node (lf 837764100167843978) (lf 8707502790911056789516) (lf 837764100167843978) (lf 837764100167843978)) (lf 15973605518) (lf 3408159) (lf 8322023454))) (node (node (node (lf 2483101701) (lf 139646433460270) (lf 2483101701) (lf 2483101701)) (node (lf 102816619585683) (lf 1071934784022380558) (lf 102816619585683) (lf 102816619585683)) (lf 130857454854310) (lf 3285391)) (node (node (lf 13825597574) (lf 112158239719488) (lf 13825597574) (lf 13825597574)) (node (lf 138001528610987) (lf 7010591501604692099110) (lf 138001528610987) (lf 138001528610987)) (lf 62129856946225) (lf 102258876825616)) (node (node (lf 88255274414894044026257412) (lf 666607517010395144) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115943859833552900) (lf 8707908139066776682552) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 68727329366077) (lf 131948912050200)) (node (node (lf 33538393350181) (lf 7010528436916257636364) (lf 33538393350181) (lf 33538393350181)) (lf 581655) (lf 3195179) (lf 131949717749790))) (node (node (node (lf 7231862348606289805445) (lf 112158239719476) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 64324987412517) (lf 9002839851673342902292) (lf 64324987412517) (lf 64324987412517)) (lf 7449960491) (lf 13086752792)) (node (node (lf 10035389090457605734408) (lf 139646433427520) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11658900736126696767540) (lf 8560118005998136262698) (lf 11658900736126696767540) (lf 11658900736126696767540)) (lf 132507192107185) (lf 1080976068271767568)) (node (node (lf 11208532105) (lf 8781415865796572561416) (lf 11208532105) (lf 11208532105)) (node (lf 12101532530700077023240) (lf 1071984262045827132) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 8389599297) (lf 1144046255204073496)) (node (node (lf 97318390243469) (lf 8707691942095406694412) (lf 97318390243469) (lf 97318390243469)) (lf 1040479) (lf 3277117) (lf 918828887084367916))) (node (node (node (lf 1006739467) (lf 100063611781174) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730989123407855638) (lf 8781415881189735350308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 110016824881924623227781164) (lf 10939727936)) (node (node (lf 1261038683667218452) (lf 927853681478058060) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 69823216705591) (lf 96762392444976) (lf 69823216705591) (lf 69823216705591)) (lf 68727597867061) (lf 4295213080)) (node (node (lf 15637880969) (lf 1098953083654209544) (lf 15637880969) (lf 15637880969)) (lf 130305886871693) (lf 3195149) (lf 131948911951902)) (node (node (lf 34637904994319) (lf 9003074034455920082956) (lf 34637904994319) (lf 34637904994319)) (lf 1925283) (lf 3375437) (lf 1144008871808794668)))) (node (node (node (node (lf 1204359) (lf 139646432968750) (lf 1204359) (lf 1204359)) (node (lf 62126769446929) (lf 828740402130911246) (lf 62126769446929) (lf 62126769446929)) (lf 16443547845) (lf 3162467)) (node (node (lf 13758472325) (lf 1080966173472718906) (lf 13758472325) (lf 13758472325)) (node (lf 11511308769138242404404) (lf 1098968476816998436) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 132507192090831) (lf 4295344144)) (node (node (lf 319523) (lf 74773166686216) (lf 319523) (lf 319523)) (node (lf 4362575929) (lf 1098976173398392882) (lf 4362575929) (lf 4362575929)) (lf 8523849851) (lf 100059853537304)) (node (node (lf 1053944578863022218) (lf 6789140486433576091660) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 44535523123217) (lf 3178789) (lf 8322088990))) (node (node (node (lf 2483200005) (lf 1080966172666970164) (lf 2483200005) (lf 2483200005)) (node (lf 1089973376620322978) (lf 738671706776043540) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 66528037642313) (lf 3228021)) (node (node (lf 44531361898509) (lf 1080977167783411776) (lf 44531361898509) (lf 44531361898509)) (node (lf 1126004372998013082) (lf 1071947978161750054) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 7584210993) (lf 4832362512)) (node (node (lf 1026915284114751620) (lf 738665111048454152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125357547602052) (lf 1044939574134423612) (lf 125357547602052) (lf 125357547602052)) (lf 140204578824383) (lf 8053653528)) (node (node (lf 59927477755949) (lf 8781415867995595816972) (lf 59927477755949) (lf 59927477755949)) (lf 679963) (lf 3178801) (lf 94561490026540))) (node (node (node (lf 2617368583) (lf 131949717749812) (lf 2617368583) (lf 2617368583)) (node (lf 64325524332597) (lf 1071938082557100052) (lf 64325524332597) (lf 64325524332597)) (lf 15906726059) (lf 13087211550)) (node (node (lf 12013756563) (lf 1144026463994478664) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244535) (lf 882798990016872490) (lf 35738356244535) (lf 35738356244535)) (lf 1085498367919587504) (lf 1080977167783411728)) (node (node (lf 15637815463) (lf 792708306576998408) (lf 15637815463) (lf 15637815463)) (node (lf 13893214411) (lf 882809985938522174) (lf 13893214411) (lf 13893214411)) (lf 3219847) (lf 94562295316510)) (node (node (lf 792728653582860428) (lf 1044912086343712780) (lf 792728653582860428) (lf 792728653582860428)) (lf 942181) (lf 3375425) (lf 94566053576748))) (node (node (node (lf 10403029131) (lf 1080963974449463350) (lf 10403029131) (lf 10403029131)) (node (lf 105015642841255) (lf 8707655926492527198244) (lf 105015642841255) (lf 105015642841255)) (lf 132507057823949) (lf 113262784872526)) (node (node (lf 3959676955) (lf 112158508220492) (lf 3959676955) (lf 3959676955)) (node (lf 34638307647519) (lf 1098975073886765104) (lf 34638307647519) (lf 34638307647519)) (lf 112434676557187076642734132) (lf 8321744920)) (node (node (lf 1044936279761125512) (lf 8781505937789120135176) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 129756131049612) (lf 3375377) (lf 100059853537310)) (node (node (lf 25841409253391) (lf 6789140487533087719438) (lf 25841409253391) (lf 25841409253391)) (lf 1876069) (lf 3408207) (lf 113254932578350))))) (node (node (node (node (node (lf 90119) (lf 100063880069166) (lf 90119) (lf 90119)) (node (lf 61027123585063) (lf 6789167509130851991566) (lf 61027123585063) (lf 61027123585063)) (lf 7315693637) (lf 3391829)) (node (node (lf 13624270987) (lf 102262903406650) (lf 13624270987) (lf 13624270987)) (node (lf 1515577) (lf 9002812838871671652388) (lf 1515577) (lf 1515577)) (lf 1080994218402152620) (lf 8321695760)) (node (node (lf 12550627467) (lf 1080977168320561230) (lf 12550627467) (lf 12550627467)) (node (lf 140200551866551) (lf 1062946276331094064) (lf 140200551866551) (lf 140200551866551)) (lf 16443654372) (lf 3490037784)) (node (node (lf 25841543503883) (lf 1098953083654373384) (lf 25841543503883) (lf 25841543503883)) (lf 100949364644900102929465358) (lf 3277077) (lf 1144016568389681182))) (node (node (node (lf 1597579) (lf 113257751363630) (lf 1597579) (lf 1597579)) (node (lf 16107577516) (lf 1098956382189092878) (lf 16107577516) (lf 16107577516)) (lf 7449944167) (lf 3211625)) (node (node (lf 43432789811215) (lf 131948912115776) (lf 43432789811215) (lf 43432789811215)) (node (lf 33539064487979) (lf 9003056033251550101540) (lf 33539064487979) (lf 33539064487979)) (lf 140203773452495) (lf 4295393296)) (node (node (lf 1400995) (lf 630578719991365640) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 1098979471933276216) (lf 581699) (lf 581699)) (lf 16846315707) (lf 102262634922008)) (node (node (lf 59926672416811) (lf 8707601870102859120652) (lf 59926672416811) (lf 59926672416811)) (lf 696403) (lf 3326245) (lf 113257751363614))) (node (node (node (lf 11074084997) (lf 8053588020) (lf 11074084997) (lf 11074084997)) (node (lf 31339638579237) (lf 765693304540315668) (lf 31339638579237) (lf 31339638579237)) (lf 13282196226605860028488) (lf 3219847)) (node (node (lf 44531361882121) (lf 8053751872) (lf 44531361882121) (lf 44531361882121)) (node (lf 68723570860085) (lf 792726998274670634) (lf 68723570860085) (lf 68723570860085)) (lf 7584194641) (lf 8053587984)) (node (node (lf 10847144912192639614982) (lf 7010510420318724866056) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874311) (lf 1062957271447273532) (lf 57729796874311) (lf 57729796874311)) (lf 8523849849) (lf 1144026463994478616)) (node (node (lf 59927477723149) (lf 8707655913298387664908) (lf 59927477723149) (lf 59927477723149)) (lf 1663131) (lf 3227955) (lf 918828887084269612))) (node (node (node (lf 1122313) (lf 9371783759039157452854) (lf 1122313) (lf 1122313)) (node (lf 64325524299813) (lf 6494019616045590200356) (lf 64325524299813) (lf 64325524299813)) (lf 15772246187) (lf 13086752820)) (node (node (lf 10182981059645083369476) (lf 8322187336) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35738356211743) (lf 1098971775351881770) (lf 35738356211743) (lf 35738356211743)) (lf 1990771) (lf 131949449314320)) (node (node (lf 15637815461) (lf 828737103596027912) (lf 15637815461) (lf 15637815461)) (node (lf 8634004080183119200394) (lf 1062977062656868432) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3547567) (lf 102258474074142)) (node (node (lf 26941189349415) (lf 8707718963693170966540) (lf 26941189349415) (lf 26941189349415)) (lf 1892581) (lf 3260741) (lf 7600977387255553949740)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144016568389681198) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189365777) (lf 6789194530728616263694) (lf 26941189365777) (lf 26941189365777)) (lf 15906709733) (lf 3359063)) (node (node (lf 42334217707533) (lf 918836586618650682) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737953558553) (lf 8781478931584518651940) (lf 35737953558553) (lf 35737953558553)) (lf 1080994217999302828) (lf 8321744912)) (node (node (lf 10335977612) (lf 1144027563506499662) (lf 10335977612) (lf 10335977612)) (node (lf 17047216310) (lf 8781713125362212110384) (lf 17047216310) (lf 17047216310)) (lf 8121147497) (lf 8053440536)) (node (node (lf 90068884532266470469812234) (lf 6789041407241773760524) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 15973605578) (lf 3473689) (lf 5637668894))) (node (node (node (lf 1089541) (lf 131949717749806) (lf 1089541) (lf 1089541)) (node (lf 63225878454323) (lf 882783597659455502) (lf 63225878454323) (lf 63225878454323)) (lf 16040927463) (lf 3244397)) (node (node (lf 9597698182) (lf 927853678659469376) (lf 9597698182) (lf 9597698182)) (node (lf 105015911276699) (lf 7010555472807673069606) (lf 105015911276699) (lf 105015911276699)) (lf 62129856946281) (lf 100059853537296)) (node (node (lf 10773348927599370608674) (lf 6789041405042750504968) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 46734412161093) (lf 1044936275599687736) (lf 46734412161093) (lf 46734412161093)) (lf 8389566525) (lf 112155286831128)) (node (node (lf 33538124898317) (lf 6494019602851450667020) (lf 33538124898317) (lf 33538124898317)) (lf 12544308438262509879316) (lf 3309863) (lf 8053751838))) (node (node (node (lf 11074183301) (lf 8053653556) (lf 11074183301) (lf 11074183301)) (node (lf 33538661834773) (lf 9002812830075578630164) (lf 33538661834773) (lf 33538661834773)) (lf 1925227) (lf 13086752784)) (node (node (lf 10035389073414974177288) (lf 131949717749824) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 68723839311917) (lf 6789203553321033809962) (lf 68723839311917) (lf 68723839311917)) (lf 7584161841) (lf 8053653520)) (node (node (lf 1035927981061849222) (lf 7010528434717234380808) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874249) (lf 130849266335804) (lf 57729796874249) (lf 57729796874249)) (lf 8523817025) (lf 8322187288)) (node (node (lf 95119232770189) (lf 828739301277106188) (lf 95119232770189) (lf 95119232770189)) (lf 8389369941) (lf 3391803) (lf 7527091331768779194412))) (node (node (node (lf 9740205143286557491204) (lf 100063611715638) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 31339772796967) (lf 765702101975515172) (lf 31339772796967) (lf 31339772796967)) (lf 110016824881924623630630956) (lf 13086818368)) (node (node (lf 3691241495) (lf 8322482248) (lf 3691241495) (lf 3691241495)) (node (lf 69823350956063) (lf 8707908131370195288106) (lf 69823350956063) (lf 69823350956063)) (lf 16846315699) (lf 139646433460240)) (node (node (lf 12416589961) (lf 1044909887320457224) (lf 12416589961) (lf 12416589961)) (node (lf 100344827939109294114947140) (lf 8781713156148537688168) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 3227913) (lf 8321875998)) (node (node (lf 34637904994343) (lf 1071933684510752780) (lf 34637904994343) (lf 34637904994343)) (lf 1925351) (lf 3408201) (lf 1080958476622889004)))) (node (node (node (node (lf 1335429) (lf 131948912050222) (lf 1335429) (lf 1335429)) (node (lf 62125695688721) (lf 792711605111881742) (lf 62125695688721) (lf 62125695688721)) (lf 16443613413) (lf 3359067)) (node (node (lf 13758472331) (lf 1080966172667183162) (lf 13758472331) (lf 13758472331)) (node (lf 66524816023605) (lf 1044925280483246116) (lf 66524816023605) (lf 66524816023605)) (lf 110621361578709332567834670) (lf 94566053412880)) (node (node (lf 10551960982613777367054) (lf 1144046255204139120) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356228145) (lf 97861904072754) (lf 35738356228145) (lf 35738356228145)) (lf 66528306077753) (lf 131948911951896)) (node (node (lf 1053944578930204834) (lf 8781289767206029213708) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 130855776895118) (lf 3440927) (lf 139646432968734))) (node (node (node (lf 4630585349) (lf 100059853537332) (lf 4630585349) (lf 4630585349)) (node (lf 133603213631667) (lf 1098956382189256718) (lf 133603213631667) (lf 133603213631667)) (lf 1908841) (lf 3342703)) (node (node (lf 113259295359110) (lf 112158508154944) (lf 113259295359110) (lf 113259295359110)) (node (lf 102816351084699) (lf 8560118003799113007142) (lf 102816351084699) (lf 102816351084699)) (lf 7584211049) (lf 1080966172666970128)) (node (node (lf 11611185285) (lf 6272631650169745866760) (lf 11611185285) (lf 11611185285)) (node (lf 125358017388738) (lf 9003074058645175894072) (lf 125358017388738) (lf 125358017388738)) (lf 2089087) (lf 8053587992)) (node (node (lf 26941055082509) (lf 765688907835981836) (lf 26941055082509) (lf 26941055082509)) (lf 974871) (lf 3244331) (lf 8322482206))) (node (node (node (lf 1105927) (lf 113257751363636) (lf 1105927) (lf 1105927)) (node (lf 64324987412501) (lf 855765297222090772) (lf 64324987412501) (lf 64324987412501)) (lf 16040960235) (lf 13087211544)) (node (node (lf 1204243) (lf 139646433460288) (lf 1204243) (lf 1204243)) (node (lf 11658900734477227950124) (lf 8707691958588081111082) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 132507192074417) (lf 112158239719440)) (node (node (lf 15637733541) (lf 792708305234821128) (lf 15637733541) (lf 15637733541)) (node (lf 12101532530700077006856) (lf 1099005860212703292) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 8389533761) (lf 8322482200)) (node (node (lf 130304007577765) (lf 9002839847275296391180) (lf 130304007577765) (lf 130304007577765)) (lf 778271) (lf 3162431) (lf 927836086473326636))) (node (node (node (lf 2885787659) (lf 100063880216630) (lf 2885787659) (lf 2885787659)) (node (lf 93696104730989123407757334) (lf 792723698397610020) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 132507057873101) (lf 13087211584)) (node (node (lf 1261038683667218440) (lf 927853681746493516) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 34638576082975) (lf 1044931877553012784) (lf 34638576082975) (lf 34638576082975)) (lf 66528305913909) (lf 113254932398104)) (node (node (lf 828759099600830600) (lf 7231979435594699227144) (lf 828759099600830600) (lf 828759099600830600)) (lf 130305886822541) (lf 3244301) (lf 8053489694)) (node (node (lf 61027123601455) (lf 6789068429939049660430) (lf 61027123601455) (lf 61027123601455)) (lf 1990851) (lf 3391821) (lf 1144008871808827436)))) (node (node (node (node (lf 1335431) (lf 8053653550) (lf 1335431) (lf 1335431)) (node (lf 11215908654132681342992) (lf 8560117990604973473806) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 16443547813) (lf 3195235)) (node (node (lf 13758734477) (lf 102262903865402) (lf 13758734477) (lf 13758734477)) (node (lf 1515702) (lf 855774094523088932) (lf 1515702) (lf 1515702)) (lf 140203907735783) (lf 131948911902736)) (node (node (lf 352291) (lf 1098982770468347966) (lf 352291) (lf 352291)) (node (lf 4362575921) (lf 101160438956088) (lf 4362575921) (lf 4362575921)) (lf 8389615675) (lf 100063611633688)) (node (node (lf 1417261) (lf 738667308729532428) (lf 1417261) (lf 1417261)) (lf 62127843434513) (lf 3195173) (lf 139646433034270))) (node (node (node (lf 4630683653) (lf 102262634922036) (lf 4630683653) (lf 4630683653)) (node (lf 1089971177395601554) (lf 9002749779680795328532) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 13282196226605860044900) (lf 3277173)) (node (node (lf 26939175854089) (lf 113257751363648) (lf 26939175854089) (lf 26939175854089)) (node (lf 1126002723126591642) (lf 855775194034716710) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 62129856716849) (lf 112155286831120)) (node (node (lf 1368103) (lf 8707601867903835865096) (lf 1368103) (lf 1368103)) (node (lf 1026932878448541828) (lf 1062953972912341052) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 17114808558) (lf 8322088984)) (node (node (lf 59926672416781) (lf 6789194529629104635916) (lf 59926672416781) (lf 59926672416781)) (lf 614427) (lf 3211569) (lf 94562295332908))) (node (node (node (lf 9597689991) (lf 8322482228) (lf 9597689991) (lf 9597689991)) (node (lf 31339638464533) (lf 1098959680723976212) (lf 31339638464533) (lf 31339638464533)) (lf 16846282987) (lf 13087244318)) (node (node (lf 97866870849683) (lf 113257751363656) (lf 97866870849683) (lf 97866870849683)) (node (lf 35738356244527) (lf 93463857561642) (lf 35738356244527) (lf 35738356244527)) (lf 1085498367919587504) (lf 113257751363600)) (node (node (lf 12416508041) (lf 8560081958509419560968) (lf 12416508041) (lf 12416508041)) (node (lf 15772262603) (lf 8560172060188781084734) (lf 15772262603) (lf 15772262603)) (lf 3252619) (lf 918828887084204062)) (node (node (lf 1062946280693907620) (lf 1062926485121630220) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 876647) (lf 3440961) (lf 94566322012204))) (node (node (node (lf 11476770955) (lf 102259413745722) (lf 11476770955) (lf 11476770955)) (node (lf 104465954169010) (lf 9002803831672416895012) (lf 104465954169010) (lf 104465954169010)) (lf 132507057823917) (lf 113262784905294)) (node (node (lf 1269907) (lf 112158508515404) (lf 1269907) (lf 1269907)) (node (lf 69823216672815) (lf 855780691592855600) (lf 69823216672815) (lf 69823216672815)) (lf 16443654372) (lf 139646432690200)) (node (node (lf 1044936280432230536) (lf 882780299124572168) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 129756131000460) (lf 3440913) (lf 1144014369366392862)) (node (node (lf 61026049810471) (lf 738668408241160206) (lf 61026049810471) (lf 61026049810471)) (lf 7315726437) (lf 3440975) (lf 131948911951918))))) (node (node (node (node (node (lf 155655) (lf 102258876825646) (lf 155655) (lf 155655)) (node (lf 61026049777679) (lf 765690006005432334) (lf 61026049777679) (lf 61026049777679)) (lf 7315693605) (lf 3424597)) (node (node (lf 11476885643) (lf 1144016568389730362) (lf 11476885643) (lf 11476885643)) (node (lf 35737953558581) (lf 828752495416639524) (lf 35737953558581) (lf 35737953558581)) (lf 8855504637150434525356) (lf 4295213072)) (node (node (lf 1269909) (lf 1080977168588996686) (lf 1269909) (lf 1269909)) (node (lf 12819316918) (lf 1071953475720052784) (lf 12819316918) (lf 12819316918)) (lf 2007268) (lf 4295344152)) (node (node (lf 90067113590792198824411146) (lf 9003074032256896827400) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 100949364644900102929432590) (lf 3375385) (lf 4832362526))) (node (node (node (lf 1335443) (lf 113258019799086) (lf 1335443) (lf 1335443)) (node (lf 1466419) (lf 7231979438893234110478) (lf 1466419) (lf 1466419)) (lf 7047274567) (lf 3309929)) (node (node (lf 43433863553039) (lf 8053653568) (lf 43433863553039) (lf 43433863553039)) (node (lf 94905178124558541550665754) (lf 9003074047650059616292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1144046262788374758) (lf 131948911951888)) (node (node (lf 1466531) (lf 6051171642093026263048) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 855785089639366712) (lf 1614019) (lf 1614019)) (lf 16846250171) (lf 102262903357464)) (node (node (lf 33538124898341) (lf 8781388846397831544844) (lf 33538124898341) (lf 33538124898341)) (lf 64327135043605) (lf 3162407) (lf 113258019799070))) (node (node (node (lf 13221568645) (lf 8322023476) (lf 13221568645) (lf 13221568645)) (node (lf 31339638579221) (lf 9002776801278559600660) (lf 31339638579221) (lf 31339638579221)) (lf 16175145191) (lf 3416479)) (node (node (lf 44533509398541) (lf 8322187328) (lf 44533509398541) (lf 44533509398541)) (node (lf 68723570860077) (lf 8560081977201117233194) (lf 68723570860077) (lf 68723570860077)) (lf 7584194609) (lf 8322023440)) (node (node (lf 88859811120685952352403462) (lf 747672310303211528) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 1071964470836232252) (lf 57729796874309) (lf 57729796874309)) (lf 8523849841) (lf 113257751363608)) (node (node (lf 97318390292645) (lf 8781442889593360089100) (lf 97318390292645) (lf 97318390292645)) (lf 2056347) (lf 3424567) (lf 1080958476085526572))) (node (node (node (lf 40133852274697) (lf 100060390490166) (lf 40133852274697) (lf 40133852274697)) (node (lf 64325524299797) (lf 6789167521225479897124) (lf 64325524299797) (lf 64325524299797)) (lf 9224444023324234301610) (lf 112163272884276)) (node (node (lf 10000416900) (lf 139646433132616) (lf 10000416900) (lf 10000416900)) (node (lf 69823350956087) (lf 855777393057972266) (lf 69823350956087) (lf 69823350956087)) (lf 7852679219) (lf 131949717749776)) (node (node (lf 12416491657) (lf 8707691939896383438856) (lf 12416491657) (lf 12416491657)) (node (lf 1679437) (lf 1071984262045827152) (lf 1679437) (lf 1679437)) (lf 3383707) (lf 4295344158)) (node (node (lf 34637904994347) (lf 882782498147827724) (lf 34637904994347) (lf 34637904994347)) (lf 1925349) (lf 3342661) (lf 9371864818334892130348)))) (node (node (node (node (lf 1106053) (lf 4832362542) (lf 1106053) (lf 1106053)) (node (lf 62125695688749) (lf 792711603769704462) (lf 62125695688749) (lf 62125695688749)) (lf 16443580645) (lf 3424599)) (node (node (lf 9887652990688889487364) (lf 918836586887086138) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 66524816023607) (lf 9002839860469435924516) (lf 66524816023607) (lf 66524816023607)) (lf 1957999) (lf 139646432690192)) (node (node (lf 10551960965571011592206) (lf 8322482260) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356260921) (lf 828760191998033970) (lf 35738356260921) (lf 35738356260921)) (lf 8121147449) (lf 8321875992)) (node (node (lf 102815948431499) (lf 639588116927201292) (lf 102815948431499) (lf 102815948431499)) (lf 13893189774) (lf 3522841) (lf 131948912050206))) (node (node (node (lf 872488965) (lf 8322482222) (lf 872488965) (lf 872488965)) (node (lf 92487031319406406334308386) (lf 1044913185855504398) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 15638257831) (lf 3260781)) (node (node (lf 113259295359110) (lf 112155823800384) (lf 113259295359110) (lf 113259295359110)) (node (lf 138001528610995) (lf 792724799251415078) (lf 138001528610995) (lf 138001528610995)) (lf 7584211053) (lf 100063611633680)) (node (node (lf 10773348923200854310916) (lf 639585917903945736) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681079912863791333380) (lf 1062950674377605176) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8389501021) (lf 113254932676632)) (node (node (lf 59927477723179) (lf 6789167508031340363788) (lf 59927477723179) (lf 59927477723179)) (lf 680007) (lf 3326247) (lf 8322187294))) (node (node (node (lf 13221666949) (lf 8322089012) (lf 13221666949) (lf 13221666949)) (node (lf 64325524299827) (lf 828743699323617300) (lf 64325524299827) (lf 64325524299827)) (lf 7449976939) (lf 13087211536)) (node (node (lf 10035389090457605750796) (lf 1144046255204073536) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11658630518499585720364) (lf 9002812842170206535722) (lf 11658630518499585720364) (lf 11658630518499585720364)) (lf 62129454063665) (lf 8322088976)) (node (node (lf 11879637157) (lf 765686708812726280) (lf 11879637157) (lf 11879637157)) (node (lf 12101532530700077023300) (lf 134148203872316) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 8523751489) (lf 131949449314328)) (node (node (lf 130303739125925) (lf 828739302619283468) (lf 130303739125925) (lf 130303739125925)) (lf 8389369933) (lf 3178813) (lf 837764092986343468))) (node (node (node (lf 9195012228) (lf 100063880151094) (lf 9195012228) (lf 9195012228)) (node (lf 34638441930791) (lf 8560054952304818077732) (lf 34638441930791) (lf 34638441930791)) (lf 110016382146554406048989228) (lf 113262784528448)) (node (node (lf 31337759285257) (lf 139646433427528) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638576148527) (lf 7010591507102250238000) (lf 34638576148527) (lf 34638576148527)) (lf 137455330025650) (lf 3087253528)) (node (node (lf 15637881009) (lf 1062924286098374664) (lf 15637881009) (lf 15637881009)) (lf 100344237589254090412032012) (lf 3293449) (lf 139646432821278)) (node (node (lf 26941189316623) (lf 8707908114877520871436) (lf 26941189316623) (lf 26941189316623)) (lf 1990887) (lf 3424585) (lf 1080958476891324460)))) (node (node (node (node (lf 1597573) (lf 8053588014) (lf 1597573) (lf 1597573)) (node (lf 35737416605713) (lf 828740400788733966) (lf 35737416605713) (lf 35737416605713)) (lf 15906676933) (lf 3391835)) (node (node (lf 112711552835723) (lf 102262635135034) (lf 112711552835723) (lf 112711552835723)) (node (lf 66524279119897) (lf 1062939679261163556) (lf 66524279119897) (lf 66524279119897)) (lf 110620845065368920025317422) (lf 94566321848336)) (node (node (lf 86441664369572064459407374) (lf 1144046255204171888) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592313) (lf 1062947375842558002) (lf 4362592313) (lf 4362592313)) (lf 8121032761) (lf 8053489688)) (node (node (lf 1053936882281627786) (lf 6272631652368769122316) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 44535523156041) (lf 3473695) (lf 131948912115742))) (node (node (node (lf 2483134469) (lf 1080963973643681844) (lf 2483134469) (lf 2483134469)) (node (lf 133602945163411) (lf 6567779561946705330196) (lf 133602945163411) (lf 133602945163411)) (lf 62129454227529) (lf 3482023)) (node (node (lf 9346855575561) (lf 1144026463994478656) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001260109995) (lf 91264834306086) (lf 138001260109995) (lf 138001260109995)) (lf 62129856913489) (lf 102262634922000)) (node (node (lf 15369347237) (lf 6493992579054663139336) (lf 15369347237) (lf 15369347237)) (node (lf 112163408068740) (lf 882809985133166652) (lf 112163408068740) (lf 112163408068740)) (lf 8523735103) (lf 8322023448)) (node (node (lf 59926672416805) (lf 8560054939110678544396) (lf 59926672416805) (lf 59926672416805)) (lf 12618104422855913029654) (lf 3309867) (lf 139646433427486))) (node (node (node (lf 1006706695) (lf 113258019799092) (lf 1006706695) (lf 1006706695)) (node (lf 33538930286629) (lf 81369229656084) (lf 33538930286629) (lf 33538930286629)) (lf 16846266603) (lf 13087244312)) (node (node (lf 3422724115) (lf 112158239719496) (lf 3422724115) (lf 3422724115)) (node (lf 11658900736126696718380) (lf 9002839863767970807850) (lf 11658900736126696718380) (lf 11658900736126696718380)) (lf 132507057856689) (lf 112158508154896)) (node (node (lf 12416589991) (lf 7010555456314998652936) (lf 12416589991) (lf 12416589991)) (node (lf 1663051) (lf 1071986461069115452) (lf 1663051) (lf 1663051)) (lf 8121098305) (lf 139646433427480)) (node (node (lf 130304007577741) (lf 855760899175579660) (lf 130304007577741) (lf 130304007577741)) (lf 843877) (lf 3211583) (lf 94563637657644))) (node (node (node (lf 2885804043) (lf 927841586850152502) (lf 2885804043) (lf 2885804043)) (node (lf 105015777091763) (lf 792723699739787300) (lf 105015777091763) (lf 105015777091763)) (lf 132507057873069) (lf 13087211592)) (node (node (lf 1261038683667202056) (lf 9371873843126332932172) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 69823216705583) (lf 1062946276330930224) (lf 69823216705583) (lf 69823216705583)) (lf 68727329169461) (lf 131948911771672)) (node (node (lf 1044936280432230564) (lf 855758701360300040) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 129756131049668) (lf 3293453) (lf 8321925150)) (node (node (lf 61026184060943) (lf 6272631653468280750094) (lf 61026184060943) (lf 61026184060943)) (lf 1990819) (lf 3457357) (lf 4295393326)))) (node (node (node (node (lf 1597575) (lf 8322089006) (lf 1597575) (lf 1597575)) (node (lf 11216124835161333678124) (lf 882783596854083598) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 15369543845) (lf 3228003)) (node (node (lf 918828891447050372) (lf 112155286896704) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1531963) (lf 8707718976887310499876) (lf 1531963) (lf 1531963)) (lf 132507192058063) (lf 8053440528)) (node (node (lf 417827) (lf 5239505895649074839560) (lf 417827) (lf 417827)) (node (lf 4362543153) (lf 1044936275599523896) (lf 4362543153) (lf 4362543153)) (lf 17114816755) (lf 100063880069144)) (node (node (lf 26941055131685) (lf 7010501415318493364236) (lf 26941055131685) (lf 26941055131685)) (lf 62127843418185) (lf 3227941) (lf 1080976068271767582))) (node (node (node (lf 4630814725) (lf 4832362548) (lf 4630814725) (lf 4630814725)) (node (lf 1089973376418857106) (lf 747678906030800916) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 13282160193960349040712) (lf 3252619)) (node (node (lf 44531361898505) (lf 113258019799104) (lf 44531361898505) (lf 44531361898505)) (node (lf 35738222026805) (lf 1062940778772955174) (lf 35738222026805) (lf 35738222026805)) (lf 7584194665) (lf 113254932676624)) (node (node (lf 10846928735012479320070) (lf 6272640657369000624136) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5302198343) (lf 1098982770468175932) (lf 5302198343) (lf 5302198343)) (lf 17114808510) (lf 112155823800344)) (node (node (lf 33538124849165) (lf 792710504258076684) (lf 33538124849165) (lf 33538124849165)) (lf 1007643) (lf 3244337) (lf 918828887084220460))) (node (node (node (lf 11208302727) (lf 139646433427508) (lf 11208302727) (lf 11208302727)) (node (lf 64325255864357) (lf 9002866873271107174420) (lf 64325255864357) (lf 64325255864357)) (lf 16040943819) (lf 918828887084204067)) (node (node (lf 1220629) (lf 113258019799112) (lf 1220629) (lf 1220629)) (node (lf 35738356244511) (lf 1044928579018129450) (lf 35738356244511) (lf 35738356244511)) (lf 132507124990128) (lf 113258019799056)) (node (node (lf 15637880999) (lf 8781442887394336833544) (lf 15637880999) (lf 15637880999)) (node (lf 13758980235) (lf 1044939574134571070) (lf 13758980235) (lf 13758980235)) (lf 3285391) (lf 94566053412894)) (node (node (lf 1062946280693907596) (lf 1071933684510588940) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 942183) (lf 3547567) (lf 1144008871808335916))) (node (node (node (lf 13624254603) (lf 927843783054721082) (lf 13624254603) (lf 13624254603)) (node (lf 101167352135846) (lf 6789203550022498926628) (lf 101167352135846) (lf 101167352135846)) (lf 132507057627309) (lf 10939760760)) (node (node (lf 1269899) (lf 1144026463994839116) (lf 1269899) (lf 1269899)) (node (lf 69823216672799) (lf 882802289357127728) (lf 69823216672799) (lf 69823216672799)) (lf 16443654372) (lf 94562295316504)) (node (node (lf 1044936280432214152) (lf 1044909887320621064) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 1695823) (lf 3457297) (lf 102258876825630)) (node (node (lf 61027123585067) (lf 8707601871202370748430) (lf 61027123585067) (lf 61027123585067)) (lf 7852597349) (lf 3457359) (lf 8053489710))))))
set_option maxRecDepth 524288 in
private def p18502 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12fc4c042d3895610642438455096a260a01ec5e312660d9c169897d064600f419942d3895600e40b08121083e12fc4c082d307e2121231cc3a712fa15de19380510aed160e01c816112ca14541ff85e312660484312855b0c72160c27d42d392d609ac1ba892512be0b4c16b829f035a09044a7802108b60662003c5e3126600e409080070b070e9c2c14007928e00e409080070b0725f4028841f0275001e0b2897f085205844b2851507fe046c2f18933007a1f34255843d0c4618942ac855b0b4e160c5c2800701c91f3601c822489cf190c2d840d7807205844b2826d0236139c2f1893301ae08c42e185590c4605944bf83ff0a2a10a421e84ab0449178e01c8121009a178c4c087c9883204ea2f1c5e30c37042c49245e38bc607144b545e3809a00e40b08965024204ec20e898512d614cc12d87c8807307540e981c7130225ac492894f0bc600e44be83270aef107c19d40fd81fa0432202c6190aed00e60e98925007207544c0836b038e253c03a819d0242053c0b2894712fe10a42028559118510164c08925080a0c8c03a8451023a25ac2d385b10c3619fc0c683e312620a7c15284e512c208fc3dfc01b0cc3008405645e380ea114408e819d0242004c0168051009a25f44998323080a0dac04985710aea15642ae85b10bc60634199829f054a0e9c4b089850cbf13ac11f41918f7e19840fe8207129e24c40c8808303250646230898308b62604232844d0f7e06444a38839040a256c4bb82ab12d6258432f87cd060a1f9c249838d0fc9197e32f826d12ca05840b7893b12fe101c12584ad08de04b4316875d8c7e167a0c8c46108ca1efc3ae819117570184056475d92620e443f280a90eb92ea612c896a97471074275823f002604ea5c9c0830cc204ec1f38196923701d446185590b4e16c40a0818704d608a414f823912c1230e2b880929073251c33082090f7e2e3c349c1ef03e219ce49889830106159e2308196895f0fec20c898108a2130c0c4846f0b62190c315448d924a24c405c8692891312241f3848c816702cc4618673130612ec25784b512b626044bf816f12be260c48d88a70d8a1e4439a8b93174603a405080d10af6159c2c8811505b214dc2a088d28ce7230c059867312fe10b441c844b130a0fec208840d082625f44c0893b007e131c295811912b605bc4b2825f026216842af863d09f60e9c499810b124a0df44af836b116519ce26684bf12b626043398b9f1752153c2aa89190a4614ec44e87b505be25da5d4c3c30cea2e4c11281d706f212041e3810d174f013c19d4b93918a19d4459832d12fa105c19a467f823a016c0fd81428ce719cc2a78555123214fc16c867f105e1ba43aa87b5014603a45c946738f221cd4074867311a6151c4684ba392622e3405288bc8ce71e4436286730a7e0b6440b80a3172724c45c980b0918702cc2ab85511746230c4bf843b11512e8e4c184bb095e12d44ad898112fe1034225816f07de259428988cf89fa2612461c42d1072112c4c2840d0a2626044b284c702de256a45dc57b0f6319242c846718aa2152c2ab88d4816702cc33887b10f1e1b0c05188148f63154c373882d01461eca338c7b10dca028c41540b3923602cc3388ba30e66230c07488bb022a16442b3858701e2038442148bb85b22e9a338c78f0a9a1ec2059c905117602cc33888cf0d861ccc5ca80e9102a2e4c16c82f50a7e148c4404b93894624c448d8977022a14ec5c98591010204042b380ad033615ec0308b8f04120342059c9311176246c5d4897701662e54251853b1726020407c8101015a044c183896b12be00742c8831d04ee066c2b38961129e15ec15280d10d692ea6189896a917722ec0588930974f25dc29a82ed174b232c4ab88cc974715342a489128ea70edc2ca86410c1d02ce467875316fe2452058c0b1003202ca482c78f17461ec245dc90511761e3c5d1c5530f6522ee45d86c3120f154c37348bb814a22ec2a98906920b1ec437280a51209140e2758502973f2e7c5d188a50aa222a25d1c5571743154c4754b9f914e23a42aa88ec967324ec4b58263126525ee4bd8b2706262c724bdc31706362ce24afc96b063625924abc5510a8a154c46749538d521c5c033884c928b14444a2494d80b210a40a14945897e14ac489494189960d3447441ff928225144ab81ff12bd25160f581e712f525064a4895303ea253249fc941127e25240f6894c92832e7c4a281e712812e7e0fc81e512ad2e762258165081a07825cdc08907912e66275840f09f90206040808507912e5e041845b03352e5629e83c307192e4e1c58b918a760f222f8c6370be12e3e4a3895b03ca253a5c6c35b071d2e2e23084a897130aac12083f103352e1e15e85278a4e14941fc4b858852051237ac32708360cf222fc0a30de9117622f845d07911bd637780a70de903f607e80ff005511163238604888711141eb844286df0d641b74b8386b60dda5c0c46103352dfe1ea80e9053204545bec0f516f71644324858696f3064c0cb810108c611941e44b7788a211b25bac42508a6125a41cc40f08950a2625b84b116a10a1e143883910da0a2442242878e6a1c74143871690730a4c146883880ff260c4c084b312b501ee03d807f07910fce1f983e7009a04ea5b9c11d03fe0a8c0c44b7181b208f25b7c119025d) (q (ReplayFast.packedGroup 6 0x1c4ad8009130601fc0f884df0ff91236008807d091918c620c84848c5718840e689250012001c4ad8931017207bc34c413982a2251c09c862181ae0024003895b02421a4c3dd461f89ba1f1a30ec45b032d0b564c0853305a9035e003895b0242067406b83e7083226040de81a5124a253c03e819681af0674003895b024225ac0dc80d68bc70c9c1ba833c8b1f0dc41e445658c86170a27cc5650b1d0ff620984e287e713e41b383a7067a25f21f1c32706790b4e2ae85d105ad08b62b9822b8c8a16f2114c983126204ee0418b8080130b4c004829f024208ac09d89650fce2584114898504c20ff2114c121174504ee11582d300120a7c0908229083a04ec009804d0cbe24cc3e28960845308ac169800902422614114896112d6187c133894f07e624ca114c16912fe0ffc0a88947085208ac1698009000e0484116822904aa24cc026813b0832107c4c0897d06460fcc4a78b8f08a205041f185a90c8a18721f9c3f3009a0b4c004829f0242066403e8b7709190ff6499804d01b204ec1f4823e84570b4c004812107fa253c2f18961045625944b5861f853e0a8c4bb8277047608e427580d9130a099c499422b8bc608ac4b045e581b2197a2f1c3fd129e0b4c0048473854a25aa1fec135033a0b4c004800712b6073c0e6898112d6249416285e312c21f24461824f045225944c2815102d2246c4a3897f085205041fe84c30b5e11cc2b1c5630c61178e1698009057e0a7c003895b0242179406c893304ce09644c2896509d605440b4823b128e25fc13582770bc517961698009057e0a7c003895b0242197c11c898504d6096c4b2815102d209dc4a3897f0bc725dc21484c303da188410f44f38c86169a169c11b023e251c4b0815112ca08ae4b582590c55002616989610f9a19cc0048139839e05a40038838801319cc09c816912fe05444a384290fca0b4c4b0894f0bc6160c11585b30ab616a40a180090bca26041fe84f28bcb05444a3816912fe10a43f28673129e160c2d9855b0b52050c0048005000216d42ae861f0b6215642b882d312c2178c1158135026e04e4003895b03b225ac492824f130a17944be86f506ce024a2f2c5bb0ae210041f1844d0bca024c1b384828bcb12ac2f2467385a62584339804d12661f16126896a8ce70b4c4b08121027610744c2824f12d518862df81410b5715742d5448d824204ec20f897d08322604003895b124a0df41b58b93091913ce33984510b720f8c2b186208273001c4ad8121033a04e4279894e82730674003895b024204e409d84190f8a260209ccba9033a05a4003895b009204e449281bd1302116c270848497532ddc0ce81210acd2dde0ce800712b60484008807d0276249420c81bd13011f9e0908247049224cc3f389848fcb0b4c4b0800711861f945c7491b86ce0dac37a897c9187001c4ad81210f9225940a88169128e07c40f78983126211840418197039e20e64b5897f12b62604261831d130225ac271853111991f9e026841d02751f960a887cd92ca1f26121896a8f8b06ec4b5467388a2062222cc45708b20f222c1c19d000e160c4ad45d78b7a175c10f83030956130c25c85351302260c22a84a68c77253c4ad8b8f03ce09ec4bb45e3929e067400385e312b50b4e169862b895e24ca27dc329079112be06c804d01cd0b4e169894f095e04dc4b582670c7112be257841d130a099c4b544af824204ec0088013095e08fc1f88198895f048409d804901be0ad408642d3800e256c09082d3095e13ce0d181a5124a260402487c8895f13ec13582d309e62614130896502d225fc0c0800702a22e3c4a3895b024218ac1f48419083e04e4257823d130225f41b3802106d6027c492462b8852048409d8013005a0124028823d124a25f41f8891b06ce0dac245898089e7048420e84eb0276004c11e42d38302001c4ad819d026e2ea44b2815102d2251c5c7897f08520b4c4c0845107fa130c0c485b10ab2188c315843d16ee13cc31cc50313090b4e0ce800712b607644b5892505a616c42ac85bb099a179618e821e89f70604003895b09f606745d489650bc705440b48947171e25fc21481410b52156c2d9858385a60624492845103b2260227dc4fb1752259227dc181000e256c090815102d2251c5c7897f085205042d4855b0b660b4c4928049027610644c08451034a0622169c0750346061a003c16112ca178c4998ba9000d06462d4803d8c8a16ca003c14f000e25aa01cc1f905a6253a003c039128e00f44a78007130a064401c8007130a1074090801102750646090841d032e116c0c842d3840a080c339403d807205844b2803d12ee0c3c4a38007130a107408d812103f20a8c06b8075035a0b3c0c384e70b9d00f601c803d130225ac169894f035e13ec0248051124a25f41be836b0f8913ee0038985083a00e419cc12102750b4e0038985007a25ac20e8947007204840c8c13b13020484008804900a2065c492897d06fa11841b581c50322260a01ec96b007a00e409082d3129e116c0ca819705620acc5cd42d3800e261420e8039024206b406bc925009204ea01ec16112be00e43e14007928e001c01e816512fd00f64b5852d02c2259428a83ff0bc624cc21485830c7213ec31e855f0bca18ec2ae85d1087a035c4b0803d05a50cce1938051083e0ce2169c03905a6) (ReplayFast.packedGroup 6 0x169c2c280e5074e25f419d83e7082225fc2148199833205040fc894e82bf001c49d8127005a057c4a781a712d5057e4b58007127606fc0e0815f124908ee0df81a7038224944a7815f930201f422d815e828f07e41518189030e0f7400281468333049c003893b0232066c0108083048224c4135805b0289057e0e4819881b701d4049402d92b6036c11d829f04f2049c003893b067a08f40a6815f086225fc4c18403097211b44a782ab12d625dc0d981f5005911b60938007127604640cf81eb08a606242da863f0b3e04bc01d8b71126508f613c8127003608f219ec29f04f2049c1f783f1029a0064030815f126225fc19e894f032e0aac0ce896b12ee07cc266802c867b001c49d811903d2067c03b81870b6a18fc2cf833c8477036c13c812704760fbc138c271029908ee093827904750fce09383ed07e2053400d82408623114c5b9402d805a0c441f0c59d0456087a0f6c12703da07be00c8021029a0fbc12041ed824e07b40a6801b00c2090449883f103d20f820f6c3ed0862066c4c181eb129d036e4ad8127128e036c0f78b8f03e207b4498898312ee020c23082ab0335036e4ad80db0c86166c19ec96b005b001c49d8119036604e44c2833d1302101c096812f167200b41edc0d901cd0cf6003893b0232105411c812b025e2ce4205897d063b0c9c5d34239882a001c49d802d007e00dc4be85e3124904e608c840904ca04b206dc94712b6036c2ea85b10b4e049c003893b023209ac18e8277027e108c1eb83dd085625dc000800500b6260c4988131025e062c2ce894f0c8a118404185bd03360a7c4b58311043e0c0c2558535094d04c600384731275036e4a3895b024e001c49d80db047208f4275898508e6001c49d8409053e0464098894f055625dc4b5831104ca04b42cf863f0ba204e2098c5b10b4e06240c383dd000a050a06dc5b112b6049c003893b02320084009802901aa036c06c893300760f6c236823b07d20fc427284ed09d6261420482690262167c2d0863f0c6618b42c2863d0ab225ac003893b04d2102419e89810a660fcc238433d800e24ec134803b01ca0e9c4be858f06791566003893b033a067c0cc894e88db001c49d846d08e706cc4b5446d853e001c49d8933007604640c4894f055625dc4b58b3906220b3c09543db800e24ec06c8933007616c42d3894712b604641ec83dd028600141ed829f08da253c155897712d62ce40d9831102620b3e2cf863f0ba20b3a236c119033e061a1edc0070042049c11d83e907de11b44c083db02f111b6226845107c3066c4a743db889a066c4a7845313061344225431d800e24ec08c826b04f205044a340d780ea001c49d80370232166c06b818b07b22dba138c01b0471035e06b89470b66156c2d4859b000e24ec01b897704e226042038b6e84e3001c49d8119063a261420a8b6f07ae0504138850312c10c76003893b08122dba06bc59b000e24ec01b80d712c22dbc003893b07f6102431c422f800e24ec081c1190255035e2cd8007127600dc08c812b01ae25fc003893b048a057c4b240d78b36001c49d8037016b100c5b74009809e1bd2003c121000e256c06b80b5129e047418e815102aa25944bf862b001225ac18c810312ee0a8c2c185b10b6615642ad85bb043e087425c84c31306260421881d9124a02e44988061029a09ac2eb4103800e256c18e815112ca25ac18c800902aa25fc06b85cf001218ac18e80b5129e0474090846d0b06258414f827b047208ec00d83ef0299002605a894f000e188431d896108e619cc00380b50c4218ec4b0894f04d6047406b800902060f8411785c30ab20f6c4b541038ce6001c05a86210c762584135862b026e0c740aa897f02a225944a7811d01ae002408181d9124a01d40c685b10b6a15642ae85c90b8a0a6c117851509ca233a081c0070c5e0c740aa80090206138c41d41038ce60c7431081490296001c05a863b129e256c0f489310c5604d409b800902421994349807902062e1a349c0b5000e077c3154673800e256c18e8151063e25922e7c5b10ab216ec2e7462b863a05444b2800712b60c7c3154621863a02d44a7800712b60484310466788aa1212317c31d000e256c0aa84cd12fd040e081802a8c57035c00487c28c4307ac0f489830c3f24c421885d380c205322e7c4cd043d0c764b580b5000e2e3c004895b063a1fda2b9c4cd0879157e08e85a70b62050c002818a898f19142b9448d898e2602236c0b5129e0474239858287b7173c16741398a5a0b4205ac0b501ae002400381210c42251c0aa8139032e116c230807f0c3d04e605a80d7091902d6004800712b6073c0e68925016a020c498862b0172251c0aa897f099a0f6a05ac00712b6073449281cf1302002409c894702aa25fc26180b5126202e41edc4e30d4d02d60908139128e0024003895b12d6073c4c0815512fe130c09b8135039a0fd405a84dd0a62216a05ac061086211845c0814d016a0fe411a83da87eb24944c0832712fa0df41b5866687b70fd4292802b02060ae205ac06117020acc15880b507160f2209cc00712b604e44b2896b0632073c4c080d7001204843398b81053e1f140f689770556258429884c705a2173c2e985590abe170c317869307b60f8423647c5827225944b5800712b60c6400487f68d27046c136822e8ce7))) (q (q (ReplayFast.packedGroup 6 0x14c00c807100f20c3c0c540538076014c188845105a608e4072859b0c8616c40af8127000e24ec08c80770466062c4a3820104f6260c138c43104e1014e22880071276101c169823901ca167c31f862d00a50b4e0af803b00262594003893b02320a7c155894f12d6095c0d380e50b36167c321863f0b6218b41698981080e11440c6807100ee24c416b805386ce014a169c15f0556253c003893b12d6069c14f801312ca095c072859b0c8616c415682af0076046409d82d3030e01c403b831185ae24c2169c15f055e0ab409d82ab129e00ec09382d3003201e4187c931040207ec4c18947086209ec0a642d385ae0b4c49842d7881e027a169c2011306134c244415f85a6001c49d896b034e253c169823f124a00ec0938007127601f44b581c102bd0b56072896a85a725dc01d801312ca001c49d896b04ae0c3c3e142cb88ae04ea11dc007047624ea14dc07d032508e60098965000e24ec12e825f1266261409cc1270bc9035e22a81e08167114c10080770315024e06b814c8077049c05989470126056c4bf80610076253c0ce801312ca001c49d896b04ae035c0a6826b04f625dc187814681af01840098965000e24ec12b80e50b36190c2d883ef029610c44c184530cc2049c003893b0232090414f818d00e202b2049c0b3128e024c01d894f1262035c10089830862088c0ad84a912fe0e3c1ad896b0026259418d8139130214c425f88cc827306740098965000e24ec12b80e50b3e18fc2e8831b047a0b5a06bc03b129e01dc0598947033a004c4b28007127604644b5825701ae09ec072859b0c8616c40c3829f060d0396003893b0232039206bc19d000e24ec08c89770546061c2da85b10c7e190c2cf80d7025a249420381d7130102ce01d894f033a004c4b28007127604e40598931040a08ce02d81fb023208cc0a183d707ba04b419e822e846704642d385a90c8619142cd85b3025a0f641174139800e24ec0ce811912ee09bc4b5825708da190c2cd80e5825a04e40958407130a08e44c040b3816600ec4a78233130606740098965000e24ec08c896b12be095c0a3897f085a03940eb8981080e14c4096827985a6167a072c0071276004c4b2819d12d6095c0a3897f012600ec093892503c200dc20680e50b3a19142e5829b0a26261427583f9003e0094056423380262594003893b033a046422981fd085606640a086430b52166c32285b30316000c072820584ae25aa059c26b061a02c4059818f89422e520a3c1190806145c096829b0b3a19142e540938076253c0ce801312ca001c49d8119089a024c49281d7130225ac2038257031e251c096859b0c86169c2d8814712ee06644c1822f12620814156845c840b0814185422f80ee07ec0c54205894602c20ccc1fd0856157a0a3c26f028d063e0098965000e24ec049892512d6095c0eb8981080e00ec4a7819d023204b44b5844d033a001c49d81190b36190c2d8818f031a0a7c099418f8b3e18fc2e8801312ca001c49d896b04ae075c4c083ed033a049c03b893100c2053413d8977061e0a8c29882d082671134003893b02320634151813312ed024e226803b129e06740098965000e24ec08c803700ea024c4c0845512d6260c12b80e50b36190c2d8818d03160c4414f81fd12ee251c099c27b07e503960ce822e8127001c045803b08d20782029c53108e100ee0e4892512d606740e589810a62001c49d8119080e00dc009896512d6095c099859f0c7e17444af82d68073049c13d824117120fbc00c814c805b046410281408053020c0cb401392d60a7413c894704ee25dc0098233046a09ac0168127000e24ec0498199129e00a40ce823f038224944c0807d0c3900a60cc894f000e2ce44b5829f0052166c2cf86430c7e169c2e88039130a03940e582d48073001c49d811902de25fc2148141028a00e402a81cb0392063c1fa802b00a6106c27f4029800e24ec499803b00510666003893b126600ec4b58119034e11b4321859b0051024e4b5829d04f2251c13b897704d600b4003893b0232024c165819d0396075c4a7892503f211b432180d680530664014446d8b4e16c40a342cb824e0a7413c894704ee0b2c11f861a859725dc01c896b0f761ef416587c081272604003893b053a09ac4b581c108da166c3218279128e169c016810b124a167c31f857501260d9c1b5897d064e013c19b4093800e24ec01b8119012600140a28429005111b64b580071276070420381190216249401b812e881f003c056433d89ce166a11fc007127606fc4b5423d890610542968984846f13cc2cd4199800e02d449d415f8c3a260209dc3730791039601c87ba805305bc4bf401382be049c003893b02320a74135827704f225dc4a38013005203944bf8403085204bc2cd86430b4e05140a0805b03f20814498894f0276260a072c16f005900a60938007127600ec49980d90cbe25ac132898480270a7413c894704ee25dc135815f005a049c003893b0232004c11f865f130a102409683f1000e24ec08c859b0c86169c0b7897f08522e140a0805b03f224c44a780830335004e14e8279128e09dc4bb826b02be001c49d80130052035406c8237126600ec07289850a0a001c49d811907ce0fec207813312fe166c21486430b4e0662072c007127600ec08c84090266166c2d086430c66) (ReplayFast.packedGroup 6 0x6661aa81990751161604a858488af16542fe84568b13010404f801900dd0d9622e838b06c916161af83788a0f03ac14880f4869f0cfc1c14175869e05d41b6450186b60e321f4c50707d214022c1c359070516061de83828aff04cc078441f80a2107c19c457982660dca239c4110669115e1e88472881704945bc423184ce115a01fc40b007d08be08d822e82270f54089413f823604fa08fc11f0461050e08d81428283046c0a0418b823a062a0c3c11d030d063608e818c831304740c4432f86460cba198c323066104b608c812c87070f441c143ad874a0eb21d4c3a50751045e1ea8116821f0f54087411587aa045229cc3d30a710e261e88388870f0f441c3438587a20e122b6c63f0ad915ce32285e08adf19142ce45698c6e17da2b3c6370afd13fe32084fe8a2b191c28a45618c8e17d21e0c6490781157e2ec86348abb1764314455b8bb2179a1a0c6190681156630c85788a6718642b745218c6616121e0c6150781145630b83c0876f18441db45038c260eda27fc60f076d0d062f48340801b158400644e58852051608d8144816704740594029824a00a203fc12500fd12ee0928b96883b107428144a3824a2e0219ac32706690cee193833a832704940c9436586520d9219bc327066d066e092819a832b04940ca4197824a065a24ec007127512360098960890f049c5b8430f87aa2e341ad80a1071a0454250830f0fbd120e07a80e90eb511ce08783bd070511c600d80e688db0d6c1bd427581d609d20a6c0e10299115e1308269150d108e1678592881f0cfc1b7835102eb05d42fa411187aa03a408843f5847203d21f9c6410bdd0f862ed832087570b5c2f54373874a0eaa0a6c4f502990c6616b857a86230cfc3ea430f86021ef2079c0e901e50c162ef8580860708e42be42d78c9217e216ac1250c390b4e11c85dc85a30d6c1e442cf8c8e1732156c041013d0a8e324860d076d0a6e32582718c6e17fa120c06701e908fe03380f0847b177c2cc423b8c82171a11cc6410b1508ae290851f07f108a62068484843b2dec07941ef81d207ba102c499093a0fe20a6c3a5029907d607a825901e100ee182803a83df0f5416f80fb022107b61aa81998c0a05d632385ec82bf1904303414d875a03cc099c6050c8e1622098c42d0a7904be05280d08257164432485da807f00fc09740e5853203d2049c1e9145101fe03e856680e301ac2d386430ad1014e23084a68077148c29f4039833a1212009c013000e00e40ba803b047204ac16a859d0c8a18942cd86430b6200e44ad8013024e001c49d811900a625dc13d81ed07e601c403f819b1262253c03b80b30316260c1ec83dd08a210c44c0809302fe12a4206838f06b6120a03fc0e502fd014e4b58053129e00e44ad803b00fe09ac0f6823902560b542cd86430b62004c093800712760464151818702fe01dc0728930825700e4098895a80ff004c4b2803912b60c5401d8239000e24ec029894f033e079c16a859d0c8a16f410f807f0976260a03fc01312ca001c49d803912b6014c4a781e7062a067c01d823905aa167432285bd043e1234218803912b6014c4a781e70026259418a80071276067c01d823905aa167432285bd043e12ac2cd86430baa1154253853506060a8c4b540538026259401c895b062a00ec11c80071276014c099893100fe01f449281b501720b54095821c80ff00ec11c803912b6049c0c98b810336067422d807e826700ec11c803912b6049c0418b9703262e040ce807f80fe0f8416a412b84561672029c03b0072256c09381f503e608a201dc01312ca001c49d803912b60a7c01d8977062a25ac12b81b3059e014a016c26f085600b2072c42f0ba5014e0098965000e24ec12b80e480770a7c0098965000e24ec01c895b02320aac15782ad129e25ac0cf825701ca166c32185b10076260c0f58453031100ee0098965000e24ec4b582570072256c4a7819f063203942cf863f0ba20b442ce86450c4a166c32185b100a611341ec83dd08a22604049823d007604ec0ed40938026259425584d112fe145c21e40538072256c003893b129e067c0938119031a062403b8b8f0c76187a01dc01312ca00e44ad844d07b20f742288981090a1054206898512fe14542b9403980262594003893b040a001c49d8053124a00dc0af803b023200e414f82ab047e253c09580750b36190c2d8818d08a2114c4c081ef130500e6093896b047603942cd86430b3a191431285a70072253c04989830266135401d8224826704cc009800702f504ce093896b047603942cd86430b3a191431285a70072253c049898302be09ec138409382be16c40098965024e001c49d811908a606640598947126209ec0ad8061029a25fc21184030a2e12d421e403982be00ec0938007127604640c981950042020c1f88461048200e4498898304d6251c103805b027d021e04383c880a7049c1698053047625aa029c12700760b4c14d894f12d6014c4c082d3047203942cd864302be049c09982d71306114c0cc894704f6018404942d7807607be26982248267014c4c082d3047203942cd86430b62057c01d8127000e24ec08c893100ee08cc4a3827b026602cc4c1843109a60534254801b04820e3c1f48373090d01c609381ee80a70b4c11c80e50b36190c2d8815f024e001c49d811908a2)) (q (ReplayFast.packedGroup 6 0xa5c0a649658202197a4b0c04f0b3d25362af85ae928f03b4172811485cf0bb41734941867e0e5c1a84485882e121249dc3070a7d206e17a881a92670c0440743ed87da1212087c0e916fa043a2cec59d06f1246e45d80d0919f209c05286a091870844068488785e6164243ac5ab0c71201617482e510091c4623f809d06f5169e2d385da8c930a3c14a82990e210bfe17f864890cb0cb41e583a8906f02941ac883690c7073404f483b833a01ea41cc41706691c2605180a50e1120de08a832b106d14561cc836e876302941ac83cf07aa03ec16f851d02260ebc2c983b10a2920de1cc83828b630e841ac85b0906b0a5c14888348ffb15ec06843af87aa0d6405283990f86043c1d785150b251f9e5cd840a8fcb103422547df89461f5407f83c8878f0f1c08647dd964a098c54746298c522a1c5878251149d1f6e1968a128fb301e419cc05d01590c0e18180d0809b013419c47d780f202b23eac08903351f4e090812503b51f4608085230575052613f812302911f3e05283828f9b03a42d9433988320ce204fc07d013d032e2b380ca82930524015405f80be05fa088c2f502211ac643a80670d611f2e23b83f880bf017c03745cd81d217323e4c52317360aea154c18305511f1e1488297106d0b9e17282df10c90b6e17382db0f091f16007801101591f0e1ac80a5021e0cac1c1414d87960532072c2df01d204445bd80e48f83111c224822a8f7b29ec2388ac88f77288c4ff81a71415048e093812304fd1df652a8b37074e2cfa16dc2df05b51de61d283cb0a290dce1e5837285b70b6c170877c8c5f020c0c945cf84c218ba238c19f08e10bbe07685ce823314d4177403f823200fa3adc3c906cb02141b245d780ce175a37fcaeb160a06845a546938d261bfc12d826515151bfe5908b5904be2a5a349cb35154e095c5ac46138336076a259cb65160612cc5b346118c261842094c1290c0e070430742b185620f22348c6910d262a341258b228d2709141218a988d232a0c5888257163119ce04182a68ccb003c00c809e8bc7012c20b85e28cc3029c3d345e180fa178232fc127024a0af208dc11b1299192e03e8192822303ec08842f185e21e52324c2f910c5191e18088868c8b204c052869a88df113c23746439036151440b421f8972087a173c2ed05ce0b843bc464180b218e2178c2f1110d18fe02c8144825b08dc096463d80b6081c31c463b83fa18e621581428c6f19fc0c880b28c6b020c25146338aba16ba318c037020518be12c825d153518b60198b6e8053116c0e580288c5700dc5b745df88a607ac11085df031508b6110822d012118a63148a4904c629fa314c24d049628e2313c49f07191886023833a8b870e642e1461f813a043230ec9bf14ea070c57b461b94fa06fc4e446198c322b7c54a819f15e9186630c81a1036629ba30cca79034e2b1a30bc617152a276c0da8af48c2f185c4e181b31345185e0df81b914f1185628889408c27184c54981a913b1184e0d681a71341184656e89b5037e29b2303c6110c0e26c40d5899c8c0f06c4303461193ba2a5c0d48ae08c1f183c0d681bf14e1183e4dc81a7134918360d88b4a8c172a4c4ec81b515e5181e0e18a68884f11840ca434193c214444ed4325864a109c1a08627087d18161f384a88bff040408643b98b2e09c42ca83d5014a0cfc27f83b9070517e61f6844a8bef10fc2ae85a48beb0f0c1bb45ef887e01ac2f6c5330c4d17ae1ac838486230f4419f83108b1f0cfc2c745e98eba15d22f3c1db0976078a17ec2fd0bd2179c56081bf135917a60cf81b5036626c22f3c1a7035226fa17ec2fd14ea26640d68a6485fb0bf44cb81b914d117960cf81b703662b82238c1a703562bda17ec1a303422672179c00f08e10bbe17782f305fe1d92177c2fb05de0bf43c2402180220084073421d81d20874088458f80ce163a0f6c39f03d909e613c812c86e70cb41b945e183a20b522efc03d0b79171608085c48bbb08d4282455b802201ba006c55b00191766041802a8baf085406842a788c2065a0fac45b0c6103d607881f501ea091c15345d580fa065a2e9c3010b99174610a80a301a1173e17d85cd814604522e5c22b0a79172617a81128b8f012419c45c58a460ae20bbc0a502ee0e122e1c0a5019916ce052810e8b3303ec2cc42cb86ba0de41bb810905950f8e20b83e28b6302941a745a78f62044a20dc41b06690f061ac83c08b3f106c19d459d8676105c1bd44ef846a13ba0bbc3bd021d017e02f817683db0cb41e581ed06e5166617c81108b1f03a405280f10aff08e422b450f80f2027a27bc33f014a115c1f98352875b03842bf83cd01c213dc1d64483876603d20a5c14b08650ede023806e86ab017403743438a7e14f416c848f022a0e14195c2710b2d04ce1bb804b067503de09980f680f701ec04f4311876e17c41a9430f86c2126c1c641998fba1a4437f87db0fa2019c18787d307420f3c3eb84f1065a06641d485170c1613e4241430f8dfe1a443e880670b1e1f6c3ad80e907aa1f742a287df06aa1f5c1d283cd09e20c3c3e5803b0f9e147407d810f0b2616542cb84450a2a08e42b383a906ae03d4195850f06f213fc045834301990c3e07483d50a16141c2c387b105460c3c1884591808601ba2c7c7dd0fb215443ed458b80820de21aac0a30f79) (ReplayFast.packedGroup 6 0x8940ce815b0162072c0e4865b0faa0e2c155800b157225bc5908b57162e00cc215824504da040c11b863e8017101c2b284f90016166c1b484f30cd915964d5892313be27344e5842b0c1d002e203803709f2166c2d185a509e6159420285630cda02cc4b88abb16462c6434880c500160242336cb4d156e2c744b58b15085609b431f465b8cda0e320c0c16502e208940ad80b114c624e4549865b133a03140c08a6903962a5c1b4866d15262a6428084b10da519b61c5865d856218d20c0c99d033a060403a8659153210b45ce465b82ca08940eb8a97039229a4058815b14c605c449c8a9302de2a1c04e810b021228ec22e80ef06ca2a640fe84b10e1511761c6842d0792117429d84a68cb3114c0fe86410322062a158c2b30561189601780c500d513c646780a30c490806278886480ef080403b432981921b2a0fac1cf03e9005e194801688cb0224232465788c21f7a32ac1050f91005e546801685ff0bb417f465381f6172408fc2f5023d14962a58557109113be29284ee8a7314e4328c1e30331193e077806c8c9b2a242888a8e8b1f1e4c3c684f10f2113de1cd858e864f2b7456281b314d9007e1468240802f19343378025003e194c0578655002e007c03783270ca2193c32d839b00ce03a405286e309ed194614c85530ca215fc32e46558caa154c32b46538cee19342a986788c9b193433a866f0ca619b41cd83bb0cb119f607d80e90f8511be07d87cc82530664094846e84cb187433e826504a519f630e825b04a50ebe07483ae8cf717cc301836d0a560ea22f8c5f1128119be337867b0aa619f23b0c0a510511d7e4cd89af0356274a381c0e910f511664ea851713e10eae23e87ca8453116411441e78fe607e40f38aaa87070cfc196835912820eac1c1470180ce1c022d9c2270a1609ca1ddc06701d213dc28b857e87730ee427f83bb0b651c0614987f08d2b0a4c07080f283331a543f781988d2f0cfc4cb469583321fb40c787e90d2e1a5438087e10736019c3af80a50afe05dc18f87fc8e0306643f685530fc61a5c14c818f0fd215fc3b0469783321c042a987028d2b066434a85530d2d15fe052839b067e03a42bf8240822f03a405187f5022d07ce48081e903e62ba2480ca2b03ce282243dc06709ed21e655a8a1d03f62b4a435c50b128e03b41dc47f591760ed23f9caef03ca2aca1c3c067067e029c1cd80d106320e1a169c28d05a60902207c32d081d1fc607080f68b4f169c19047eb81f6043a3f4c7eb0aa61fa23f7c7ef0a9215343f847ef8fe6154c3fa475f8ebe154c3b047ed8fda1fbc2ab87f08fdb154c2aa87ec86230f441cd806706210c0e033830304811cfe1c680b0887b10a402d81fb087915f60ce822488470674211441f833a107a211c4130b8d0e9e1b583a70e7d0f7e2a9890085a70b4c19043b380ce0e6c06642a987461744051857b0afa1ec41f983b3022907be19f839b070d04ae190812b03dd0876070821c828b21ec435855310f1047e21182a88017002c002826d023e0f7c0a246338856114c0fe89a4845f13cc273867f07ba08ba21ec1430c6610f24cbc2ed01d220da3eeca2f0dc724c41a58a2c8dc30bf40ed81988d8320ac10886e48c1f09b428143ed87ca0fb2303c10105661f9a2b9c03b077e109c29e447188e20a245a484ad169511c65a68b5309822d5a220c4410bca11c4560444194ea2a5c0d28a6887ff145c1ff4231947208c43ee426584ca29fa127c24f0c39094e129824904be2a02129ca8704a62c3a1ffc51316a90cc601883ff06960e9c19885730881140e019863f046e2dba27cc407038618aa188c33f0622140c28b84f904810b8e17186c08553147416382a885c71b8c2a986e084d30b8c190812b1331098e23d83f884a3104419d40e38016038a126c24d04a2098c132824b14990936134824d15360954540424d849a099c5424269946e28ec1278a3c84c70944525825314b90946134826304a22c6a237c6070c1e07140d78996816712c4237407780ee02cc05585590b6d16e62d785b9134b050c002818a933302a4388c0ed0229172e25085ca81ef03dc1b946cb899e0d34365464986b61c422ebc057005e02dc03545398bae14e21d9c3b306a5187630e8a851636095c589461d8c3a2a6c1228b248c3b090c1258a8e8baf175c30e81b3036a277230ec5d7138a06fc30e45d78382070c0db89be8a7314e42eb8999038a18722ebc1bb162114e653d89a503722a5a231c649050d0efe2318194876b0e8c2eb429b822a044c1d983b5077a0efc1c4829b0a712dc6291853c830f01dc0c34a4f8556128a51cca4f14a6099451c446588ca065a5b3c0fb05be044a59cc2f905be2302505c2d70f62282a0bbc0a50f620b5c2c082d90a82123c0bb42e7803a008c05642db85ce0b6a1b2c3c506c91f5623287d487730e6c1dc440f872e103a242c48506f12cde05280a31049200e17282e91005187e080861e962306f44ce49919322030c50a4a8381522a0a546c01f004a02b41c7458185ae1ec4052811502260ecc2c0483581d20452145c8350e260a2c38d48638092218a541c2e9022929e610880a31421295623f837a9493085c0674a1386b60e42312c0a90dbd15ce2b98624941702940bbc17707660e1a2e4c0fb0b91272627a8864930b189c4c1c5270791172605185c8829b)))) (q (q (q (ReplayFast.packedGroup 6 0x38e0cc844101c609540d081bb14e1095653d81af14c9038e22085e503821ef2040c1990102095413081a301c5098612a8ae1037226e212ac1bb037a06944d842498492290c56b8255159909261248a47048e2b3a124c261049229020c8c04b04a1061e10480c9017a26420a4c1f9030e06440a441978aa61e92082c19708ca065408283c885671d7c0d881c314cd0abe1f9823909060d4213fc27f05d60bb43b4427f90420ba43ce427d84fa155c2a8881884fb205c2aa882e84cb25cc295896e840b147c102854084bf22cc2a888b084a70a5c07084f514a50546141815104f9093e17482dd0f05076e0ed823185fa066210ec485091105460a8824c82670d6c099846c8017153400541cf839e0662101c04707c507b62018429087d023e002808e831b07c4320418183b606620a6c4550951052602d8203027d048e215863d022b253424b41138702041e31e85ad0ab202aa071c1a113b9020604080e3135a06bc4df40e3838a06c45604081938a2b240d68af680f71094019834d0bee2dba029c8bb0ba1009600589150aaa2462005c5490a9e244a004c2d90142009400487910d8a1cd446288a701d204542ca8239047e03844224009804a1f14058820905b20284004818f172a0e2c29d83c901f204242ce800b0226164c22280530e561cc439689c90e25014e08985970ace03a403d805305c61a9414b821c80a7019c029407b913e228c0a6883e80a7043c06882970fee20fc1da805280171bcc343878d0f0e1e3c3b8878900ce10ec07081ec8013009403d830d0616009400b8009016202042a286c710321cdc45480e90ba6165411c8241050a002a040c8c90e721b2446a88ab01d2019c1d6884880f71e542a28792804b02c403d8b95016201ec25082250a760e2c00b80090f7e1f1410482d90142039c040833917560f2407c8109020216741838337004a05ec0a4841d03aa038c0838123000e2d9455f818d16d6298428b84290661048e007831b05260a544b78b4506921cea083c107001e131414982950e9d041e0c6800f06360a4c5a78a57074e2762071c0e3020e2cb44a28b30820f003c262810681c7259c5978b350c2a2cca012c20905b20a140718107004a014c425877303021a9a083c123020e238410e879682471bdc39182bf0b4d041e08382e3112a1eac03387ea820f087434487010f3d038e2ab810701c6238c3cc821d0e75038e07182bf0b4e1be43d0868b0e021eb2071c0e30e4a225c380888c820f009441e877512a61faa03dc017001202c4185830d020e002e09181010f7e1f1407383e909de002c04083c905a21d6c5d58361066e10cc1fc810d00f6075c0e9842080171f14157827f00162eaa06bc0d711dd0636595831b168106261ef88fe830303a41814107861a09dc3df87c501ce0fa40b0824d01fb03f442f854910b903f62a6855310c1035e2a988f080371ba42a486ea8013002426a80b109ae006a059c2310166173c51d825f14b90216454832d118d00f601e82530c39008e2a9888e8037111c22483e90036005c01180ad071a00741b080d68047008c04180850a4e119c06bc5cb07f213bc186405390a2212c1d086a6801f003c42c885d0aaa2112007c00f108e1544421400f8aae154c42d40098162003c004801b972a0c2a004c009020e05bc3e28053061a035c04182b3055602b427d801b0291035e007800901620e3408387c507860f6c15e40538162003c5ca403d849e0992007c009020e042c0b2822501620e2c2168b91094e014c06b400982de08940ad87c50162002c0048307061609fc5ca8a4f071610b40078b9c801300240b2816f044a10d405882d9020217fc22e81c907860e2c15e8b71173200f4059c2310b9e095c12d8a3c807b00f43ff89530d52213442c82a90ee900f64ab852510b5009638a87130aae1c5a005c0190046009403c80fc801302cc01e829f06160024216853b0792002c0b2822502121f940f0403d807a123c059c0090e7d00f600480b1001e02cc183826b001606040b28171044a06740ad81e1081a00f4216844a81c71ad435985550d7100f657189711576277c03a803d0b5218fc1eb83dd0c5a0cf40c640b3801202c4080845c801f042422e4009801606040b2816f02e208940ce815b01620f0c1ad8363071602b40078055001211a420381e10216024414f80b315c625c45918a5b08a200cc316825d01de166c2d084e70a42038c0c640b3889e02cc4a1894b031207f443a85b48167113c20380330c5a166c2d085a30b4a13cc27385210a66158c1b4863315a22b7452280b301de193c1d0806886d300cc5548ab1147e063412e80ef01c500260b2816f02e208940048237853e024629e830a8013067400481d715c22ae44b78b5708a607f40c481910c8100260ce81e109f20da4004856b0122250c31d894a812302444d589b103fa1902048c09115ba18941a483e315b50246019845300ea063432c85b50b6e2adc558875d080a0314318823701210da65a68ae312e2277c03a803d0ad618941a48368807b15bc01e862d07b2063227cc5a90ade00fc004836987c62d1a004c03d0012250c4a58453031100262b7803f007a00cc316810307b21024004818d031201d44d5400995ca2b6c0048ad104ba29120c4c1fd031108de31280c5073e01a414986c2801706040b2816f02e2) (ReplayFast.packedGroup 6 0x840c943bb814a0eec3e643f581d220d43418595063e0fd21f2c3e50c09176600b81250bb1191e0df8a6e8c0f028c34145c5868e25e20fdcac3155a07ec50842599652297c12c8b3e8b1b16343b2880d05da201a2c6c58d05d2191a2c6c78505d61dfa264c2df05ba1dba260c5230202171430382bc8197032c2c644b184121a2425944a1896220b425085e4896312c434687b3014e19da258c0a309e21284373446388c62c0c58484b11615118e23184c1096e2c32231c463160912ce25984bd09922db2344c4b9099e2da2342c685017203044e746859436031c4c64407835e27da1aec35d131207144ff435d838206fc4c942b586ba0dea122c465056a0f220f1c40703c5090e314824504b2090c51b41e583ca2812341c91b1069014e02982ee847f2dec11f467d8a62261a33cc0a5077106f60de8af28cef12843d34463895a2c1a046c399011909d61488274850f118c143424584ae091233ac493070d0be621884e085c30b8417c4269851a09a2188c0eb0a160c4208fc0fb023e04422fcc5f9115104ae16f812a8bf31b1c2fc87368cdf1b542a986d68be7154c3a045798aa61e8a1efc3df0be50db6239883909c50a8e1ac833f072e0a8c2f9836c811b02942c0857b0119115e16b87ce811b023452440e18796038419685790d290ee619f83d501da142c1dc84568cdb0294435465b8e6e195e2a287388c9f213c19e88568c8b1ce439a85450e6d18fe39e85530e7518f637c85530df510d61f787570aa61d621f7c54d08690b6e25582db12ae151c46942db87de2352169c0e905ca0b4a0cbc1970f4d046616d81188bf3234445f833d0f25162e10a8491070d152e2a8888089131ccc237c7350aa21cda1f7c8d10a9623321dbc3b70b1504be23788bb025d0e761768488825f0e7409742ff81f621f214bc2970e650a2e3e38732850f0a2c143429791960a5c42142f985f20bdc3b342f187ce17e208cc11905e221c208cc2ff023109561f782548c771e64033868a823304643bd42758a1609d2112c3a300ce08944ad445d8a92236a1afc45d0d05025e1af809714a9103e1e5840e8c730304063891e8c6703144c5463185d22dfa316c8ef074223fa315c8ef12160e6c37546258d8a229c1d088b28c3b18744ca80c51465187605f80b713d917be2f7861c8ab7040415d42ad8ab6248a0e8c1d1055916d629d85b48c3b2d244b5834b1681156e4a581a91271068e0d189d8803300642ad42ad80fa0ab20efc1df12aa009e4df80c515e5005600a802701cd186e54a89db03522b7a30aca9115b206a44eb45cb80c21f5a0bfc17f12aa172c579460d95ba18344ec461383f212fe0048b3c896b12d425f8b568c1f2adc56e81fd169917de28b843c8bdf17bc5a1834d12d117be1a3834912d906ae49c896f0356252a123c2451502091c51d4245848a097452545d58baa2d2a2f6ca23131e070c4fe45e98386275a2f2c4f10ed907864fe81ab140d04a60f081288baf2d2c54981c313b1175656e81ab152512a6230842d0951173e2b2801b8036154c2a686ec8b9702fc50741df8b4a077a2e0c6c50aa21b1a0cac19d032916de40a8553105916d615886568b4f073403f45a58192030c4ec45658d921b1c2a286c482ff15944b580c1125d017e02f817e80172e9400580250aa6245a2d1c0831755077e49180c7000d02060ef80808b4316ac2b5458389ce18ca2b5c1f10c71027604e81988acb032405e8a20822b10ac08a86408ac704241e44559821629622a0c0bd0441036e0d480da8a7f11840e440ab80ae02fc055452781b617a431540db806e036a0e4c1c90ba910fe2eb85ed087d14960e38083081514860e3867289f709bc27244f98f0e24cc455419b8336191405180a90d7d066e343878b014e1d9a043c45b0faa021c0cd44f5939a2a1c0d48ad080bf010402f44cd952e091458b44c59532277c0d48ae2892f028c3b0449580ce25fa09bc1370331050e2298059085607f40a1894d0929120e008848289130bac1708764890b155c373448386be16720eec1dd03310dde131837688ff154c34644498892165a05ac033016911d61cc867c88cf0e6c381445d8aa61a12228c72905be1bf2091c381040e048a224c271069d110659b876b014e1e9221ac5490ea90d3e1ac834e8843123c26f441d8de20b74377434f872e0d3a203c4790c2510161be83f188fe06621c1c39707050f061e883c08447088c0cc43ef8aee0df21efc33f072e0b5c2c143dd8aaa1b921ebc5550dd1084e360821304361a7a0eec22307ad038e0ee80e287b70fbc1f884a887af11f422484e281a3019c1cd80d08777165c2b380cc85730f0c1e282b8876b0e8c03380a50e0612d41a9c3a3067e07bc2fe860107e60c141a984cd01a10eb625b8af4874f138c1bb819106f50816102853e86d30f0c1bc426388ea098a193c327115d0cf61cd83ba864f23e42a988fa85670acc1938a95038a268a193c1c10386276a159c9ef154606fc5a841e9824e048412641e583ca28340fd8aaa83cb07940f48a0084ab0acc56a875f03522a2a0dac255064e06cc0da89e0864f186c57d4255953629f40dc89a8833f0c9c12a81a7033d095612a8a9286730d2c02c84290bdd0cc64aa81a712910c1e56389c3035a2bd2181c1a303722b7a130c5590b81095619381a114ed067e56e819f15e5)) (q (ReplayFast.packedGroup 6 0x1ed4476882f12120ba4033839b0d0501360c7800d002e1104058819900c60b3416a8a21140e0134412839b1039013610b8183009a23743cc8889007609a4439404d873622443d2803b05a621da00bc063001a063c0cc804d0412005c34f86e90dba1a2c08f82cd0d6e00ec13486ae802f01340c7800d0332018c2558017012e14f4247849909a6041409485530ac61b3c34686df0d4212841ab80e9067e2a0c1958388812f082429183d9012e154c12786a0812f0a6419085db0f6211fc41a855309e1005e02681210aee053c0b280970786147c2fa801709a610ca04bc00d033215dc2c2840b009a0584031829905c614f41f484d304aa042c2a982530d5501360cc80970a7a1264082809b009a10641fe404d8332025c29e8499020a026c2bb85c70099026e00a819905fa038c084813a812f0f0c1d3847b002a0dea031c00d06be0664031800d031e02c404a85530df61cf43a4866d07361c7c510803b07b1025622f87090ddd018e006818f0e8e1cec3aa839b03321be416680a501622882006c00d0e6a00343628199001a229c0c788bd07361e4403180a502ee28842bd80d103720eca006c00d031e1a04397872b0e6e066437980a507360ee42ba86530e0d00360c7800d03321e1c34387930f1a1e2c1d2806303360e6c5108311058e15c2031c18f016100360c780970c0e0664006809b01aa025403140d5890603542ce804f021a0f1c080893a81ab0f0c1b883eb0a79026e0068199031e025c303858500c60df41bc83c30a7a134c23286e080c7026c084810b002a142c14880e90162066c27382fb106a165411c823b0a0e09cc13a8065044e04f406e8063005500360cc818f012e181c1488367024215dc2c282cb009a026c084810b03ca053c0b281c902c2058c058819b09ce018c43c892d140a286c5008a1913ea00ac018834d023a061402c832308020cbc06a800c83cb048409d84df09c6169c0b481550162066c0f284e6827711ec09d837b840a141429d84e0809b0df41bc83c5009a04320ccc09d07e2101411185770ca1025e0c785f900760dec04e8097080a088c2bb81988c0f219c434833d0d590dee0c78573007602c40cd837b140e139c0c1887f0d660cf443e44e790261a6c19e880e880b0274202442f8aa61aa217cc42f05f10f661bd85f905821e0c35c889d0e4e224c19e888a86f70b34163887f11061dfc359887d067a1c8216ac07d08ca0dec24182d484cb0994296867c86db22dc1d088aa864f0c9c1d088a285d722d41d088a8854f07044d441dd8d0a26f450680bb15e1062623282a70719061e2a288aa826b0f6400381870269020e0c48083081619240ee836506da0bac2f084de85d707743ea818901060baa1b6c1890106102c11142eb85d602b20eec1890106102c092838d0c6a04040ee85d685d70bcc2ff4189831211941c7413589ce24aa04cc099026a19420c4cb8d031e1ad434885cf086a088c1b681890c0e0bac2a48a790f69181e0c482110c5a18e43034189842215342a9869503111ad635a854d0aa620ca35ac82f0a9220c2353c76f0a8a1db2348c18f086a0b640c78b8d0b9e0844111836d0c0e15342a487b511da23f4348890e8c0f08440c486950aa623bc3db862d00ce181a34ac7b911e22444348c0a30fb5130e3488b0487b3130c1ec4691838229da344c35b08f6175a31cc31315e518ce4f581bb1381063603c8061005501c602c80710319061e3198187000d18ce0c3863886ef10b41bb422584320d6c11283b78c660edc037463380ba2e322bac71b00761c822b8c77b00761dfa273c0c101762482261c0bf09850f664c880c90c65062e15f858c81272b9c04984b281b700dc03a80db0aea15c43ae84e716de0f640c546778066040a261c187132202dc4e044c1883200e2259cafd155e07e456244b188321302231c4630962130c259433988020ce2333c1010bad067639987510aa61d3a03ec19d00f90fae0ce83ea8043067401044c1833a199a122c19d0981078e0ce82448333078c0cc45e78bce0662287c19d0a1d0fb60ce83ec844b06741124097812e0662332c19d0cc90b560ce82d4820b0674082464b833a192a10ec19d043908a60ce822887570eac0cc45c7833a171a2b9c19d0ae50efe0ce83be8c9319240cc462f833a18ba232c19d08c9187e30f81988ce706743f3404d833a013204fc19d013d109e0ce84268cd7067433942a7833a0a9a2c4c19d0b1101fe0ce807e88f311e40cc41d983b206620eac1d5033104d609a8198839b07340cc41d383a606620ebc1d70331026604c8198838f071c0cc41cb839606620c9c19d032511de23b81988917067424544818902066223ec47d0331102e0ce840a8cd327cc28889ee8b0719a42c18b088cd306840dd8aec8cc72d8c57481af1675160e0d78ac688c313cc2c1407d80fa102a0dbcb4b152606dc579437788c20fe200bc01706ed098e00b8262840b005c10243ab802e0eaa302c0171305175e00b89848a0b005c3e0422b802e08aa27cc017170d0fe600b83f88057005c01541e98bae07a40e081c513410fde0d0893487d70a9c09442bf85c2206c3ca427f84fe13e2123ca73037e26ea0f4caa1037e27aa00ac1e9002a19ac2a9866883d3198c00ac3f707d6141400a81e882570a4c15f812a8487090c1234231824a04843e982308043) (ReplayFast.packedGroup 6 0x342c4826500fa003433287d702de136429f81e1012202fc0c785ce807b00f4010409183c20b4c0cd407d804201f4071403d80fa085a010c0910a7204a4010816f027a00f2010c129038605f401081e50122003415981950352102c32a85110032173c13f829101ba019c041826505d607a20e1c4650cd61cfa0cac02103ca0654094853908ca02840e1816d003205d41f5839501b9065629881c50626065446841c38042024409481c3032a278406e852b010623420e1c1c3153624e429580b7081619541314021804204a20cac2b3068214441538668824b190c40c40918252109c1df80910a7204a40ca83e70c5e05f409281e5040a173c2c682bf05c2020c05342d783360b5611382d38aa60372166c235053900ae02080790055078e57983ad15f104be033812e8073116c01c41af8c1a078c0e281af13690b2612982110e1d0816102857c856f0adc1648976800f0adc00382c996b60d2c5af42b7856e25d41a68b5c856f0d242e242b1958a06bc57942a3958a06b44e0418d831a0c0c18342918eae1be4180870c85071074379400f81fa003a126c7070e420bdc39c41bb8376093403381bf0db1093639683ef0e8906ee46c845d113d00962558671004a0b6a0c0c2d90a85021e0c080870a7106160c28614836f06dc26181bb03662a82121c24d13810836024850e8357090c07e41a7835608340e081a712a109d645680a50f1109ce44f8399114108ee55c8ae1144610f45a841e5847607940e281c1133d07962f48a90830f061c27a41b184e607940d881c515a107964d781af03c909ce56a89d3035a2c82134c5530a95025604a82528487090c314423f81d208fc41a4263837e1bb212ac68d0aa61a2a129c35f0d010946006819c8057017401541df879e19ea0dfc5350b9d061e0c381ad03bd06161288a6b037e0612128c615035a0612127c24f137506364db818d13b5093e4e381a113bd061630a89b3034e267a0bac18502ea06fc32685130a2e2a92126caf3037e29da01ec03d01f9068e56e81a315e5091e2628247035a069c4d3420f833e132c30c406380c606cc1074245849a03f2107c3f7126d082e105820f0d8502ce05980fc830f061c4e6423b953e27940df8b3c844f025c278868c83cb2c840d889cc83c31eec0f081c103c9085e2ea8217035e0704536421795d6069c550420d926a06bc49e41e5880e1eea0f1c9eb035a2baa0ccc199136e07145764199835e06b44f741838c36060c0d6819883bf299c4d781bf15a106a655389f3037e2d62053c4970f52029c3b74199834e268a010c465056200820bac17513e2144c4e841758a221162061c1750a1a030a0c6c1a11385061e4d781a7133506161ff8b1f0a222c920c1c647136d05f61ae85ec81fb05f407e8845030621043b88713067a20fa0c1c0fd031e21244228545108d05f635280fd81fa063c0be81830aa61c5a0c1c18f02fa060c2a987748307063c0be800d085e060c42a8853109a0ec42bf883d00760a1a0c1c18f0aa605f638c86ab0eee193c42e40ff8d321d8c3fb8705001e035440087f9031e1fec19e87fe8043064c07f864b0042043206dc1a901b505de0d48526827b0adc0f1413b873619e201ac0350671049e0928376823b049c27583f881870f4415140bd87320cb408e80c3017a0f7c1b741338c1217c430485690c060b5c19683cb0a2a02dc1a740a98152047e224883481ab047c1f782ed0a9a152400686e911da23f403383a10d2e0fd406a8908823f15242a687b4823b0e0c05c840e81ab028c06a40dd88821b7434580a90d3d03560c786b4802f019c4be400d802e00342e740cb8a8a229a031c331126d0156024804503bd005e00b800d009b10d43224017802e0d6c1bf800d0956037403183d501d214045c687c505ce1efc0cc80a10cd616740c6808b0fae042c084856300aa03545c183a7026609442cf8577041200241fd817b050a032c13f88350cc61654192804d0a22143448e84fe8197019c065824081ab03a41ad862709a613442f182630d1205f427684e906160a141418119106a165411c824101aa013602688ec81ab03542a2811d0efa239a08ec2cd030d018e00b800d00c618ec033879b0a8a1e72031c0dd06b600342808b8d0f8a0b9c3df81990cd616740c68109023a2e0c2cf826500c504762698689061624fc353876a81bb0d6c1db406380c61ed206ac8f10a9a22a2031c7b90a9a1e4a00bc01700c617e204dc76d104e207c19e870e80c7003400b80630a9a1d544178909092608441c388ec812f026c2f240638f72243448c8759067a23c200bc0b1001a066400b8441009a018c16688d3117a205c10686750e69018e510862b0736152445e404d914e15244774017833200342a9865705aa154c058800d03360134106801700ce061a026c4e70ecd005e00b85450a2e23043ca84671155005e00b804d125628345018167034e27e2026c04d140a24b40d3816313f501360b0816d124e069c4944017941e24bc0b68a16801b063c0068063002e06640268553012e1db440f833d104d025e04d809701aa18c43cd839b0f4d035614c821700ce1e6c07482e9106a16543d8823b0bb60c841ec803b048a16cc3584097853202c410b8a21012e0b24033884e813713c43304097943628540b68930809b003400b8199042e063c0318441009a))) (q (q (ReplayFast.packedGroup 6 0x2c41138031141e001449782110592019c40f402d8036063c0068001016203740018031125e00cc033870d0eaa00b43a04033903a23b446b802d842211ac0164031805e283c26d831f02e6285a017c0190446058c2c4840b0251000e06e80028037063c00680b100360374017800384a61b3436a868b0dba000c34f402f891e000401787470e760e6c510402f805e1e6440e88d711ba03a41ac8399070a0cac541402f80ce00bc47988250f4a0e8417483f4805f019c1cd833f03de17f430083f3060a0d441d988c306d6208a00dc18f0162003425585530942001400d86fb0e1e1d24164874305d20234016c223141d006e2a9829900361e8c47a857f11b1006e247801b103e1e6c46f821105d20e6450583e080370e84510400584a61a8436b868d0dbe1b3c001c2e9023d000601680050002063c05880028003000400d800580021594016818f000900b6016802f0aa600bc00083dc805f00043748001090900b6000802b8b821b0a002c0b10336288a001c2d5144500060008af71696031c06080c913ba288c3ec896e800300ac4b780011446058c01f4001805a00144ee80031572016c05b896f02c600045ab89dd152e04a401b817102da2d4459080330b3613cc27d84e5167a09ac1368b17149e0aac04485b5061100b600289dd00022d5c015896f02c604a43358a2301762d2a015c00513ba03145a5400580062ae40008b570a7e2b84002896f00b200ac590802d005e05940248b5100ea10a42878a23021619fc52c85ad006203bc299806d0696015a017c00512de00ac016800300022d5c0bd84d50af900b60018ab9164201640008b570a7e2b840e98a9702ae288c0048b3d03f209bc09f85a90ade19dc12e8558805705bc002896f02c22a5c0008b570a7e2b840018ab916a200b403a817d005500b605a859b09e608bc08d8613144500ae002896f169600045ab853f15c2000c55c80bf069a288c0048b3d03f2046c2d7855d03da2a5c10681d2800b000c0008b57000a12ac26a800d02da058c5a88b210a2e2d4455c8429008200045ab853f15c22a5c201823b0012143c0168b3c800b000c55c857d00022d5c29f8ae103a62d2c0b68a97164200bc59e8317000a09bc51181710056051c5a8402f8012288c0b88b510806132c2fb402d96422a5c0fc800504de288c0a0802b0259001654b8b2104de08cc0a4869304ba133414f813914b1000e0ac896f1696031405f89dd0b96288a000c02d000600040a780048003000c016814f00022bdc210820b16962bdc25e802e80072d2c55c800315ee12f400281f1005f123c26f869c800b2bdc5a5802d0182032402a8a2306aa25ba001c001005a0014001896f169605941448034800b000c4b78b4b005a031405f89dd1446042c2928a5902c22b840188b2101de01a2001c163005900065a5802d0006277400080c7018a01ec57b4001805a00144b780d9005a00144b78163000627745a58af7097a07c411085bf0b7a16ac263856b0002023a002c00313ba2d2c016802f000a2ae40218af7097a01c403e834906ce015e1998b44808700b40e3804315c100160168005029e2bda002c005000608242d18080800b000c4ee8b4b005a288c03983810176041c55c815312de015c03b8ae1038e2bdc25e81f70a8209840554003805a074c57b81cd15c207ac2298b4b097a000c4b7800516a210940b3815316422ae400784610b7216ec311855f0442087c5ba82950736110a002c16b0059000e01681d315ee073457081eb169612f406485df0442000c00285bf0b7615b4230806b15720d340aa8b5081b3054c55c407b82c625ba03ac00d0af9010e01681d30cb201d44ee403f82da00fa016c02d12de010c0b68113005a25bc3ec85388087044c016896f007f2c84007802b80ba2a5c266825d002a296402180d90bb200ac094403396422a5c01f8103168a1a4c12e813c805b044c54b803303222bdc08a807b02b6050c55c8b21085606541fd840916b200b408184cd04ba13ac52c81390bba121a016ca970226166c279802d097d0656281826f097d01ee5a5848f16a211c4201807a828706440b78af6822b064457b8b4b0226123c0ca811508ca1cfa08aca9702b62ae40198ae1025201a40a1816f164101a60fe86410b5a14cc229805900da01a41cd83a3022906560c88af7091e13642be41919696123c104819116a2137419441918226082407181910b462ae20c8c2090a722a5c5a580c9006601c41a481911689050e07785588227044c24784df02262bdc511848f169603041c084bd07261b6a089c48f028625bc0898a2302b205c45a584711572048c226845303922b820a1c065144625bc0a18157817e2d2a0a1c1131446094c0df848f021629640778b2102de055c5a88ab9096a081c0a1869d0d462b8411185730539044e54b81130a7105f6255857c827b258452c4113944627740398b4b017604f44b7811302b22ae209eca231696277405d8073027a2d445a58a230226056c55c413d8806109425b834d087d041e02d8207020d044e02d8207022502460ce8293001d01f60f8822d044200142d085be806b2d4401a841f168900f601e860a80170094005403d848606cc0dc89a080430084255800d0cca162401e810b0166024403e87d702de136429f81e1034e02fc25082628123008401e810b0166) (ReplayFast.packedGroup 6 0x137a00ec015000e038c00e81a7044500760018015000e038c094800d0446085c33280bf0fae078200ac121000e063c0068015003a00b401f81d309ba0d943ec833300ae010408081370bad00fe00e8015031e003419987bf0f8a015c1aa804101ce17fa016c007002a0074006820d005a05840b1800300ae0ccc2f784d9005a14840d781b103320e8418d8517116500b626e866b0101007600a800709c6088c01f801d005a04042ff8673095e0af201fc02d001a012441d81d2805b0f0c1c7401d801a00741998057002a063c0b18040803b005400384e2802b04840c7800d0826055400a838f07860f141b08003088e05ac0b283f9026a218c016810b02ca063c185818f02d205ac0bf80fd07d200fc1408118802b005400683650826048400e86670c69007600680070826005424d849f09aa04841fc816906ca05540c78081021604242b1860509d213b407e830b02a2092414381e700d50056003816509bd001e003801d031e0c2c1f4830d09de00542068447061e0fe2019c16b02e602cc0b9816b173206aa00ec00709a20e4c206830f006601740b98591088e05ac00e4033800e13441c68363078a0e4c05680330bc20bcc0864033800e13441c683c30ab6000c02b84d7031e010c0338033049a03542284033800e13441c9838d06c602b4030800300ae003426b818f00d606ec1d08032808707fc035401d816604740d54007800e0f141e1830f0006003400e883900ae063c020865f0086156c15c85e1020a072c270849f07160eac11a82cd050e0772021c00d031e007402b883900820c3402183e909dd010e00383c3078a00340c7801d00ae20e4020865f061e010c08283ab0396127c17c843280870c3432f830f057a09ec13b8043093e10ca021c3f9083205ea020c5ef0616010c15b402d857a0aec11a830c800f003400e883900ae063c313838d071e134c173802d0082106433385ef0616001c021c313031501060ed80430216158c02a83aa805b19ac31a847d0ccd00a639f8390803b00a4016801d00c60762016c06308f900a6014802d0032088c27081db0946221c2ff402d80520034101812102c6073c270849f0756054c022805700060d540b381dd00d20fa4277828680530034016802902c601042704029805a0034014804188aa122a014c00d00ae000c0c7839309c200a4004816d0c22091c0c28187074214dc18b88b6805b000c0c7800d08321054016839309c200a4004816d0c22091c0c281750a6e18b2016c4150832003426981db007a185c0da80830a22189200ec00d04060744031847703ae138424f80030082015c1aa806f00be057400e83f900d20b340164069831e0c2c034858d00d60b7415f4069831e01ac0fd806903e501ae09280d51066154c4184069812607ec1a380c1144d018e00685888087010c02b405b92d625dc150848c80b30e5c1ac83a5065a0f040ef405780ae1e6c02b805900c5015e5cf805b00c6015c44485531115015e0018069031e015c006806300d60ec42a988d680d7018c034818f00ae02945b3859704e2164c07d800d07aa23641ac83990bd6123c03585190ef22392035c53d00d301a406b806280b701ac031805b174223a202dc05b00060034038806900e623c43cd88d9031e148c074805709e20d641cc834280e7154c031405b80060034038806900c623bc3cc88d7031e00ec02b8441103a200c43983990422160402d857b0b0e03cc06780df011617fa038c63f00c5016e031828f00b501b617485cc80d7018c2aa80630aae23b2034c06900c603542a488ea80d3153c031c8a900c6015c3c386bb014a01a4139872b113e229c1ac80e9079e1514455834300c6015c034889f0f0e1cac28c852305fe0eba031c0631156032c4544063831e018a034c00d00c722944548551114d016e146873a80b3154c3cc40579142237c2a988dc803f03ac00f405589da13a41224043833e18641a680630bdd00fe12c825b04ce2942016c10109f1006e016801b000100de1288742806b03a4120403389662af40f88b6080632e2c094402f835a2b2a016c02d037a2762016c1c50c65006e58281b913d5000e00185ce800b0ba405440038036063c00680030aa6089c002401b831e006c2348253001a1af436286bf0d0e1aec074802d05c5006e129800d005e063c00d86bd0d7e1a1c35d82d70d36047c17a82fb0d6600ec356401b801a19bc12a802f031e003401886df04a60034017818f003600c4367831305ae047a018c553000500be129800d0aca035436886d90d1e0b8c07080fc805b0e5c1ac833f074a0f2c19680c28037063c006801b005a00bc36287350f2222f445380a500ce0e0c462402f831e006c00085f9001a00b4295802f0d7e1aec01885fd03360d3a018c15f10ca0b8a017c18f003600042fc800d005a14ac01786f30e5e1cac2d885fb088a2194398402f831e006c00085f9001a00b423582230a5600bc45080b10336289404c86f5143e0cb445c402f8002063c00d85f9001a14bc294802f0f0e019c3c3802d03360e0c3c6402f801a063c0168359073203a419e80a5075e03ec43e8523068500b645686bd11661e2444f833d0e59006e0c7800d005a154c00d802f0162089c002892f013600cc3a4874300621bea019c0670f36237c46c803185d20234111401b805a154c00d818f001a)) (q (ReplayFast.packedGroup 6 0x4200dc0110bc2002c107801106ea0b2c057401180060864005801b007a00440ed818d016612dc01780708023004400dc539083e0df2008c45b08ca027a005c00d002205bc005816900de015a005c00d0022006c0b7800a8037028420680288023007402b800d02e2000c1d18209003601040048b8d0022020c04e807d008a0124030895e8083000c1d1805b12f6019c237401d801a006c00180570016010416382c1003a02d403e400b813a011c2068029085a00541b4800a8037003400180690182000c10c817d011a009404d8099003601fc01c40c1813a030c1b480c1081a002a061c0790182103418e40c186fa15dc094846d01820052042c29f09560212005c4ab0015004614f8010810712ac04140c1895612a2018c4ab006101262558048807b12ac01e40158956005201fc29f007d00a6255844a800b00a4002401f81aa007a013c29f004d007614f801c817f12ac12f40bd853e0a0a015c29f0055021e14f8086817712ac1f240b589560892059c4ab096102be25584c0815b156c00240ab89560f6a054c29f0bcd028625583ec813f12ac10e409b895608a204ccb71000902564b2800481270a7c25d40918956129a047c2bd000902360808004811308d40024085803e001413e808300fa155c484858b0ea9002e22581310015010e21b8176802300440028043058e1e4c00e812f117d020e00f85550aa212243c8812f117901f645f8793076a1cda035c2f505be1c1a00bc577002d01261f283db085a049c0a6806b06f900be017824e807b00f40fa8048808f011c1be406b8aee04a2023c5770a71005600180150142284c03b801e802b007c02b83a3013a0054280833b0162011c0278a21126217fc03e4015882e104400a806a8103027423c82b480fb0184002407b8c3e001203cc5ff000901de04b8551088101c603881e3099e12f45a94073842a086c07f82c5103101c60f18b4909722d32037c539013a000c1d181b680d728cc51784ad146100ee01d8004800f001c00f40698746015a031c42b0c6d00fe002803f091a0a941e487d5129d018630e806700c20b0c3a484910e1d018639784910e0d01465148a9d15ce08cc55e404b8fa20012006c00d003d008e23184dd003d00160028809000a008c00f80691139008e002878100a20ba40258063111a001c02b80a911210016030801f00c601440038057000a01442a98782800b012c0118553112600144054063801a007c0348063113901a62aa805080c7003400f80618aae0146441877f110a09a4001804b000e015c19e887e80971c8439285530e4d007e025801f122606740018905105a028c02886308097000c40a804b028a232c482828b033a0bbc2ca8239006a015a025c04b00c2000c244890500160184465803b110203ec2db80a300a2043a030c00b120a000c00f8913033a00ec44d805101c901661e6805880bf1f7402b405d879602f200fc00b00ba00ec2a98145120a000c00f82ef1055007e0ce80030b2a08e400f805680bb24140ce85531132003c109812a80ab15fc18b83f480a3019c02b4031829a00c2025c091052d00062c1800115ea069456f404983460a8c0dc81a11369008602b8049009600844ad404b868e0d344ac404980ae2c0c4ae83491601010e16080108033279c492801913d100e615886fe806702942d8857f023e180418a830501a100b62bc87a080570604013402982020af2013c18b073a13242c6402195fe0d2c5814011802200a4013816f02b60084013802b0af900860168962802300e40138033008600e4013857d001a0084008804f0bfe064a021c129029e05840d8802d805a15f201fc96b007e288201cc02700ea107c025809f0066000c0d3850f03c202fc10b40338066178c20b8577066a0dc401c8042808b0e8c4b5803f07462882021c0570c220ab41a6821d05e2060a01fc0bf016e2762019c02709ae00ca013c03f004e178c014803f004e010c08482288087000c0bf802700f200340038665015d00fe013800302fe01e401f840b01c500fe0138423007d010610c83a315e500fe20f8028804f000c01f85a5004d00fe4aa896b018e248a019c00d00660cdc014403380520044025804f00a200cc09484d90bfe128a019c03f0051008619983e30dea0082016c00d005a0a14019833302f500fe0068838806700a4016c4ab09ae135400080070056250c4b8896b089e048c058892e8057135c006822302ca008402b841b0006019c0038095016228841a48a1e805317bc02b401d8e6e0b1c39040198696015a00bc1d506f9000e00b80190006241c00b85570033000c015401780061b941eb86c4802b11b40584007802e00540038019003a018c0c48128803b005c00a8007044614e4271810b0065005e003818f001a007404180290006005c016865b00ae10e4033803f064e0e841b68345074a1e2440883d30a1203a43a985d2807f12744c0896b091a0704125853104f100b602b86250e6a205c469879100ce028c180893112ee0d9432e4017803a000c02b8083001a005c45986250e6a2314033832d12fe11cc4be40178006005c02b801d0106063c006802d05d6125439b402d80ae195c033897f0a8a0db200bc057003a020c003818f001a11cc00180170cae019c1f48264802f015c45a82eb0e6e021400b4029803a001c01484650446) (ReplayFast.packedGroup 6 0x8c00180570002001c0338005003a002a002c57b0f62001400540078012001a005c0090015001603680048003006c0004007800e1d52005c0070f6900260058004800f004c002c0070012015c00c8005001a00ec00a802710de206400182fb00ce007a002c007001200540138057000a2062003c00f000e234c004803b00ae205c39a8005800a000a007c00100ae006c39a800910da000c0338025102d00263c880150f25001e00385350099001e001800900ae019c00380171031002600b8792800300240008010800f001c00780a306021a0a004c00b001200060098000800b03ec17a80208003000405f8004804f11bc002402580a60012011c27d0009008608b8004803f0aa4002401d8ba2001200dc39f0009006621d8004802f151c00240158aa20012009c5550009004600088b4801f0854002400d804a0012005c5570009002600088fc800f01a4002c00f001618f4007800b0012001402b8003001a037c03c810d01f2001a006c01300ce004400687ac8023154c14c80f70f5d001e02b800300ce003c0058009000e004c00887af012e0e0a009c001005900462a9851d00b21eb2007c05700160024000878900061e341e5832d0266163c1d4400d865a04cc1b9400b8002015c004833f000a000c005800d09ee0cf406f807908ea22ca006c0010016003439c80030012015c39685b10c0208f4052870709260c0414d400d8002000c004805700161cb42d88601047a1cd409d871b00761724383400b8002002400180a500ae002c0068011001e00ec5b3859704e20d3c2f980368023000419f813b05ca03b441b8740801f1c7c2a9871c801b000c02b8009086a002e052839b00ce0152004c0010012015c003800b117e1cbc45688bd001a003c2c98445040222e2007c0070222204a006c00d000e002c3978009000a015c00180790076037c409886901460bec11f400d8012001c005872f01d2015c0018067000a2304006807901be03c42c387b10ba6204a006c007001622fc460851b00ae000c004872f01d2019c07d8b390b32164c2ca82cf047203d4007400b8002002402b80070006007c00588f70e960e84033800d1672029c1fa400d8012007c003874b01d2015c0018067000a01e406f80f10b0e1ec40368828801700240028057000e000c00585530e92019c07280790076037c04b8805047d002e004800500ae001c0018747001601e401d80df0882200c11f400b8002000c033800711e60e8416f8b3707e9002600381970f15001600380050012003400587a6801b00040048005000e23d2005c00900ae0014003800307421d2448188bf00ce0cb400f890d12120a6407282af0076165404b88051069002602b80050116000c1cd8009014a002c00685b100ce180418280cf00ba1d32005c001001200140458057000600dc00888b480130004002808b00ae00243d18003081e019c37d40098f5e0016000808b00ae001c001800900ce002c002878b0f12103c3c640058002002c02b80030012019c0458007000a09d445683b307360eec19f857b077a115a002c00300ae022c0048067001a0e8400580070026204c05180cd0af61ec40028111007621a2009c00b000e23042a288bc8023019c008400b8002000c02b85530012019c045800700161e843d2840f0f59002e000800300ce001c00588f300230e6c1dd833f00220ef43e7400b8006019c00383a10066004c2ca85970472159c0054013800601b4412401180ce17f43008239060a002e01a831f01a500260458057000e000c004800a801b16c418c85c28017000439686f30e5e0f3c2d885fb0ac214541968730801310d4000855300ae001c00187470df21d042d883b1014a180401d823d0e3a200c388400585f61c42000c00d00120044000800b0006006c0588069002a0df400281cb002628cc50a84b9145d004e00d80770005001600d80b1000600240348001002a004c008800b000a005c03881db02a601cc5578b07142a018c562400580220024000801506fa12041b480810016001405680950032026418640198112052c1fc40178012000c00d80b100d200440008017002a004c0ac801902da0da401582370002014454e8257164d006e000800900220d6c00a8378803300441b389d915262b7430780da8013000c00480bb003a006c00c805707460cec009401980ae006c00e80090022000c1d180130aee013c018801d0036000c1d180130aee002c2188019041205e200cc00300220024042807880270044000800b00060df41b4837900be00641e280b9016e00fc01080130396023a00dc0030012015c1d180bb015613f4032801d091e01dc00d8a21146a0d4c2968908803b02c4004c01106b60de4000846d09021884004800100220d6c1bc846d09020c7403d4009803a1294000801106b60de42bb8b8d08da02a40498009004e008a00ec001002211b423c8091003a072c0178029009500be0048b8c80530044001800108da11e4048801d0396015c1d1802300b6019c03580bc804700441ad83790aee015c008800b00060d9c1d18b5f13c62b9c0218a9c803b0004008835b06f215dc2368481046208ac16880870119006e0058003074610ec5174011813a000603a800d0016006c00182190022000426580388023006c005802300fe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18502 : (runProg 6 (evenMask 217) (s18502,get4 s18502 0) p18502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6621 := (m.poolC false [30, 57] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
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
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h64 h78 h84 h87 h90 h94 h96 h104 h112 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u108 := (R (R u112 (R (R (R Z2482 u104 104) u110 110) u111 111) 112) u128 128)
  have u80 := (R (R u112 (R (R (R Z2485 u104 104) u110 110) u111 111) 112) u128 128)
  have u79 := (R u112 (R u80 (R u78 Z807 78) 80) 112)
  have u76 := (R u112 (R u80 (R u78 Z816 78) 80) 112)
  have u72 := (R u112 (R u80 (R u78 Z818 78) 80) 112)
  have u105 := (R u108 (R u107 Z2226 107) 108)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u112 (R u108 (R u107 Z2269 107) 108) 112)
  have u100 := (R u112 (R u108 (R u107 Z2273 107) 108) 112)
  have u124 := (R u112 (R u108 (R u107 Z2274 107) 108) 112)
  have good : Claims4 f s18502 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5520 u87 87) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1164,Z7085,Z1164,Z1164⟩,(R u49 Z2525 49),Z3688⟩,⟨⟨(R u65 Z231 65),(R Z5713 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1411 u75 75) u123 123),(R Z7435 u94 94),(R (R Z1411 u75 75) u123 123),(R (R Z1411 u75 75) u123 123)⟩,Z2779,(R (R (R Z4741 u72 72) u76 76) u96 96)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5837 u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1592,Z7668,Z1592,Z1592⟩,(R (R (R (R Z2995 u90 90) u106 106) u124 124) u126 126),(R (R Z4963 u76 76) u124 124)⟩,⟨⟨Z1042,(R Z6870 u104 104),Z1042,Z1042⟩,Z2006,Z3399,(R (R Z5265 u79 79) u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5558 u87 87) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1224 u20 20),(R (R Z7139 u94 94) u104 104),(R Z1224 u20 20),(R Z1224 u20 20)⟩,Z2574,Z3774⟩,⟨⟨Z300,(R (R Z5754 u96 96) u100 100),Z300,Z300⟩,⟨Z1467,(R Z7475 u104 104),Z1467,Z1467⟩,Z2821,(R (R (R Z4824 u72 72) u87 87) u126 126)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6719,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1646 u16 16),(R Z7737 u94 94),(R Z1646 u16 16),(R Z1646 u16 16)⟩,(R u109 Z3145 109),(R (R Z5002 u76 76) u96 96)⟩,⟨⟨Z1097,(R Z6940 u104 104),Z1097,Z1097⟩,Z2062,Z3493,(R (R Z5289 u79 79) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5610 u90 90) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1306,Z7216,Z1306,Z1306⟩,(R Z2652 u20 20),Z3861⟩,⟨⟨Z363,(R Z5773 u96 96),Z363,Z363⟩,⟨Z1521,(R Z7569 u94 94),Z1521,Z1521⟩,Z2852,(R (R (R Z4862 u72 72) u96 96) u106 106)⟩,⟨⟨(R Z958 u20 20),Z6794,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1807,(R (R Z7776 u94 94) u104 104),Z1807,Z1807⟩,(R (R (R Z3262 u111 111) u123 123) u128 128),(R (R Z5033 u76 76) u124 124)⟩,⟨⟨Z1113,(R Z6976 u104 104),Z1113,Z1113⟩,(R u45 Z2312 45),Z3550,(R (R Z5429 u87 87) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5652 u90 90) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1323,(R Z7279 u104 104),Z1323,Z1323⟩,(R u113 Z2720 113),Z4338⟩,⟨⟨Z475,(R (R Z5803 u100 100) u106 106),Z475,Z475⟩,⟨Z1576,(R Z7601 u94 94),Z1576,Z1576⟩,(R (R Z2891 u104 104) u128 128),(R (R (R Z4891 u72 72) u106 106) u124 124)⟩,⟨⟨(R u84 Z1026 84),(R Z6833 u104 104),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u109 Z1930 109),(R Z7805 u104 104),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z3327,(R (R Z5220 u79 79) u126 126)⟩,⟨⟨(R Z1146 u94 94),(R Z7007 u94 94),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u49 Z2499 49),Z3633,(R (R Z5478 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5539 u87 87) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1201,Z7102,Z1201,Z1201⟩,(R u49 Z2531 49),Z3712⟩,⟨⟨(R u65 Z239 65),(R (R Z5722 u100 100) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1416,Z7448,Z1416,Z1416⟩,(R Z2784 u126 126),(R (R Z4780 u72 72) u79 79)⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R (R Z5850 u124 124) u126 126),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R (R Z1620 u87 87) u96 96),Z7678,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,(R u43 Z3005 43),(R (R Z4972 u76 76) u87 87)⟩,⟨⟨Z1064,Z6886,Z1064,Z1064⟩,Z2022,Z3433,(R (R Z5269 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5571 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1255,(R Z7146 u104 104),Z1255,Z1255⟩,(R u49 Z2579 49),Z3800⟩,⟨⟨Z320,(R (R (R Z5759 u96 96) u100 100) u126 126),Z320,Z320⟩,⟨Z1490,(R Z7492 u94 94),Z1490,Z1490⟩,(R Z2836 u87 87),(R (R (R Z4835 u72 72) u90 90) u124 124)⟩,⟨⟨Z883,Z6735,Z883,Z883⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7746,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u64 Z3160 64),(R Z5011 u76 76)⟩,⟨⟨Z1101,Z6944,Z1101,Z1101⟩,(R Z2176 u44 44),Z3500,(R Z5297 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5616 u90 90) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1311,Z7238,Z1311,Z1311⟩,(R u84 Z2667 84),Z3881⟩,⟨⟨Z372,(R (R Z5778 u96 96) u106 106),Z372,Z372⟩,⟨Z1530,Z7574,Z1530,Z1530⟩,Z2856,(R (R Z4867 u72 72) u96 96)⟩,⟨⟨(R u84 Z970 84),Z6806,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1850,(R (R Z7782 u94 94) u104 104),Z1850,Z1850⟩,(R u64 Z3268 64),(R (R Z5040 u76 76) u126 126)⟩,⟨⟨Z1124,Z6980,Z1124,Z1124⟩,(R (R (R u109 (R Z2328 u105 105) 109) u110 110) u111 111),Z3581,(R (R Z5441 u90 90) u126 126)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5665 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1327,(R Z7414 u94 94),Z1327,Z1327⟩,Z2734,(R (R Z4458 u90 90) u124 124)⟩,⟨⟨(R u43 Z519 43),(R (R Z5811 u100 100) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1580,Z7607,Z1580,Z1580⟩,(R u113 Z2924 113),(R (R (R Z4901 u72 72) u124 124) u126 126)⟩,⟨⟨(R u84 Z1030 84),(R Z6849 u94 94),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1959,(R Z7837 u104 104),Z1959,Z1959⟩,Z3351,(R (R (R Z5226 u79 79) u87 87) u100 100)⟩,⟨⟨Z1151,(R Z7022 u104 104),Z1151,Z1151⟩,(R u113 Z2508 113),Z3649,(R Z5491 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5543 u87 87) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1209,Z7110,Z1209,Z1209⟩,(R u113 Z2551 113),Z3721⟩,⟨⟨Z270,(R Z5735 u124 124),Z270,Z270⟩,⟨Z1423,(R Z7453 u94 94),Z1423,Z1423⟩,Z2797,(R (R Z4803 u72 72) u96 96)⟩,⟨⟨(R Z747 u16 16),(R (R Z5862 u106 106) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1627,Z7694,Z1627,Z1627⟩,(R u64 Z3063 64),(R (R Z4979 u76 76) u90 90)⟩,⟨⟨Z1088,(R Z6895 u104 104),Z1088,Z1088⟩,(R (R Z2046 u104 104) u111 111),Z3460,(R (R (R Z5274 u79 79) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5585 u87 87) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1278,(R Z7159 u104 104),Z1278,Z1278⟩,(R u113 Z2614 113),Z3817⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R Z5764 u96 96),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1506,(R Z7522 u94 94),Z1506,Z1506⟩,Z2843,(R (R Z4847 u72 72) u126 126)⟩,⟨⟨(R Z907 u20 20),(R Z6742 u104 104),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1755,(R Z7757 u104 104),Z1755,Z1755⟩,(R u64 Z3173 64),(R (R (R Z5015 u76 76) u96 96) u106 106)⟩,⟨⟨Z1105,(R Z6962 u94 94),Z1105,Z1105⟩,(R u43 Z2218 43),Z3517,(R (R Z5307 u79 79) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5628 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1315,Z7249,Z1315,Z1315⟩,(R u49 Z2688 49),(R (R Z4044 u72 72) u126 126)⟩,⟨⟨(R Z378 u16 16),(R (R (R Z5786 u96 96) u124 124) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1541,(R Z7588 u94 94),Z1541,Z1541⟩,Z2867,(R (R Z4875 u72 72) u100 100)⟩,⟨⟨(R u84 Z1017 84),Z6814,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1859 u44 44),(R Z7787 u94 94),(R Z1859 u44 44),(R Z1859 u44 44)⟩,(R u64 Z3275 64),(R (R Z5052 u76 76) u126 126)⟩,⟨⟨Z1131,Z6996,Z1131,Z1131⟩,(R u45 (R u43 Z2393 43) 45),Z3601,(R (R Z5464 u96 96) u100 100)⟩⟩,⟨⟨⟨Z194,(R Z5671 u96 96),Z194,Z194⟩,⟨Z1371,Z7419,Z1371,Z1371⟩,Z2759,(R Z4574 u96 96)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z5816 u100 100) u126 126),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1584,(R Z7646 u104 104),Z1584,Z1584⟩,Z2958,(R (R Z4926 u76 76) u79 79)⟩,⟨⟨(R u84 Z1034 84),(R Z6853 u94 94),(R u84 Z1034 84),(R u84 Z1034 84)⟩,Z1975,Z3372,(R (R (R Z5237 u79 79) u90 90) u96 96)⟩,⟨⟨Z1155,Z7029,Z1155,Z1155⟩,(R u113 Z2515 113),Z3656,(R (R Z5506 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5549 u87 87) u96 96) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1217,Z7130,Z1217,Z1217⟩,(R u113 Z2555 113),Z3756⟩,⟨⟨(R u78 Z290 78),(R Z5747 u124 124),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1432,(R Z7458 u94 94),Z1432,Z1432⟩,Z2815,(R (R (R Z4813 u72 72) u87 87) u90 90)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5872 u124 124) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1636,(R Z7702 u94 94),Z1636,Z1636⟩,Z3105,(R (R (R Z4989 u76 76) u90 90) u126 126)⟩,⟨⟨Z1093,Z6934,Z1093,Z1093⟩,Z2053,Z3467,(R (R (R Z5282 u79 79) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5595 u90 90) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1301 u90 90),Z7192,(R Z1301 u90 90),(R Z1301 u90 90)⟩,Z2642,Z3843⟩,⟨⟨Z356,(R (R Z5768 u96 96) u106 106),Z356,Z356⟩,⟨(R Z1515 u94 94),(R Z7535 u94 94),(R Z1515 u94 94),(R Z1515 u94 94)⟩,Z2847,(R (R Z4857 u72 72) u126 126)⟩,⟨⟨(R u84 Z925 84),(R Z6784 u94 94),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1780 u100 100),(R (R Z7770 u94 94) u104 104),(R Z1780 u100 100),(R Z1780 u100 100)⟩,Z3237,(R (R Z5020 u76 76) u96 96)⟩,⟨⟨Z1109,Z6967,Z1109,Z1109⟩,(R u45 Z2306 45),Z3525,(R (R Z5312 u79 79) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5647 u90 90) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1319,(R Z7261 u94 94),Z1319,Z1319⟩,(R u113 Z2713 113),(R (R Z4216 u79 79) u96 96)⟩,⟨⟨(R u65 Z440 65),(R (R Z5794 u100 100) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1572,(R Z7597 u94 94),Z1572,Z1572⟩,(R (R Z2887 u104 104) u128 128),(R Z4882 u72 72)⟩,⟨⟨(R u84 Z1021 84),Z6822,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u45 Z1892 45),(R Z7792 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z3318,(R (R Z5056 u76 76) u126 126)⟩,⟨⟨Z1140,(R (R Z7003 u94 94) u104 104),Z1140,Z1140⟩,(R u49 Z2491 49),Z3613,(R Z5469 u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5702 u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1388,Z7429,Z1388,Z1388⟩,Z2770,(R (R Z4616 u100 100) u126 126)⟩,⟨⟨Z618,(R (R Z5825 u106 106) u124 124),Z618,Z618⟩,⟨Z1588,(R Z7657 u94 94),Z1588,Z1588⟩,Z2971,(R (R (R Z4934 u76 76) u79 79) u124 124)⟩,⟨⟨(R u84 Z1038 84),Z6858,(R u84 Z1038 84),(R u84 Z1038 84)⟩,(R (R Z1991 u104 104) u110 110),Z3388,(R Z5247 u79 79)⟩,⟨⟨Z1159,Z7070,Z1159,Z1159⟩,(R u113 Z2521 113),Z3680,(R (R (R Z5512 u87 87) u90 90) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5529 u87 87) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1165,Z7095,Z1165,Z1165⟩,(R u49 Z2526 49),Z3707⟩,⟨⟨(R u65 Z232 65),(R (R Z5714 u96 96) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1412 u75 75) u123 123),Z7441,(R (R Z1412 u75 75) u123 123),(R (R Z1412 u75 75) u123 123)⟩,(R Z2781 u126 126),(R (R (R Z4748 u72 72) u76 76) u124 124)⟩,⟨⟨(R u109 Z663 109),(R (R Z5841 u106 106) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1594,(R Z7673 u104 104),Z1594,Z1594⟩,(R (R (R Z2996 u90 90) u106 106) u124 124),(R (R Z4964 u76 76) u126 126)⟩,⟨⟨Z1044,(R Z6871 u104 104),Z1044,Z1044⟩,Z2018,Z3413,(R (R Z5266 u79 79) u126 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5563 u87 87) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1240 84),(R Z7141 u94 94),(R u84 Z1240 84),(R u84 Z1240 84)⟩,Z2575,Z3793⟩,⟨⟨Z308,(R (R (R Z5755 u96 96) u100 100) u106 106),Z308,Z308⟩,⟨Z1468,Z7479,Z1468,Z1468⟩,Z2827,(R (R Z4825 u72 72) u87 87)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6722 u94 94),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7738 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u109 Z3147 109),(R Z5008 u76 76)⟩,⟨⟨Z1098,Z6941,Z1098,Z1098⟩,Z2068,Z3495,(R (R Z5290 u79 79) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5613 u90 90) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1308,Z7217,Z1308,Z1308⟩,(R Z2653 u20 20),Z3866⟩,⟨⟨Z365,(R (R Z5775 u96 96) u106 106),Z365,Z365⟩,⟨Z1523,Z7570,Z1523,Z1523⟩,Z2853,(R (R Z4864 u72 72) u96 96)⟩,⟨⟨(R Z959 u20 20),(R Z6797 u94 94),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1838,(R Z7777 u94 94),Z1838,Z1838⟩,(R (R Z3263 u111 111) u123 123),(R (R Z5034 u76 76) u126 126)⟩,⟨⟨Z1114,Z6977,Z1114,Z1114⟩,(R u109 Z2325 109),Z3553,(R (R Z5433 u90 90) u96 96)⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u99 99),(R Z5653 u96 96),(R (R Z139 u75 75) u99 99),(R (R Z139 u75 75) u99 99)⟩,⟨Z1324,(R Z7402 u94 94),Z1324,Z1324⟩,(R u113 Z2725 113),(R (R Z4430 u90 90) u96 96)⟩,⟨⟨(R Z480 u14 14),(R (R (R Z5804 u100 100) u106 106) u124 124),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1577,(R Z7602 u94 94),Z1577,Z1577⟩,(R (R Z2892 u104 104) u128 128),(R (R (R Z4892 u72 72) u106 106) u126 126)⟩,⟨⟨(R u84 Z1027 84),(R Z6839 u94 94),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u109 Z1931 109),Z7808,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z3328,(R (R (R Z5222 u79 79) u87 87) u90 90)⟩,⟨⟨(R Z1147 u94 94),(R Z7010 u104 104),(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u49 Z2505 49),Z3635,(R (R Z5479 u100 100) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5540 u87 87) u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1203,Z7103,Z1203,Z1203⟩,(R u49 Z2532 49),Z3715⟩,⟨⟨Z247,(R (R Z5723 u100 100) u126 126),Z247,Z247⟩,⟨Z1417,Z7449,Z1417,Z1417⟩,(R Z2785 u126 126),(R (R (R Z4781 u72 72) u79 79) u124 124)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z5851 u124 124),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u96 96),Z7679,(R (R (R Z1622 u79 79) u87 87) u96 96),(R (R (R Z1622 u79 79) u87 87) u96 96)⟩,(R u43 Z3009 43),(R (R Z4975 u76 76) u87 87)⟩,⟨⟨Z1065,Z6889,Z1065,Z1065⟩,Z2038,Z3434,(R (R Z5270 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5581 u87 87) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1258,Z7147,Z1258,Z1258⟩,(R u49 Z2588 49),Z3810⟩,⟨⟨Z323,(R (R Z5760 u96 96) u100 100),Z323,Z323⟩,⟨Z1503,Z7502,Z1503,Z1503⟩,Z2840,(R (R (R Z4836 u72 72) u90 90) u126 126)⟩,⟨⟨(R Z904 u20 20),Z6736,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1731,(R Z7748 u104 104),Z1731,Z1731⟩,(R u64 Z3169 64),(R (R (R Z5012 u76 76) u96 96) u100 100)⟩,⟨⟨Z1102,(R Z6950 u94 94),Z1102,Z1102⟩,(R Z2177 u44 44),Z3501,(R (R Z5299 u79 79) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5621 u90 90) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1312,(R Z7239 u94 94),Z1312,Z1312⟩,(R (R Z2675 u100 100) u124 124),Z3884⟩,⟨⟨(R Z374 u16 16),(R (R Z5783 u96 96) u124 124),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1532,Z7575,Z1532,Z1532⟩,(R u64 Z2857 64),(R (R Z4872 u72 72) u100 100)⟩,⟨⟨(R u84 Z971 84),(R Z6809 u94 94),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1853,(R (R Z7783 u94 94) u104 104),Z1853,Z1853⟩,(R u64 Z3269 64),(R Z5041 u76 76)⟩,⟨⟨Z1125,(R Z6983 u94 94),Z1125,Z1125⟩,(R u45 Z2334 45),Z3582,(R Z5444 u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5668 u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1360,Z7415,Z1360,Z1360⟩,Z2754,(R (R Z4462 u90 90) u126 126)⟩,⟨⟨(R u43 Z522 43),(R (R Z5812 u100 100) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1581,(R Z7619 u104 104),Z1581,Z1581⟩,(R u113 Z2928 113),(R (R Z4902 u72 72) u124 124)⟩,⟨⟨(R u84 Z1031 84),(R (R Z6850 u94 94) u104 104),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1962,(R Z7838 u104 104),Z1962,Z1962⟩,Z3352,(R (R (R Z5232 u79 79) u87 87) u124 124)⟩,⟨⟨Z1152,(R Z7023 u104 104),Z1152,Z1152⟩,(R u113 Z2510 113),Z3652,(R Z5492 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5544 u87 87) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1210,Z7111,Z1210,Z1210⟩,(R u113 Z2552 113),Z3724⟩,⟨⟨(R Z272 u14 14),(R Z5736 u126 126),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1425,(R (R Z7455 u94 94) u104 104),Z1425,Z1425⟩,Z2807,(R Z4805 u72 72)⟩,⟨⟨(R Z748 u16 16),(R (R Z5869 u124 124) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u64 Z1629 64),Z7695,(R u64 Z1629 64),(R u64 Z1629 64)⟩,(R u64 Z3065 64),(R (R (R Z4981 u76 76) u90 90) u96 96)⟩,⟨⟨(R Z1089 u87 87),Z6897,(R Z1089 u87 87),(R Z1089 u87 87)⟩,(R (R (R Z2047 u99 99) u104 104) u111 111),Z3462,(R (R (R Z5275 u79 79) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5586 u87 87) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1292,(R Z7160 u104 104),Z1292,Z1292⟩,(R (R Z2626 u99 99) u123 123),Z3823⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R (R Z5765 u96 96) u124 124),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1507,Z7523,Z1507,Z1507⟩,Z2844,(R (R Z4849 u72 72) u96 96)⟩,⟨⟨Z908,(R Z6758 u104 104),Z908,Z908⟩,⟨Z1756,Z7759,Z1756,Z1756⟩,Z3176,(R (R Z5017 u76 76) u96 96)⟩,⟨⟨Z1106,Z6963,Z1106,Z1106⟩,(R u43 Z2223 43),Z3519,(R (R Z5308 u79 79) u126 126)⟩⟩,⟨⟨⟨Z87,(R (R Z5629 u90 90) u124 124),Z87,Z87⟩,⟨Z1316,Z7255,Z1316,Z1316⟩,(R u49 Z2694 49),(R (R Z4084 u76 76) u96 96)⟩,⟨⟨(R Z379 u16 16),(R (R Z5787 u96 96) u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1542 u14 14),Z7592,(R Z1542 u14 14),(R Z1542 u14 14)⟩,Z2870,(R Z4879 u72 72)⟩,⟨⟨(R u84 Z1018 84),Z6815,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1862 u44 44),(R Z7788 u94 94),(R Z1862 u44 44),(R Z1862 u44 44)⟩,(R u64 Z3277 64),(R Z5053 u76 76)⟩,⟨⟨Z1133,Z6997,Z1133,Z1133⟩,(R u45 (R u43 Z2394 43) 45),Z3602,(R Z5465 u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5677 u100 100) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1383,Z7420,Z1383,Z1383⟩,Z2760,(R (R Z4578 u96 96) u124 124)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z5820 u124 124),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1585,(R (R Z7654 u94 94) u104 104),Z1585,Z1585⟩,Z2959,(R (R (R Z4927 u76 76) u79 79) u96 96)⟩,⟨⟨(R u84 Z1035 84),(R Z6854 u94 94),(R u84 Z1035 84),(R u84 Z1035 84)⟩,Z1979,Z3373,(R (R Z5243 u79 79) u90 90)⟩,⟨⟨Z1156,Z7032,Z1156,Z1156⟩,(R u113 Z2517 113),Z3671,(R Z5507 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5550 u87 87) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1221,(R Z7131 u104 104),Z1221,Z1221⟩,(R u113 Z2556 113),Z3765⟩,⟨⟨(R u78 Z291 78),(R Z5748 u126 126),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1435 u20 20),(R Z7459 u94 94),(R Z1435 u20 20),(R Z1435 u20 20)⟩,Z2816,(R (R (R Z4816 u72 72) u87 87) u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6007 u104 104),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u64 Z1638 64),(R Z7703 u94 94),(R u64 Z1638 64),(R u64 Z1638 64)⟩,(R u45 Z3108 45),(R (R Z4992 u76 76) u96 96)⟩,⟨⟨(R Z1094 u87 87),Z6936,(R Z1094 u87 87),(R Z1094 u87 87)⟩,Z2056,Z3488,(R (R (R Z5283 u79 79) u100 100) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5604 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1302 u90 90),(R Z7193 u94 94),(R Z1302 u90 90),(R Z1302 u90 90)⟩,Z2645,Z3845⟩,⟨⟨Z357,(R Z5770 u96 96),Z357,Z357⟩,⟨(R Z1516 u94 94),(R Z7536 u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u64 Z2849 64),(R (R (R Z4859 u72 72) u96 96) u100 100)⟩,⟨⟨(R Z934 u90 90),(R Z6787 u104 104),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1781 u100 100) u106 106),(R Z7771 u94 94),(R (R Z1781 u100 100) u106 106),(R (R Z1781 u100 100) u106 106)⟩,Z3252,(R (R (R Z5026 u76 76) u100 100) u124 124)⟩,⟨⟨Z1110,Z6968,Z1110,Z1110⟩,(R u45 Z2308 45),Z3545,(R (R Z5418 u87 87) u90 90)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5648 u90 90) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1320,(R Z7262 u94 94),Z1320,Z1320⟩,(R u113 Z2714 113),(R (R Z4244 u79 79) u124 124)⟩,⟨⟨(R u65 Z449 65),(R Z5795 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1573,(R Z7598 u94 94),Z1573,Z1573⟩,(R Z2888 u128 128),(R Z4885 u72 72)⟩,⟨⟨(R u84 Z1022 84),(R Z6823 u104 104),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u109 Z1918 109),(R Z7797 u104 104),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z3320,(R (R Z5212 u79 79) u96 96)⟩,⟨⟨(R Z1142 u94 94),(R Z7004 u94 94),(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R u49 Z2492 49),Z3614,(R (R Z5470 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5703 u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1397,Z7430,Z1397,Z1397⟩,Z2772,(R Z4664 u124 124)⟩,⟨⟨(R u45 Z634 45),(R (R Z5826 u106 106) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1589,(R Z7658 u94 94),Z1589,Z1589⟩,Z2972,(R (R (R Z4935 u76 76) u79 79) u126 126)⟩,⟨⟨(R u84 Z1039 84),Z6860,(R u84 Z1039 84),(R u84 Z1039 84)⟩,(R (R Z1993 u104 104) u110 110),Z3392,(R (R Z5248 u79 79) u96 96)⟩,⟨⟨Z1160,Z7072,Z1160,Z1160⟩,Z2522,Z3682,(R (R Z5514 u87 87) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5530 u87 87) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1166,Z7097,Z1166,Z1166⟩,(R u49 Z2528 49),Z3708⟩,⟨⟨(R u65 Z233 65),(R (R Z5715 u96 96) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1413,Z7442,Z1413,Z1413⟩,(R Z2782 u126 126),(R (R (R Z4749 u72 72) u76 76) u126 126)⟩,⟨⟨(R u109 Z664 109),(R Z5847 u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1611,(R Z7674 u104 104),Z1611,Z1611⟩,(R (R (R Z2997 u90 90) u106 106) u126 126),(R (R (R Z4966 u76 76) u87 87) u90 90)⟩,⟨⟨Z1045,(R Z6872 u104 104),Z1045,Z1045⟩,Z2020,Z3417,(R Z5267 u79 79)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5569 u87 87) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u96 96),(R Z7143 u94 94),(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96)⟩,(R u49 Z2576 49),Z3794⟩,⟨⟨Z309,(R (R Z5757 u96 96) u100 100),Z309,Z309⟩,⟨Z1471,Z7481,Z1471,Z1471⟩,Z2830,(R (R (R Z4828 u72 72) u90 90) u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6725 u104 104),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7739 u94 94),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u109 Z3150 109),(R (R Z5009 u76 76) u124 124)⟩,⟨⟨Z1099,Z6942,Z1099,Z1099⟩,(R u45 (R u43 Z2103 43) 45),Z3496,(R (R Z5295 u79 79) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5614 u90 90) u96 96) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1309,(R Z7218 u94 94),Z1309,Z1309⟩,(R Z2654 u20 20),Z3868⟩,⟨⟨Z366,(R (R (R Z5776 u96 96) u106 106) u124 124),Z366,Z366⟩,⟨Z1526,(R Z7572 u104 104),Z1526,Z1526⟩,(R u64 Z2854 64),(R (R (R Z4865 u72 72) u96 96) u124 124)⟩,⟨⟨(R Z960 u20 20),Z6798,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1843,(R Z7778 u94 94),Z1843,Z1843⟩,(R u64 Z3265 64),(R Z5035 u76 76)⟩,⟨⟨Z1115,Z6978,Z1115,Z1115⟩,(R u109 Z2326 109),Z3557,(R Z5435 u90 90)⟩⟩,⟨⟨⟨Z141,Z5662,Z141,Z141⟩,⟨Z1325,Z7411,Z1325,Z1325⟩,(R u113 Z2726 113),(R (R Z4432 u90 90) u96 96)⟩,⟨⟨(R Z484 u14 14),(R (R (R Z5805 u100 100) u106 106) u126 126),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1578,(R Z7603 u94 94),Z1578,Z1578⟩,Z2893,(R (R Z4898 u72 72) u124 124)⟩,⟨⟨(R u84 Z1028 84),(R Z6842 u104 104),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1939,(R Z7833 u104 104),Z1939,Z1939⟩,Z3339,(R (R Z5224 u79 79) u87 87)⟩,⟨⟨Z1149,Z7012,Z1149,Z1149⟩,(R u113 Z2506 113),Z3637,Z5481⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5541 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1204,Z7108,Z1204,Z1204⟩,(R u113 Z2549 113),Z3716⟩,⟨⟨Z263,(R Z5729 u124 124),Z263,Z263⟩,⟨Z1419,Z7450,Z1419,Z1419⟩,(R Z2786 u126 126),(R (R (R Z4782 u72 72) u79 79) u126 126)⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R Z5852 u126 126),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u96 96),Z7682,(R (R (R Z1623 u79 79) u87 87) u96 96),(R (R (R Z1623 u79 79) u87 87) u96 96)⟩,(R u64 Z3057 64),(R (R (R Z4976 u76 76) u87 87) u124 124)⟩,⟨⟨Z1067,Z6891,Z1067,Z1067⟩,(R (R (R Z2043 u99 99) u104 104) u111 111),Z3436,(R (R (R Z5271 u79 79) u96 96) u106 106)⟩⟩,⟨⟨⟨Z35,(R (R Z5582 u87 87) u126 126),Z35,Z35⟩,⟨Z1261,(R Z7152 u104 104),Z1261,Z1261⟩,(R u113 Z2602 113),Z3813⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R Z5761 u96 96),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1504,Z7504,Z1504,Z1504⟩,Z2841,(R (R Z4839 u72 72) u96 96)⟩,⟨⟨(R Z905 u20 20),Z6738,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1742,(R Z7754 u104 104),Z1742,Z1742⟩,(R u64 Z3171 64),(R (R Z5013 u76 76) u96 96)⟩,⟨⟨Z1103,Z6959,Z1103,Z1103⟩,(R Z2178 u44 44),Z3505,(R (R (R Z5300 u79 79) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5622 u90 90) u100 100) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1313,Z7246,Z1313,Z1313⟩,Z2681,(R (R Z4012 u72 72) u96 96)⟩,⟨⟨(R Z375 u16 16),(R (R Z5784 u96 96) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1534,Z7578,Z1534,Z1534⟩,(R u64 Z2858 64),(R (R (R Z4873 u72 72) u100 100) u124 124)⟩,⟨⟨(R Z988 u87 87),Z6810,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1856,(R (R Z7784 u94 94) u104 104),Z1856,Z1856⟩,(R u64 Z3271 64),(R (R (R Z5045 u76 76) u106 106) u126 126)⟩,⟨⟨Z1127,(R Z6992 u94 94),Z1127,Z1127⟩,(R u45 Z2335 45),Z3591,Z5446⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5669 u96 96) u124 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1362,(R Z7417 u104 104),Z1362,Z1362⟩,Z2756,(R (R Z4556 u96 96) u100 100)⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5814 u100 100) u124 124) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1582,Z7623,Z1582,Z1582⟩,(R u113 Z2937 113),(R (R Z4903 u72 72) u126 126)⟩,⟨⟨(R u84 Z1032 84),(R Z6851 u94 94),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1964,Z7843,Z1964,Z1964⟩,Z3353,(R (R (R Z5233 u79 79) u87 87) u126 126)⟩,⟨⟨Z1153,(R Z7024 u104 104),Z1153,Z1153⟩,(R u113 Z2511 113),Z3653,(R Z5503 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5547 u87 87) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1211,(R Z7112 u104 104),Z1211,Z1211⟩,(R u113 Z2553 113),Z3733⟩,⟨⟨(R u78 Z282 78),(R Z5739 u106 106),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1426,(R Z7456 u94 94),Z1426,Z1426⟩,Z2809,(R (R Z4810 u72 72) u124 124)⟩,⟨⟨(R Z749 u16 16),(R Z5870 u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1630,(R (R Z7699 u94 94) u104 104),Z1630,Z1630⟩,Z3067,(R (R Z4987 u76 76) u90 90)⟩,⟨⟨(R Z1090 u87 87),Z6898,(R Z1090 u87 87),(R Z1090 u87 87)⟩,(R (R Z2048 u99 99) u111 111),Z3463,(R (R Z5276 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5588 u90 90) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1293,(R Z7161 u104 104),Z1293,Z1293⟩,Z2628,Z3825⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z5766 u96 96) u126 126),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1509,Z7526,Z1509,Z1509⟩,(R u64 Z2845 64),(R Z4855 u72 72)⟩,⟨⟨(R u84 Z921 84),Z6780,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1778 u100 100) u106 106),Z7764,(R (R Z1778 u100 100) u106 106),(R (R Z1778 u100 100) u106 106)⟩,Z3211,(R (R (R Z5018 u76 76) u96 96) u124 124)⟩,⟨⟨Z1107,(R Z6965 u104 104),Z1107,Z1107⟩,(R u43 Z2224 43),Z3521,(R (R (R Z5310 u79 79) u124 124) u126 126)⟩⟩,⟨⟨⟨Z88,(R (R Z5635 u90 90) u124 124),Z88,Z88⟩,⟨Z1317,(R Z7257 u94 94),Z1317,Z1317⟩,(R u113 Z2708 113),(R (R Z4112 u76 76) u124 124)⟩,⟨⟨Z406,(R (R Z5788 u96 96) u126 126),Z406,Z406⟩,⟨(R Z1544 u14 14),Z7593,(R Z1544 u14 14),(R Z1544 u14 14)⟩,Z2873,(R (R Z4880 u72 72) u124 124)⟩,⟨⟨(R u84 Z1019 84),(R Z6820 u94 94),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1863 u44 44),(R Z7789 u94 94),(R Z1863 u44 44),(R Z1863 u44 44)⟩,(R u64 Z3279 64),(R (R (R Z5054 u76 76) u124 124) u126 126)⟩,⟨⟨Z1134,Z6999,Z1134,Z1134⟩,(R u45 (R u43 Z2395 43) 45),Z3606,(R Z5466 u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5678 u100 100) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1385,(R Z7425 u94 94),Z1385,Z1385⟩,Z2763,(R (R Z4580 u96 96) u124 124)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z5821 u126 126),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1586,(R Z7655 u94 94),Z1586,Z1586⟩,Z2962,(R (R Z4930 u76 76) u79 79)⟩,⟨⟨(R u84 Z1036 84),Z6856,(R u84 Z1036 84),(R u84 Z1036 84)⟩,Z1988,Z3375,(R (R (R Z5244 u79 79) u90 90) u124 124)⟩,⟨⟨Z1157,Z7043,Z1157,Z1157⟩,(R u113 Z2518 113),Z3672,(R Z5508 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5556 u87 87) u100 100) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1222 u20 20),Z7132,(R Z1222 u20 20),(R Z1222 u20 20)⟩,(R u113 Z2557 113),Z3767⟩,⟨⟨(R u78 Z293 78),(R (R Z5750 u124 124) u126 126),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R (R (R Z1462 u76 76) u90 90) u96 96) u124 124),(R Z7462 u104 104),(R (R (R (R Z1462 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1462 u76 76) u90 90) u96 96) u124 124)⟩,Z2818,(R (R Z4822 u72 72) u87 87)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6621,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u64 Z1640 64),(R (R Z7735 u94 94) u104 104),(R u64 Z1640 64),(R u64 Z1640 64)⟩,(R u45 Z3115 45),(R (R Z4999 u76 76) u124 124)⟩,⟨⟨Z1095,(R Z6937 u94 94),Z1095,Z1095⟩,Z2059,Z3489,(R (R Z5284 u79 79) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5605 u90 90) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1304 u90 90),Z7200,(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R Z2650 u20 20),Z3847⟩,⟨⟨Z359,(R (R Z5771 u96 96) u124 124),Z359,Z359⟩,⟨(R Z1517 u94 94),(R Z7540 u104 104),(R Z1517 u94 94),(R Z1517 u94 94)⟩,Z2850,(R (R Z4860 u72 72) u96 96)⟩,⟨⟨Z936,Z6789,Z936,Z936⟩,⟨(R Z1782 u106 106),(R Z7772 u94 94),(R Z1782 u106 106),(R Z1782 u106 106)⟩,(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z5027 u76 76) u100 100) u126 126)⟩,⟨⟨Z1111,Z6972,Z1111,Z1111⟩,(R u45 Z2310 45),Z3546,(R (R Z5421 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5650 u90 90) u124 124) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1321,(R Z7263 u94 94),Z1321,Z1321⟩,(R u113 Z2718 113),(R (R Z4248 u79 79) u126 126)⟩,⟨⟨(R (R Z455 u75 75) u105 105),(R (R Z5799 u100 100) u124 124),(R (R Z455 u75 75) u105 105),(R (R Z455 u75 75) u105 105)⟩,⟨Z1574,(R (R Z7599 u94 94) u104 104),Z1574,Z1574⟩,(R Z2889 u104 104),(R (R Z4886 u72 72) u124 124)⟩,⟨⟨(R u84 Z1023 84),Z6824,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u109 Z1924 109),Z7798,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z3322,(R Z5214 u79 79)⟩,⟨⟨(R Z1143 u94 94),(R Z7005 u94 94),(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u49 Z2495 49),Z3616,(R (R Z5471 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5708 u96 96) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1409 u75 75) u123 123),Z7432,(R (R Z1409 u75 75) u123 123),(R (R Z1409 u75 75) u123 123)⟩,Z2773,(R Z4668 u126 126)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5835 u124 124) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1590,(R Z7661 u104 104),Z1590,Z1590⟩,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z4936 u76 76) u79 79)⟩,⟨⟨(R u84 Z1040 84),(R Z6863 u104 104),(R u84 Z1040 84),(R u84 Z1040 84)⟩,(R (R Z1995 u104 104) u110 110),Z3394,(R Z5257 u79 79)⟩,⟨⟨Z1161,(R Z7073 u94 94),Z1161,Z1161⟩,(R u49 Z2523 49),Z3683,(R (R Z5517 u87 87) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5532 u87 87) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1167,(R Z7098 u94 94),Z1167,Z1167⟩,(R u49 Z2529 49),Z3710⟩,⟨⟨(R u65 Z237 65),(R Z5716 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1414,(R Z7444 u94 94),Z1414,Z1414⟩,Z2783,(R (R (R Z4774 u72 72) u79 79) u96 96)⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z5848 u126 126),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u96 96),(R Z7675 u104 104),(R (R (R Z1619 u79 79) u87 87) u96 96),(R (R (R Z1619 u79 79) u87 87) u96 96)⟩,(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126),(R (R (R Z4969 u76 76) u87 87) u96 96)⟩,⟨⟨Z1063,Z6879,Z1063,Z1063⟩,Z2021,Z3432,(R (R (R Z5268 u79 79) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5570 u87 87) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1254,Z7145,Z1254,Z1254⟩,(R u49 Z2578 49),Z3799⟩,⟨⟨Z310,(R (R (R Z5758 u96 96) u100 100) u124 124),Z310,Z310⟩,⟨Z1489,Z7484,Z1489,Z1489⟩,(R Z2835 u87 87),(R (R Z4834 u72 72) u90 90)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6733,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7742 u104 104),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u109 Z3151 109),(R (R Z5010 u76 76) u126 126)⟩,⟨⟨Z1100,Z6943,Z1100,Z1100⟩,Z2175,Z3498,(R (R Z5296 u79 79) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5615 u90 90) u96 96) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1310,Z7225,Z1310,Z1310⟩,(R u84 Z2661 84),Z3875⟩,⟨⟨Z369,(R (R (R Z5777 u96 96) u106 106) u126 126),Z369,Z369⟩,⟨Z1528,Z7573,Z1528,Z1528⟩,(R u64 Z2855 64),(R (R (R Z4866 u72 72) u96 96) u126 126)⟩,⟨⟨Z962,(R Z6800 u104 104),Z962,Z962⟩,⟨Z1849,(R Z7779 u94 94),Z1849,Z1849⟩,(R u64 Z3266 64),(R (R Z5039 u76 76) u124 124)⟩,⟨⟨Z1122,Z6979,Z1122,Z1122⟩,(R u109 Z2327 109),Z3575,(R Z5439 u90 90)⟩⟩,⟨⟨⟨Z159,(R (R Z5663 u96 96) u100 100),Z159,Z159⟩,⟨Z1326,Z7413,Z1326,Z1326⟩,Z2731,(R Z4440 u90 90)⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z5806 u100 100) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1579,(R Z7606 u104 104),Z1579,Z1579⟩,(R u49 Z2902 49),(R (R Z4899 u72 72) u126 126)⟩,⟨⟨(R u84 Z1029 84),Z6844,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1943,(R Z7834 u104 104),Z1943,Z1943⟩,Z3341,(R (R (R Z5225 u79 79) u87 87) u96 96)⟩,⟨⟨Z1150,(R Z7016 u104 104),Z1150,Z1150⟩,(R u113 Z2507 113),Z3641,Z5487⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5542 u87 87) u96 96) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1205,(R Z7109 u94 94),Z1205,Z1205⟩,(R u113 Z2550 113),Z3719⟩,⟨⟨(R Z268 u14 14),(R Z5730 u126 126),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1420,Z7451,Z1420,Z1420⟩,Z2787,(R (R Z4783 u72 72) u79 79)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5860 u106 106) u124 124) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1626,(R Z7688 u94 94),Z1626,Z1626⟩,(R u64 Z3059 64),(R (R (R Z4977 u76 76) u87 87) u126 126)⟩,⟨⟨Z1076,(R Z6892 u94 94),Z1076,Z1076⟩,(R (R (R Z2044 u99 99) u104 104) u111 111),Z3439,(R (R Z5273 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5584 u87 87) u124 124) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1276,(R Z7158 u104 104),Z1276,Z1276⟩,(R u113 Z2605 113),Z3814⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (R Z5762 u96 96) u106 106),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1505,(R Z7506 u104 104),Z1505,Z1505⟩,(R u64 Z2842 64),(R (R Z4846 u72 72) u124 124)⟩,⟨⟨(R Z906 u20 20),(R Z6739 u94 94),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1754,(R Z7755 u104 104),Z1754,Z1754⟩,(R u64 Z3172 64),(R (R Z5014 u76 76) u96 96)⟩,⟨⟨Z1104,Z6961,Z1104,Z1104⟩,(R u43 Z2216 43),Z3506,(R (R (R Z5301 u79 79) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5623 u90 90) u100 100) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1314,(R Z7248 u94 94),Z1314,Z1314⟩,(R u49 Z2682 49),(R (R Z4040 u72 72) u124 124)⟩,⟨⟨(R Z377 u16 16),(R Z5785 u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1540 u14 14),Z7586,(R Z1540 u14 14),(R Z1540 u14 14)⟩,Z2859,(R (R (R Z4874 u72 72) u100 100) u126 126)⟩,⟨⟨(R u84 Z1016 84),(R Z6812 u104 104),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1858 u44 44),(R (R Z7785 u94 94) u104 104),(R Z1858 u44 44),(R Z1858 u44 44)⟩,(R u64 Z3273 64),(R (R Z5051 u76 76) u124 124)⟩,⟨⟨Z1128,(R Z6995 u104 104),Z1128,Z1128⟩,(R u45 Z2337 45),Z3598,(R Z5454 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z5670 u96 96) u126 126),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1365,Z7418,Z1365,Z1365⟩,Z2757,(R Z4564 u96 96)⟩,⟨⟨Z579,(R (R Z5815 u100 100) u124 124),Z579,Z579⟩,⟨Z1583,Z7644,Z1583,Z1583⟩,(R (R Z2942 u105 105) u123 123),(R (R (R Z4923 u76 76) u79 79) u87 87)⟩,⟨⟨(R u84 Z1033 84),(R Z6852 u94 94),(R u84 Z1033 84),(R u84 Z1033 84)⟩,Z1965,Z3357,(R (R Z5234 u79 79) u87 87)⟩,⟨⟨Z1154,Z7027,Z1154,Z1154⟩,(R u113 Z2512 113),Z3654,(R Z5504 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5548 u87 87) u96 96) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1215,(R Z7128 u94 94),Z1215,Z1215⟩,(R u113 Z2554 113),Z3735⟩,⟨⟨Z283,(R (R Z5740 u106 106) u124 124),Z283,Z283⟩,⟨Z1429,(R Z7457 u94 94),Z1429,Z1429⟩,Z2810,(R (R Z4811 u72 72) u126 126)⟩,⟨⟨Z750,(R Z5871 u126 126),Z750,Z750⟩,⟨(R u64 Z1632 64),(R Z7701 u94 94),(R u64 Z1632 64),(R u64 Z1632 64)⟩,(R u64 Z3070 64),(R (R (R Z4988 u76 76) u90 90) u124 124)⟩,⟨⟨(R Z1091 u87 87),Z6933,(R Z1091 u87 87),(R Z1091 u87 87)⟩,Z2050,Z3464,(R (R Z5281 u79 79) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5594 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1296,Z7191,Z1296,Z1296⟩,Z2640,Z3830⟩,⟨⟨Z354,(R Z5767 u96 96),Z354,Z354⟩,⟨Z1510,(R (R Z7533 u94 94) u104 104),Z1510,Z1510⟩,Z2846,(R (R Z4856 u72 72) u124 124)⟩,⟨⟨(R u84 Z922 84),Z6781,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1779 u100 100) u106 106),(R Z7769 u94 94),(R (R Z1779 u100 100) u106 106),(R (R Z1779 u100 100) u106 106)⟩,(R u64 Z3220 64),(R (R (R Z5019 u76 76) u96 96) u126 126)⟩,⟨⟨Z1108,Z6966,Z1108,Z1108⟩,(R (R u43 Z2225 43) u44 44),Z3524,(R (R Z5311 u79 79) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5636 u90 90) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1318,(R (R Z7259 u94 94) u104 104),Z1318,Z1318⟩,(R u113 Z2712 113),(R (R Z4116 u76 76) u126 126)⟩,⟨⟨(R u1 Z414 1),(R (R Z5793 u100 100) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1545 u14 14),Z7595,(R Z1545 u14 14),(R Z1545 u14 14)⟩,Z2879,(R (R Z4881 u72 72) u126 126)⟩,⟨⟨(R u84 Z1020 84),Z6821,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1890,(R Z7791 u94 94),Z1890,Z1890⟩,(R u64 Z3282 64),(R (R Z5055 u76 76) u124 124)⟩,⟨⟨Z1137,(R Z7001 u94 94),Z1137,Z1137⟩,(R u49 Z2490 49),Z3608,(R (R Z5467 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5690 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1387,(R Z7428 u104 104),Z1387,Z1387⟩,Z2764,(R (R Z4612 u100 100) u124 124)⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5822,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1587,(R Z7656 u94 94),Z1587,Z1587⟩,Z2965,(R (R Z4933 u76 76) u79 79)⟩,⟨⟨(R u84 Z1037 84),(R Z6857 u104 104),(R u84 Z1037 84),(R u84 Z1037 84)⟩,(R (R Z1990 u104 104) u110 110),Z3378,(R (R (R Z5245 u79 79) u90 90) u126 126)⟩,⟨⟨Z1158,Z7069,Z1158,Z1158⟩,(R u113 Z2519 113),Z3675,(R (R (R Z5511 u87 87) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5557 u87 87) u100 100) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1223 u20 20),(R Z7138 u94 94),(R Z1223 u20 20),(R Z1223 u20 20)⟩,(R u113 Z2558 113),Z3769⟩,⟨⟨(R Z296 u72 72),(R (R Z5753 u96 96) u100 100),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1466,Z7464,Z1466,Z1466⟩,Z2819,(R (R (R Z4823 u72 72) u87 87) u124 124)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6713,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u64 Z1643 64),(R Z7736 u94 94),(R u64 Z1643 64),(R u64 Z1643 64)⟩,(R u109 Z3143 109),(R (R Z5000 u76 76) u126 126)⟩,⟨⟨Z1096,Z6938,Z1096,Z1096⟩,Z2061,Z3491,(R Z5288 u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5608 u90 90) u96 96) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1305 u90 90),(R Z7206 u94 94),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R Z2651 u20 20),Z3854⟩,⟨⟨Z360,(R (R Z5772 u96 96) u126 126),Z360,Z360⟩,⟨Z1520,(R Z7553 u104 104),Z1520,Z1520⟩,(R u64 Z2851 64),(R (R Z4861 u72 72) u96 96)⟩,⟨⟨(R Z957 u20 20),Z6793,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u43 Z1789 43),(R Z7774 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R Z5030 u76 76) u106 106)⟩,⟨⟨Z1112,(R Z6973 u94 94),Z1112,Z1112⟩,(R u45 Z2311 45),Z3547,(R Z5423 u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5651 u90 90) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1322,Z7270,Z1322,Z1322⟩,(R u113 Z2719 113),Z4337⟩,⟨⟨Z459,(R (R Z5800 u100 100) u126 126),Z459,Z459⟩,⟨Z1575,(R Z7600 u94 94),Z1575,Z1575⟩,(R (R Z2890 u104 104) u128 128),(R (R Z4887 u72 72) u126 126)⟩,⟨⟨(R u84 Z1024 84),Z6826,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u109 Z1925 109),(R Z7803 u104 104),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z3324,(R (R Z5219 u79 79) u124 124)⟩,⟨⟨(R Z1145 u94 94),(R Z7006 u94 94),(R Z1145 u94 94),(R Z1145 u94 94)⟩,(R u49 Z2496 49),Z3620,(R Z5472 u96 96)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5710 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1410 u75 75) u123 123),Z7434,(R (R Z1410 u75 75) u123 123),(R (R Z1410 u75 75) u123 123)⟩,Z2776,(R (R Z4722 u124 124) u126 126)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5836 u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1591,(R Z7667 u104 104),Z1591,Z1591⟩,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R Z4956 u76 76) u96 96)⟩,⟨⟨(R u84 Z1041 84),(R Z6869 u104 104),(R u84 Z1041 84),(R u84 Z1041 84)⟩,Z1996,Z3395,(R (R Z5258 u79 79) u96 96)⟩,⟨⟨Z1163,Z7078,Z1163,Z1163⟩,(R u49 Z2524 49),Z3684,(R (R (R Z5518 u87 87) u90 90) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18502 ok18502)
