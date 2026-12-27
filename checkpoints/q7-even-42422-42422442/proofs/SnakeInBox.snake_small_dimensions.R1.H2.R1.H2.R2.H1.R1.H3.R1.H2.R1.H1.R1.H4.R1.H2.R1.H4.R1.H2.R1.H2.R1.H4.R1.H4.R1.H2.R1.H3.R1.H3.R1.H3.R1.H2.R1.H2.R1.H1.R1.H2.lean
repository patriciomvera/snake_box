import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s29249 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 57349) (lf 57349)) (node (lf 129205167055019) (lf 11677859886) (lf 129205167055019) (lf 129205167055019)) (node (lf 57729796874249) (lf 950362887414054962) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108541542600) (lf 9445534699940041080874) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 79791760605864921497911300) (lf 3408249) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1409168) (lf 17046683760) (lf 1409168) (lf 1409168)) (node (lf 131405666967751) (lf 7010501413119470108680) (lf 131405666967751) (lf 131405666967751)) (node (lf 70926084186193) (lf 8560172060188781084734) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1140957193) (lf 918841538044854318) (lf 1140957193) (lf 1140957193)) (node (lf 16577454263) (lf 837769594302578742) (lf 16577454263) (lf 16577454263)) (node (lf 2023635) (lf 8560036924712169029644) (lf 2023635) (lf 2023635)) (lf 9372081034555501134010)) (node (node (lf 12550627467) (lf 113259898847256) (lf 12550627467) (lf 12550627467)) (node (lf 4228309023) (lf 950373879980359692) (lf 4228309023) (lf 4228309023)) (node (lf 876647) (lf 9445831925420820168724) (lf 876647) (lf 876647)) (lf 8658034801))) (node (node (node (lf 1335435) (lf 3227973) (lf 1335435) (lf 1335435)) (node (lf 59927477723149) (lf 113261912113206) (lf 59927477723149) (lf 59927477723149)) (node (lf 8560262142083443769540) (lf 1098994320172548156) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15772246187) (lf 8781587021274110623786) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (node (lf 6863008549520194945170) (lf 810734802398773278) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843434513) (lf 8560054936911655288840) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727597867093) (lf 9445804936808404729936) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 112163273048140) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 113257214640206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368585) (lf 7674692288364302270476) (lf 14564368585) (lf 14564368585)) (lf 139105067180221)) (node (node (lf 319523) (lf 94568603549726) (lf 319523) (lf 319523)) (node (lf 140200551866527) (lf 950373880517230612) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990851) (lf 9002776810074652622884) (lf 1990851) (lf 1990851)) (lf 3514795))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 112163608428616) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 1153044113307729988) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590573) (lf 9445579740334361378866) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112709673787531) (lf 12080930868) (lf 112709673787531) (lf 112709673787531)) (node (lf 11363716799950764785700) (lf 1144001175227334686) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 114912791167120) (lf 8560145008904202862600) (lf 114912791167120) (lf 114912791167120)) (lf 1135041812513849524)) (node (node (lf 810731505810817156) (lf 83572547584016) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 138001260109995) (lf 1004392885984198664) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827019) (lf 9003056020057410568204) (lf 1827019) (lf 1827019)) (lf 70927023726655)) (node (node (lf 1026919682631049378) (lf 12080021544) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1614019) (lf 1044957720103157796) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 8560172045895129923620) (lf 15638241445) (lf 15638241445)) (lf 3490079))) (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (node (lf 1564847) (lf 13825212494) (lf 1564847) (lf 1564847)) (node (lf 130306155323533) (lf 1153055659186454644) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773485231) (lf 8560172059089269456956) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11745239175) (lf 1335392) (lf 11745239175) (lf 11745239175)) (node (lf 103915996881045) (lf 94566053969964) (lf 103915996881045) (lf 103915996881045)) (node (lf 8117540287063797563540) (lf 9445804897225986129928) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13872528070710259515480)) (node (node (lf 12282159239) (lf 139647641436176) (lf 12282159239) (lf 12282159239)) (node (lf 8389107757) (lf 1071979315988381704) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 6936777493816350752788) (lf 8389369933) (lf 8389369933)) (lf 70927023841401)) (node (node (lf 57727112241189) (lf 112161729380396) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 1153044111294464038) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 9445498668943998795814) (lf 16577847527) (lf 16577847527)) (lf 3195179)))) (node (node (node (node (lf 155659) (lf 3277117) (lf 155659) (lf 155659)) (node (lf 8633913990596238000266) (lf 102266661453876) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595147973) (lf 1098994319501459506) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 8560136020396645777450) (lf 7449976939) (lf 7449976939))) (node (node (lf 110511187370119) (lf 3506553) (lf 110511187370119) (lf 110511187370119)) (node (lf 92484965266054652776169490) (lf 837756396002148382) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 13893198023) (lf 8781388844198808289288) (lf 13893198023) (lf 13893198023)) (node (lf 13577380161132188991568) (lf 9445804926912800079934) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 9731940489) (lf 954870335600754742) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 1144016568390123578) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826967) (lf 7010528436916257636364) (lf 1826967) (lf 1826967)) (lf 70926889492541)) (node (node (lf 10671579287) (lf 10201530392) (lf 10671579287) (lf 10671579287)) (node (lf 8523341855) (lf 1071972719187050508) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 7674593222366639472676) (lf 1892581) (lf 1892581)) (lf 17249059068))) (node (node (node (lf 7158066364012550996100) (lf 3424585) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906218155) (lf 12214796342) (lf 15906218155) (lf 15906218155)) (node (lf 8560262142083443769480) (lf 950367286265937982) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727060930661) (lf 9003056036550084984874) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1663115) (lf 13087408144) (lf 1663115) (lf 1663115)) (node (lf 8929061901273685835922) (lf 9371765731446508404766) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750395921) (lf 8560090965708674318344) (lf 53331750395921) (lf 53331750395921)) (node (lf 112434676557187077582389300) (lf 9445831971600308535400) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1220629) (lf 113262784675918) (lf 1220629) (lf 1220629)) (node (lf 105016045559963) (lf 138546787516512) (lf 105016045559963) (lf 105016045559963)) (node (lf 761931) (lf 9445579719443640451084) (lf 761931) (lf 761931)) (lf 141304224653501)) (node (node (lf 1368227) (lf 102265185058846) (lf 1368227) (lf 1368227)) (node (lf 140200551768223) (lf 1153037513016737812) (lf 140200551768223) (lf 140200551768223)) (node (lf 7315726437) (lf 8707664933691781955620) (lf 7315726437) (lf 7315726437)) (lf 3293449))) (node (node (node (lf 11074117765) (lf 3473761) (lf 11074117765) (lf 11074117765)) (node (lf 61026049810471) (lf 13422690376) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947084) (lf 1071979320820219984) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930598572) (lf 9445669812326908952626) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 112711552868493) (lf 12483584058) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148170901) (lf 98963563118632) (lf 12148170901) (lf 12148170901)) (node (lf 1728707) (lf 9002893888271801679880) (lf 1728707) (lf 1728707)) (lf 2023543)) (node (node (lf 954862087049461892) (lf 95667175669776) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224227824150619963546) (lf 950362884595482632) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056403) (lf 9445795892225754628108) (lf 2056403) (lf 2056403)) (lf 115457138711701987074490430)) (node (node (lf 30239724216359) (lf 13690830888) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412161093) (lf 1071979317867429924) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 9002947946860493013028) (lf 16443547845) (lf 16443547845)) (lf 3227941))) (node (node (node (lf 1630343) (lf 3285391) (lf 1630343) (lf 1630343)) (node (lf 131403384971431) (lf 139651802185806) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306960629901) (lf 6936606350433440595976) (lf 130306960629901) (lf 130306960629901)) (node (lf 1144045712696983758) (lf 8707800054874742849596) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 13892968593) (lf 1597552) (lf 13892968593) (lf 13892968593)) (node (lf 9002857884217955877012) (lf 918829987938271278) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 729159) (lf 6125057699778824273932) (lf 729159) (lf 729159)) (lf 8523849851)) (node (node (lf 10268893321) (lf 918813495263854608) (lf 10268893321) (lf 10268893321)) (node (lf 139100906021037) (lf 950340894631034892) (lf 139100906021037) (lf 139100906021037)) (node (lf 794719) (lf 9445534687845413175316) (lf 794719) (lf 794719)) (lf 70927023808609)) (node (node (lf 1400875) (lf 11543642156) (lf 1400875) (lf 1400875)) (node (lf 5302198343) (lf 950363986388828202) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 8707709970787567370278) (lf 15503777959) (lf 15503777959)) (lf 3326251)))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 12080382004) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 950367286131720252) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 9445579735936314867754) (lf 16040960235) (lf 16040960235))) (node (node (lf 684626317392527492) (lf 3391869) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102816619602099) (lf 1144001175226744862) (lf 102816619602099) (lf 102816619602099)) (node (lf 1712209) (lf 6936723444023752441864) (lf 1712209) (lf 1712209)) (node (lf 16846332147) (lf 8781587035567761784900) (lf 16846332147) (lf 16846332147))) (node (node (lf 1712273) (lf 109964249792584) (lf 1712273) (lf 1712273)) (node (lf 1491096) (lf 927851480844189768) (lf 1491096) (lf 1491096)) (node (lf 9076798002143725928598) (lf 8781415867995595816972) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 114852675792889672658288700)) (node (node (lf 6509813785) (lf 9297870665461944008728) (lf 6509813785) (lf 6509813785)) (node (lf 34638307647519) (lf 1153044109549633548) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876131) (lf 9445480653445977653284) (lf 1876131) (lf 1876131)) (lf 3162371))) (node (node (node (lf 4630585349) (lf 3359055) (lf 4630585349) (lf 4630585349)) (node (lf 12684992677) (lf 112162668904506) (lf 12684992677) (lf 12684992677)) (node (lf 13893214411) (lf 1071979319612260414) (lf 13893214411) (lf 13893214411)) (node (lf 68726792233005) (lf 9445804915917683802154) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42332338626571) (lf 107212585173016) (lf 42332338626571) (lf 42332338626571)) (node (lf 64325524299827) (lf 900806794409476126) (lf 64325524299827) (lf 64325524299827)) (node (lf 62127843385361) (lf 7674692286165279014920) (lf 62127843385361) (lf 62127843385361)) (lf 139104664576213)) (node (node (lf 10182981059645083369476) (lf 1144030866671910996) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 138001394393267) (lf 1144052852273938528) (lf 138001394393267) (lf 138001394393267)) (node (lf 1007643) (lf 8560172032700990390284) (lf 1007643) (lf 1007643)) (lf 139104127525053)) (node (node (lf 29140078370853) (lf 116558836432926) (lf 29140078370853) (lf 29140078370853)) (node (lf 1144019321196232862) (lf 1004396186398179364) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7315693637) (lf 7674692301558441803812) (lf 7315693637) (lf 7315693637)) (lf 3244301))) (node (node (node (lf 13221798021) (lf 3162467) (lf 13221798021) (lf 13221798021)) (node (lf 1360147564766552102) (lf 113263388508236) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 114912724082829) (lf 1153049062116687976) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 9445804920315730313266) (lf 1957999) (lf 1957999))) (node (node (lf 7527046280383705464964) (lf 13690830883) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702322573477) (lf 109957605818408) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327672045589) (lf 8781587002582412951560) (lf 64327672045589) (lf 64327672045589)) (lf 17114783987)) (node (node (lf 10268893331) (lf 109960827043856) (lf 10268893331) (lf 10268893331)) (node (lf 4094124085) (lf 936823494854443016) (lf 4094124085) (lf 4094124085)) (node (lf 2056347) (lf 6936714443421567451156) (lf 2056347) (lf 2056347)) (lf 141304358887615)) (node (node (lf 88859811120682653817520134) (lf 983080) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747322053) (lf 1004407181648838694) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 9445777891021384646692) (lf 1892455) (lf 1892455)) (lf 3162407))) (node (node (node (lf 22541129293831) (lf 3457393) (lf 22541129293831) (lf 22541129293831)) (node (lf 16040452263) (lf 138552693194836) (lf 16040452263) (lf 16040452263)) (node (lf 8707854109071898132620) (lf 8707493781512778776584) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712428351662) (lf 8781695117560772362300) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 13892837511) (lf 16913031292) (lf 13892837511) (lf 13892837511)) (node (lf 11437512784544503578662) (lf 1135002771931463726) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 974871) (lf 7010501415318493364236) (lf 974871) (lf 974871)) (lf 16980599027)) (node (node (lf 972861642219094152) (lf 10200875032) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 138551150198956) (lf 950352989259120652) (lf 138551150198956) (lf 138551150198956)) (node (lf 1827023) (lf 9445588731040941719572) (lf 1827023) (lf 1827023)) (lf 8658083937)) (node (node (lf 90068884478223274941366282) (lf 98967723868206) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15503843527) (lf 1004417077522071594) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642281) (lf 8560226090190170095654) (lf 66528037642281) (lf 66528037642281)) (lf 3277107)))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1138823) (lf 1138823)) (node (lf 59926403964941) (lf 139650057355316) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668971721) (lf 1044951124644003900) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846282987) (lf 7674728333653995716650) (lf 16846282987) (lf 16846282987))) (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (node (lf 133603213615283) (lf 783713204097630238) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750412361) (lf 9445480638052814864392) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224480056519836713138) (lf 8707908152260916215888) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14026940553) (lf 927853686511222860) (lf 14026940553) (lf 14026940553)) (node (lf 34638710399019) (lf 927853680941187148) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120967257) (lf 8707664920497642422284) (lf 8120967257) (lf 8120967257)) (lf 141304224768237)) (node (node (lf 794649) (lf 900803495874592792) (lf 794649) (lf 794649)) (node (lf 105015911309471) (lf 950357387842568212) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892515) (lf 7674611236765148987428) (lf 1892515) (lf 1892515)) (lf 3252619))) (node (node (node (lf 2483200005) (lf 3391829) (lf 2483200005) (lf 2483200005)) (node (lf 15906349229) (lf 12483166266) (lf 15906349229) (lf 15906349229)) (node (lf 1679437) (lf 1044951125180874820) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 8560136024794692288562) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9887797121270329483274) (lf 11544059948) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 33538661720085) (lf 954849990474891294) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858284177) (lf 9002857859474782650376) (lf 114912858284177) (lf 114912858284177)) (lf 139104664330421)) (node (node (lf 99516071190661) (lf 138551552344160) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015911276699) (lf 950336496316022792) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810635) (lf 8781587004781436207116) (lf 1810635) (lf 1810635)) (lf 9445872513899808129212)) (node (node (lf 88255274414891845003001860) (lf 138549069316126) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1056831) (lf 1004407181514620964) (lf 1056831) (lf 1056831)) (node (lf 6778560549) (lf 9002857874867945439268) (lf 6778560549) (lf 6778560549)) (lf 3277077))) (node (node (node (lf 2617434119) (lf 3228009) (lf 2617434119) (lf 2617434119)) (node (lf 16040452267) (lf 13691191372) (lf 16040452267) (lf 16040452267)) (node (lf 121510062301381) (lf 1153051261139943532) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826438094895) (lf 8707718990081450033212) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10671497355) (lf 13826023502) (lf 10671497355) (lf 10671497355)) (node (lf 16443220149) (lf 6641611587432091074604) (lf 16443220149) (lf 16443220149)) (node (lf 102762974726248130400632852) (lf 8781695088973470040072) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577781943)) (node (node (lf 10671546515) (lf 9664462864) (lf 10671546515) (lf 10671546515)) (node (lf 68723570860085) (lf 1044951121154342920) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321741) (lf 9445471637450629873684) (lf 6510321741) (lf 6510321741)) (lf 9445881521099197104318)) (node (node (lf 1035927981531652258) (lf 98967589650476) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 117111478853765) (lf 1062965521677123622) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040927463) (lf 9445804912619148918820) (lf 16040927463) (lf 16040927463)) (lf 3309863))) (node (node (node (lf 40134926016521) (lf 3277173) (lf 40134926016521) (lf 40134926016521)) (node (lf 1425580) (lf 16912449632) (lf 1425580) (lf 1425580)) (node (lf 100949364644900102929465414) (lf 7674512142180183867400) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856946257) (lf 9445795918614033694780) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 927837191354318986) (lf 112163272884264) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12282388647) (lf 900818889574252596) (lf 12282388647) (lf 12282388647)) (node (lf 1777863) (lf 8781388846397831544844) (lf 1777863) (lf 1777863)) (lf 17114816747)) (node (node (lf 10671579283) (lf 100065759117336) (lf 10671579283) (lf 10671579283)) (node (lf 4228341807) (lf 1004406080392364044) (lf 4228341807) (lf 4228341807)) (node (lf 106390194929471084095537232) (lf 9445777882225291624468) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 70926889525345)) (node (node (lf 129204361732267) (lf 112161863598126) (lf 129204361732267) (lf 129204361732267)) (node (lf 1646665) (lf 1071972721200316458) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 9445795906519405789222) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3408183))))) (node (node (node (node (node (lf 90117) (lf 3391803) (lf 90117) (lf 90117)) (node (lf 6862972516324592599178) (lf 11677925422) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99135754527527676485877828) (lf 1004407182454145074) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638249672) (lf 7010609518202224869418) (lf 15638249672) (lf 15638249672))) (node (node (lf 79791760605869319544422404) (lf 3424633) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1466419) (lf 16912449656) (lf 1466419) (lf 1466419)) (node (lf 14027448519) (lf 7674584199774221926408) (lf 14027448519) (lf 14027448519)) (node (lf 13577380161132323242088) (lf 8560226103384309628990) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 44531361882121) (lf 954870335063883822) (lf 44531361882121) (lf 44531361882121)) (node (lf 12282290327) (lf 9371783759039157452854) (lf 12282290327) (lf 12282290327)) (node (lf 1728663) (lf 9445480640251838119948) (lf 1728663) (lf 1728663)) (lf 2072701)) (node (node (lf 837756402512576650) (lf 116558433779736) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8523341879) (lf 1044951121422778380) (lf 8523341879) (lf 8523341879)) (node (lf 942183) (lf 6272640672762163413028) (lf 942183) (lf 942183)) (lf 8658034785))) (node (node (node (lf 1597579) (lf 3260741) (lf 1597579) (lf 1597579)) (node (lf 11611234469) (lf 116560447045686) (lf 11611234469) (lf 11611234469)) (node (lf 7969930299079227113608) (lf 1099000917242314812) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9224444023324234301610) (lf 9445669807928862441514) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 8929061901273753084066) (lf 9297969747952281223198) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750395977) (lf 9445498652451324379144) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727597867061) (lf 9445831958406169002064) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013723795) (lf 112163273179212) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 9372081009808703979598) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368537) (lf 8560136003903971360780) (lf 14564368537) (lf 14564368537)) (lf 141304224719085)) (node (node (lf 352291) (lf 95668115193886) (lf 352291) (lf 352291)) (node (lf 105015642808479) (lf 1044951121959649300) (lf 105015642808479) (lf 105015642808479)) (node (lf 1597603) (lf 9445498667844487168036) (lf 1597603) (lf 1597603)) (lf 3178761))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 113263120072776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132458639373) (lf 1044951125986181200) (lf 51132458639373) (lf 51132458639373)) (node (lf 130307497500845) (lf 8707718984583891894322) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835723) (lf 13087703092) (lf 112711552835723) (lf 112711552835723)) (node (lf 11363716799950764785684) (lf 1134993975838441502) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 114912656949392) (lf 9445588724443871952904) (lf 114912656949392) (lf 114912656949392)) (lf 1103514964915290292)) (node (node (lf 954846693886673028) (lf 86871082516496) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7010609527555859234970) (lf 950350789967396872) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056415) (lf 9445777877827245113356) (lf 2056415) (lf 2056415)) (lf 115457138711704186634747998)) (node (node (lf 1026915284114751620) (lf 12214255656) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630403) (lf 1062965521542905892) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 8560226089090658467876) (lf 16443613413) (lf 16443613413)) (lf 3244321))) (node (node (node (lf 13355786375) (lf 3309933) (lf 13355786375) (lf 13355786375)) (node (lf 16040583343) (lf 13825343566) (lf 16040583343) (lf 16040583343)) (node (lf 130306960629957) (lf 1153055659991761012) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773452495) (lf 8707746011679214305340) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13892722823) (lf 786499) (lf 13892722823) (lf 13892722823)) (node (lf 134702859460773) (lf 9297978763947629002798) (lf 134702859460773) (lf 134702859460773)) (node (lf 9003002018649834406036) (lf 9445831918823750402056) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13872528070710259417176)) (node (node (lf 1253401) (lf 6715398548333900709904) (lf 1253401) (lf 1253401)) (node (lf 11658900734477227950124) (lf 1098994316682887176) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 14832804045) (lf 7674647256766074994708) (lf 14832804045) (lf 14832804045)) (lf 70927023841393)) (node (node (lf 57727112241161) (lf 113261241024556) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670170696942895236) (lf 950357389318963242) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 8560090982201348735014) (lf 16040911047) (lf 16040911047)) (lf 3244331)))) (node (node (node (node (lf 548883) (lf 3309885) (lf 548883) (lf 548883)) (node (lf 8633913991695749628042) (lf 109963242962996) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 110514274869385) (lf 1153037515030003762) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742763) (lf 8707709972986590625834) (lf 7315742763) (lf 7315742763))) (node (node (lf 84122371432581) (lf 3539321) (lf 84122371432581) (lf 84122371432581)) (node (lf 92487031319406406334308386) (lf 900806791724859422) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16040714443) (lf 9445471630853560107016) (lf 16040714443) (lf 16040714443)) (node (lf 1990771) (lf 9445831948510564352062) (lf 1990771) (lf 1990771))) (node (node (lf 1187981) (lf 918844288233209928) (lf 1187981) (lf 1187981)) (node (lf 12282405017) (lf 7600977402648716738632) (lf 12282405017) (lf 12282405017)) (node (lf 2023623) (lf 7674611223571009454092) (lf 2023623) (lf 2023623)) (lf 68727329366077)) (node (node (lf 12819095707) (lf 138548666662936) (lf 12819095707) (lf 12819095707)) (node (lf 34638576148511) (lf 1071979316256817164) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925349) (lf 8560036937906308562980) (lf 1925349) (lf 1925349)) (lf 17249059068))) (node (node (node (lf 1089541) (lf 3457353) (lf 1089541) (lf 1089541)) (node (lf 103915460059301) (lf 138550679928886) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560262142083443753096) (lf 1004410481794383934) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68727060930637) (lf 9445777894319919530026) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476885643) (lf 89619861667856) (lf 11476885643) (lf 11476885643)) (node (lf 1482805) (lf 837756399626174494) (lf 1482805) (lf 1482805)) (node (lf 62127843418129) (lf 9445534681248343408648) (lf 62127843418129) (lf 62127843418129)) (node (lf 112434528969722038816768052) (lf 9445804952201567518828) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10182836929063844724740) (lf 116559172075604) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 138001528627387) (lf 139646433362016) (lf 138001528627387) (lf 138001528627387)) (node (lf 1007709) (lf 8560145011103226118156) (lf 1007709) (lf 1007709)) (lf 141304224522429)) (node (node (lf 1400995) (lf 109961766567966) (lf 1400995) (lf 1400995)) (node (lf 860289795624386718) (lf 1153044110086504468) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7047258181) (lf 9002812838871671652388) (lf 7047258181) (lf 7047258181)) (lf 3326217))) (node (node (node (lf 13221601413) (lf 3490145) (lf 13221601413) (lf 13221601413)) (node (lf 61027123585067) (lf 13422755912) (lf 61027123585067) (lf 61027123585067)) (node (lf 100344827939109294114897932) (lf 1153037517043269712) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1067481769849749676) (lf 9445777898717966041138) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112711552835717) (lf 13087752250) (lf 112711552835717) (lf 112711552835717)) (node (lf 16443154611) (lf 98964099989544) (lf 16443154611) (lf 16443154611)) (node (lf 1990867) (lf 9445615746041636225032) (lf 1990867) (lf 1990867)) (lf 8523817079)) (node (node (lf 954862087250813060) (lf 98965710602256) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9224218816401005428890) (lf 950363984107126792) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728667) (lf 9445804899425009385484) (lf 1728667) (lf 1728667)) (lf 141304358985967)) (node (node (lf 88858040197222780681601030) (lf 14227767336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681079912863791333380) (lf 1153037514090479652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 9445669804630327558180) (lf 16443547813) (lf 16443547813)) (lf 3260709))) (node (node (node (lf 11208417415) (lf 3342703) (lf 11208417415) (lf 11208417415)) (node (lf 16040452267) (lf 14227865684) (lf 16040452267) (lf 16040452267)) (node (lf 8707854109071898132676) (lf 7231754255613330292744) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144045712696983726) (lf 8781587031169715273788) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11745353867) (lf 1335416) (lf 11745353867) (lf 11745353867)) (node (lf 1499191) (lf 954858784957300782) (lf 1499191) (lf 1499191)) (node (lf 974937) (lf 6272631652368769122316) (lf 974937) (lf 974937)) (lf 8389615675)) (node (node (lf 10268876937) (lf 918813496337596432) (lf 10268876937) (lf 10268876937)) (node (lf 139100905971885) (lf 950349690724188172) (lf 139100905971885) (lf 139100905971885)) (node (lf 778319) (lf 8707709960891962720276) (lf 778319) (lf 778319)) (lf 8658083961)) (node (node (lf 32438747504683) (lf 11543707692) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893181639) (lf 1004407181917274154) (lf 13893181639) (lf 13893181639)) (node (lf 9076870068535266164902) (lf 9002857875967457067046) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457327)))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1204357) (lf 1204357)) (node (lf 59926403964965) (lf 12080513076) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906181) (lf 1004410481660166204) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846266603) (lf 8560145027595900534826) (lf 16846266603) (lf 16846266603))) (node (node (lf 900799099506311300) (lf 3416479) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 100617462112403) (lf 6862972508620426952734) (lf 100617462112403) (lf 100617462112403)) (node (lf 44535523156041) (lf 7010510420318724866056) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662515) (lf 9445669822222513602628) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731940489) (lf 109964249923656) (lf 9731940489) (lf 9731940489)) (node (lf 1474712) (lf 927851481917931592) (lf 1474712) (lf 1474712)) (node (lf 6510288981) (lf 9002776796880513089548) (lf 6510288981) (lf 6510288981)) (lf 114852675792889672121417788)) (node (node (lf 253969) (lf 918817891967893528) (lf 253969) (lf 253969)) (node (lf 69823216672815) (lf 950349691261059092) (lf 69823216672815) (lf 69823216672815)) (node (lf 1925351) (lf 6567806592340562624548) (lf 1925351) (lf 1925351)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 3457359) (lf 1409392645) (lf 1409392645)) (node (lf 11611185293) (lf 113262180548666) (lf 11611185293) (lf 11611185293)) (node (lf 15772262603) (lf 1099000917376532542) (lf 15772262603) (lf 15772262603)) (node (lf 110016824881924623630630956) (lf 9445831937515448074282) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9887652990688889487364) (lf 10940039198) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 29140480991253) (lf 900806794946347038) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192721) (lf 8560136001704948105224) (lf 62128917192721) (lf 62128917192721)) (lf 139104664576181)) (node (node (lf 10182981059645284720644) (lf 10939662432) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 103916399583387) (lf 138546787582064) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608356753915930) (lf 9445615748240659480588) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9445872513900345131228)) (node (node (lf 55528894308389) (lf 10603986974) (lf 55528894308389) (lf 55528894308389)) (node (lf 1144019320927797406) (lf 950357388916310052) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7315693605) (lf 8560136017098110894116) (lf 7315693605) (lf 7315693605)) (lf 3293453))) (node (node (node (lf 7231862348606289805445) (lf 3309923) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745452199) (lf 116561923440716) (lf 11745452199) (lf 11745452199)) (node (lf 130305886871749) (lf 1153049062921994344) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574799) (lf 9445831941913494585394) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 918828891648401546) (lf 13691543628) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702322573461) (lf 7516979240) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135043605) (lf 9002947931467330224136) (lf 64327135043605) (lf 64327135043605)) (lf 16577880247)) (node (node (lf 10671562903) (lf 112159850332176) (lf 10671562903) (lf 10671562903)) (node (lf 4094124077) (lf 950373879711924232) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956932425629850) (lf 7674584206371291693076) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 140204578824383)) (node (node (lf 88859811120685952352403462) (lf 16912449576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840344261) (lf 950373881725190182) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 8781713118765142343716) (lf 7449944167) (lf 7449944167)) (lf 3211559))) (node (node (node (lf 40134925950983) (lf 3482023) (lf 40134925950983) (lf 40134925950983)) (node (lf 16040583343) (lf 139652204838996) (lf 16040583343) (lf 16040583343)) (node (lf 8707854107422429315212) (lf 9445363544462503018504) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9372022478413690945710) (lf 9445777904215524180028) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 13892968607) (lf 17046986878) (lf 13892968607) (lf 13892968607)) (node (lf 11437512784544503578646) (lf 9372080992216517935150) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038938879508502) (lf 7674584201973245181964) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16980599019)) (node (node (lf 1269787) (lf 94568200896536) (lf 1269787) (lf 1269787)) (node (lf 138551150149804) (lf 1004396184787566604) (lf 138551150149804) (lf 138551150149804)) (node (lf 2089183) (lf 8707800032884510294036) (lf 2089183) (lf 2089183)) (lf 70926889590897)) (node (node (lf 90068884532266470469812234) (lf 100067235512366) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893165191) (lf 1044951123436044330) (lf 13893165191) (lf 13893165191)) (node (lf 62129453998121) (lf 8707908129171172032550) (lf 62129453998121) (lf 62129453998121)) (lf 3391797)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 33538124849165) (lf 102266795671606) (lf 33538124849165) (lf 33538124849165)) (node (lf 119311039013001) (lf 1062965523153518652) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943819) (lf 8560172049193664806954) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885787659) (lf 3383707) (lf 2885787659) (lf 2885787659)) (node (lf 133602810945683) (lf 9297942726354516951070) (lf 133602810945683) (lf 133602810945683)) (node (lf 62127843434569) (lf 6936741458422261956616) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007157) (lf 9445777915210640457808) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 954875282128011340) (lf 1204243) (lf 1204243)) (node (lf 33539064487979) (lf 112157703012428) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288921) (lf 9445534683447366664204) (lf 6510288921) (lf 6510288921)) (lf 141304224768189)) (node (node (lf 794641) (lf 83570937561112) (lf 794641) (lf 794641)) (node (lf 140200551866551) (lf 950362885400789012) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990891) (lf 8560054952304818077732) (lf 1990891) (lf 1990891)) (lf 3285391))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (node (lf 15906218125) (lf 12483231802) (lf 15906218125) (lf 15906218125)) (node (lf 59928551710789) (lf 1062965523690389572) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127639725) (lf 8707709977384637136946) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9887797121270128132100) (lf 13087637548) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64325524299813) (lf 9298113863140357341214) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912724066449) (lf 9445579717244617195528) (lf 114912724066449) (lf 114912724066449)) (lf 134705544077493)) (node (node (lf 117108257235077) (lf 13087211632) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911211163) (lf 1004379691844468744) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056413) (lf 9445669791436188024844) (lf 2056413) (lf 2056413)) (lf 9335178535360133824700)) (node (node (lf 88255274414894044026257412) (lf 139648580960286) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1056829) (lf 950373881590972452) (lf 1056829) (lf 1056829)) (node (lf 15906709733) (lf 9445579732637779984420) (lf 15906709733) (lf 15906709733)) (lf 3293461))) (node (node (node (lf 4765048839) (lf 3309929) (lf 4765048839) (lf 4765048839)) (node (lf 12819226791) (lf 138552156323916) (lf 12819226791) (lf 12819226791)) (node (lf 130306155323589) (lf 1153051261945249900) (lf 130306155323589) (lf 130306155323589)) (node (lf 110621361578709332567834670) (lf 8781505966376422457404) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 11745239179) (lf 14228414548) (lf 11745239179) (lf 11745239179)) (node (lf 12148056213) (lf 9297969755648862617644) (lf 12148056213) (lf 12148056213)) (node (lf 134704738771141) (lf 9445777875628221857800) (lf 134704738771141) (lf 134704738771141)) (lf 1144050111280365750)) (node (node (lf 12282159251) (lf 9664593936) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860077) (lf 1044957718224109576) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389402717) (lf 8560036929110215540756) (lf 8389402717) (lf 8389402717)) (lf 9445881518900173848766)) (node (node (lf 1035923583015338118) (lf 100067101294636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111747289221) (lf 1071972720931880998) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798375) (lf 9445831934216913190948) (lf 16577798375) (lf 16577798375)) (lf 3326247))) (node (node (node (lf 40134926082057) (lf 3309941) (lf 40134926082057) (lf 40134926082057)) (node (lf 11678351504) (lf 17046683744) (lf 11678351504) (lf 11678351504)) (node (lf 12322848423588720623686) (lf 9445399573259522048008) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 62129856913489) (lf 9445804925813288452156) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 927837191354318982) (lf 13087146024) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12282388631) (lf 98963563479092) (lf 12282388631) (lf 12282388631)) (node (lf 2023641) (lf 9002749775282748817420) (lf 2023641) (lf 2023641)) (lf 17114816699)) (node (node (lf 10671579275) (lf 102264782405656) (lf 10671579275) (lf 10671579275)) (node (lf 4228341791) (lf 950363984375562252) (lf 4228341791) (lf 4228341791)) (node (lf 843877) (lf 9003074038853966594068) (lf 843877) (lf 843877)) (lf 8658067569)) (node (node (lf 102815948431499) (lf 113261375242286) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729796874309) (lf 1098994318964588586) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108541542600) (lf 9445804913718660546598) (lf 128108541542600) (lf 128108541542600)) (lf 3424567))))) (node (node (node (node (node (lf 548869) (lf 3178813) (lf 548869) (lf 548869)) (node (lf 8633913991695816810658) (lf 138550143057966) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 99135754527527676485877768) (lf 950367285460631602) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638233288) (lf 7231970447087142141994) (lf 15638233288) (lf 15638233288))) (node (node (lf 84122371432583) (lf 3449251) (lf 84122371432583) (lf 84122371432583)) (node (lf 32439284441139) (lf 17046683768) (lf 32439284441139) (lf 32439284441139)) (node (lf 16040730831) (lf 8560027915313891016712) (lf 16040730831) (lf 16040730831)) (node (lf 13577380161132323242064) (lf 9445669818923978719294) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5435957261) (lf 107214464221236) (lf 5435957261) (lf 5435957261)) (node (lf 16577388711) (lf 1144014369366736950) (lf 16577388711) (lf 16577388711)) (node (lf 1827015) (lf 6567806579146423091212) (lf 1827015) (lf 1827015)) (lf 70926889558125)) (node (node (lf 1302559) (lf 10201333784) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 1062965519932293132) (lf 4228243487) (lf 4228243487)) (node (lf 942187) (lf 6936723459416915230756) (lf 942187) (lf 942187)) (lf 8657969249))) (node (node (node (lf 1335443) (lf 3293509) (lf 1335443) (lf 1335443)) (node (lf 12684992683) (lf 12214599734) (lf 12684992683) (lf 12684992683)) (node (lf 8560226109437932765320) (lf 1153037515701092412) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 8707908131370195288106) (lf 1941613) (lf 1941613))) (node (node (lf 1269899) (lf 3539327) (lf 1269899) (lf 1269899)) (node (lf 8929043885775664726162) (lf 6863008537417445982238) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843418185) (lf 6936777487219280986120) (lf 62127843418185) (lf 62127843418185)) (node (lf 66528305913909) (lf 9445795942803289505896) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013756563) (lf 112163273244748) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559987) (lf 1144030862041153620) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564270233) (lf 8707709956493916209164) (lf 14564270233) (lf 14564270233)) (lf 141304224719037)) (node (node (lf 417827) (lf 98966650126366) (lf 417827) (lf 417827)) (node (lf 140200551833775) (lf 1062965520469164052) (lf 140200551833775) (lf 140200551833775)) (node (lf 8929278100447367282850) (lf 6936777502612443775012) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211529))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 116561655005256) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 1062965524495695952) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 9445588747533616136242) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95117487743109) (lf 12215148598) (lf 95117487743109) (lf 95117487743109)) (node (lf 12685058227) (lf 94566053412904) (lf 12685058227) (lf 12685058227)) (node (lf 696403) (lf 7674728314962298044424) (lf 696403) (lf 696403)) (lf 9298262528114529304756)) (node (node (lf 954862087250813074) (lf 9664004112) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9224227824150620029098) (lf 1004393985495842824) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826971) (lf 8781713105571002810380) (lf 1826971) (lf 1826971)) (lf 115457138711704186634616894)) (node (node (lf 1026919682161262724) (lf 12482723880) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663171) (lf 1062972118612672548) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 8707800041680603316260) (lf 15906676933) (lf 15906676933)) (lf 3178789))) (node (node (node (lf 1237127) (lf 3342701) (lf 1237127) (lf 1237127)) (node (lf 1958063) (lf 13825409102) (lf 1958063) (lf 1958063)) (node (lf 121509793800333) (lf 6051162634893771505672) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773452463) (lf 9445615774628938547260) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11745353873) (lf 1597536) (lf 11745353873) (lf 11745353873)) (node (lf 134702859460757) (lf 837765195719196718) (lf 134702859460757) (lf 134702859460757)) (node (lf 9002984002601856041108) (lf 8559955859918876213260) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 13872528070710125199448)) (node (node (lf 1677893641) (lf 6862972500923845558288) (lf 1677893641) (lf 1677893641)) (node (lf 103916399665325) (lf 1153037512211431432) (lf 103916399665325) (lf 103916399665325)) (node (lf 16980353237) (lf 8707664924895688933396) (lf 16980353237) (lf 16980353237)) (lf 8658083965)) (node (node (lf 57727112224777) (lf 116559775957036) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172895966150788) (lf 950362886877184042) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 9445534697741017825318) (lf 16040911015) (lf 16040911015)) (lf 3260715)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 112162266251316) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 1153044112099770418) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960491) (lf 8781496949281563050026) (lf 7449960491) (lf 7449960491))) (node (node (lf 110511187370117) (lf 3187075) (lf 110511187370117) (lf 110511187370117)) (node (lf 92487031301390908245950482) (lf 86868935114782) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16040714439) (lf 6272640657369000624136) (lf 16040714439) (lf 16040714439)) (node (lf 7852679219) (lf 8560226106682844512324) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187977) (lf 927851487487967304) (lf 1187977) (lf 1187977)) (node (lf 1491124) (lf 918844281589432392) (lf 1491124) (lf 1491124)) (node (lf 1630359) (lf 8560054939110678544396) (lf 1630359) (lf 1630359)) (lf 114852675792889672658419804)) (node (node (lf 999903581552459926) (lf 139648178307096) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216705591) (lf 1098994316951322636) (lf 69823216705591) (lf 69823216705591)) (node (lf 1990885) (lf 8707610890496253411364) (lf 1990885) (lf 1990885)) (lf 2105598))) (node (node (node (lf 872488965) (lf 3490121) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 139650191573046) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 1044957721847988286) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 9003074050948594499626) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624500363) (lf 10939990040) (lf 13624500363) (lf 13624500363)) (node (lf 33538661834789) (lf 837756400163045406) (lf 33538661834789) (lf 33538661834789)) (node (lf 62128917192777) (lf 7010609499510527197192) (lf 62128917192777) (lf 62128917192777)) (node (lf 112434676543674628493180980) (lf 9445831973799331790956) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10182981044251920580612) (lf 116561319559252) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103916399648939) (lf 138546787582048) (lf 103916399648939) (lf 103916399648939)) (node (lf 761883) (lf 8707718963693170966540) (lf 761883) (lf 761883)) (lf 139104664527037)) (node (node (lf 1466531) (lf 112160789856286) (lf 1466531) (lf 1466531)) (node (lf 1144019321196298414) (lf 1004393987374891044) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 7047258149) (lf 9445534696641506197540) (lf 7047258149) (lf 7047258149)) (lf 3178765))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (node (lf 61027123585063) (lf 138551887888456) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912724082885) (lf 1153044114113036368) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413930401964) (lf 9003074055346641010738) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 774698310208405636) (lf 13423108168) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702859460787) (lf 1144016568389681192) (lf 134702859460787) (lf 134702859460787)) (node (lf 1728659) (lf 8560226073697495678984) (lf 1728659) (lf 1728659)) (lf 8121147447)) (node (node (lf 3691192343) (lf 100065222246416) (lf 3691192343) (lf 3691192343)) (node (lf 9224227823600260169882) (lf 1004407179635572744) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056395) (lf 9445831921022773657612) (lf 2056395) (lf 2056395)) (lf 141304358985919)) (node (node (lf 88859811120685952419553314) (lf 786472) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681115941660810297348) (lf 1153044111160246308) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 8707908128071660404772) (lf 15369543845) (lf 15369543845)) (lf 3309861))) (node (node (node (lf 13356032135) (lf 3375473) (lf 13356032135) (lf 13356032135)) (node (lf 12819226791) (lf 14227996756) (lf 12819226791) (lf 12819226791)) (node (lf 8117504253868195217548) (lf 7674476113383164837896) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1076488969238724782) (lf 9445669817824467091516) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 13892837515) (lf 1597560) (lf 13892837515) (lf 13892837515)) (node (lf 34638307680295) (lf 1135002771931267118) (lf 34638307680295) (lf 34638307680295)) (node (lf 729111) (lf 6567779557548658819084) (lf 729111) (lf 729111)) (lf 8523833403)) (node (node (lf 14563877013) (lf 927820694518611984) (lf 14563877013) (lf 14563877013)) (node (lf 103916332548268) (lf 1004392886252634124) (lf 103916332548268) (lf 103916332548268)) (node (lf 1040479) (lf 9002857866071852417044) (lf 1040479) (lf 1040479)) (lf 70927023743073)) (node (node (lf 90067113590792198824411146) (lf 138550008840236) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15503794375) (lf 950367284923760682) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 9445579733737291612198) (lf 1908841) (lf 1908841)) (lf 3162419)))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 1335429) (lf 1335429)) (node (lf 33538124898317) (lf 12080578612) (lf 33538124898317) (lf 33538124898317)) (node (lf 119310502109321) (lf 950373883201585212) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726091) (lf 8707718980185845383210) (lf 15906726091) (lf 15906726091))) (node (node (lf 900803498022609030) (lf 3441021) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 133602945179827) (lf 7600842271570151194654) (lf 133602945179827) (lf 133602945179827)) (node (lf 53331750412365) (lf 7674593206973476683784) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880243) (lf 8707908145663846449220) (lf 16577880243) (lf 16577880243))) (node (node (lf 114908697043081) (lf 109964249989192) (lf 114908697043081) (lf 114908697043081)) (node (lf 1531963) (lf 954873078608461896) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 9445498654650347634700) (lf 8120901717) (lf 8120901717)) (lf 114852675792886373586534460)) (node (node (lf 794655) (lf 83570400231448) (lf 794655) (lf 794655)) (node (lf 69823216672799) (lf 950350790772703252) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990887) (lf 6936741473815424745508) (lf 1990887) (lf 1990887)) (lf 3219847))) (node (node (node (lf 2483134469) (lf 3490127) (lf 2483134469) (lf 2483134469)) (node (lf 15906218149) (lf 116560715481146) (lf 15906218149) (lf 15906218149)) (node (lf 13758980235) (lf 1153044112905076798) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 7010609522600271380530) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9887797105876965343236) (lf 13087522846) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64324987412517) (lf 918821191845249054) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858317001) (lf 8707709954294892953608) (lf 114912858317001) (lf 114912858317001)) (lf 139104664461525)) (node (node (lf 99516071190675) (lf 13087146080) (lf 99516071190675) (lf 99516071190675)) (node (lf 138001394393259) (lf 139646433427568) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827037) (lf 8560226075896518934540) (lf 1827037) (lf 1827037)) (lf 9445872513900345131196)) (node (node (lf 88253503491431971867082756) (lf 10604118046) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 516157) (lf 950362886474530852) (lf 516157) (lf 516157)) (node (lf 7852564549) (lf 8707709969688055742500) (lf 7852564549) (lf 7852564549)) (lf 3178773))) (node (node (node (lf 1105927) (lf 3342691) (lf 1105927) (lf 1105927)) (node (lf 12819226795) (lf 13690994764) (lf 12819226795) (lf 12819226795)) (node (lf 112713566560397) (lf 1071986468652433516) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574767) (lf 7674701321951836094524) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 918828891447050372) (lf 13691805772) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12685058213) (lf 139646433230888) (lf 12685058213) (lf 12685058213)) (node (lf 102762974726248130400632900) (lf 9445669789237164769288) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114783975)) (node (node (lf 10268893319) (lf 113259361976336) (lf 10268893319) (lf 10268893319)) (node (lf 8389107771) (lf 936823495659749384) (lf 8389107771) (lf 8389107771)) (node (lf 1810525) (lf 8707601874500905631764) (lf 1810525) (lf 1810525)) (lf 9445881521099734106334)) (node (node (lf 127005875364007) (lf 17046683688) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713432342661) (lf 1044951123167608870) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 9003074047650059616292) (lf 7047274535) (lf 7047274535)) (lf 3227943))) (node (node (node (lf 40134925950981) (lf 3506545) (lf 40134925950981) (lf 40134925950981)) (node (lf 11745468561) (lf 917600) (lf 11745468561) (lf 11745468561)) (node (lf 8707854109071898083468) (lf 6124985639985762959368) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856946281) (lf 8781713131959281877052) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 783713206245867654) (lf 17047249022) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 11437512784544503480342) (lf 6863008549512073887796) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1777875) (lf 8560027917512914272268) (lf 1777875) (lf 1777875)) (lf 16980598971)) (node (node (lf 3959676955) (lf 95667712540696) (lf 3959676955) (lf 3959676955)) (node (lf 1564735) (lf 950357387305697292) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 9002947938064399990804) (lf 1826975) (lf 1826975)) (lf 70926889590881)) (node (node (lf 90068884532267569981440010) (lf 102266258800686) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15503777927) (lf 1062965521945559082) (lf 15503777927) (lf 15503777927)) (node (lf 66527500509225) (lf 8781695105466144456742) (lf 66527500509225) (lf 66527500509225)) (lf 3424565)))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 1597575) (lf 1597575)) (node (lf 59927477723173) (lf 109963377180726) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107132035209) (lf 1062972120223285308) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943787) (lf 8560226092389193351210) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155211) (lf 3408255) (lf 1155211) (lf 1155211)) (node (lf 102816619585683) (lf 9371729702649489375262) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535523123217) (lf 7231889363602151653384) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727597867123) (lf 9003074071839315427408) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3422724115) (lf 954875284275494988) (lf 3422724115) (lf 3422724115)) (node (lf 67624059232299) (lf 1135019264605814860) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120901705) (lf 7010609501709550452748) (lf 8120901705) (lf 8120901705)) (lf 139105067245805)) (node (node (lf 1297089471254298640) (lf 1143997876692451352) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 105015911243935) (lf 1004406080929234964) (lf 105015911243935) (lf 105015911243935)) (node (lf 1925315) (lf 8707628904894762926116) (lf 1925315) (lf 1925315)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 3490135) (lf 4630814725) (lf 4630814725)) (node (lf 103915460010125) (lf 138550948364346) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162629) (lf 1098994320709419076) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 8781496953679609561138) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9887797121270329483268) (lf 11678277678) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 64325524299797) (lf 86869472444446) (lf 64325524299797) (lf 64325524299797)) (node (lf 114912791199944) (lf 7231979435594699227144) (lf 114912791199944) (lf 114912791199944)) (lf 1135041812513980628)) (node (node (lf 117110136316053) (lf 138551552344176) (lf 117110136316053) (lf 117110136316053)) (node (lf 138001528610987) (lf 950340894362599432) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810587) (lf 8707908114877520871436) (lf 1810587) (lf 1810587)) (lf 9445872510601273245884)) (node (node (lf 99517413499013) (lf 11543085096) (lf 99517413499013) (lf 99517413499013)) (node (lf 175930450886716) (lf 1004417077119418404) (lf 175930450886716) (lf 175930450886716)) (node (lf 16443580645) (lf 8560145024297365651492) (lf 16443580645) (lf 16443580645)) (lf 3326229))) (node (node (node (lf 1122439) (lf 3342697) (lf 1122439) (lf 1122439)) (node (lf 1433767) (lf 139651667968076) (lf 1433767) (lf 1433767)) (node (lf 114912724033677) (lf 1153052360651571310) (lf 114912724033677) (lf 114912724033677)) (node (lf 110620845065368920025317422) (lf 9445588753031174275132) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13892722827) (lf 14228676692) (lf 13892722827) (lf 13892722827)) (node (lf 16443154597) (lf 900814490990870572) (lf 16443154597) (lf 16443154597)) (node (lf 134704470204565) (lf 9003074032256896827400) (lf 134704470204565) (lf 134704470204565)) (lf 113643749955258445950943320)) (node (node (lf 10671546503) (lf 9664659472) (lf 10671546503) (lf 10671546503)) (node (lf 4094074925) (lf 1062965519663857672) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 8560054943508725055508) (lf 6241820749) (lf 6241820749)) (lf 9408965512754617893054)) (node (node (lf 1035927981061849222) (lf 102266124582956) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172896167502018) (lf 1071979318001647654) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257863) (lf 6936741474914936373286) (lf 15638257863) (lf 15638257863)) (lf 3457321))) (node (node (node (lf 79790579942186610048679940) (lf 3252619) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11678351504) (lf 983152) (lf 11678351504) (lf 11678351504)) (node (lf 12322920488879407095882) (lf 6272631650169745866760) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 70926084186217) (lf 9445831947411052724284) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 927837191354269830) (lf 107213927415852) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 16577388723) (lf 98964100350004) (lf 16577388723) (lf 16577388723)) (node (lf 1777815) (lf 9445471633052583362572) (lf 1777815) (lf 1777815)) (lf 16846315707)) (node (node (lf 12550660251) (lf 109961363914776) (lf 12550660251) (lf 12550660251)) (node (lf 8523341883) (lf 1004407179904008204) (lf 8523341883) (lf 8523341883)) (node (lf 876645) (lf 9445795896623801139220) (lf 876645) (lf 876645)) (lf 8658067553)) (node (node (lf 129205167038635) (lf 116559910174766) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535120437257) (lf 1153037514493132842) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638249700) (lf 9445831935316424818726) (lf 15638249700) (lf 15638249700)) (lf 3473719))))) (node (node (node (node (node (lf 90119) (lf 3244349) (lf 90119) (lf 90119)) (node (lf 8633859947400709554314) (lf 139649654702126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614661) (lf 1062965522482430002) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925227) (lf 7674692304856976687146) (lf 1925227) (lf 1925227))) (node (node (lf 110510650499207) (lf 3473785) (lf 110510650499207) (lf 110510650499207)) (node (lf 63225610018867) (lf 139654889193596) (lf 63225610018867) (lf 63225610018867)) (node (lf 131405532717255) (lf 8707601867903835865096) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323209296) (lf 9445777905315035807806) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5435957257) (lf 918841538581725238) (lf 5435957257) (lf 5435957257)) (node (lf 105015642742935) (lf 927843785336537146) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023647) (lf 6936741460621285212172) (lf 2023647) (lf 2023647)) (lf 70926889558077)) (node (node (lf 10551960982613777399830) (lf 10201464856) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341871) (lf 1062972117002059788) (lf 8523341871) (lf 8523341871)) (node (lf 106994141370981130044981282) (lf 7010510435711887654948) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17249059068))) (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (node (lf 11611234445) (lf 12214730806) (lf 11611234445) (lf 11611234445)) (node (lf 8560262138234951729288) (lf 1153044112770859068) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792478765) (lf 8781695107665167712298) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1400971) (lf 10939924496) (lf 1400971) (lf 1400971)) (node (lf 8929061900174174208146) (lf 819742001653530654) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 62128917192781) (lf 7674647250169005228040) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727329169461) (lf 9445804950002544263272) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7748434236364146507923) (lf 1144026468625399884) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559979) (lf 8053981280) (lf 105016045559979) (lf 105016045559979)) (node (lf 119311240331416) (lf 8781496932788888633356) (lf 119311240331416) (lf 119311240331416)) (lf 141304224653533)) (node (node (lf 1351843) (lf 100066161770526) (lf 1351843) (lf 1351843)) (node (lf 140200551833759) (lf 1071972719723921428) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876069) (lf 7674647265562168016932) (lf 1876069) (lf 1876069)) (lf 3227913))) (node (node (node (lf 10000375941) (lf 3440993) (lf 10000375941) (lf 10000375941)) (node (lf 34637770743847) (lf 13422559304) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344827885064449117683724) (lf 1071972723750453328) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413930598604) (lf 9002947954557074407474) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112709673787525) (lf 13087719478) (lf 112709673787525) (lf 112709673787525)) (node (lf 12148170917) (lf 900818886352863272) (lf 12148170917) (lf 12148170917)) (node (lf 1745107) (lf 8707745983091911983112) (lf 1745107) (lf 1745107)) (lf 1135041811574325428)) (node (node (lf 7822230218758660702340) (lf 94567664025616) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9224227824150620029082) (lf 950352988990685192) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1728715) (lf 9003074034455920082956) (lf 1728715) (lf 1728715)) (lf 115457138711704186097745982)) (node (node (lf 8412526040113556504708) (lf 13422362664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 1071972720797663268) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 8781587017975575740452) (lf 15906676901) (lf 15906676901)) (lf 3195173))) (node (node (node (lf 1368199) (lf 3211631) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 138552290541646) (lf 11745452199) (lf 11745452199)) (node (lf 130305886822541) (lf 6272523563778688778248) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773255855) (lf 8560226102284798001212) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 13892837521) (lf 1335408) (lf 13892837521) (lf 13892837521)) (node (lf 134702322458773) (lf 9371783754641110941742) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 9445399575458545303564) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056315)) (node (node (lf 10268893333) (lf 7527172381168909221904) (lf 10268893333) (lf 10268893333)) (node (lf 139100906021045) (lf 1153044109281198088) (lf 139100906021045) (lf 139100906021045)) (node (lf 16980353229) (lf 9002812830075578630164) (lf 16980353229) (lf 16980353229)) (lf 70927023808625)) (node (node (lf 1333122667058085896) (lf 11543511084) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1630279) (lf 1004406082405629994) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 8560136018197622521894) (lf 16577781927) (lf 16577781927)) (lf 3309867)))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 1106053) (lf 1106053)) (node (lf 33538124898341) (lf 113261777895476) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107132035269) (lf 1004407183125233724) (lf 128107132035269) (lf 128107132035269)) (node (lf 7181262891) (lf 9002857878166480322602) (lf 7181262891) (lf 7181262891))) (node (node (lf 110511187435657) (lf 3219847) (lf 110511187435657) (lf 110511187435657)) (node (lf 92487031319405306755432466) (lf 86869471985694) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8781650092566125297862) (lf 6567788562548890320904) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577896691) (lf 8707800059272789360708) (lf 16577896691) (lf 16577896691))) (node (node (lf 14026940553) (lf 954873085252239432) (lf 14026940553) (lf 14026940553)) (node (lf 12215287960) (lf 918844282663174216) (lf 12215287960) (lf 12215287960)) (node (lf 2023575) (lf 8707628891700623392780) (lf 2023575) (lf 2023575)) (lf 114852675792889672658419772)) (node (node (lf 253977) (lf 711652312061558808) (lf 253977) (lf 253977)) (node (lf 69823216705583) (lf 1153037512479866892) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876163) (lf 8781397866791225835556) (lf 1876163) (lf 1876163)) (lf 2105596))) (node (node (node (lf 2483101701) (lf 3391821) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125925) (lf 109963645616186) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302231115) (lf 1062972120357503038) (lf 5302231115) (lf 5302231115)) (node (lf 62129722466349) (lf 9445795908718429044778) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1155085) (lf 13087473688) (lf 1155085) (lf 1155085)) (node (lf 33538661834773) (lf 9371783745845017919518) (lf 33538661834773) (lf 33538661834773)) (node (lf 53331750363153) (lf 7231970428395444469768) (lf 53331750363153) (lf 53331750363153)) (node (lf 112434676557187076642734132) (lf 9445831974898843418734) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 83418980840614172431630340) (lf 116561319690324) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916399648923) (lf 139646433427552) (lf 103916399648923) (lf 103916399648923)) (node (lf 1007691) (lf 7674728317161321299980) (lf 1007691) (lf 1007691)) (lf 139104664395965)) (node (node (lf 1351717) (lf 113260301500446) (lf 1351717) (lf 1351717)) (node (lf 1144019321196298398) (lf 950352990869733412) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7852630117) (lf 7010609514903689986084) (lf 7852630117) (lf 7852630117)) (lf 3195149))) (node (node (node (lf 13221666949) (lf 3539297) (lf 13221666949) (lf 13221666949)) (node (lf 1360147564766552106) (lf 139651399532616) (lf 1360147564766552106) (lf 1360147564766552106)) (node (lf 130306155323595) (lf 1062977069569114216) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135037413527748780) (lf 9445795913116475555890) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 918813498284261508) (lf 13423370312) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 99517816152213) (lf 954873077803057192) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 8707800026287440527368) (lf 1744981) (lf 1744981)) (lf 8523800631)) (node (node (lf 3691241495) (lf 102264245534736) (lf 3691241495) (lf 3691241495)) (node (lf 1548349) (lf 950367282642059272) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 6567779561946705330196) (lf 1663131) (lf 1663131)) (lf 141304358953199)) (node (node (lf 88859811084653856798556166) (lf 917544) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943859833552900) (lf 950352991003951142) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9003074085041038983332) (lf 8781695104366632828964) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3326245))) (node (node (node (lf 1122313) (lf 3441009) (lf 1122313) (lf 1122313)) (node (lf 131404458746023) (lf 14228062292) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707800064226900869260) (lf 8559919828922833928200) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144045712696787118) (lf 8707908141265799938108) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 11745353863) (lf 16912769148) (lf 11745353863) (lf 11745353863)) (node (lf 11437260579116744491030) (lf 1144009971320356910) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 974919) (lf 6936714439023520940044) (lf 974919) (lf 974919)) (lf 17114833147)) (node (node (lf 14563877001) (lf 86871619387416) (lf 14563877001) (lf 14563877001)) (node (lf 138551150198964) (lf 950350790235832332) (lf 138551150198964) (lf 138551150198964)) (node (lf 778271) (lf 9445579723841686962196) (lf 778271) (lf 778271)) (lf 8658083953)) (node (node (lf 90068884532267570048622626) (lf 139649520484396) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 13490512007) (lf 950373881993625642) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642313) (lf 8560145025396877279270) (lf 66528037642313) (lf 66528037642313)) (lf 3227955)))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 1597573) (lf 1597573)) (node (lf 59927477723179) (lf 138550545711156) (lf 59927477723179) (lf 59927477723179)) (node (lf 128106595131529) (lf 1004417078730031164) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 9445588743135569625130) (lf 15906726059) (lf 15906726059))) (node (node (lf 900803498022609028) (lf 3506557) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 102816485367955) (lf 783713203023888414) (lf 102816485367955) (lf 102816485367955)) (node (lf 62127843434573) (lf 8781397851398063046664) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846315699) (lf 9445777908613570691140) (lf 16846315699) (lf 16846315699))) (node (node (lf 14026940557) (lf 1144024269602144328) (lf 14026940557) (lf 14026940557)) (node (lf 34638710399027) (lf 927853679867445324) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288969) (lf 8560090967907697573900) (lf 6510288969) (lf 6510288969)) (lf 141304224768245)) (node (node (lf 204817) (lf 7822320290746845429784) (lf 204817) (lf 204817)) (node (lf 105015911309487) (lf 950352989795991572) (lf 105015911309487) (lf 105015911309487)) (node (lf 1892547) (lf 7010528450110397169700) (lf 1892547) (lf 1892547)) (lf 3227907))) (node (node (node (lf 4630618117) (lf 3375445) (lf 4630618117) (lf 4630618117)) (node (lf 12684992653) (lf 12483035194) (lf 12684992653) (lf 12684992653)) (node (lf 8634004080183119200394) (lf 950373883738456132) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016824868412175078228012) (lf 7674692309255023198258) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 81000834017446539126980612) (lf 1335336) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987412501) (lf 918821192918990878) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858316945) (lf 8781496930589865377800) (lf 114912858316945) (lf 114912858316945)) (lf 139104664461493)) (node (node (lf 117108257235091) (lf 13087211616) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911276715) (lf 1144052852273938552) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810643) (lf 8707800028486463782924) (lf 1810643) (lf 1810643)) (lf 9445872513900345000124)) (node (node (lf 88255274378863047984037892) (lf 10604183582) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8657559613) (lf 1004406082002976804) (lf 8657559613) (lf 8657559613)) (node (lf 7852564517) (lf 8781496945983028166692) (lf 7852564517) (lf 7852564517)) (lf 3227925))) (node (node (node (lf 2617319431) (lf 3211625) (lf 2617319431) (lf 2617319431)) (node (lf 1433771) (lf 13691125836) (lf 1433771) (lf 1433771)) (node (lf 130305886871693) (lf 1099008065611399276) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856700463) (lf 8560145037491505184828) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 918828891648401540) (lf 13825761358) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12685058197) (lf 139646433361960) (lf 12685058197) (lf 12685058197)) (node (lf 102762089264516544363790356) (lf 8707908112678497615880) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114783927)) (node (node (lf 12282175639) (lf 116557896908816) (lf 12282175639) (lf 12282175639)) (node (lf 33539064504365) (lf 1004417075240370184) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510321749) (lf 9002749779680795328532) (lf 6510321749) (lf 6510321749)) (lf 9445881521099733975230)) (node (node (lf 819750800901554310) (lf 95669054717996) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125908377215173) (lf 1044957720237375526) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 9445795905419894161444) (lf 7449927719) (lf 7449927719)) (lf 3260711))) (node (node (node (lf 22541666230281) (lf 3178869) (lf 22541666230281) (lf 22541666230281)) (node (lf 11678351504) (lf 983136) (lf 11678351504) (lf 11678351504)) (node (lf 1695823) (lf 6936642379230459625480) (lf 1695823) (lf 1695823)) (node (lf 70926084202605) (lf 9003074060844199149628) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 927837190414745734) (lf 109964249595944) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12819292339) (lf 900818889037381684) (lf 12819292339) (lf 12819292339)) (node (lf 1827033) (lf 8707601870102859120652) (lf 1827033) (lf 1827033)) (lf 17114816755)) (node (node (lf 3959644179) (lf 98966247473176) (lf 3959644179) (lf 3959644179)) (node (lf 4228341815) (lf 950362884863918092) (lf 4228341815) (lf 4228341815)) (node (lf 8657838161) (lf 9445669795834234535956) (lf 8657838161) (lf 8657838161)) (lf 8658067577)) (node (node (lf 102816082665643) (lf 109962840309806) (lf 102816082665643) (lf 102816082665643)) (node (lf 8486430125394151096454) (lf 1062972119015325738) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487820872) (lf 9445777892120896274470) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3359031)))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 112162400469046) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906121) (lf 1071979319478042684) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846250155) (lf 8707800044979138199594) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403029131) (lf 3441023) (lf 10403029131) (lf 10403029131)) (node (lf 133603213631667) (lf 7822230222052832739358) (lf 133603213631667) (lf 133603213631667)) (node (lf 62128917192783) (lf 7674611221371986198536) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727597867109) (lf 9445795929609149972560) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10403094675) (lf 112161125564492) (lf 10403094675) (lf 10403094675)) (node (lf 34638576115755) (lf 954876377143345230) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901657) (lf 7231970430594467725324) (lf 8120901657) (lf 8120901657)) (lf 139105067245757)) (node (node (lf 303139) (lf 10603528222) (lf 303139) (lf 303139)) (node (lf 140200551866543) (lf 1004407180440879124) (lf 140200551866543) (lf 140200551866543)) (node (lf 1925283) (lf 8781415881189735350308) (lf 1925283) (lf 1925283)) (lf 3350935))) (node (node (node (lf 9463472261) (lf 3391835) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884133) (lf 139650460008506) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 1153037516237963332) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590605) (lf 9002857882564526833714) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95117487743115) (lf 13087653934) (lf 95117487743115) (lf 95117487743115)) (node (lf 64324987297813) (lf 86869472575518) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912791199888) (lf 7674701293364533772296) (lf 114912791199888) (lf 114912791199888)) (lf 1135041812513980596)) (node (node (lf 117110136283269) (lf 138551552344184) (lf 117110136283269) (lf 117110136283269)) (node (lf 102816351084699) (lf 950349690455752712) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827027) (lf 8781695091172493295628) (lf 1827027) (lf 1827027)) (lf 2089087)) (node (node (lf 810742502000967812) (lf 11677319208) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 565315) (lf 1044951123033391140) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 9445588739837034741796) (lf 15638241477) (lf 15638241477)) (lf 3359007))) (node (node (node (lf 10134560903) (lf 3178861) (lf 10134560903) (lf 10134560903)) (node (lf 16040452263) (lf 116562057658446) (lf 16040452263) (lf 16040452263)) (node (lf 121510062301325) (lf 1153052361456877678) (lf 121510062301325) (lf 121510062301325)) (node (lf 140203773485263) (lf 7674728343549600366652) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671497351) (lf 786467) (lf 10671497351) (lf 10671497351)) (node (lf 16443154581) (lf 900814491527741484) (lf 16443154581) (lf 16443154581)) (node (lf 9003002018649834406084) (lf 9445795890026731372552) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13872528070710259515496)) (node (node (lf 12282224791) (lf 138548129792016) (lf 12282224791) (lf 12282224791)) (node (lf 8389107765) (lf 1071972718918615048) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 9445498659048394145812) (lf 8389369941) (lf 8389369941)) (lf 2105473)) (node (node (lf 22542605918217) (lf 109962706092076) (lf 22542605918217) (lf 22542605918217)) (node (lf 7822338331541218279556) (lf 1153037514224697382) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 8560054953404329705510) (lf 15638257831) (lf 15638257831)) (lf 3162411))) (node (node (node (lf 79791760533807327459983364) (lf 3375481) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1425552) (lf 16912449648) (lf 1425552) (lf 1425552)) (node (lf 12322920488879407095878) (lf 6936714436824497684488) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 62129722695761) (lf 7674728344649111994430) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1187857) (lf 837765192699297838) (lf 1187857) (lf 1187857)) (node (lf 12819292327) (lf 98964100481076) (lf 12819292327) (lf 12819292327)) (node (lf 1728711) (lf 6936723446222775697420) (lf 1728711) (lf 1728711)) (lf 16846250171)) (node (node (lf 12550627475) (lf 112160387203096) (lf 12550627475) (lf 12550627475)) (node (lf 4228309039) (lf 950367282910494732) (lf 4228309039) (lf 4228309039)) (node (lf 942181) (lf 9445804903823055896596) (lf 942181) (lf 942181)) (lf 70926621089889)) (node (node (lf 102816082649227) (lf 11677728814) (lf 102816082649227) (lf 102816082649227)) (node (lf 57729259970569) (lf 1153044111562899498) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 8707664936990316838954) (lf 128108541542600) (lf 128108541542600)) (lf 3522871))))))
set_option maxRecDepth 524288 in
private def p29249 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbb41454cc985960bec09182a48f2b193c64a87e10f2a1f4c42f881d0f8a1e4c6418035197e2d4c5ab82ab1992333c30585b31d6607846668f4719a60ad415f85af194e31e466285bf061a0c4c17d82fd02da3d2e76385110bba18027a3cc950f26320c3e280350b663acc0f08ccd05562d4c5ab85bd061a0c4c0ab8f47194e0c2415986d90da631e47a686c309ba33127a3c1570b7a1a4c17e86c30a4614447a1c5dd0bf9332615587931906067c7a18cd30b863d1c759857b039a0bac1768ca7035a1a4c75a86bf05460da46644f478b860aac3c98c8316a62d5c0f08ccd047232c466485fd0c060ab42ca85990bba176c6538eb50d860bec7a2c5210a213d0e3c98f4b1905193e3e28793190600d43278ccd1e8a329c7a382ab1e853d3e2dd85fc9e9b0efc3c98c83006a217c40e860b088a16bc1e58cd307f216f42ff4f4b85763d2611c8cb09e8f177c3c98c83033e3d1a7a2c64f199a177c3e28793190600d40cf8f451e8f06ec2d385fc9e8b193c66685df0f26320c15a8cd31d8716f42fe464f8352217c3e287ad01361e4c6418035033e16b40dd8f410472333c327867519a2179412f827f03b203fc17c80b7194e10e42228ec31989193e30582ab0c6a193c21c8cc51d86329c7a1c2f906193b0e3c98c8305660ad463c8cd3009e3b0a7a0c2ab03521e4c6418cb119920ab415d8ca719a60be43498eb490b321f442c4f3f8c22192279ec18102fe00a23d7c88f0f5d3cee667870b0c6d3ce63068cd08f231e440064f3782fe0d1a79ac69319a53cce2e386489e6304ac0b1830e9e5f187c2a94f2d90fa2182795c7310e42027a794c4cf09a63314793c3c11e4b119c1f243cf877e16d426983ce9e471edc43e87b09e43118c22985529e230b5478847ed911a1fb278fc2f706193c763a883ac9e371534238487b8d5a04c43ce887a8e7b18242e986330b0e217c44688508e6b1cd429d873c9e33177c2fe4f1787820f9278ac06d0a213c4e411886910f13c460d38049047a06fa327c60b0346026c222864e9e1f019c0ed4f0d8b96069c16e81c08c9f193c0f8479f8f3e2192785c88d0fa13c260d380510b9a07122d7c5af077e00dc22283cf0d4e18da783c5d90bf93c163cc87d49e07161c3cf88549e030f0c034848d0bc60fda767cecf193d3bfe30581ee9dfb184c77dc6150aa53be600f81fb054d3bde34986be90ef1c9435f47938f2621da77ac7d3111e1f8223ac1a704a63bd40e185890b1611d277ac00f0022076c2c982069de7094c1024ef1823a0a223cdc79b0fe13bbe76688049ddb3b343d64eeb878201442e683e09dbf1d443c647bb878201442e683e28f3b1e743dd4ecd911a1f7a23ac1db0032081a237c4750a7211ba3c9c1a7046a08c41198223199e32c46368c9f1dbe3b3466285cd038a3b3466285cd046a333c1188cb1046631b41118c9f1dbe182c10682ab05b631e43c982c7194d3ba605d8ee790c63b9642087b28f2700cc1e0809b03460c6c08e81f30fbe1e4c3d687b5017604c421c84cf07c93b361198c6d0446327c04d8235199e182c0d18231196208342d88445006e3b347728ca7063607cc3ef87930f5a02ea772c037077e0b3c1688c7919a6134c05d83cf1dc71ec4770c87d10413b361198c6d006e08d466784450b620efc1188cb10446327c76f809b0c16068c10681a7038a16342e58cd30e1618dc42f88610f261e643ef882103e60f3c18a831b09a6329c7668c789dbf026c30581a3041a069c009802b00a206f40268cc518f20efc2d8844501761eb43d887930f321f7c41081f3079e0c5418d84d3194e334c76ec693054d21de0d38ed7198a21dc008802b009a31e476e81c105560b1c16e82d5194e334c65881a5023a1a3426981310f6a1e4c3f6828f062a0c6c18b8c9f197e09541014edd809a31e40248c6d005600441df81a70b16169c2e385cb199e334c22284d3079e20843cc87b11db2327c76dc09b043202ea76cc257040d21de76b8cc5034e06fc0e182ab05b60b1c16e82d50b16169c2e38c79194e334c6588ccf023a134c0d2868d0e161ab443b87930fda0a3c18a831b062e327c65f825504093b5e0d380510b9a070a76ac87d0f913b4e2d9803903753b4631080ad04113b3e1968cb09d9b0484153464f8c6a1f7c446885e8c9b19342c5864e8f7f226c3df40fb8b8a1cca07cc0f9003203ea765c69305a21b0a664cc8319620ae463c4adf80ae17540e74ac5877e00f41e783cb158a0fec2698c78958b334c1fd8cc8957f2b142f98ade956702b42a94a8f8152154a545c883110a204a302c60515162acc2f88ab0951b221c415c873105518163028a8f0bde2a32302c5f30bea2afa301c6050b12180a764c0a1044e0332134c26916f93b1e20984090a212df630e866c96f72dec5be85109d8b187c103442b8dfe1bf42d24425885613e42124ec3878213742e483e48c37186c30c85529d83211441cc893107120d644988448f431e8441a4ebf8dea07dc1b483489d7b1bec3ac46718c3a082a337c6710b2619ba1a2c6210aa50d0e1a2855106853aee30586329d7328dc1a989e68c7718ec32085a4957b05f40c6499b850a0bca161c28506a20b0a4c7c67b0cf239ba051c0a3157a063c4cd40a3833206544c7409f813e028c2a94eb78346092c18c81ee9d6b04841524eb3833e06da758c047019d) (ReplayFast.packedGroup 6 0x1e4c641803504fe03fc0594f398b763c1a794c793190600d43f388410f6602cc07f86aa83f301640d68b5316ae07e419683370c2e32fc12b8207015a154c658864d0e4e2b625aacf0b0f892b661db8cd483f31cf40d687931906327c0fc820f15b232c20fcc1f90056327c02c831516aa0d2479487c5111a1f7c13c8f318f26320c0cf824504c63ce40f74f299992333478ec5bb0c963b462c985fc83f31cf40d68ad903f133263c98c830b5a067c66441f983f201641a48ed104c209f2768c0db04f107e664f81f901aa31b20fcc64d0f26320c01a8b551962083c39e81ad16a62d5c3818ed10c96166c2ce8615054a154c16482cb0aca31e466981f913c93b4639e8059062a06b43c98c83033e16342d382a505563aee0dd87c910fa201c1b14cc9837606dc7a086ac96ab1cf40d68ad9858a0a9443cc58d0b36192a3ccc0d50f2b115c23485528e7b016414b830c8d5b078464a467d8472193e39683728b031e4c641819f03761f1444687df1dfe07bc667860d047233441328ad883f32d4c5ab84cf09a633142e2864e8237091412381d71929016608d81f900b21e4c641819f05ee0be465f8c9508ca0db411b8225047231b464f8ccf048e182c04d84091d9a07c214ac3130d7e1b0c2b2829488cb0bdc154ccbf076a32c214ac5231e96138208dc1f900b206b43c98c83033e0a8c1508693023604846698c790b6e00e415f81bb0f9621a43dc8f3083f301640d68793190608340fc8c9f041e0a520fcc20d03f20a561b68cb083f31e4c641821b043a07e46364059835a1e4c64182c51962016410d820f043a31b464f81f9999e028430b829a80b31e4c64182cb19a616dc1648c7900720b1465882ab035a067c0dd87c5111a1f443ef805903f20a5415482eb05ee0be465f8c9508ca327c11380a104ae080a232c247063207bc0f68581000e074a14ac7931906067c2db82ab007206ec3e588690f7206b408d8125052604c40138013003e2d4c5ab84cf09a633142328295193d1196113829b1da2162c30f83e508ca154a14ac4d3198a1e4c641819f0b6e00e40dd87c910fa201c43086ad0b7e17146668ccf0e163aec1b182950cfa0c646688cd5197e098c78e46ad89a63314267802700261e4c64185b707ca3ca421c8ccf0e160c76305863683f301643c98c83033e0b2c66985b705560b2463c803903761f3442088250f9621a43dc87c910fa1ec443087c5111a1f7c1628cb1035a2d4c5ab8c6d0d5a32540fc81e1199a1cf41548013004e046c0918131099e134c662831d0b7e0f8c76385db0b490c762c5831d08720f9239ec79319060b2c66985b7059231e401c8b5316ae0bec17e860307f23b1c5aa46ad835a0be4154801b03ae097c12d825319a232fc3fc8c9e83f30b2463c82c50f26320c0cf82cb19a616dc155803903761f2443e87b10f8a22340fc86ad035a095c053820a8d5b31b465887931906067c64f809b016603fc3548795063232fc355c26104fd1aa6122827e83f331b41648c79058a32c402c87931906067c1658cd30b6e0aac01c81bb0f9621a43dc87c910fa1ec443087c5111a1f7c3e88607063a10e435480b301fe07e464f81f1048a09246688611048609da0fcc28103f209fa354c59d0b161e4c6418039035a067c0038009013604c464f84cf09a618746628cd107ca175c00981d105d60aa218ec6070f26320c2db80bb0136327c30b8f3a8537089c10442958cea1e6202cc2ab059231e41628cb10596334c35482950f26320c0cf85b7007206ec3e4887d0f9621a443c8f25199a0c440b1829b0d2e1a2c2d0858d0f721ec40d68b5316ae1aac35684cf09a6331402c8ccf063a31b4095800b001202cc07f828104fe090c12c8cd10cea1cf218ec04b07c60f9429284650852027c0bbc3ef005101661648c790596334c3c98c83033e16dc155803903761f2c43488790d160b1465887b90b1a1aa414a831102c61aac35684d3198a01646648c6c80b30b2463c82cb19a61e4c641819f0b6e0aac01c81bb0f9621a443c868b058a32c43dc858d0b361aa414a87c910fa3c94666831102c61aac35684d3198a133c2d08595100e1ec43e2888d0fbe1f4414181ad06c604ac0048177017602cc21c80ff0c960f9413f8229001e091464f81dd063a0c6464a81e100b11aae3c98c8300721a8409946a98d16166c2c687931906067c2db803903761f2c43488790f9221f43d886a90d561c0c38584d3199e331432386490872119c1148c6d193e3d2604d80ba9e4b16542c685fc9d6f1c1c66a4b55998a2d461df84d307991fe63068eb68c1f0b143c98c830b6e334c34987931906169c2d98ccf0e5a1afa2c1c4dd0d8513462e18793190600ac01e8039006a331463c8c6d0782137479240598f26320c0cf8039036a1f2c43488790b6e2d545a8858303e216042c2860f039a073c35486ad00b21b3426882f30a661fe4449883e8b071e4c64185b7033e001c04d81cf18da160c2ea86ad199a134c2dd8cc51993012c79447998c1218ca3cac7df0fa207bc0f68581000e073a327cf2107c9102604d8793190632fc0cf840903e207b430583191e92333a204c7c50f26320c01a8cbf033e2d4c5ab87e30f321fbc3278c950f2a06ec2bf85a70b6616dc2d685b9199e334c6668cc50472180c2fe8cb10812104c2ca85990bb60c642888cc9194e)) (q (ReplayFast.packedGroup 6 0x2134444465b9136203a307c7650dd21c42303c153157918060bd818c836f00f40db45af8ac60f442704583810216063e8888d0f4515fe2f485e70a21134630e866a88cb1bec14ac6d70ead07e60d4830d060a14442f48294839b166c2cf8125054d06ce2cf859300c2076a08dc7ed0f8901662df8ec70c0100162dd864a8003098465f8059194e000418f85ae8003000412e8c948003095c64f8059194e0004669868d0f26320c15a8261197e09140cf82ed05161fc443487d70fca0994668860d0bae1192000c261197e1e4c64180050002169c2d98ccf023608a430b86490e5a1c8c56c8cb0823700140008261197e091402c8ca70f26320c64f831f04ba32540d982ed0fc621f408d41b384c232fc02c8ca7063e1e4c6418005000216b466685b3199e15ec122819f03de07e41088cb10b0231b208dc57f0af6067c3ea87ef039a06cc1454005823618342d74001800217442688cd104be32542ea800489a317442e980059d863332000c261197e091402c8ca70f26320c2688ccf04ca33440008855101a1fa4002400189a2333c1308cbf048a016465387931906000444787e1000b16bc0cf831f04263bfa000c4d1199e098465f824510ce000466a87410cee196a000c7d3000a33342de84d1199e098465f824500b2329c3c98c83033e17f42ca85df192a0bb40e9800104ae327c109860719620b6443b400590ce134466782450f26320c0cf86750cb61cfc39e8cb10c1e001401e80390b0e331463c868b0b920b7c2c1473d8e4a1e22268c4d10b86183c65882390e5a19242cd82d90d7d19f608580cc8c1f1e4c6418607041e16ba303c059194e1e4c64182ad04c232fc18b8245033e06ec3e2888d0fbe07bc2d7c257193d160611c85c30e5a192430986170c9a2d4c5ab8469013e16042048c948b03098465f8059194e327c18f82450f26320c0cf82ed021603340238c7905663bc43f888690fae1f94232c1d3000e07d206bc2550c2e0812069c0d30022035a22ac6171de510262dd8f1885fb06b417e43e58b921afa1a0c25d0bbe3c3a19cc0650a210cc6434880885fb04841698edc85531ee443487ca852b01b40ed427d814e3b620fcc7931906083c3fc811b84ca334202cc05908ca046a02cc11b05f2325417b8cbf00b20a7414f82fd05f60a4418a81ad0f26320c0cf8b5316ae183c1968331065e327c123827d03f2333c3058eff0fc61fa443e880d0f9221941548c6d046e0ce414a804706e603540a48565013d0a563c98c83033e2d4c5ab8c7900723b4c15f81b719a6078466685bd05290ce611b84390c6e1c0c1b942a98f26320c0cf8cbf192a091c77f87e9101a21943f388410f661f8c43e88210f921f7c446860b16a62d5c01a809b081216040db8f4703c2334c66682bf0b5e31e466282810782013c76385bf01fe0f8421c80b683f31e4c641819f16a62d5c11c82a903f231b401a860703da1f8c3f3887d10821f243d981b703c233342dd828101fe02dc21c83730c961cc477d41f98f2a07e2154c793190631e433e803919a60afc2c0427d82360bdc65f8059065a327c1488793190608341098ccf06e61ca41dc8cd483f3011c06a8f2b06e5046e02c8793190607e4667811b043a084c767411b823632c4162830c82371e4c641811b18da00d40fc8ccf0e7a201c66985b700b20c540cf8f350e163aea08dc1f9199e1e4c641873d100e334c2db8059062a067c08d823719623cd43858ebb0f26320c01c8c7905920c3208dc1f9199e1cf44038cd300b206b43c98c8316a62d5c08d802b007a00e46628c7907820b2475a858d0d2e09f46588f350e162b6c39d85670aca0f9213ec2c9065e0dcc0a485650aa6027c154411b8e7a201c66981ad0f26320c5a98b57023609f41558f35057e0a946588c790d2e011c0a4814106e605b42b28553013e137c154c45501a909f63c98c830e7a201c66985b700b2067c0dd827d193e0cb419b82a884fb1f1444687df03f2333c3c98c8300b20c540cf8eff048a042c13e411b83f2333c3c98c830e7a201c66985b700b20c540d6819f065e0cfc19c8cb1193e32fc79a860b023606ec0f78ecd0f8907e63c98c830e7a201c66985b700b20c540d6819f068207e40c0832f067e05f419c8cb1193e32fc79a820f023620940dd87c5111a1f7c3fc81ed19a2026c636823b02160994066800f01e920963c98c83005600f401a8cc518da119c11d80d4900f06b416586930549046e123811b00ce32521a0c73d00b20c540d687931906067c309869706620d0437a82a51962327c15582c90596083c63c8cd3007216dc0dd87c50f921f34446887d10821f7c3d88825100e08ec636860703da091479d48078f26320c66985b70c9219342e285bb087233145628ccc83f31cf402c81ad0f26320c5a98b5703f210e47908795198a31b42dc803d0c0e33244034eb790822092664c7931906084410d8ece900f0c540d687931906067c05d87b10f5a21f444687c90fbe06ec1558f35054a32c42ca832d064a327c65f81ed048a091c0ec8c948c0f026404d8c9f0452185c76c41f98e7a016418a87931906067c0fc820d047208a411d8cb10692327c636803501363ca479881f30c0e18346688f39199a33243e4887d100e3adc1b18f35835a1e4c64182ab05763cd41524eb78e06191c2c485c30cd6334c3a88eb69e77) (ReplayFast.packedGroup 6 0x3ef621a846c9f770fa423d4fb9808a0f7a429c4330aa505860b088529d833b0426a47218e42154a77dc5570d4a3bea3d0c7a110e93ede0ac80289f6b1b2c7cdc6e90ad93df614981269ef717241f04f539ea61352363c431091d1b06363858d0d813bfe2d68eb29df715a476084d89df305640934ef18c3619b2769c77f1df52b7e08d828c91371b5c3ab48938b7e0f82447c7910f69223602885cd038d2216377875691071bbc3aa487d885e11e2439c04f07c121ae32a83930e9121a6020804509c12176031851090a7056c01443d7898e0f5a428c55b1f3521363b38f7a90831b3c7be41b78b7206da22ac1a908a9035e0d580d6853706ac14d402180423be20d2c1a51de11d160f18ade8af3068c77f456b833e3b4a0e5c1a103950a360d2828c85170694145428f834a0a3a144c1a50511073e0d081ce83a706840e941f1834607c20f6c1a303d907ce0d181f283df068c0f741f5834607d21e5c3bf07950f361df83cc8377067c0dd447b8ad611ea26cc4c509b1135626284d48ad315a42bc456d8ada1d120c3c56f030d1d1e2b687468e8715b43a1447f8ad611fa23cc56b08f111f62b5847c8373067c0dc41b5833e06d2279c84d09e520b6426882c801b21f400647b790fa1eda3d3c87d0f4d207e447881e8f8f223c3e347dd90e61f7241fc88511051fd644287f48a67224c299482f912620ba3f9c8930fe5200644d8800901b2034435483d901a2172413c80d104d1ea642087a88f7321a43dc4587911a161a3c8c88d0f21161e42885868f2f214c2c34533907e14ca279c83d09e500363cb800c83a306840e84ef38ad23bca17dc2cb0d26048c17d82a496af14842b18b569f67054c0c647498ada1d227b8c5651ee11ece2b987b299a3149466846018aea180204bc1ad012d0f3e01d83ce84fb06ac13e4f0f83523c3a765c5cb1d953b760d68edc84d317941344ec583563b1275ec5731d7919c60d58670838f069c0e341c5834e07121eec3c107b90f8e1e083e28d33132c34c4127899a049a0e0c1a70381070e0d381c2837f069c0df41dd83520772101c1ab0405076e0d481da83b306a40ec41d78352075a273c4c709cd138626384e089cb131c2724437878a10da1efc3c107bd0f861e083e087ef0f0c1fb420b8356082a102c1ab040908260d58208840f06ac103448f8ae2123a3aec5730eb91d562b987548eb315cc3ac4c838f26320a153c1ad054d0a960d682a4854306b415042a3835a0a8a75ac1ad1d6906362ba818c8eaf15cc3ab475b8ae61d6a662c6d119890d060d4834088eb088c23a4fb182a205c27d7c3ed0a213eb61f584b908513eae21884709f533d1c3704fa78976108a7d2c5bd0d7a16542fe4f71898e1ad47b847b38daa1eca796c57107d61442410cf2d10413e8e2e085fe9f4303647cfc0df00513d0e21284230b7a3d0a7cdc5190eea3e6a7cec6cd0dc13e6e7ad87109f33220436e4f8989323e22545ca8b07793e5e25686869d8f069c7634f958de61bc42d24f938a7a154439d4829910a20a2668c153011e05c244cccd111313e460b882d706d93e3e371887f1f1b226c2b688990e890e36376856d071a1b3c3a24f8b8d9a1b8a795c5231e550a562ba83a70529137e063802889af131426b43d789be2d5c1eb864a95bb17c42fa8adc9f130fa42024f878d12220c442886e9f0b0f242014f2b8d723caa271c4c70aca138a7c1c181086a154a232c57308c93e060b8815706193dd62868170992f3dd44434c8999b232240f08c969063226c4184f7f807e03327bdc56d0d963dea3f8c1ab0fe13df61c98f6a9ef7195434387490fc221b27bcc2f50fee203a276c4ed09d60bd25abc4c716ad16be26385ae9eef17d428e807907d212742024f758d0e21c643988709ee7159c3994f7187ae137a303c3a10ae6181a7b7c5750c0d2af62ba8abc9e57131c2b28f2a9edb159c39c4f6b83920bd23f5c8730fd53da62638f2a9eb71b84448cf5b11213d9e3e888109ecb3d4c3704f638aca1cea7b0c4310aa53d7e2a784729ebb04dc0144f5b912622027acc6eb0d460d661ac87109eaf131435084d88f8315d43e044658736119207cc48501f13d562918c948fff14f429a87fe9ea720e44404f51811602140144f4d8d4a1b827a5c6cb0c1d200e44988028fef226c3fb46618cc2206a7a3c7e110fd20ee44d883b09e5206e36886d50b49138e29184e29033206c40c4f41914220ce43988329e771ae42b287369e6b1a8c370499b8d9a266a798c57507422af2795c13d09c53ca628e8efb8bde1b8a779c517095a15e276cc5df0bfd3b3e37887369d8f17040e04ebb8aa21cda669c2bb1b591fee44287fa99a3226c667465b8cb62262667c80f0779332637c86f70b49331626586f70d31329e2b986fb07421d7264ac4c70ac6138a63cc4c709c52d5e1e884de95b712dc218846c95b3131c26f484b909a212a04bc1210541025604a800f012d2b162ec88778b7617fa433c6510d0d219633086650b4921561488342906b1bac1aa8710904b0a1471a480985220d1a3ffc15f03191fe640d87fe8fe3185c10347ef90861f8644d88988fbf15b436783830e891f5e0ea83088fab0fac21447d1912622423e4c28506411f061cc815f1579183e2b686e90eca183c3a28891112622723d9c5d90ea91d0641a88908e7b21343e046779096))) (q (q (ReplayFast.packedGroup 6 0x2a5e2b987650ef61df45954a958ae215cc2ba8c5f137619644d74a938e0615c42b985750f1609fc5498a9d02222a5c54a8a99093e3132549c57315252a760ca89fe95271dec3b28aee9013182431a456b8ae615d42b58ae707122a4a2b5c5730aea0dec1be8a9c834b15142a188088237303462d8bab0ad6046c0d250f180c2075a877c5730aea0cdc1d850ed955e15d4581c9b30336250a557c193032a2562554c57515212a962ba8aa907120e0c1be8aa4955315cc2ba8aaf16060dec5544aaf8ae615d41bb8381155d43ae82580b2a1d306544e64a91939a06544cf4a898ae615d454485730aea0dec1be8a90a1cf015c86e50e58bca076a871c5730aea0e1c1c28379155d074602b81d0a1c315cc3b58b318f061ddc59850df8ae61e3286cc5d30bf12b362b9857521b20eca005c28f00163c0a544ca8907122b3286ec5d7039d436686c83b0a1b7029c33850d98a8a150c148834aa1af17e441e87da85e3179478742ef85e213c417750d5806e0f2c869cee3016943460178eb2a19f185c114827ca19b174c2d69073219700d475950c988223baa846c6590e8d24761f4849908f5246e48e891b00512c6634982a4962700fc084908c961f2c4c587849916312c2e2538b0a961b125c24d8b0c9617127c2568b0a962712542518b12a18f18443234fb58ec23ed27e2c5671f89431620b85bf008a0f8a861c517093215a2860c11f014a00a285fc517217b156c2b4501d8dda407285dc8a1114620cc425847909d215a285cc523011604ec0b850b78a2e12b40a550b5808a16fc20b83e0a167185c2e3822f0c952b462f885ef15a126764ce8b2aa16323a42f788cea15f17d44de50ad90e22122855c5650ace3c5a6f1c3f90bf536762e285c90e69365652485f1138d2b264e785ef138d2b1e56485ef158d32a62e582dd0d852b8668b8eb519c92b762b3863f0e712afe4de8add157e2b82647cca903ca07846474ca99bc6077c6544d0f9a1e36c41088d209a1f08541078cf29a0f381c685821b1b3133be6878d951a0e084c6774d9584323652687cd251b6a08447054cf799ee085410d8d9c99ef343c1078cf6a153091c0f750a7843239a2696d0a72152385410a8d2ca153085c1108d08a14f396470182191a39429649b85ef1221428e02190a18b8e070a494c9292142244c253890aa14312b42518922925324d4488849b1251384e709831f062e3822709ce570636384a84fc611213b0834325509b8b9607026cac21f1b2940ce02481be9b27187412c820681f7159435a80fb15b1360615a8d809a3340cc3714d05942a28ec1428a2899db3414676821304223462676cda9043233b2682cdff1b26087c6825099803e052284bc5c70381425602381488eb31d643ad86d51991424e2c883e0a12315642b4508f8ab2129c2b440f18ab2128c2b440ed81e203b4014508d813a033a845c5ed20d94226026805109c1421e2c5866ca10b3e5480245af8a4216ba841c615086d42062c985faa0ff011c02584e0a0fb41947d0507b90361d6a83cc0db01c200a281cc049207141de3758710a0eb027407b46618eae19843ac50738bf220f43e750718dda052a837c54d08d541b627e850d084d41ae25d8424a0d3004c15250678b361b0a817c6cb205d41960bc81590319198e33183ca9df305e477c50638ace41863228738a0bf17e404087a910b541760bc8552a0b7121425f5059885e11f282bc1f70685415637a83469f6f05747db50538d9a1b2c51644f389e61b8a4cdc6eb0c561c4a1c5c14f0716266a7adc7750ab63d6a828c6cd2055413e37c875ca09b3a8c72482b51b95412e76a87b0a09318c43894f5b8d463d6a823c5950d8541162e581c6a08717bc42650418e921fbc2b4503f8bba176c28844d98aae136281ec273091d40ee37890378b961b0a4cec99d03222b02811c5bd204540be3b4903699a740bc81d8cd31c8140ee15882b51b7540be6ed902f1cf9052e0a58568a073171c12081c6a06f155c7ea50358d463ea63748fa90ad91b8637090338cee15a2818cbcd184e0ab4606502f855a394a816c1f706911fe63fc88a4a0571454350855f1fa93e367a3838c9eb73d6c7ac414b9f1a210a0a2c14b00260512814cfe108fd409e35086e0a04b19543a450238b761cd22c3c58710393cce30b8f32a0431a4c361501f8142081a1acc6a706b140761c78fc2a03701240e350198d961b8280bc6110b490d6637583588f2f1e5c75b83caa02b0a44809c6fb068d40460dd8663904e1f3a32fc6630cbe1692807cc7915b21ccc09d900d8b8a0f82805c3f70a2113ce2798888a013165435f5007886a11ca802c6910d7d400e04e80cca0031bec3ae4fff89723ff61f5848e9ff717c43724ff984d62df27fbc4fb0a1e05c27fac04b07bd3fce2a784709fe317241f14fef87d221f27f6c0e300513fae1f185c508e103be07580ef00513fa62fa8f8a9fcf3f3c39d4fe58c4a1cca34cc29f0d313e6e3678f9a9fc7173478b4fe1906621227efc49510f93f761f584be9fb718443254fd9878e1a6c56c4fd7874e06327eacf6509b13f4e02583e09fa3143c0c64fcf8a9a11ca7e6c6d7074e1d727e5c3a11f8d3f2600d81409f8f1bec3ab4fc59f2a154a7e1c6550e8d3f06022803f08dd3efe02380cc9efb14bc3a141ff83fe0d220adc15b1ef9122e30d848b086d) (ReplayFast.packedGroup 6 0x3ec27c6c8e1032a22ca62fc51518bd2c0e5578b029eeb097c12d875c9ee3353415a8d1a9ecb0a5c7934f538dae0c327a2c4f50a0605c2793c151024d3bee292808f1f01330e84b81c10b961cca5e0ccc31d0e07946df44f989f23dd25b6c08f17822db2777c429084616fc78b4ed380ba00fc04947158f1e1c526fac5151e9925b625584a7092e25b2299c4c50aba14ca6c7c8db11ba00a2687c8c7118a00a236fc6df09d61b92683c87f0fc2300a644c55d0a2a322266cc6a50a2a17c464b8ffa991317bc1e48c5f9ea61b9262ac5150d42135437283c7211531260aa808902e12f7628e855d07921a945ee4c33873a2af2307c6cb0712183a618c56107922faa617c37d06ee28b2616c19703322562615c519205d266e2b0899a9847145c769448b8a72122a60fc5191df524c630b8930961f2c2c5874b0d893e2c32435c6cf10d5305e1cd901498071dac6014b458aae2d125a0c5c916812cce3748b329827010c0df41b782be3f5a0cfc19f036d1a5634a859b0b2a19b434b875c981f14847b84c038dda0df42b6c6cb0ad92fde77984ad109221c43444bf1898e3d125f5c6a117bb3d9426a4bd789320fa423c4bd18aa6122e054848a80c7018c20583f6979305f42ba86f50ace154a5e2c35513352f062cb858f0bf92ee63508ea897172e2c64481e303ca363a5d8c3c10b42163c29184e115b204f435f4bad8d9641c25cfc5510e712e2e66c8df503be373a5c3d0a512692db61e083c30a4a109a5adcd0f1a0d2d360d78cef043a33da19dc33b0aa524662b984c90786243636b8b4c9217242c24a84a31219242e48c84991215249e3c28926969b055c28849318452192a493c5a50f0224da48bc927122e0f24498429b81420a6a5a2c5130ad12d0626e83e296671d943ef4715873e3f1a30cc5d90c321692387c70f0a561c523f7c5690fde1d1a56fc51f1f1a3e2a00cc01901992a9602585c51e4d2a4e5f8820f182d26762bb89848e8b187413e456b8c461692283c1a10e89115622a8bad1782078c5a0445588aa2d140f08b5a88ab077c0f28bd68777018404843b7809242821d7c58b038506962e080d78092070a005c00b021643b2051c76b0f0629ea005c00b0a8615cc29a83bb05b2028c06b83710f1a1cca08dcadf1771035e1db83bb05aa2ccc2b9836702361e2461a8bcd064e1e2a051c3bb05aa2e2c06b8bcd01460d9c08d40a387760b5406b8b8b179a0edc5dc85730aea0ebc18580a30f02069206bc3bb17160edc29a82d705b213dc63c82c500160aac28285070a1215ac1b88703133a035c22a8b7b173e300c6198bd1006a04742db868d10f62aa426981df03c230ac5a690c5185926761db8b330ae615d43c58a93075e0c2c05187810ed62672549c5050a0e142427b8b7b04222faa2b5c3bb17160edc59983670ad60c9c08d878a8ad7046c61a43b787760b5459983b9076e2f345c8878b043e433c62d43b787762ccc2b98b8b0ad62dcc1db83670f110ede1ba83b7077515ae1dd8b8b06ea0b545998b6d178a08645d88a9306ce0ede2b58aa504a60eda56fc5050a0e142427b8adf16f52dce5e48b7304262e1a5e4c211043e2fda5cecb6d176208645e24b8b8e522a4a3c5cbff04222e421ddc3bb16662de43c58bb704222f9c0058b8b181e095413c4b8b877615cc1dc878d184d0eee3c58b330ae60eec5c5878d17212e2e2b9821b0f1a2f323c5c535001615d427b878b05b60b7463c8b9d18463b5c60984d316c326c40ca8a6a8f172ccc1b085450016150c2b98575058e0b743c5818f032a3ae44c2834706960c2c12a83b28f1714d42a185730aea1e2c4dc4b33801615d4595c9a1032a279a591c2ff163b177c0ec428f8d1a0a3a54ac03515292bce2e08af18086070a577c7cd0f5201f2576c08115cf1ea43e64ae38b26192a56fc21f185d2b360c789a0953b15142a1902c953310740494a95a1d606ea08dc57321c2046c3be8765165d1e2e3c68736876f141c2848395858a0c22005c00b04ea43b2146c60b03e1002e00583651552083415582d505ae0b1416c828d0aea2a744d1428d8aea15cc1d8828d05d615ac5dc8c33173e300c2db80390d1a047456f81ba851b15d42b983b10ad62ee46198b9f180616dc01c868d023a06ec3e287ed051a072454b8bd0834b15d44da8987032229d2005c5710ae619bc005411b8ae6438459b87711659002e86f83b700161e2c10682ab0a8a150c28285070a1214d427b811b0e721cdc114823b05960d242b58c0f16f62fac601809b0c1a0c6c0f98eef06c5046e1db878b0ae215cc54c83b700161e2c61a856b034a0e541c28a9480171e2c10682ab0a8615cc2ba853507660ec456690ef05d60bfc18a82230452089c3c6873915c62f845e68c5b023630345c881a10bae00d430485b305be06ec63187c50f9e1a343f6800a95c715c42b98a9995322b8c32b865516452b8e594878316650ede554827f0f16150c2a085730aea14d41db83b3159a0bfc1118229044e1e345ee8bc918aa2e2c62f873903be2d8408c8c4908e21a042208b1c876f307c61890df076e317a54dc5e503b12a662b98af315da1da457843958ae615d45798a9b072a2b8a405cee510152a5e03381d6952715cc3c4456ba1c615aa3c5ca930ae215cc33787030f162a5c62f8a990cb219545314a998ae215cc53486571501)) (q (ReplayFast.packedGroup 6 0x10ec51b837b02ae0c2c4e68a1106a211ec52a902b0ae614942638c0f20d6412681f85fc88f70c2c50889cd08f640ae53586a518aa29d223dc6d702ae15cc29284c717e23cb41f38a61085e0ef4407883108f6125c53a4ffb84ca44f27b5c195148d3d8e85686869eaf1ac434c4f4394220d744f34c558be23d0a618c5f10d0d2fae0d681ab06852c1e358870e955f1ae47b148e384c21d7246fc0e31e7909a636b839b20020c24134834c90773ec40144391829e0e447b547fd8cae453a3fdc5930c911e462568499160d1aee1ad8712867301a419c44d7a2a2135a307c05d005110ee02d915685eb149425d842880b72abc02d913f113a20e40c781950c1e261417a813d1ead0bd689f889f0ff620fc44e87d1107227341858a25029e21047f48a470a4a023c0b882f514aa16bc535855f18a90bd64ff86e9209209d44f3405ba2c645d40c781950c1e0aac2b7818516063fec7c68a2511be238c53d86cd0702053c21d8a6b098a14542af86a120562fac7ce8129007621fc44087f710761f444e682f505e6016c41a81c9023a28dc4ff812b1eca1c543da8ff70f2202647a8443b832a10ec52a814f07021b340c28f8d1ff6183c291813d0b5e273464a8a470d763fa443f888b0fee206417a81c913fe45c451b8355077910ee0a783810d9a061458181950ffa29ac28a86a1186240ac7ce8a47025221fc440808f0fee10ec4e68ff705ea28dc38a81c913fd1ff60a783810d9a061458181950c1e04f44e69177077a0d541b08a3713ce1bec82b87fd0fee21c443f8fe9148e023c7fb878f14ea1d5431585f10ca21a0a82bc2f505e60724141905713fd45de0ca860f030a2c0c4e6813d0ac2053c1c086cd101e204440987f70fa220fc17a8fe90392291c4ff808f1fee1c5451b8bc514e93fa628e8fe8a2eb458c185860e9feb29c452683c914b53d960bf8f649fd73fac23643af88ba3fd2116c049014208b41d782069eaf04a47ab8a6aa2e71a8441a51718e2a0e7c40d82cb05b208041a1516f8dae0e9489c516d886212dc238516b8b5a06ea82bc39f20ad409e28a9026a2d316e40dd5167870a0e044f9516580ce03d282bc36520ad40d61ec886920fe42240294fef89263fba387c8652279183e307870e9eaf157c7ab460f8c1e455a568c5f50dbd183e8b1860f0d460654568913f206a227c41f86df0bda2abc28e851514d62954523906b87a2023c8354ad1832a2b4453d5035871240d2568c70f032a2b4453c515d89361a1a568cad106193d0e54586de95a30d7c351878f08ca2b44360915c95a3183c3c7846522c20d7c0ca916314ea2abc2918ad116ae0f4404784bb1e852b463c7860315a20dbc7395163831e06544c25161832a29528afc55f106945761b78e7ca2b7156c370c5190dc1456635286dea29f1a1c3d0847e890315cc36b815720021204288460f8e1e06543078a3714f20dec1aa86eb0ac23d9c81743e589c20f9463c460f8c1e1c3e0ca8a108c1f06548ab835f0ac21a8c307914f144a0e0453a835f0d4618ac3875157832a29e28aacf010a21454e22284028dcb17bc28e883f0dca13bc7945151878e10928a7ca7b0f1e11928a6c3510779452e0aa910e9f5f1b647d751498dae0e6c80051478b8a0f728a2ca8b1f153d9e7b383bca09315841b09048a28739146b882b31b7d17ee3d985faa28317c436f470d8df61c341a484378c4210da89fc3891f6905de1e181768c773e5431d4fd98f5e1e92372c83f10521b947ec8402a27b1b5c1d2875ca2771b5c3aa4b0587120e0458245838a0e015c2c151398f1e1d5a89bc6b518f144d636b8714a2671ad4320873aa26317bc25286868c771ce439b86b10c7544be02490e2a0131624804512d8afe0772883c589220d1b6e2cb85a10db640b2895c58f0b2e17ea894c5910b3217f2893c0e90979449628a8fd4887715bc0ba86eb0875448e02e80f4a2432f345d582b318193f8e0288fe2a23f36741ee4ed18b163b4288ec2db223701340e25119883a180a877c04d21dd445e09082a6a22b16442cf864aa2271a3c35f85890db501ae0eb81d900d615fa888c0ad0415443e1f78bf08897185c1044447888e14a4225510d8fc215b2885c5f1158d224e20788929eaf14547ab51098b8e0712883c5930c8d44163858ea4a207017404840d78b9608cc06b50fb846a1932068c22701a1438687d90e0a2031b5c3ad50ff8476193287ec4f70aa543ee2c6859b0c8d2c5628a851d162943e621784950cb242ec3a450f78c2e081287ac84b21e7125484850ef8b8e071a068c0a101a13fb606e8fec83f707ec1a450e38b96071281ac6cb206943862e186bca14b1bbc39c4c5f8ae20fac5f8455d8bea15741e48c5e9d8314642ac86a51d813f761c7814a8a67109c7ee842488771f4441c85610a2a1a8426a843b0a653b0625183c91d8215a2386c5730df62acc1a4443b88761c32833c58b20cd0f5e29083d6a143172c39d508b90d205c2838c3790cae0ef4343881590e22052644c6a5191140be1af86a30e211c3e1de8f670e1d1a1632b8f870f421a127c3c65720b1390e7c386e29c2b0a9c1844dff9bfe3854721831b1cb137fe8178e0b062e37fa817c31f063238ea816c3c30992144280ac62f0d093656454819b11c92b266ca85f515913fee45a8fd7832a239205fc0bf018a00a27d8c523026e) (ReplayFast.packedGroup 6 0xff41e54d6d9d9a15e2593c6030b7a0bec16586930bfa40fc29086c28d5f134c5a88f130d5d028e0518b269acf055c2928fae9ac308c416a81c09aaf026c6a8c60b03e5353e3ba915a99ef1e0c68c405b8eee016a677cd4f19de33dc15d82ad1acd353e6a78d511b720adc6d24d51855e0af46d54d4f9a9e35441588d5699ef33bc6b082b51ad933be15f82b9056638fa675ccef19ee088410b8ceaa33319e4404519782260a028cac113007e3b2220fc16f083e02520dcc5b7057e00e40dc4007839e001c0f84fbd8a4a05dc014808908453d067a0908c9233023c292856307a216bc25d8919084604dc0bb80c11f790c76109831ca32704740954eb59d6a464c6ac82af1b59464e15c82ad1ad13ad66dd8d6f0566390259accbb07fe3992169c2d31d692c9e593876f0f0a2cba593cb270ee22cd28c8c00f00360524624518f8542025c09181708307047c0c1518da20e3d3a8c5c5570ab2294a7adc6cd1eb5346628c8d18a313029c10546dd87421d1475e46778a3217bc77986770db9461e44b884b1689461644a883f204d460e02191818b820712885c0a704052bde26684c702911c863988720958f442c56385f515ed422e291813b211545fe34982a2a2370b9c88d517d8b521754200867f0bf145ee2d5850722f30f2c40f87d29ed3148c7b44109821202740488029224605e4793461f8c3e08228bbd02b181544fe41887e1227d03d624783f301e945d616e90e2a01715fc805488f8c3e0812096c88f025945c636787710295455e2b286ef0e651b1626384cb0d8945461c39024a29f1b5c3ae513f88fe11f42778f7ca2231bec3aa510f8c1a092c0f741dd8026003c152859503b909b617f826ca21b0ffc1e54f87842e15e2136c26d03ad188631082069eb714647ad4cc999921c3a59bc77d166d2f1624b8f8689b31dec5e2448b8a9e122a14ec51309b105fe0bf829c89ab144c26a46998da61a6258ac51916293b4e0848ed29893149462450f98c424442807c565201d42de3b690b6978b15845e24b378ee22cda874c39f200141ae2f98bf6a0af0f141e08472a06b1ba4389502b899a132c1524fe58dae0e9439e870e9eb3156c7ac4fd58bc619b260acc15041e2fba7cbcda31bae086467e429d853a3c9a7c7c6450e753dee3528f9c90471ee441144d58aae135235dc6eb0c5a1aea7b0c5711ec13dae736870b1d3d215e40f88569ecb10c425a8ffc9be31a945a2867715a133366668dc303be37c2743c5ef17ed333e377913c98570fc42884b41809e108a582c6a5185524862ac90f8901b0bac18647db8dda061a0ffcf3d03fe00a23ebc5f11f151efe0a8813502e11a0e1cb87d68adf027c06a44f398f2139c2908eea89e3171478b44c582421206026814888770f244904391809e2d021c5ca230792287a154c80d0fb50a7e2f78f96829f13847bd8c7881c343a40a780e10bea14741fc8603032a1e3453a8a7b0d960e243718e8710fe222c3f088190e920ef432a89ff04ea09544f38e2b041e085410b8dd11a860edc75241878d963e3a0a7d163087603840c3814f061a065450882a914ea0fe430186ef0bea0e6c36b875d0ca20e2c1c88a55053e09e41b480c90c8a1cec34d8ad1110e21c46188491093611c42188a60853f1944333827514c23d0c24d829f07790e461cd8a7507f210e42528c891d061204535438b8ca206541c289ff0cce0e2c530414fa2c606540a780e0830f06548b180e1146e29d40ba837b029e28441a883bd101e204c3df883f1e5213c40c3414f887617d428e856f1e5629ac262830b144a053c3668f8b09e621fc1f487f714c20e4407489fe8abb159c064864522d914c602681be87170fa424d914e855315942b38a6b14aa1a942ae4269855206ea070d1631ed606541c58269011e14942988f81025210ec53d8a110d960e240708a6b0a2a1a946fa8fd510fe14ac88640e1939a1bd42b280e113fe29ec3658a750f1a19542f88749113e228441f887122821a0c34d8fe481c3303c2b28919038a28444e68b6d061a238407083971e7a3afc4f3878d036236fa298c30b160a10ec795830b14f627345358a250a2a053c53a85f11f1621fc3df87e10ada14c40c34815826a3d9214fc815186109a60ca91631ed60e2c21d829f030a10ec134830c853f06141348a251e560d9c535851521d21b3414f89ff07221fdc43f8bf19f1617c453a429f87021b340a786f5073e29d42f88f8b10fe1efc3fb82f305060d1c0b9818684d3149404786f502ae0c2c1cd86d7053e05c44e68a1114ea400453582690ca2052466c800f0022013c248842307d63fec07e49198a4a04ec81a42698dae133408f81211e5a09a214fc15707361b5c39e90010a4a24642b986f5098e303c2b28bf1221e42e479683ed1e7a186c134829f0b49121e0ab86d707361cf480085730dea131c2b285231232144479e85e307ee121c2a9473d835a06a418444818a46131c1cd848109790e2e8b18195146e05d41bd838b14f6300c45188a50e7a20646678a25029e061a667c30b229a28421c5d1631ed606541c5447b8be245121c5c38b14d6145423d8a25199e3ae453a90e90d9a17c47c5887f0fee0e4413a89fe999f0e2c535851508f628943668a3706f629d41de8813107e1b8c2f890e8871711ec5128a3706f610ec7958a1106a20e2c3fb8cce88f7)))) (q (q (q (ReplayFast.packedGroup 6 0x2b52334d18522e510ee1aa855f0a2a1bac3bb86a10e2103360668d9522be2db445742c38a4a2432066c8ed0d76033421d8565078219a42918f2b09c22b64094869b058642c436f42c3802e009c011801d10fe22043f087f3180623d44618f990586343a334c8e50b470664457443b8b3a16842d185970b1e249c21d893a819b23b4066878108771e0c49a40cd819a24a425e88ed22560f0421d8913125e248c1e48e8d0bea23ea21dc0cd125212f435d88ed162a44ac46c86690dde20d43288657119e0f042f78e8d087623e484783c9108e240c41f913d11ee242247cc017004e008c00e891b12022d1489e8847120e20fc47bc6cd184520d649484bd162a44ac46c83c1002e009c011801d106a17bc746843b11ee246c5a2884910e230c447c48f7a11e3f847f7443b887624b241ac9291222243c5a2884910e230c447b4669925212f446c83c10b3a165c334878d1d423a4c3298916819b237446786bb11da23942ab80cd11d21e0c2b383c1078a17bc41a88b188e6045c23548358c4a2fda066c5670782005c1e280230982033235dc8ed0b42168c2c7859d0b2e23643c786bb1162249c35e912b106a2e1c49c8bb9125920d647888d90f1e1aec458849f162a16842d1858f0b3a165c4938017004e008c00e855b0ad221143e888350d42363a458c913127624d449e892f09321e0c5a286a12262211235dc8d907821aec489893b126a24f424c87830dd6156c85f88450fa220d4817869b120a2e7c0cc88b08d7723641e083c50b3a16842d185970b1e249c4858937122a24fc24f90bf0dd60d542ad88450fa2136438986bb124a189447e856320ae11ac06484c0921716842d1858f0b3a165c493912b1762158c47290b1121612f474d4bb1a2be2ec445751f79bae35241088e2ea3eb0df47a54f9989920f0c291890c99d7148c2b284e08e231c443e88f98819b11b4235864501992d365a68ceaa3e7154439951f18336255a8afc19911c944c63e8915e9f13148c2704b9f8a4644c259bc5490a861442598c5171f112cbe29e8b9e96132cc459b8b2e95af0dec5844ad595ae1dfc56a42e384620b8a8f7c56515b147b612e8f0ea3d71b5c3c642e1809a0b840df518784462bc27d4c55b230e0d62353c6a705391d863b08fa89e0706842eb8f02a3d3039c337514d8ace3d82814d0c307d240a223ec47d13dd22962568b4488fb11f41c384e981ca275a23ec9e923b2279c23e80e50f82275c4ee901d114a20640cc8973061645344ec447d93b6476407289d710d61954450883301ce278c24f847f08fa13a4297852922e1479e44c901c8adb127c329856ca3cb17bc0c35043870e410a8f1c54f08d5071e00881c6a26304f427247a187d2124c32b91310f4221f28f0c153031a03941d6504582a630ca5aacb5521a1402e84490449e2b3c54805509b84ae442a82ec4cd20b90d161a2834c90bb217404942d38d260b4a171c2e3213521060a688409d63027475851df8da20a8a886c0312219477625d847095370bfc54d45e783b22a6c2f3875aa3b705b40b38510a3b327ac3c189e6904b0ddc41251d7864a0b14151432986520cac3ca51d58f4e01f2449c45d1125474e12f90e4a25b1444182912ca3a3045c14051cf8a462b625a8c1e316a1435e12e827696a317541ff80310b6245ec283862f21ad208e01d8b5082d30f3c01d84d31045017e02f81690121473612f81da851f0474147467d813a19f28e5c16b06254726022900ca38f00b421f910ca38b1ca432651c385ba425a411c82302654706171904490f7134c01d811d0d1a0adc43d516584ba45928dfc78101c146f634a82a6a34306dc2a88fcc923b3edc288456da3422d120a5c7690a3212640a5891d106220cc42188a10ad214ac2b6414b8a321b2c297852902953ea635086cb1f51042602e803f02113df68618659108620c43f08f7d17ad46ee2b3864522b546e62b2855292431dc41c389209fcf159c3228fe6a36f12143374ef78b960d0c1688ef6a0931704824511b8b96446a569c7670ed22b4a886c5ab221946d60be86fb07420d2270cc1010165001e2eb860d0492001a6c4ce191b12078c6664e19835e07946664c9f9c320ffc64f51b39cf638441248deca24b1b2c3b591249e97157c3508f4a80b71c0c02d51258d4a4492580c38106f62c027eac60b013602ec771ceed03e12a7e55c8a9e958706b40d5834c9547132c1534a8d951a3dda550cab915412a7e54f8aa2957702a407b4ab995762b0c3538ab895771a8c3528aba9ce33b8c05d4a9f8d422a7a486c573121921760aa885c8ff716243fd4e6b8a22186c7ea4df58d9637d24c7ce6b131e399c33a8e689cd739ac738867f1ce944168828ea883f700a479e81faa35b05ac8d651b1805e07445aa8eb2a35f08c460951ad8082043488141f980d60c0c0fc51ab865a0a9a8d4c5b3043e432a8d3c8310fc221f427787428e831d048484fc38dd23f0a8d1c17d2345469614a8551036d214e42985a4a3470e7475f406d80da076a177c1c9101e1fdc17751a1a27e210a8cfc35f0779467632d838ca33739e46dd82131c21456e37a83690e7121a6434814e9e27030c06580288fb7057c0c6438f871e1f6a6dcd14f0dae0bc41844797877e1e5a139c75104e619ba6d5c2670bbe3c3a2b5c4c90996151c2a4856a8d5f16d43574da5887a) (ReplayFast.packedGroup 6 0x163e2648bed16da0ebc0998bfb021a00e40678bf30b5a083426683cb0cc63adc0f087cd179e06ec8b282ab0566163c5f144c996da0ebc0998bfb021a00e40678bf30b5a083426584c7099a01147f885c908223c5c5f78439099206ec15582b305721b145f18be506d20a9a264c3af008a033c5f987cd0f9e3b9441e84c903522f3c0f08c23115513261d78bf9099104ce1d7810d16da083401c80cf17e616b415f81bb0f9e20f43e68ee5075e04cc5f680450b222b9c5e781e1184622ac264c3af16da083426484cd00ba183c0148b71013202da611c3af008a033c5f984c700ba024c1fc84110f3a2fbc082867f16e22a945fa4ae7875e01140d48061012610445f78bf9099213341d7804503520184014809916da08340678bf30b5a06ec3e68ee5016e2b9a2c8c3af008a131c21c8fb91e2e13c4208859117ea2fbc2208ae78c1e2dc23cec5ad03c217542fc413396da083401c80cf17e616b415f81bb0f9a3adc3e587b9075e134c09940cf875e2db410684c7218a2fb401e85b9184630b45cb80cf15ce2fec26982bf03761f3475b879d0267208c1fc809502c604ca573c2d915cd30b661183af098e43145f685b9007a2db410684cd02d601040a3809505560fe420e81bb17de1f3475b83cb087a10fc5fa823b16e1033e5f28c23075e131c8628bed0b7200f45b6820d057206ec3e587b9019e2fbc20e809502c6464c0998be309a62fec1658ae6819f12445b6820d075e131c8628bed007a16e45f282b903761f3475b8c230a8e14dc0678b7108da10fc4a983cb0962295a067c5470a6e00fc11d809d08d6033a611c10d075d2ff626384cd02d601040a14bf98c1e04145b84bb187f202521d7cbf917de0ebc5a3802f06822f3c0ef805717721f343d48bb101fe042c03e808102ca0fe41fe8b9717da013c1ef4bb1968e0ebc1a08bcf03be00bc5d84bf9875e2d1c017811106822f3c0ef8bb197721f147858bb0875f2d1c5f98c2317f20ebc6164bf997e6308c5a3802f03ca2ee43e7883d0b5a2db462a8bef17fa2fe42e985f90cea2fd411d8c2c98ab308c5a3802f03ca2ee43e7883d0b5a2db40818b7104762fd433f917d0bf22f3c2e891ec97fb2fcc61180ff168e079482d8bfd185b04045b84c23968e00bc2d681e517721f343d487cf107a1f147858c2317de04445d8cbb104fd308e200808100ae2f3c8f682710ba22fe433d85f897fb2db4106843908ba198c5f64bb996da083475981b50b6e16b41558bfb15ce2fca5d8c24504ca09745fc90e7179d2b562ec8ad4970f16fc21143af898e0eba5b6cbb1170e2db44de8bb916e2042c1404bb9843e086c5fa872917c92ec65b685490a021e3413c82811eea2f3c0ef810d168d011e16b8046970f1e3c5b6cb6d01462ff25b6c5490a021d5c3aa826304f124561ff8914965b132c26386c2962b0b6449e4b0982e20f02573c4cb098e249a56ac4cb099216ec80b4ad38c2219b21d7c3f907fe10045f683af17dd011e0238af6927b1cb449e43df8a8e131c29b8feb07bd183e01f84c9099a0274307465d89ea43f2154c2a90cb92a6e2e9802f03ca10048398eb2927f111461b493d8b861b12335c5890b1619aa49dc441187524e66fe8ea903c6338a49bc57109fe12242a949358a8e123a497cb090ee21dac3b28b2c925b0eac89d83b092530cf45ef49278b7a1b0a492c02f036a2b9c041457d8afa07ca0f7c60d049207ba0e5c1cb1dea15e219ec60d0492439c77a81f086770cf419d4923805a040c040491b985a26140cd8940922f0fec33146af82fa404a01dc03b0d5d2456018917a8cef1dfc33b49138f023152331c03d0cc51af611586bc90f716d443d49118b623692487c7751eb10c762d9831c92171dbc8a84909845e3cca137c26f15350a3e15b828e920f08e48e2490585ee475a411c5b510451b4e37e86d28917151c2454903808645d20d2c23303490ede12083b6886f02b421b4621815a1882386c5390e191a1624b868492031e0466c48fd8a46403a47dc77f1d0d23d63bb8f3491db1e0461848dd8eee40ba46cc5151ef50d662af83588da71b4c7ab46838db21a0a46ac687215a2d12467c153217241f2461c03f20051a6637e8698917f026c73846638b72198c0cf48af80c2474a403cea51bae079466f42f1809a0b6c0df427184e20bc23bdc5b31d650b36166832f024a3b7236dc2b3056e376a35ec2d5041119ce2ba85530a060632104c1c1037e162c00882088b4716cc86845a18a4a02340b8459d84d6436a2c7c8070f823b721e0d16312de06644d940cd8ef60e1c7e140278d361a845cf895680470f0434d86a30d42230c5cf88dc802f3f5c00b401d81c22c0a00bc8e5116a03344658017119e15d42d181530a461f0436d401791f6233c45788ed11b2005c2ce85a1004e008c2cb858f003a23543c486bd11ea23c46c786a1117e091432c86731d5d1d2632c83870e9123561e284c9179223ec46788f511aa23b436588d9124222fe27e8c33117d23ee46785750f821b6c0a985a2919f233c47ccf310a1e1e3c7e548cf878a13245e488d5115e2364476851921e6210c418849520b2194441ac835194d22be3c188ec90fb3f2c41ac50f1e6113ae24a855909d613bc2b48fe110f91d0e2ac842f2176469c3a1884309d615a23f9c84b211d1c4636585190dda1da47ee46bb95a6)) (q (ReplayFast.packedGroup 6 0x247c5a98c370216151c29b846d0846110c52083ff1886043408884230c050cf604d81df04220cf2221c10d0222144448f8b53186e2d1c21184c7166e0b544998443148e433c0678547098e0ffc1e48c4312560d0456a8bd3091e311c58f865304922c944718aea8887110c222810d02222d4c55883ff0f0a2fda558cab1032a26aa558c1110a96063407380e50f0a312c1398c471486195c4fb493394da0f24524491f8a222d1c08581110a8e14dc236810d08462ac458d8b4f080230e448f82d50946124c2528b2112662b54247491f821a2d3c2008c39021604442a3853708da2adc2568b0d123e2c5c074848f01ce2ba456a8ab518760e143408c291dbe30fa58dc111021a042c2a3853708da10fc1fe83fb16b22d2c55bcb1b032a2c3c0738ab69697042c08885470a6e11b408684ad161a247c58b80e9091e039c5748ad5156a2d741c2868116963b7c5b24b47821604442a3853708da04342118b8116722dfc1fe8ab19482291c58784a701ce06545584afd8ace11c22c1c02d0b052bd6085907495cf158c7b04ab98ac63eaa4ebc5c10bf91de62b3846c8e8334ec0808cd48df31de43a0431f995a326c18f8ca48def1bdc37c886520f51c1665c8cbb0e0a32d24cbcb870c05243e72e890f1c8124ee0078fc8921f0c7c7084895a09602da3a0c4a70e82266a3a6c6031ce50f961f28c908e97055c78a83088dcf16fc2de8ad886f706dc18742098026024a0bac6ef02ea285c0ba820913e20dec373855107523eca1bdc1750583243c50842098dde1bec1b7817510f60b041bd88950412091437c874b0e9a462454b91b28e971b9c0ba8a110e96243e0ca89a4912b1ddc3be817515f91b9e160830e86f70de41bf8af4858315440db8175142a016c4d2417582ea15440db830c82eb05d437d82c106f626a2160c2c102ea1b9c53b87f580b626ca373c35f0efa06544db8f67121d0f9649d8de687733d440b842c18aa21b9c0db82c107810d664ee837913ad0b060ba86fb05820d641bdc05b14750d6637382c10aa206dc4cb42c18aa21b9c0db817506be1bbc37d836f0dee14ec1bd8ae70506445c1f286c115720ee417c8deb136226dc4cf8359112a1fd441f82c103c21b7a1f2c52307c92b9e1bd85510dce06dc0ba835f15ce1a8c4db4ae786ea055c36b83090dde1bec1b785490ae62b9c71f831f1c1e094c23a81f902da33ba573c37502ae1b5c1848551036e1bbc37d836f0dee15242b986c10d7e16f429181f904a626dc4cf893f1547384c71c493f8be226d2373c37502ea0d7c37786fb06de1bdc2a882a30dce24fc412830f1f66269a49fc93f0dce265e37d89a8927f0dd42a8818d02a60c3a3a5c5511f651b9e37d838106f6286a104c7530e9639720bac6fb0dde22ac1b786f7147a05d41518a2b06ee0a1471a874d1c8229e42bb819b1c6e04444af41758dde2a0c37786fb041222ac0ba878314f105d637786fb140a0dbc0ba43238336257a0bac6ef0df628f41bc86e7077a203c400893f1cba0e9c17f8753137237b473d817504920c8a49fc6ef0aa21d343ed89b9032603844af42098dde274c1d286fb0dde1544104895f03261f6c4dc493b83ca3612104ca3d11560dbc07289b906f609d44f681b11b5e08240df9097009234b2455c351147921ee1aa8a088f97133455147b9870622647cd46c58c562782307cb9303be2e5216ac2d5127e31122c8cbdf1796077c5b2458f974a315c2698c3a828f428c0a344f18a8e131c29b8fe30f76103c23844c9806a00cc5c943af898e13fc27a84f1228e011421442d5887e24ea0a3c2d5169104ce42b85f8819f033c5d781470462152c2a484cb099a04cc16382a7054a0d6e17b83488267033c5d78147046a2fd41188be504662dc40998b470a92151c263853717c60d6c16d82dd172e2fec39d870b10f62fb47f187bb020211c425d895e86b7033c5d7814704622f945f1835b046a2fd41198b711e122fb422285370a8e3c242398a0c86b7033c5d782af05622e5c88d8bfa828f033c5d78f0d17f6051c06782f1175d051e0678baf0a9615242638b971dae2fb4269814717e617047638d61058e2f945f1834b10f628d41ad89e4828f2e5c0678baf1dae2fb426981330a0613d40b884ff09ea04cc2f68427168e2fb41ff84c702ca265a099c0cf175e010c8ba8bfb02662e5c0a38af118263b5c2e382d5058e2fb45fa8be517c61c2c43d4147819e2ebc0998b97008645d45fd85490a8e131c29b8233046208d45f28bf50e761c2c53884d317da3f8c3dd841108e104ce02184c7099a0b6c0b58146819f033c5cb8bfd075d04ae26384cd0285033e1d7813317f6043402e80cf17e6132c263858f025607840488bcf04ba47b4878858906161b0a095c03917721f3475b87cb0f72163c2648bed075e04cc5fd810d00ba033c5f985ad0122024c0b183f9079604ac3078b71088a2fd458a8be5057227048c982cb17c504ae01c8bb90f961ee40d68be3023a0acc095458f89922fb41d7813317f604342a58549002200fc5b885910b1e11145fa8b1517ca0ae44e086ab05962fa41a68be3062e27122c7c03916da0ebc08680110b222ee43e68ee50f961ee401f8b710a6e132410685470b1e0fe405d8009012a27240b1847304722f9415c812a8b23033c5f983af0a96140c0f08bcf04ba459487882ff0319) (ReplayFast.packedGroup 6 0x246a56dc56715b5196e32d83bc80db14442bf806c97df46741de4bed87461f6a5f4c89901992f967e58bd30daa2df25f1c5c508492f7e103801103852f6e1d48bd581e641945c4c01701dd1d6e3ad8b890eb92f4e1d08ebc979f0e840be834c88bf114422f8552978716545e148658cce005c4324ae586ee0dfc5724bc7823211ba5e1c59b0cd92ee63228f72975f17cc3434b2588022c925d3c65717ad2e862538686972f072427687d6972b1b2c4854b898dde1e3a5c3c4ef22a51ff61f487fc909b17c44264b818bde2dc628e818696db17c459f4b6b891e2d962a6854f068d204637481868e2714643c2855b0dd60d541de88111026205c3e8883f10961c4c371867f0ad12d8e0db85510f1e0a525afd06501dd2d6629d854d08d921ae0ca89b08cb7196c4354b5388ca028a5a7c49f227d137e06084de96970d940fb91b49267023c4994b4996922d2c6d9822119e92d2e10e821f1a452d2669e8dcd043639ba55dc06909fe154c49b8aba942f23241aa88ee91570d7c455487b90f6285a5a3ccbb1b76079473948ad833222b25a1c53d06952cfe3668d1890d3148c0b58868967b131c83f856e964b015c2ea905e878b1bd41a543c387860f14247801696430a5c79b4b1f8c3e1ce21abca3706ae279a447d0f7111e1ce258dc5650de21ac439b4b15898e46e2580c5950db238520a4c01b001e0522273c52309cd2b8e5568182888f12941e4844695b31db48474ad58a3215a2273c565111a402c8f742058aca139a0e3c2050406162c0e34ab7a0162b623ccc013024a1e62556c01121312a9e2e5901a8a6b14d42a187328ccb199436a90e8933309c48d046bb8d7627424cac5510a7a41824c9c5671f1d251e02691170b1a071249ec563200d24ce2928fac89ab0f1c26a4929870645c2492c5ef09621a1a31bc5b1075e208431b4907942a0d4451d489596022a9c1bb8aac901326cc8df8a748f67081c31082050302154a357c19b128d183e31f84728b23159489b458187421aba221c2d121c50f7e33a8808875f16c401b83ca8373029c07b4191808a0f7a095c5110a8e131c29b902d0222042c221819102562dac7f184c908e104ae085810d167204442a384c7099a14dc2c881b907be2b8c09583f9085211c4106823906822ddc5b7814300ae077c5b48165057224920dcc10b021a2ce408880ff002a013c5b481650b0206e45c2860f06820ebc0ef8b6e8c1f2ce45c08429170619fc2008998875f00bc26383410b7e2dbc1ee805707f2020c3d287c70b4626543178992837306e41d745818216043459c804f16d2059429b801502222e0407f854708e20f540dc8933170506e686780cf005e0d0456a8b6f1712015c0ef824900fa1604873412b8216043459c802f022203fc2a3853707be2b8c1fc842908e20d048678b6f019e015c0ef80810f4a1f1c0958b6902ca06e45c68b1516ee083c4b945918216043459c802f022213340b18171009e0f7c1fc842906822dbc02b81df01061e943e3860f098e133410681b5055605220c8c4430a2214dc088810b021a151c8168b37120e11c486785c5019e026c2648191009e0f7c2148341112a0834322878f0bfa3ce43d980a316ca16444948c5c912b1334307c279225241e20c8c111021a042c2a3853708e213240b88190899308d476b41918a6e042c088854708e2433c067809b0872043407f84c903220d04214860f127a2e4c44a8ba2927b132404d893d156e2256108889512552ade55b8bba927b310c0b28985130e12b44be492b8b5a0794759460f8992026c59f8b3d16b2084405b87b11daa45ac15582b9057e2d2449e8b628323132429b810b0222151c23890cf019e026c21c810d01fe183c59f8b43042202dc3d887ad1daa3b345588b5f03222d642d681e11d6506461328ad50bb223844568ad30322039c459460f8a6e042c088854708e2433c067810d01fe24ac132860f07be10a42ec8ad315d7039c1e0460f8992433c067809b087200541ea8ad515d6015c58d84c901362e845c9860f1746084420080b71fb2248a58dc165130a261c4be80b5095a1ec46c491d495d72e545e98bd5156f0594499c40112f924ae264809b08721b1c4998ab7016e24ac3d68bdb172a3b34306816503e2091448f4ab784222e4c0b28985130e127c4c0492b80ae132404d80b70f621eb43d38ecd15622f1c5d381df02ca01f2483c4430a220444085810d15c6003c00880150056013c0b88aeb120e131c7f1810d022203fc58f80cf013624ac1d7834115aa24cc059899d0f621eb476a87a71d9a2adc0b28b5f15622d0a55bc4c71fc62cf45c98ab7172926764c284a7130d24ae0868111125626740b2897304ea2c6a58fc10d0222095c867892b133a059458dc1110a960f040c680e7130a261c48f84a70f0a311c1398c4a933b2e942208ba092572d4c2208b5c923f261c4ba86571301241e0b884c71fc6151c1068907019e095c86787452136123c07e8ca70f1a028c48f4907843208444958bbb167e2f0c5c9890702ca26745e54aeb8a22042c2218111021a2b8c027817115d329540cc897e95c7131c77783de956f015c0ef80811d660fe42d383dc956b015c0ef80809563183412481f092672d4c5dd8c47067a2f4a495c211042a2ed248fcc59043e2f2a471c58915c5160e0f182490b05110e08681110a22))) (q (q (ReplayFast.packedGroup 6 0x39b4220874d0c4f29042568a568bef03446948e7912ce046454c8e730b522c4c6dd80432192399401b844511a23cdc1fc83af1fd63adc106821910b62bc470885cb08ea39f439a8ded14b6175436286270bee1a743cb4f3780ba024a589c967153239cc0688d291cf2087c71f83f91ef610447f58e6492cf04445898cbb19b239ec4b38e731e6e078c6f6826d08ea097403381d71cba384417c824b121e0d0c4fa4f59841a070a79bc74d1dcf066c4a24967997603446948e790e9a259c2078f36962703446948cbb1cf21d34331811112cd198e0688d291cf20fe47738fc31cc903460858e790e9a2c4c0698233041a32ec0688e6d0cc6034c10682331b76168c3e7883d0f8a3b3478585b3044e384466c8e7b000e130c6f683f9068210f47394f1785fe3972669c3050a212a6620e8e3e881b017c049840d083644b23eac03f022a2a62331cdbb1eae32ea21ec67521b103466dd8cbb087a39940688b4703be16fc78c8dec81a3012c24885b3197600bc2d187cd0f9e1ea43cf883d01a2198c2c485bf1ce6100433f8cd50bf202046f685d300aa473473d4663809632ec7e98f1707f21484040805500ae37b41a0825d0faa2bd2068c0ff095212cc0688f590c6910f66dd85b3197600bc1fe843d1222198c75b8b4703be218c3e68ded233206ec2ef8e7b04be2c7417c8ec319a5401e05984a901752ad66dd8d29197600b42e283f920062ad40818e6d1c32103c2d68e72a00736ec10889311c212ad66948b111b7600b405987b11daa1e9c4958e7306822ad46f64ff99e0e39ea774c09b0c1635bc31a80331dd13b9e6dd821f07f23b9c736840f1ce62d1c66c8e7b0cea4332773cdbb043e16cc65d802d0206110477380bd1cf61ec476a8eb3168e3fc62df8f069fdf171c11a8af09fd70ebc75b886307be336473d4fe184461d12183cc25184e017418381e11bda47b412e81d7060615fa183c60d184a309c0cf87c51e163b3400381f11bda091412591ed152e3974183857e9ce300dc73883ca9fbb04147364f41820202f270ccb111e8239cc4958e190f993d0658885bb126238447a080b30f623b5486881df081237b27a0c0ff097e12141a08f409f93040c21f90d49f8736ec65d8445043e3d5c3314fbb87f60f2a7d6c5d91f453d663058e1096470fec5914ee7817a3b9c8cc4e3f8232130a591c43f0b564352588c09b12d7433c7084967898639b4081844112d612b44b349698b8a3f4a3a6c74d021625a23a6c74d1a5229544b481191cda10fc73290b51ce627347ac8a748e9b25a4088874c9013202453b474d94aa34a473684411cf210fc73285c50e9a25a45888a751262125c5308b231fb638fa591ccbb005a03fc6128c271f5a08d44e68dbb168e077c2098ded00d607e459188549f73110421f8e79239239923a6ca75148e27342f9874c9f5b083418a824503ee384404d81ed1f1f3bb40594f85820a254a7bdc441088a39b42088e649e673ccc6944f598be229da7abcb4703be3d1e1a08dec9e8339ec19e8dec9c333b9470c4f379cca1114080895291bb224446e4f35890a3fe2799c10119753cc610682809e2b3c544fa837713e53cbe7978379070e28fa797c9f506fa281a78ac37906fe286a58bcf150ca619544fd4b1195ae25a40728a3714ea27fc1bc8e5d1e5e0e9c8f38a7a92d329d44b48ad7161b03cc13f496d961a2c442528b1692d312fc736896d12d13cbe51289ff139a072454b8dec9e2b2a04503865714d13bd61088d289ddf22bc6f64edf9592292a74dc01d13652b5e4d98ac1803a29da4b4c969097e2c5c2508e6c8ac3158481a4aab95560e2456b4aab95820df455547618ec22572749c9610caa2522362c62d0d893a3687c8f2e9d0f1f041e048df91be3d8271fc64b0c2a3ff2090c121212938366db8d270422383200ec185003938e658d82a31c8138567a08bc485e71b340a682f2960f1ad4583439582be0e9c36b839485e70dfc1794e138d9640947a387d69c1f22646014293826a0a4c77c4deb841a09e241dd0b91075369610682769b2b1a846964d8f858a3be20f3c5f500f2079a373c6e70bf92ca63c0877716512d3e3298b4e9b131e3c43e83c088f71e0423d4d8595163fa2696ca8b1f391ff625085ef0ff9242e48583871131343e2188c2b1f891d0e24a87428cd3157c3344aa183be46c254fca9f15411c362a7870c99df162482348ab915621ea1efc5a907bd183e2b3860e99b3044482d4ca78abe329a3b0c5150ec133560f1917c979f1bec5e74947859e251a495c02f12550ebe22283ae995b08d48e1491180622442136c06704d9224e02588928917150424540f984ca044407c41ff97d607fa334c7770cd11c362a3870c994f1ddc8b947a18f021e8262ac06f1b11311e0168e1885b30b647b442e58b5e0b945ab4c458752198214bc2971df1310e09b817e96bf0e8c5af4c3f9df20ee261bc523027a3da41dc82cb1df130ae2b886d91855124e21784928773054c06c83b8985b3cac1864c2983f20c2237bc6ef0aca16445838c788cc31bdc3304c2388560d142d24ac384ea0ec2249c4931f75186e32b915c81df05f41ce8ac301dd07360e6861a90a710ac42949218cb213ac4904bfd80a210925fdcefd0c912fe600b907897ef128c7c24963870e0e0c4b14bf58a6e151c239465b870e1dbc32d4bf381ca) (ReplayFast.packedGroup 6 0x39cc1268ded03c604cc6948b11005a433c8d9891521ce39943e9845b0f5e39b408180b48267174c65d843908c2119c7368e65166a19ec2d58133221909360e78e7301ae06847f7823501a210e41db8ed71a52399459a8b110b56435407f90d6839f035c0d085c7046a39ec06884391d8e070c76b804d1cca35bc1df81cf1c22068c306824d1bda175c65682c71cfa39042da8586849b102406b41a181ae39ec0688dbb049a0684739833b1bda433c70882111a52118423383df1cda399475b867b07f6216c3ce43df8b5a10e423084671cda399401e8fba867739ec0d08e730ba636ec2d6824d01ae034421c81cf1c220844694846108ce39b4732867b007a0fec1e58eb710b617e44108b46834309346dd81a101ae39ec0688439081237b40e78e1123660844694846108ce39b4732833b232e32ea19dc5b9007a077c02b83fd22f24372126cdbb01ae034421c824d1ce616b40e78e11067637b40f083df1a52215c82590ca87bf10e423084670a6639b219dc0d7060e32ec73d860d01a210e44108d291622215c3d68ecd03e209141258f17152d0c1e068843912561f347728eb710ae443473284671a5109366dd81a101ae39ec0688439039e384430689bd068237b48d981df1976465c6948b111dc6215a0e7d0cf01ad068606b8e7b01a210e4106823b045234a47088b110c1a215c3d887ad1daa3b340f891b3049639741a08e73125632ec08686aa81af39ec06884391cf218240e7820d049a068470881a30432084c6948dbb034a035c6098af11ce639f476b85a70ba60cec73241a1841a39e43048439060e2bcc6098af108ea3b5c73985a70b9637b473285d31cfa068419dc3bf05e20b1c3138d6e860f39e46dd821f0e9909360e7820d1cf639e430480d1087232ec183824d1c22068c10c8d290092069473985a90ba63b5c7328b3500621e5c06b81bf1cfa0b1c3468e40849b32ec73c80d1087211d46f6833b1ce616a40f18ed704990cee06881a51dae11bc12b811104f50c1e6dd8e79039e084c708821f1a520834085825704ed093665d83071cc9073e73d8e7901a210e40e78e7307be217c4308ecd1dc21b141268cbb067637b44318e111562026c69488d18466465a431d1870446172c2e68e7d1cca0f3c1788d6e8677010c6128c2700c204348f6825d2206024c87881570a4a15fa126c6c51cf6034421c83df10c63b944308ee110b2217c7858c25184e443473288d11bda33542838e6d048a46cc126844d08b2088c72e833b22152346068843908ea3b5c70882331a52026c01680ba8d8b39ec068843907be218c77288611daa217c7668f0b1b7624ac65d86c51c22215c69488211bda07840034857806a3d22410c25d00ba2bd47b28ed28d8b034421c83df10c23b546dd892b19761b146f681e123521d368ca8d288d8b36ec4958cbb04a606cc878869d1a5200d48b582f9235a3ad234ec227203d073e73c8e7b01a210e40e781a50b8234a434e8cbb2306461c708809b068237b455887e71dca02ec05c8033006e03fc6b78e652236431420b85631ed2025234ec1a51a5239ec0688439005a1b142e0860908ea088c6f681c31d8e3b5c0d085d7009a39946b783bf0b620b741638e7d0c4f39042c3c3cf0d1a161a0e7ce791cf6034421c8dbb039e32ec3138d29006a1a74362ce11013602ec3d68ecd051a0d048d9469d81a239e40e78cbb021a017412b81b91eca024c88c8fc08c4f36ec21c85b300ba3b4c3ea83f9082e39b47329199007a20841e541cf9b7616cc0e78d291e8e00bc068843903be43443e68ee51e81073e2d98e7b0c4e0d046f691b300ae077c2eb8b55039d189e11383411bda077c4de4533922e399221ec4170c05106e20e8fac860f2cd488688570879034606885331fde0344299864b1a5236ec3628306882b06644c04307882a0c1c736874d13c2129c4f44415860e39b420d83f91b760344299864b1a5200d4588874d184a309c10690070f623b543138e65216a011420a8e730b5a432c0f08ded021a47b402f857e8c4f16e421f8e7088370344299864b1a521d347dc8626860f03446dd85330c9634a4362853301a238fc2088e6508362a64739864b1a522c4466c8e7b219e0c1c708464b8476044c06945839e4604c2299c0d10d3a0edc69485c7046a3f6c73d8cbb21f642cc471864b1c22184c4eb8e7311a20fe44b3906d0a6603fc2c18ded0386003c02685a103b625ae07283c092cf3f8c79d888c8a67034434e85c7046a3f6c46883f921f6238c4eb8e73216638441db8d291cf632ec29984fb1106259c2c1895b1bda0974749496781a21a741db8f3291a31a74068823511c6275c7398eeb166a3b7a34eccbb01a236ec34e8e6d11a234a4588896b1ce6259c1fc8ab51cca16e47e4496b99761a7473688d11a52040c0688b111b762c8c3318e650b8a400a4b3c5bb1db224c46f68e11067a2b1473d48d181a208ec08580d28d3b32ec6dd802f01a217dc694869d156a39942dc8e190d8b08444b5469d8222130a331c02f21d624aa2fbc1170476034a220c195136903463318e7901a234a42fb8e6d08821d3434e8a5715d212b40478a408d3b034473c8d290bee39b42208f848cc739e40688d290bee39b422086631ce619fc52b46638d3a198c2fb8e6d01a234a473c84410b82295c33c8ff88d3b39e40688d290bee)) (q (ReplayFast.packedGroup 6 0x10ea585c9e7169628da2afc55f033603944af455f8f060ea41a7819b01ca246c7b78fb3129e14f42a882d92272255c364855e932326441e080db0fea14641a789a106ca26a418589a706ee2a4423d89b4932306543fa40db81b62a0c287c0db041a143c58583710c0e2c3a287c0db16222c2c287878301c206644c84b1181b60c8c5854b0f832a26e2585ca7901b7143c06d893f94ee1c560ca89b681b70834585871501b523e61bc83bc81b723e428c8b0b017a0d3c185805b134e036c4d1837f077a204c41f8f8b127e267a06dc05b161608341b88b03116622d406d48f9961608343fa87158c0e0dc2287c20d11f20dc206dc8150e2a036c27d850f1ea20b5c0b84b0b841a36241b8496792ce26b213dc66704f52bd68338cef0cd92bc650d8ca7144515863b1856095df332c639844519bd22460f08c988cc30e94330455f8d42157c813889120ed2bb65168f4b14452b167ce830b144d2ad62f78a1c95330c2c4d349e18b1642024b6c0e11369259e17289aa872b26641ca493b87120e0c4d348f5861625322b0c62b0ac1237637486cb11ba23d2491c98323ea25ea48ec57f23d9245e1c489a2922b3194638821318cd218e5018a850cb22992430c40115da24aa42bc11104fd01560e1805489a3134442b485d8606334a42dc617045e171c5ef479d8f3a31a20e1c1c310b31e043c28a7690af399c65883ff1cbd2086585896c8f3b326c1088c7e8f2f010c0e2477d961e29d23bdcdb31a46084470445f79b5e380c1088d1c860f11842fb4061808601841838d67012508ee8ba805104751d4e12f827e8033003c00c474d84ea2802362c19b12b51aae70390a71a4118d637790628c4f066c53a441f805e2bbc2d1405f883e017c81f45e18086438a2eac53d23c5020602b8080812305ac49d80908b57161c39c45a98a763c6a2c3c53b1f9d14ce29e8ff28a0f0fe430141b9993632d410c8c6880cf019c0dc44d189a239842008cae89a30fec1fe8cb28813102473443e587ca13440f081e318fd13466d98cb303be379a035c4fb00d5106e7348db1043e3482206c85d0129102670382131b610f7e0cc898a801b047400643cb8bb21342154ceeb15721eea05ec2a901790eee2ba891c86773b84411430780860eea05eca770efa2a0a05cc04900a211ca001c0b9000602f2154c78316510a3628085490ea90206016808084f70e94880423ba2360b746548ceb0625070e53e878314e904ce2e08f18822b308460884d31735001e766800681f3018401f81150819035e531849914e903461fc83e08177175c15490e680ab035c05d80f91fde08d42e38cbb039e39cc02a81e3038637b400791d280ab035c05d80f9046a073c7398fef1976034421c83b71a522c4401680551bda015c099845b1cda040c20080b51fb20202099c0d10872035c05d80f91fde32ec0e78e73076e34a45888e65166a16ac08090d481f3035c05d8dbb01f204cc65d88af1bda078479c8e728343084442b41339b7601bc7ab40f99b7602ec06b80d1087204cc65d80f91c22068469480350422215c3d88ed51d66067c2d68e651ce6105c56241a18476465a099cdbb01ae02ec068843904f637b402b81331cda03e470881a11a52084442b83070f6239cc3d385bb0bb2378c49141a180ae00bc21c84671cca16e41fe83cb104e1eac0838080826736ec05d80d10872116c2308e651a5216e407c8e110422215c82590d081f3433c05dc0d701a210e473c81331ce616a40d08d29017603e465d828d1cda11bc33f85cd1dae461c88e820d1dd23842146c0d701f20a3465d40f981f2035c0998e7303c609c46f640f98176034406b8e79026639cc0d085a9087203e465d88af008637b42ea828d1cda11bc33f85cd1dae461c1068e110c1618d4430810d00ba216404983f90bf10a3608c826504fd03e606880d71cf204cc73981a11a5216a4016827b1bda03e4736867f02062c9207cc27b1bda035c0688e79026639cc0d08d29005a02ec21c8c25184e099407c91b71fc2384476d87b11e0a3b84283910d048e399472e844d08b2062c3a9855284f709c406b40bb826639cc06b8dbb01762d1c0f08eee8177034406b8e79026639cc0d08d29006a087c21c91a90f9a3b9442b80bb017a384404c82590ce23f7412c80f91e6a46dc2f08fca834306846dd824d8466012433e405580de097c2f281db1dae01547328b35221a00c441387ab010203fc13d41a18342384430584390426093465d88af1bda07840d08e110426182c2d4826500ba2bd42428e6d0cfe18d44308ed50ef600e48d68d6e849b16a421c892b0f9a1f3c75b879f221a18d4732867f08ba39b2099c13301ae073e2ec89d68267093406880d7026637b40e78d291cf210e46dd821f03be32ec19d8e110486026c42b87ad1d9a0a34122810d04f50cee0998ded049a36ec0ef8cbb01ae0964086827e849b034406b81331bda073c69485d91cf209346dd85c11f460f7c708833b1976106c20b846e8677034421c8057005a0cec3d88eda87bf088c12c861d17bd0cee1fc8ee10f4e0ebc4918e65081e39b2126c0d101ae073c69485d91cf210e410f803523521f347728857017a384412c8b7d090a2ae4736846f0206431465d41cf84ca042c13f41a184b2187434e413381ae176412f8f0e81af034421c8e7b01ae06847f78cbb039e) (q (ReplayFast.packedGroup 6 0x18ee2b2863a92d3148c784908921c6473a3b1ce8d04150e4e3b1839292cf070c73943938726273249dc1c31c82025c6b744ed8ece13b228dc51b0a3e29da493ce450636385a384c70919b91d8e53c8a750ec629ea1c9ca7b14f228944ff83931309248e792892689e70b6c279420984123ec2485c81b1f8d210652e8a810c562a1a3fcc58d0549006e0ec81d70b2a006c152439390820e4c3fc8f9a91f3127c259895491eb0fac5b548f1958e2b2c57f85f315f107ee5f581fa83ff008c37d88f511e207fa47ac0e9002d082600d820883cf07240f348f180462c82474c6532081034e10680d291ab1e3475048c782a603643e090b901be00a440a830c917f0c2c8f0413599a2036409c81351f3d22961b7878f00a9226677984ad0be63d8a42ad1e91d1120d63018525209120862638ae68eff14f475d4745906a1d148da46dd8dba442a14fc77f053d1bfe3b786fe8c9f008c327456d8eda15b23bec8210ef9214607f891a8033038c00c426780460c3a033c26700cd139e79584e6904b008c55747b9804621523ccc02323551e160118f3a8eeb008c60b42e980460ba21b9c02306e50db6011836c86df008c1b7474788ce25a238ac023235d1c4e00f87988dff0df45f746f98f0a2e821a2c6ff0689051e0a390968dd7086445f41cd8f960732364c505157518de22286368cc30d44412437181e62e221b5c3931c250d9e51b834f14f60df453b80a31c1d008e011836b06e23cac5358a770a2a29d41b38a37069e1984185837192360dc41b58a7501ca29dc42c8e9a8cc328941bb847b13990e36289851b13050dae01186c907823cac0ca89b10aae144c1b389a916060dc44da878506d626ac7798843108e21243f0883f10e226dc302829f18063e2c32889bb199e269a1b5c02306d626d41b389a9069e0e340ab89a706ee19844db46c986e2008c1b580e50501198623d899e8ac342bc68c455f8aae0f7e2f784ad19ed093e0f5824e871b14940478f9086e3008c1b58278849f0de432a901d11421fac1274323832a2682172c19513510b660cc897a858b09847d940bd9a2a087c6d14023858a29e401182c514f60b1405e8023125e2b5a05ec2c514ea0b940a982c5064602f417282c5069e0df453b8fb51e96227453587d105b215842b18a54817b02f41068c3306e10d9629e8f5e86470b144ff83870caa1d8c374834f11321d1a172c2c500460d3c49782e5146e1ee43e08a2485cb0b144c28a75004624bc374834f06fa29dc28f8f4b18064794535889d148e1f44172856114a90b161628365161d0b160118365150e0d9453f838d058a0d941918365069e008c4978a830d96242c5024323a08a28f2162c023125e0d941c68a831806228c425832311e223bc2af82c514e22294526438d87be0d961c6830b06c90e3621d8365071a0c2c0cc83c10f8225ea1c6c38d06ca0c2c1a786e906fa066418a855b13121b2c28c90b70df21b221c6c36500460664185898c86cb008c497838d0cc20d943758a2686cb0d9449d8713145200744d347138dd20d3c44c87de86cb1c4c2ad86eb143628a41b289db0c5a23ec0cd8a1d058a2532375c6e90dd51c4e37486eb033225e2375c34f0fbe0e0c44c466180462a04011838d147e0d944f7862d0ab62a1433088fb0336293c4b082c50a1f06644c6438d8046143c1c6843b14fa23a44738195136a0df41a78f4b033629b42af895a871b008c497850f00460e341be855b032a1bac1a789a7136e1b3c28c8f4b216e1be44b3886a871b0df41a7819b071a28a446288c7129a2bb40cc855f12f10e361be855b03361bac18a81990d9e0e3485b889d0fa21364364871314960b144ae46c9869e26244be8ae905ca248a287c50f150119860ca89ba8a1f0d3c6178a85145a146423d89d489db17c456f40bd946e0d944f34023817a008c53b443b8332261a1cac99d12fd02f601180bd01b7066c4ae40bd80462a0c06d89eb072a02f421d871506ca156c1a782c5149613b44278819147623e450144ed9de629f221dc02301ca1c521cac02305af06644c4427b893e195c46a414d8cc209ec00b4023829a0c2c287802313ce008c05e843b069e0d944ff8a25139a3c540e483bd101e204c3fb883f09da2fc20a6c50f0876008c05e814d130a063c1ca89b2829b279c1a7836513fe261451289cd1e2a053436683bd03923de2011c43b0a1e0d3c01189ed06ca1e0c51e8a0506f206540cc819b1372262c4af830b058a28ac5268d8513a50b1616b8cd0804710ec287877500460f0400e89a11532268c1b289a9119626d2011c7750a3210ec287819903361b2418a8991004623d43ba834f0616231c4628f150abe3d9c578402382a61bac3ba8519069e1b341bb88510cd21a6c0118b0b114e009c4ab8523027a3da464a81710a7a0b144a98045024e03b41de895521ea205a585c6eb069e1b3442880230d3619a458589fd0d9a19a44658a6c9617054c291813d0abe2e7c85c8c9519a2424a4c8c50f087614643ba819903361b244ba899116c625e24c8c199130e232e36683790e251b261a786c90c0e232c464894f0abe0c2c51a8a1b1e2a3652364c97306ca25ea2afc523027a363c1dc443b887626444dc80bd003910ee2af8a790a1e157c58580e50752238448d8bdb02a63ecc09c85a10a7a15444e68a4705b244e42fa8a6b0d92) (ReplayFast.packedGroup 6 0x1bbc8a786d70ae601a40ab8c5f1f321594263814d160e2d5c5e882690dae15cc034914b1f32055c62f814d0a46430437b414d8dde453c05f8f2b0aca15cc33681cd1e561b5c2b981570a46131c61440f5945e0d445054069829a01a42638523121a0a0413484c70a4624341f984870dde02fc2b28f99091a120c24489372182029489e80f509c616440a786b10e4615742d282030c450a0678091a080d302fc2638523121a01a41fb414d8dde159436b88831f32131c291890d017e119407d814d06ae1844399869b07ae0d3c3ab8375052a0a041fa89b71226267a1fac859032a2b02031c0631f010d5e33683eb06ad0f5e2b287391636405a1abc52301f6169458d86b106da2ee447e428194ea1b5c0ab828106931cf41d38f8c85033e6414083a708810a0622088cf0d8909de3e0844084130e9c3c6412f8aca44ca077c8e10336229a05fc26902ae148c2b284c7017e3ebc2b985430a8a03bc0978369041208a43c6915a841310dc1a4412f8b3209e4563828081df131c2918157017e3ebc2a185930aca437c09780ef0e6e08e41eb40ef825e131c2918157017e3ebc86f80ef07f216642ca8f2b0aca133c3968209222e13746208969179a40c401e85b9079a3adc3e681bb041a238c48c82808413131c29181571f5e309c2ba8bab12d22f3415c82c0825f131c2918157017e3ebc86f80ef0a8617442b287030e7214d462d83f905d6058c267836d041a08dc112823117222ffc5e6860b006a16cc31b8c4109ba04bc17c82f717c230d45508a8916ce078420b8c5281df15cc05140bf8b2a3cac05f835701de08220fdccdb03be37da077c27701de02fc13481570a46131c62181fb072e09fa0fdc6f50db2165c0fd83f50a222a7413f4277817e0a02077c0bf0b2e115413b8b0304d20db437a8c4301dd11561ab8f2b017e16541b4820984120a9a1abc0bf02ae1b641ab84c70a4630ac876874a86af02fc1ab83a316050f8633d86791b9a37cc0ef8cd68763284c1a88a3886af02fc13f41d58f820a9a05fc4551e5615944b485990b2e148c2638269017e138c0a7835703aa1c8c1d883f515e21c8457e802918861e3437b827921f2090a1d8c90d0f1907567958523017e0d5c1348565029e11544b486d902ae131c1f083b10c061914051827903aa141428885eb179a314c12c878b157d141605f810d09f10ec639c8b3715e216a21abc1131f0102fe22a8f2b0aca25a40ab85990b2e09a429184c7026e02fc1f080a307621ce42a186f51f4215fc5808ac306ad0f8636c890d0bc6220a1d8c1370b32165c13483b10c8a41e413c43578c06472c02a835711e227046fb8dd103be336a1abc35706ba0c8a1d8c0bf0aca028c09b84550a46131c0ab8c2b0db216642cb858904d23cac1f088e3126212f43be91cf04ea313438e851107620fd40fd8f3d086f0bdc1e243b182ae131c29186d90a220fd42bf813716020ec44348ae6817f04dc22a8f2b0aca25a436c858904d2055c29184c70bca09d43a680bf0192437c2bf85110a0a178c26e893d15ad02fe13485890e9a1154795856512d21b642cc859702ae148c26383e1239e1c5c86f84370a22090c1fa80be8e9b1594391864507c2473a2f2c5970b2a16240ab82790e9a1c642f2474d84f211542cb85950b12055c2b285050e2e17967f2878c8a0b1cec377878c88ab3cac2b285990b1209a429184c708aa1c9427191cf026e21cc2828369145209e2282c7290ebe0d3c0ab8c2b0db216642cb859506da445c86f878d0a221d2c1d383f500521c842488505127e038456489a9136a41c44d7450584ea1d3450191bf134511563018f2b0aca25a40ab86d90a46131c28285e50bc6144456f8aab09c61cb4554892d02321152555d1cb15552b7e4b4886915571154554492d8a822aa457e811308a9141657c850509c61cb413485230aca053c56f86d911063cac4b481570b32165c1fa8af101461c840148c4306da08dc2998127021a17a41fa815715ce2e2c356880705ee19e45558bc08e43030421a8afc8a0b3cac0ab85990b2e09a409b8af90a0a0fd42f4802923962b9c390871f125a06040548b148e4304dc0ab86d90b1209a42918565239e1c844394af995be1b644418f2b0aca25a40ab8523098e144408680a315db2f3462981e516cd2b7e36c815704d2148c2b284c715be053c5768aa90a212bb636c88830d76055c79583f523962b9c57c492d86da2c0413a892c95bf1b64576872d02ae16642cb82690a46131c554851107ea2b7c09b84dd0052137c49e4adf82ae131c29186d911061aec554851107ea09a479585231f022b7c57cc9d1003a267a578c11909f12bb62b281570db21624134852309c6473c09b887315521c862cc8597098e14441fa802909be10d457682390e423cf41b64aed886a044457e4ae78b32165c06c883a95bf16642cb852302d6024c61f82f7119d10de29184c702ae30ac21b86d90b32165c7d785110aa6053c1fa80ab1eb92b5e2c9824315ae082c8a4878c95af164c121915b1602095410546ad98aa33343568c82959731cc67e81e51a8509a62b28157211504be5e68bab18b6303408e85b3056609a40974ac7988628a255dcb7317392ade3c58bcc955f223455b4a998ac6473a516ca39094e28c2202c07b080928a60748bf887873fb400b84b9078526468bf8ecf0545)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8343fd46358c6a060a298c20d0a61139e10684e6951f08347df4a89841a2cf2531c20d17f51fc610687f093df2ee40c149eda0c6060a2b7c20d0add00661068018911f083444748e3841a238a4f5c20d154d071e10681c68f6708343d9455d8aba060a389c20d0e2527a6106910a918708344614147841a051a225c20d08950bc610682f085c3083417049e7841a4702002c20d0009193e106864e8cfb083433e49e5841a4742446c20d1119278e7f3818293bf46ec0c149dd841a3b1a4edc20d203527668d181828c3f083430f4621841a18824dec20d1e85269610690ee90f3083443c49a1841a44524cac20d1e39264e1068cc292e70834579493d841a364a496c20d18252436106909684fb083413e490b841a3b5a010c021030523f61068ec491e73afc0c1463d8c7a060a11fc23f030509061208182846b08d40c141bd837a060a11cc239030508c61188182847b08f40c1436986d2060a119c233030508de11b81828197032c0c1422f845e060a115c22b0305088e1118182845308a40c14227844e060a0fec1fd03050896112818291e3083475c40c38186060a0e0c20d038106fe10681be84eb09d40c1464d841a193206ac20d01a9081e10682068c87190c0c146418c82060a324c20d0c910dce106837286db08341b641f783ee060a062c0c5030523964c981828c8b19140c140c98192060a46ecfbf008e2ab42b1809e91370d5402a46c5874a226a13cc749150226d43c7862712b6039413c88e714ea1b145098a7d11ba289c313895b026a29243668f2b14da155c5648cf70932128c531855d14ad2376362830b14251b1653a86ef0556237436288df9f9a0e9c0a987c101ca41940738bc3054e36e246ec2ab0ebe289c313895b01ca181c5008ae514720ec41428281139d1d2639f878c8d9f1b3c3a480e714c5233e0898f7e918f0b6c16e84e49183112c58f45e59dae425c81985e4917b031c35740079e16001a45dc1c31cf118ee30e85a4802f005c31d48b9802e30fa45ac0171e2503b600b80ec915b005c48548a9802e332209ac0170269220e00b88c68eb3005c3ac4873802e237a1ddc017077521a600b8b069077005c41d4853802e214a40dc0171889200600b8c228773005c1dc47cd802e343a3c5c01716bd1df600b8c3689bf005c26f474d802e233a3a5c0171fd91cf600b8fb68213005c0844733802e3ef2387c0170e1d058600b81608c33005c30c46f7802e3f1236dc0171e791b4e00b90848d5f005c83e465f802e197a34bc0171f2919ae00b881a8857005c21545a5802e1692014c0170051188e0738a20817b47dc7cb8213017914162828e111a2a086c6d144e9949229d453e8a8114c6155c8298f7c8837106c274821d044233ca308c113178d17962c38cc28ba32b2453e85f3149514363a8866a828305040a2804f23dd13f628684fd1f4d16666c9824280cb005c284850300ca3cf454780288b2f1e3c75e459194c6125452b457f9bb608446a645619a8637441088e2a831319cc0c48abc8a6b08cc76b452d9b3e086c68845058a0a083c77a45059b76085467e44e99b8a086c69b44979b42375410c8cfa890f2eec5de8552890701045a044378ab6146446e434d918223841a68483086e121a244c38717d1121e1af81ab035a239c46488bd032a22cc5e788f30cb61f04462443791c2120c46488ad032a4114459434d869a23ba1cec15706110d367c68437035606b424188e711e623240be86f5078a0d341a78399073a231432d88bc89072304475843711e611f61be83f6886f3e3421b830c83d707ac1a98e1088ab078c63e44378dae06a40d683a702be0c2220bc99503050fde3b583511c1d0fd636d8d811ab10fce2c4908687af0f5c3c1878115f50f5e5098a110a320f5c1f989c10be20fd450c86cb0dc621fc3f08b9501ca27c21fac15301ca181c18681b7074e266436b81790612039c8de43f3833225da1ebc9a5237e03843c18afa86b303844da89ab136232244d643578a7641ba1a4c2fd222e1a5c39d43238436366a00bcfd7116a005c4724321870e3ed200bc0170336039c45440f18a2e03c2177c3fb1981090e1218b4d030509a61a886a51a59080e28c8bac839b1b2c7a6418384d225cc56681cd0306080c4ed837f09d1080e0e681830f82080a134cb2b039a0dd40c18f6f040703941ac41cd93ce073419189e90306127c07389e2839b066413489ed039a27bc10189d912e606544d0860713ba27ac28c82ef13b64684031865113ca27a448089bc85df0d448ec8285077a203c40b8801109615a4296852b06410a0617783bc84d307344f7820313b225cc0c188bb117247640ca89a10c0e27747d489e5119e0e9c4ed8f5b13d5080e4b98323030622ec45c91d9061604d44f589db13be1b3410189ed1e5627942ab8560840747642ad8560839b0c8c39f847d03071abc4f3414d94fe0d7c509412794ea18bc52a4069a33601a46eb82171b4501a6107821d1c5d018e36b8157069202fc7958565098e148c48686d702ae01a462f814d07360e9c09381cd0306018c27041cd814a049e0a680690a461bbc13484c7121a15cc58a8127015205da0a7c14f14aa125c530414f893e129c528412782ae04dc17b8126829b1b5c2b980692296055c62f8c0f1f3202fc37782690aca131c8a7814d0da63cf47f28ef0829b) (ReplayFast.packedGroup 6 0x1d0e5038a10838f1d0c50784b9038d1d0e3a18a0d0976071a32cc3a714320e6450486ed074627c41ba8a110ed6281c5078659211a2284451883310962f5c29490c2940f066c073894a8ed71d7c3b8885514311d9628b8bf68def162c37b44898dde237a1cfc7650911080e3b48202839b1dac0e641ff873e07fa3b3c76717010bd604782f48edb1db45a746d3869a1b4a01ec03d22d118ee0d5863a922f06b434985a48f9b15c43e6424f8ede093a389c4cd0e2521a658b827686d71d9c1b548118dde21a23f6c53b1685050e0a182e88e13078464941839e12060c486846e8e0f0c4418983970f711c1638287070e12338a383c7070e16337a1c2c385122e281a1c2c385070e26ea2c2c951128a25744b0895f0a3a17d4408428b86260a4418842898c8a11ba004cecd0fda0a2414580090b0a07ca55ec6db06952a8659c8b3b0aa52a060be836c8c77176431d4a6986ba0d4c504420d841a034a20fc057083d28563e08f6f061d07e60fc816d062527ee3359110937b066c4e6492f847e1cb439483f49213368c6af82bf1c650756011890520ca075415248bb85f61a4c16689050319006e17c801a911f3b044db485582ea0a5241bc23f004620dc8bb433d90aa223c15a8e011a3632ac19e8de4911f38cc6a68dfd067a338a42ace51056a3aba41bcbcb056a31823f5cc0d179a0ad463146778dae0c221fac3f51b5a19dc72947c3a24e130a3d9ce8b1b7e0afc6b8471da08a2fca273c4e71b92369c15b8d5289cf139c72382b31ae91a9e6e58d770566392233ecdcb1d460afc6bb4677857e35a2273c2b5057e358a1ebc193135d0e4e53e875f003a09e2123c24716a10d161a28d9b043e34321a2c213043233d20c9c19514ee29d40c991bf12b10b9e0ca8a36826f04dc014425180460c3211fc023142208fc0118a14847f008c0cd83d71295071e0cd894a82bb05740cec0e51bd505760ce81bd034e037c0ae419d846a0324784811108dd057606c88d882b344740b8410f868a1eca066ca7906aa28da00fc277003e039c0728b16803f03340e382770f1a007c497827506e618b41b08e7b1176171c55040cd8f1a007c49780cd14f6039c13b866f14d2127c0888ea0819b071c13b878d003e24bc07f81a7087203340ae815901ce137c3378d4b021e39ec1b0835500061eb47668223046a38c46ab8eaa821f0d3c1b9836f047e08ac00183151d5638c42448d6d0f59033613b892f033a156c066883710863bcc12880df01b2039c33782e707262afc5228ea1021e20ea1c9c4bb12322af4750425184ee033442181990ab63bcc4be84bb01ce19bc2738980819b1f8406680e7169e27ea0cec277125e27fc066838711421fac0ce839314220d7c244419d93fe09dc07f818502c6039c128866f14c20674085810d02221f0c6a58ce11d421e9c0168057093601fa1c9c02313fe0e1c497885523d239ec1aa8a3707320e4a2c1c0e71301139e24f8ea085cf15b45218cd1026a04a43538a0e838f09dc00f8a79150e071c2b18a7101ce15b453341c781ca071c06480c70cf9071e3c6801f125e2a1c13b8a050caa29e48f48d4b038e0dcc73d8221042a3aac4848e30838f2a1c5028387046a45b44e98a67093e2134541401f8f1a007c2c18231111d007e3c685670bca1e3400f81c70b8e18942b380230e3a09dc4de805506a628fc17387370cee28bc5408557146a139c16c4a8191f628ea33bc4bb15023d62173c69b05ce1ae451d8a350d96155c33b8a2f19a20b620e3c0230ace1ce439a810b038d26f600f85670f1a26f4011871d0b0623c402a45838046160a4dec78d137a08c43c685670bc926f644789bd00a9223e32280c913da3c242c3471d8dea05f41e282d10e6d160e32280c913da1cd40e3c54d0ace1c7435c847323ba1eea00fc0e50ace1e3407f8439038e1914064855d0456277c39a82770cde27b487c86f10b0e1bcc8ee839104161eec00f84cf0d72028c1538b171a9639ec7288d7f0006047401982af0b05071e2b3878d0c42071c5e480e70cde09dc0518b1718b9071e4478023038d2b0655f8a610936291a55fc4ad093e290a55ec49f14bd194e53d865314c12abe2e38f58852f0a5c0ad83ac8def164c21986f686af159c4858f591e220d5c850450f8a1e29ea555c19912f92aa60cc89fe91bb15d482e81a70052137c46e4a818a9a14ec02488dd80a211b246cc029117f0b6c1638ef891370d841a98a3c8d9f346c67382b71a9913a61088ca287ef45844d64389869e0d744f6427784ee28e4540862712b60e241fb80230f1a13a444d8a7e89d32a043138a7512b60e241fb8277147229f43c68199130e300c44f883f0a321dc40ca89b509d21a6c56244e980461dfc45f42778c4e256c53a88e7032a26d413b8a6d110610ea13bc62704ee29d40ca89b51502256c1c483f70ee2239c0cc8987208a039c500813509d109de13b8a7487130e1c1c48a0101ca26d21fbca750332261c53a8a1314fa2a040ca89b50d9e1f041fb8a388d9f189c53a8195136a29f45098a810ee2256c4738a2701ca2804367889f107e2364536874d11060eb2106c20d11b9233e10688ce918308344604aa7841a3c322f2c20d0bc9166610685988e8b08343a24aa1841a3cfa0c1c20d206504be0978182802f005c0c14a9d841a2aba45ac8b503051b7610686dc8ff7)) (q (ReplayFast.packedGroup 6 0x94410481570bee1d7c1b7872b0e36180c3c683a504fe023c292823f004605c48c88129155a2b8c3028491032626cc4d88c1f136d18164cb893701f917de2f585bf0b7a148c8f7878e8bd7008c18945af8c0a16bc0708a7c8b5f18140708a4b0be627420dfc2f9037d0d162a9852d057e2ea216ac34505a9163e68982131a8d0dee1bd837306da1bd4069878d1ee50dee1b68b031502181c011837a8b0b47c4535457fa23605c2055c0ab156515ae35a86b1017e16920a1c0db14ed043e193832d0666043a012c9ed0c8a161a00ac1ad002a00940a1441d8f2a17da1d7c41d075d14de2bf8e328a6b14543eb40278336009a278c04317f9132e1ae80c489931a443698481817e1b0a236c6f50c3d115638b87008897350c67e81e11a05086e6e5821b1a7511160f18d82878b415412a83c4884310846ef81df194110860f281e11919107620e8def03be330220ec1e50e110ebe1d78dbc881726f44a243af9b0e078c640402792be009c4b0435780920d5a1cec6cb0aae1da4370435b9ba236440f18c8a868b1b3c10c8ead1c9e0adc6be42d59c02357c15b8e32852f0c341ce8312849b0a5c1268345043211546c141e983d22582156cdd91c6208446a542979b1a37340f18c86849b33d467481e31229091e08b80d2848309041238b9905722eca123c2af055a2e4a120cc01176a0acc5cd41ed86aa253a013c1951236250c12081ed129a2ccc44f883f0706054c453855b0dd21c0c096873f048e255c09e852302e225742c2808d0a323e742d789290d36009c4a9849118f2102c24a85390a7a25547d9903d052e03b2123c94d07061d82120c30b03db07b406241e992b207a40cc894083d3256411f81e912be07b621b895c83d325640f481951286054c61981e91b4a0da20f4c1e9129d073668381cc83d308fc23e895c828f064c4a1412d8ee22562039c24d098e02c43dd8073022a04b411f823105c6358438a853113ba162c0a381e903da086413e80ce83db08fc2a585490a8e132c26684ff0a02140c29b84f516fe215c5508b830f320c9415282f9019e2dec1238b6e83d3131c05887bb0996133461d867316ba163c62782a505f20ffc5ec81e3159d051e298823f0996133415386bd0ce6215c10c80ce825b01cc26384cd028e120409641478996131c81b412d8a8e14dc26380b10f7601cc08a84730a96152426584cd03da18c43e582a504460d6a08ac90d046901ce01182db058e0b740f68235022a01cc06741158b8e08d47ac80110a96152442d844b04aa0d1a039c5c71eb200ac2a584c701621eec2a481a303d20d2c1208c11022a2ddc6008b9b028e0efc52289cb01360474039807b02590906263821516fe2da45c68b7509a60b520f6c5370a96131c05887bb0a92151c239873b0c62088c067834b04820ebc20e81ed1842302418d8a30875f131c60d8c070b1e0b5618d8a348483131c05887bb14e23fd451e811506363012058c0b11216131c7f185cd034e151c29b84c90a6a088c8ee84f104fe097413284ff0a020b52058c42105b6108416e80b1048213fc27a81a50466109c08980d285ab17ac2b540b188da3fbc05841ed898e1074385811514a502c62108241004618c42a485370e760fe426383af14a629c420e8b85183630ec62b82d506aa00dc2da83cd0232207411189571d9a09fc06780b1048a07b220ec41d088a30f43858c10883b2ddc3858b8c875f090421080230c620fe42c783af1186152429b842100461cec12081150b1e0fe431883af0e16296c16a8445083a30e44e98a7f0be22a0a1d7cc3d171a00dc1d784450dd6088c06746318a9214dc39d8631022a163c46e8221171918c62638a5314e218c41b08c1a91bb04542c7822111872da42698b7e90af2da45c682b716e919ce5d28c57056e301a210c4c7099a1204210846d8a6e152c27a84ff084615242a38f45078219cc13088568843010c27f84f52306108408c81a7099a2c0c1b8827e8483090423684bb1e6111b62a3853708da08d4239446d834e131c26688b5118611ae62482db232109062a384ff0a6e13d4235846d084610844b98240918715242a3853712360f0425d80d901be237243dc30f0fff3a1c1b6409d9236230c7a2809d151d1e563ff8d9704361e523ffc5f7042a1e523fcc4a70966254a3cac5f71a12083c678452d97962f342a944699c1a14b410a820f19f10b2616491168313062477e8a63213a1c643ca41898e4e11a432640a78c4227a405388fd031111c633f867b08e11dee20083fd1a611dbe66b8cb3042e3282204c40911f212862508a608ed7133408f8f20881323e44ac421d88121dac10b821d1b311dae70f820f1b891d0e69b82151c3d196638c8a6289af171c0268f5886470c8c68682211c490c8e10b82151a7907063bd81c1042a0c8a238cd451cea086c6e94323841e33d20e0c3231a1906fe0df81c100261fe2160c7711241031616080c50619093e2898557168a09ec42285ed1072135a0e3c86d10ea20c44258ba70a523bca062c0c51296066c50840c59426071c0af834d047e196450c876f0f8228241be86ed0d5e03943ff818d13e2153c0738655049e283c33780c51c2a396c506811110f61914238465982ea237c4bb81991421071e1d38399074619645058a110ed6286450486ed13e209dc32a81c70e86283c337849f11a9) (ReplayFast.packedGroup 6 0x8fc01180fb00861e5c48191091e1216346a686cf062605bc08d81d509ca0dec06a411b808202440538ce7004603ec7848d3312063534269823f0d9e1e5c2c6890502de3ecc2728b6081f7010404882b3014e339c11f8cfd057e35343498905059a2e3c5c880230bd63ecc18682f915222c9c22540918046472a020c041021a2c0a020c10d004603ec020809081f7046c07d810d117615d4057871500460d34053823f0ce63be448d816f02a60c348d287c103d20dbc082872f0e3e1a9c7c4906700ba24740b383010d1e1b640c68601228616942a780291e5e183c04687c282cf15d418485110746062c364411b81f6043445d85750e2a008c1a680a7047e011408d8673123605bc18691a50f821e2c0f48f2f020a450c35383010822103208dc16b09ba051207dc0a7023608e40b3837b0e2a043411f802323960c341fa80fb1605059e38a810d014e08fc01191cb061a0c4c1fa82f702cd06c604f80a70a6d046e0868f3081f70bdc3ed409f813e089206ac02303262a7a050c0a7047e318c29682bf1755027e04f836d0c9e03ea04fc36d01f6095c1b683350666008c310809f13ce172c00882070b361afc361872f0cba2a7204fc62106da0cd41998327065a008c1a683730e5e197408d809f01421a74467858b0b26166c8338b2d100241fc2ba850901aa3b2445884dd1611046e19a8327014e15cc13d8756813f0db41b9872f0c420cd4199832d0046046c58a9067040e2ab4051809e82370db41938575070a046a04fc0a7047e4484339809e821f2fcc1e040fb81f608ac0118531004603ec115892d065a0c9c23a83131fee0a5a07dc0fb014e2d4c12840fb844a029c11f832d0fd60fd419a833300460dcc07d8145098e1594087824d078103ee1b982510d32029c232832d047e0fd40948335064e008c1a6815702da3dbc0d882010d06169407d86768363029c193823f04a23dbc54881b11b7e11941c2461d8c3a22b2159c0a7047e346c67e82b319cd19ce053823f18162f2c1598ba88ce31b24288458f805e21822bbcdeb0469139e74283b51cd9123682581ba867b185c32442b58d561d0c11082171a15052655a8a2680b3008c189830d06020bdc17f814900b237ac1cb836c80b309dc051802306260c340ab80a7047e08e411b8225046209d43f583f502d605b4095819309fe0164073866f10d20cf46ec4059814e08fc82687eb1522181415a846f207e01620a4c2f70602055c05380230ae605d442a839b074a1d541b6836f047208c403184e702da2ab40a4812b091a03f2273c0a7047e139c1fa857714ea163c34084e68c3f33f40808c8a883f077c20f453f814e08fc1ad8c8f0a7e0acc0f08d788a7f323c1598d5b03ca31d20b3c16716050ad6053823f06b624e415a8c8e86f714f48f942ef85de32fc73f83ff1d050bbe1778cbd08023a02177c3fd05dd0b3e16784c486cf0af415f8db4861f082c338904e8593064c4d942c3993a086463542679a6e34d433a8d3883031d3c8aa40a7814e1e3a0b3cf6f06dd029e0b380a70e3608fc7fd818084bf28dc1bc89fe814f029c13f4167814e097c0f440a78f1a17ac053802309120c32053c3c1014e0da40c989a9136608fc1a789b70726066c4a1816704ea0b2454889a30d4a0de4489425f8336029c1b48366815b02b44bc424d80462fb41874167847e064c16189a6814f0db479880a709ea140c28084ff0a7e04aa053c0a70e36008c0b38259092d059e053871b0e56437c08740a79e621c94011875f014e064c6f580e50ce60f044d982790f1a138c7a98efb21d226c44d586510aae2262053c02310f6099c053872902ce008c1708abb02d60c3412f87c1049a2a42133c10b1e61097e011825f03f1082607089aa835f0db419285f6814f1c9439480a706f606bc30f40a7821608fc0d8867306da08fc0d882670e5206bc392823f036208241b6872b064e029c548467381ca2a42133c32504ce3dbc548461f847e0db42fb8325064e082667682b50411097e12f871b0046125a2fbcb031ede246a2c7c58f0bee39341598d7a8bef0afc15a8d648b1f37546aa82b71b51099e3ff8266892f1e3489e830c89070d443e442c385d60606155830c815b0664512409f8302027c2a980ad017904ee0c98783136504de09d81368413125c2c78211043e38b20b3c16700461e343c7817505860da41048f1f0bed0b0e011878d06da08248a4830c84130824783427b8a02043a0b3c0230412059c3c68175061a09fc783913c82cf008c189878f21be1e3433982090ebe0b0c0b3816d004605d41a685ed0bfa3c1c301830d207e1c3c03191a1099a120c13d42c380461e340ba878f0ce6187c104875f069a17b427185fd0c060c342ee8cd10e1e0b0c2a3827b1e0e3ffa33bc1930b0919ce30f8cc50f1918c651b8a7b14ee291c3768b708c3f1c943c745858b0a26da302c9b3094e26b2241c0dd07d612e41a6848301c600a213dc1931366268c1eb89b504f626c22fbc75d229e477a2c2c23f137626cc58289b08593008c3c6878f00c616140c9848913610826011830d0b7a17ac2df878f0e56473c011878d02ea08240ab914f0c06149416485f70cee22bc7c045f78046163477d81d516050b26011878d02ea453c8f5858d029217dc14b82c906d23fec6f545f79eea4392104c25104120e6c3c642098bd6))) (q (q (ReplayFast.packedGroup 6 0x2047378deb03ca163c02b8de904e2263c4e740818046029c6da80a1021a32d40858d25005a03fc6d58de903be02a430183f901021e8c3d28f0b0f8e06d475982ab0af620340e840a99da209f2053c0230142042c69281111cd2043465a8475044637a413e80570b16164c053890b1cc5029e01180a9005a03fc1fe807f0f4a207c8e389d71cdd0286011810b1a4a04447348243014209d4072890b1cc611bc21f83f68143008c0888e69021a32d405083f90802180c73740a18046042c6928e0b0136090c0868cb5005a044473480ff0142029c7318425087e04cc2e08de90152015c03f87a50f5e37ac05b40a78046043465a810b0486173405480510222069c73480a71fc602d41e08fb10e96053c2c88a74816b037c06c873d10760e52054c02302ca44746b540a78046044408580a11a4a382c04d8243021a32d401680ff08720f4405a87b10f4e029c0ae83c0814f008c65a816308d601fc02b8f091bd20c2c0eb40a18046090c73480a11cc60aa45608a488143008c6928e69078e10fc2378a40813f008c3a2409d86160312048c0230c2a185c309848701222a4c77e40918046305202cc0231b9639b41078e228083242c21240238046028c0204053886622c2011c251014e008c42a8041027624fa023c4ab095229d2020c0530462008c189809f025202440298239008e0104053823f02a6334404e82750c0609443e0836f1e5e016445d914305fe14fc4e889d508fa271204fc047012217ac07281630aea014c11c80ff0082027c0538023014238bc0678ca31abe07e41188de1083e368a050c047012217ac128805301fe010405382370462028463d8cd119ce3564301809b0cc635e2050c04701221f041b780530472057c02c872f046208dc2ba80ff0082029c011816d0142337c62c8d491bae026c3318ea5207e1b9c49140a1808e014c11c809102be1f041b7805901b20394053802310aa011c13b809100460d3405380df01ce044409b88690cde248c750867f1d4d0166053837b031a044402c409d8122029c011885504a102461e0804700a624fc0c98091013a0da44d482c90a3208fc1a7827508fa26d44d1899f13760de423d8063134d0276029893f047e064c1648519008e029c1b789b9086e1a8c4dd8465134e3e74445881904ea268c1bf919e812324fc11f81930592029c1e0809106de26e421b89bb08ca0942048c19300a608fc49f82c90a3226c41b489a90d4a0d3c04889a706ee34b2048c0230326014c11f893f059214644d88369135207344dd81750d4a155c05386c52276194404883d7013a0fdc57a89ee813b125427586e08123064c4d88053059224fc11f83690a3226a40e689bb014e1b5c0ab80470aba26b44da8359094e149425c8c4b1e59014e02980a1013e029c04882510142029c04f8053013a008c4d283c103260dcc094836d08ca2a442c289b7017e3d3c13b85f10ac1027604e836c81230b8405e405386da008c0808325142a0dcc04880d50046029c050809f017a223410280470326014c11f83c107ee26cc4d8888f1df626aa048c37306da0404197872d0e621bd401180a9121a0242054c04706e6014c3968023091602a484180e701d224341b68101064a028404f80a7047e1ecc48482ad0326092c4d1410186e60db437a80a7004604043988993125d0406050809f014e08fc16a80d5814e028404f82e30179028608580468123029c11f80a10aa60d146304053808e042c011804706da0dcc0298107014e027c04880bd0c7218fc06a8100820f159c37a834d15b6013c57b887281ab014c1b980a7013e024405e8ab706da1bd40238023069a03543b5804f145104061b980a7013e02f43968ab706da008c1a6810110fa11944fd866b106e2b4c2f191db0781040604f80a70cde21a415640d580a604a41b980a7013e024405e872d06da011c1288deb08ca1c1c0728a990ced014e0488373014e027c05e872d036218e431f8ab70ace0db437a804100460d3411f892f065e0c941a288ad0862113c229843504ee19f40298ac104a20c4c0bf873281230dcc2b380a700461792023c0a7047e0d3c023810101aa08e40488b0306de253c4ae91a5129a25641bb85191a5a1a6c352915712ad035602380d48203011c0f440d581220db2023c0471e6208c2023c0470082027c053861f01aa02f40808373008e029c11f872d035e3dc2080c041013e029c08084e881ab010402380a70c3e027c11c8b0301aa0dbc3818107020a04043a08ca319be026c305811b10be3b3435481f08237010411c80a719be16cc04f8ca30c160c74319843915de3364261840f19c219d466d410784720104053861f013e31cc68a8d49020e34ec08d85a30f9e1e7c18e8439161a12fa08dcc731596077c1a08d0281f7066c51b40d5960602763e082508123029c0f4887d028d011e023836d046d011e048891b014e008c04e80d5160617dc2ba815310fa1f04822817d065607a407d8047041a0da436091130a46158c33840fb86560c94020809f014e08fc0118f4502e20ca422f85230d4e1b0408383691946322c1098cde81ab027448d80410046034c1b486c10a462c0c0a98eb102e1027611b80a706e6034c04e86f51ee6115c5e48b028123029c011823d13d640e41b6837301a61bd47b94041808208dc02081131e6101060488041014e) (ReplayFast.packedGroup 6 0xc2c0628a770a2a0732017c37d0dda1cfc18a87df113a200c24180c5027216840174341946e0df4376873f14ea1d241a083a3144a1bfc3ef80cd06a2227c062883f1e5629ac29a8a768683099407986531d110cee0d381ab00290cd65e983a10c3a08c20c8c1911e41008e01184d08667008c2d5432f8046139a0dcc02303710cb601184688657008c4b3424180460902194c02307c90ad601182b4864f008c551402580460092192c0230789070601181c0863f008c3b7431d80461c1217bc0230a090bd6011847085db008c3ce421d80460872174c0230fd90b8e0118abc85c3008c20b42d5804627b2166c0231ed90b2601188c0858b008c18f42bf8046278a159c02311c90ab601185988553008c1a442978046106a0f5c02303d504be011812e84fb008c4c840178046005a13dc023127509b60118e3884a3008c3bf424d804618d2125c0231f2509260118b648487008c5a4423f8046198211ec023121d08e60118580846f008c77b4231804646d2115c023131d08960118eb48427008c7b5420f80462faa106c023223d0806011870c83ff008c6ce41f980462d6a0f8c02315b907a6011902283c3008c5db41d780462de20eac0231a4507460118c18837f008c6d941b580461cda0d9c0231cad06c60118d1e835f008c65741a3804638120cfc0231cc10676011873a8317008c39a418980461ce20bfc023196d05d60118d2682df008c71e416d804636da0b3c023048505960118be6828f008c71b413b8046395208dc02318ed04260118e34820f008c652410580460d1a081c0231ccd04060118cb881f7008c63440f98046324206ac0230695033e0118342818f008c70440c18046326a05ec0231cd902ce0118e72810f008c6f64069804639f201fc0231cb9006671182151a750056034863f00aa00fc04a80b30e461c6406a80cf08c2119c06380c1017a00645ab8425011e021c00a8028803300fc02a80690c7e02cc3918719019e02f404a846101aa1d7c0ce80190b5e03ba00cc0f909be0064560896d14f902f600584cd017a062207cc8e711d6238407084ad135503be0118e671c3a083c6e140cf807e37ac01180cf01aa00fc0e080b30ebe025407285ae819f0254077896b004602cc3c6809501de00fc25d80d50382015417a808f01ca142c1f7842507aa07fc0678263083a0c2c44a80f90be22a4207cc2790702289a077cdeb007d03560348f3900d23d3c01f80b31bd6176c067c78d04c21d6a05ec00b023e1c4c17440b3812a00fc01181c302161412034c03f00d202cc6d280f3160502ce011810b048501a601180690486015401f85670f1a1bbc39d80b31606044c08b83c1043a0e4c56085250f7e3e3426f82df189102ce0ce8f3080c321940304069804600fc2b390a5014601a202ac0b3018a015401f40b38f1a02cc186405580460d7402a40bb80460152059c03f1bd61bbc7fd40959e6200fe01186450486032c064891b160603bc01f40839e5615ac18640818192246a03ec5890b2a1202038c0fb129d019e5c583e10d590186335875a807f09fc0118bdb058a1e34597402f939a29dc52385f50c6100b61309064803738ac10a8d42801b008c67f82191bb9001e01180071cea099401f4007800e02042054007800e00bc030800d13ae008c04080071e6232d41a08de900ae019c6928595007e091412b82611c163964306809b03e21f8c78281d305d60bb471d82c720d24602006c023005e32d400380611a4a00b40408e6f03c637a412e847523da09b400d8e0b0b12396471d83431bfe068c306809b223a092c4b281f511fe35ac038800d0fc5018604080339e6208ca017c00711a2008c00380811836307403080231a4a001c01780811e62088c705809b1cd237a455887e71dca008c8d68d6b00660414059402f8046349401180070102306c60e8f310446382c04d802f00c309748f68061152d00be011800701023cc41118e0b00ba010c04984111cc60fe46f48ab1120646b43f18e77067635aa003c0231b6a00bc003807d196a017404a8083048502560118c1b183a1f5473781e1019d01f601181e503be01f2033c0230bae174c03e405f8bde029a003c007007f020413f4007804636d41228007196a09746f490e70fa61f1c01782570486279406a4007804600bc6da8081235a3cc46b5803904fe097412b8de91c16001c88c87c51dfe39ba017c0231b6a19440408e69005e32d402e805f235a00fc7988d6b1cde263c01c85ad0ba63bfc3e7883d0bf20fe41fd8093008a398a02fc0231b6a020460d8c1d235a00fc73781e11bd206a412e91ed152e06cc2f482ff05f22174084816f0486025403388f5231100fe0118db5235a35ac01c80811e62306c60e843d1cc616e40418243007e3b4c02f83f91d8639dc1b390111045020e040825704fd01f673783411bd100be0118db5017a00bc0118e690ca239bc4c785ad153500be01180bd1cd236d41a08de903be00bc0418e0a805f077c017800700fa1f140b181b505560c4a041c0231cd202041138d250206251203ec24921ce1f643d4860d00ae020c03e849d096202ea06ac0231256067c73788931cc5033e07c8de8817b020479840b787f20e4200dc2c7003502d616381be815316f448b40a794ea02860ca819904f2261a040c023014e36d40508257022239a40868cb501fe)) (q (ReplayFast.packedGroup 6 0x4d41a78097120e34140a341e784d229da0d9c3a102fa1bbc24f857508ee10e41008b1514de2d14421883120b1060653b81491406007c02f84990a2e2a14051838703022f5c29785290fdd0606418883310862284861852b211904160be8399052204120a4ca77032a26dc0cd80e512b904fe21880719ffa007a02fc05f00e20c5400f81c303d61e3c09f8355019a22ac50b8a7f0292469451541498bde12b40cd8b3f12be15542ab819914e21df44c5413f868e017e0e18071062a007c0f5813f14ea17bc0f381b3144a4684328805f130a0d3c4ac84b1124a21d4416814904be27fc3fe8a61090a180c741414981e629847bb834a80bf052409f801f03d6017c0f381b3144a46840af81630a4e15cc0c0818c836706cc0f889fe836729d42f7851d038606ca0f3c1eb003e04fc53a85ef0a3a070c1d383a9144a27fc0d9cf8b110e1f74438861b14c2039c4ac81e7069504fe02f81eb029204fc1d383a90142007c0e181e9108e20fc0d941e9895a066c5a2895713fa039c0e38a5e8367007c2f7851d03863e2c4f981c71442066c073894c827f017c0f581c300e2007c09f8353036612b40f48b45108e212441f887106ce17bc28e8f8b040a066c4a6420581ca27cc0e3862283d3070c0cc84ad0bde236c4c181e914462cfc0cd918b12ae22f43228fb3022214ca0f4c34f23e106ce0508148827f07ac0a4801f027e17bc050413f8292070c038801f027e06cc1bc80a1095a08145a2884910e207a44f98867234107a60a480a101e6007c25681e8840b017c4fe80f303d303942608208827f01c41bb81b280bf007c03881c303d6017c0f48205095a1594377813f06f2083414f86890ca218948d0882506190836256886f03321b94291891b01ca25d209fc01f038607ac02f81e9027e08140d9856506ea0e9c10684ad077a066440989790a461b92106ca8b11ed081609f805f003e07ac28e81c300e20c540f8825f040a0e9c8a28a24840b01c418a805f027e07c412f81b38c0606ca0f8c0e5005d04fe0f4805f03d6070c3778071003e0d4c1a880c51e561ae441282b30c4a07c452a84a51e56238437788250c4a1ae428e891b0d12390c43a84ef0d9a20b42018a25078e0e9c102813f0d5d07c6574855911f507a6053814880bf07ac0a4805f003d05260e186ef00e20c5414a81f10f0a07a406281eb06a20cac0a4826c83e307ac377829500e22b24106418591ce1bbc0f882cd0c8a206c0c28a00841b07a400f851d03860cac1a9824d041a3a5c1c58f8b1112212c1708a5514ae462c77942e1879203c453541e98dde07a42fd4149850a0522038c07107423dbc0e181eb05c20d64512801f14ea1b34794888710e221fc3fb85ef00e208e4141817d0df6261417989ff01e60d1406b886686b31f0403842e180e20b8430381eb003e039443e80e7014206644ba81c713010b8616a807180e207ac00f8a3701ca27d40738a331472071e3c185ef038e186a16ac17d07423ecc48d42818e060d5406684ad147109a630382d684130d2c30185d1020507ae53b801f0336070c4ae80e51406039c5328a7d0696195c24c8baf113221b42948831174d061636e81ea803f007c52440f58c56001a00fc01f12a2066c523401f94961e04104801f01ca27da00fc185148e146416a80c50f02007c52788cd01b2037c0738359143a0dfc0cc897d0c0e28bc07a82691a5a291434d813709c506160c28a4d01ce0a0216ac2d501ce2b0216aca47033225f4795830b148a28742ab86cd159233da00fc01f14950b261aa80bc803f291c0cd8951148e06541b4873f038626ac52480d90f1a0b24517801f149a0d541a342c9919a220c0738a450ada290a00fc5750a321cfc18a8c031146212c8478a410ace007c00a82c905aa0b842a480e50ec50da65558a4686b3290c5248a4706b2210c3b68a4f109221c406b8a4b06cf4684328835d91da0d2a1acca4701ae070c1ae835914990d763e08a2f168a29145258519033606644a8897d01ca018c4fb8a4f15920e3a1acc18514960a0652389ab1556291c1408359143a293c21b809c86b30a0452786e9148e14642ad80d712510a0652388cd0eee0d64522852306ba28740cd860712a228bc07283551eb60ddc4fb80c5027a22e41a5828305010d7646683a70e9a066c4a8435986b2181c5174359948e14643bb8ca7112e212c06b90bc8303152c0c0434b952227444e7835d1146212c4508871113e20fc4e68519033225c40cd894506b226fc1a589d50d7622dc32a8ad9053e27244e38135123227046fa89ca86bb0d2c4ea8359137e2e544e7435986b227321a5c9cd069626fc1acc195133e0394773434b952227444e789cd069625c41ac89c30d9a066c4a28607138a232c4e9830d139e273445b8f2b026a272c2af89c686b30d2c4b889cd033646944a2878f069f0c2c244434b833227321a4c0ff1e610d1e3c780ba868b0ea47e8875c82a3055c0a882a48683065453b4173894e12b45204127824e23c400340d79582035c524402f939a00bc1d48a7b03861c741a0891a805f246c0a9871d146e070c4ac88e11f6641945ea80f3005e298453d8173144a0a8409c89cd0b42291c53b8343951a3fa2150c0c5054208fa0b9c91b0a7a422c5358551229e0c2c53a8651018a2734204890114ed00be29e908b14d605cc0e1802f144a) (ReplayFast.packedGroup 6 0x238c4988fe3065a07e40ee867b1e9e07020eec0a70175074e2e284670e8e2a94290864d11c626840e586970176437c54441cd884e007a0e5c727017506f62b3846d03390616377819c82930b74279412d95623bb462340998bea025a017c10b1606042c013819b005e09fa049c5f1012d0176391878e80471094011801e8087010c798890b00ba045c08983b7084a007c011809301320ff474a82171c3608b412a83b51d010266021890b1e6201740898117084a007c01183b71d32085c70e822d04aa0ed417740938086242c798805d0226045c212801f00460edc18f822d04aa0ed4660405d80863cc44858148808702647848233046a34f41118d0d029209fc0e6805d008631ba02ec18504660264784814904fe099469f82231a1a08d469e860b025a340469883bf0b6207343f48f030d16175c3f18f05048a017404980570026074c15382871a2d061611980991e12052413f82651a7e088c68682351a7a182c0968d011a620efc2d881cd0fd23c0c34585d70fc63c141308245019e010c637809300ae004c0e982eb05490526088810d1a6a1094637877b003d026611982351a7a0264680812d01fe04441388d351a7e19e40a64099844608cc68681d503960aac02e827501fe088c1198d0d046a34f4305820303de42a469f8d2b022234d404c81491a861a040a6414995d609ca04cc0a10d02350c13987510616039c1d9405d818a06f411182331a1a08d469e81a7030a31bc0a481dd0406354404c805d11b2448a0eec233044607b46864149846603141118d0d046a34f40ea8205039904b6798823303aa052468682351a7a0824695831904261f94198812d1a2e07741068363037a1c0c3858a09046e35020eecd1703aa0aac0ee8d41057a339417c911d0b1a2b820eec2ab08860be40ee412d9a7a34340ea8d2b06320a0c09680cf14120ac41578d4122363392096c1d506360aac10987e5066204b2109d10f04e234fa106cf31046607540a48d0d046a34f42218d410e160824695831906c62014766910f0ea634fa104c25b04fd06160498f31046607540a48d0d046a34f40c282058406072e18d82c71a2d061679882330292343411a8d3d039a09fa049c27f1e6208cc0a48d0d046a34f40ea8027048a06147848d31006207548718d410e1607142d3858d1a1a3e1c3f187e51dc20cc41b182bd0562339468b8ae105f20bac6808057039601e41e684cf0989010e3f18ee11e6208cc0a48d0d046a34f4021805d2206024c1fc81ed040617847848d411a62208c0b58ce484071f9419881d5055604b6096836283db075418a831b1a2e251c2218ce51a820b1c15e80c4839b07541228579030b0c641308d2a825b1c2c16e8d4082130ffc00f4105846a11ba058c3eb003d0256408916e804f02544ac802712b206544a1891b012a0414062878d029a258404b86cb12b2146405886f5025a1f04822894d1292258c32d90250712228c3f98952820b025c04a80b1123625640a689610a3204144a68195128641144a4836b0695041605886f512b204140c240b1812a25844ac894f06fa02c44a98559021106160ca89428163025c04a80b1018a25844a786ed06fa04b44ac8519039a300c4ab889f107e406434d8b57003e1d9c0a640b1929e02544ac80b112ae144c4b086ed06fa04b404b8187069617c40a64109812e080c3fc814c81633cac48d40959606025416a894e812b05340e1895900be0c540c2891b0a4a025c0f680632342255c328820508121fe408480b10b3a0252102c14d168a2124438835c83db246c0c2814d12b207b44a6814d0386256404b830d1e56255c1a5855716d907b602f852502a61bbc18a857308121fe47b283eb0ace167400a80b10a223d84368874f047609420c2c31512be07b445241818c5a06020a6c95b014309dc473814d038629d40c28a7d040a28e4050801d033222144da89870dae017c8328a27026a0a82102ca75030a08244da8f6f0875061653a8277030a0e84220418594ea08141d88199130e06540c2420594ea239c13b8209136a017c09a843a829b29d421d8193136a09dc02f88e7026a05340c2415d82ba025a0c2c279017505761068a39041226d410281c311ce09dc1098a6d02ba289c366866914fe029c0c2415d8dae0e9c072815d036e15440bd8295061e093600a878e842729d448c843a841b29d410489b504ee181c21d4209832a29d2102ca7504ee017c220420180460ad419183fb08020b0c663415ba23a004c0e282c702b63c9c18841f185320b8a0f5c2131d4507a626380b10f7506ce7ce80968313023c00f418186c2001a0a4cf310445051e212801e828714e42a6818882131b5c0af8f2c812f025c5328a77033606544ae80e7136d005e03180bf0f1a005a04bc341012d036e24c9028812f052404b89b708ee218c3288a7700be23ac0cd8199234225744c481350619025e4db814714fa036c0c08a770292280c4758859028612ec52c82c1150a06cc51d8379033226246688135069e04a404b89071a0a09ec084816f8ea205ba06dc18114ee11dc0a48a0303d22a141608a590976036a0f4c1490f1e07a45f2823083d32a0c51d83551149051e53b89b708ee05244758a7d0386127c0f3814715061e3c05e8ea106aa0fcc19a8a3a83cf070c33788d4828f29dc24f818103ce036c16b88eb19a2)))) (q (q (q (ReplayFast.packedGroup 6 0x8c02c80510036007c43b84bd013d006e00280591e62028402885c700e6003c4d088e30d2e01247f7800d10f2047c0e1801b036a2654836801d0f19006e1a587231d86024c00d4059955e0012024c0492072002c2b74005804602bc183811f0c96016438c88e3001e029400280910a9615142b7804b132a1092057c02300a6047c05780a111c60d2c04b8f4f0be20702057c0d3097e07e202cc11f0046070c17b830700b1029679880a10696007c43b85f3014a0702029c0531bd5027e00680af013e085464f40af820634d410a8e1c814b0c1c1db80ee80ff008c15a80190c060c8c006405381d23cc201dc3b5075d008e03f801f0046009c25884af14e9008e011807f00760282011c491014a1c8406b8023127a014c085824305ea0572029c491014a1c8401181bd00fe003c05785cb08de014c2ea89db05361a7416883248047035c24880a5002a242c1ab86110045035e03f8602814b0294007863f04061bd403f801f014212b447880ba815f1eec35c888c814b029406d800d00fe02bc06b914d09ea140c28084ff0255036e03f84910226035c2b8819115b5029603f80a501b600543f880e901ad036e1db854f0922242c3bc407f80fe37aa057c00b099501fe03f8f31015e242c06d8fef0c21036e24881830016242c0398425017b13f441a810e815f01fc12b8014800b42740028be2811f066c52a400f8ace003c03fcf310142053c073807f012d00ee00f8173094a295200cc1191e61003e0eb808f015e070c2b3800f0e4e02f410d90b30031003e04780af0aca159c38182b5052e3f8c007892d230e25cc155834b1e621adc0508deb04b208ac1108e8f1d323a742f985f105b600ec6b9400f8aca159c04780af052e3f8c006879304423a3c007842502123a62007c1c3011e00341108e9f015e0a5c15a81ab0b8237ac12a800e811f023c798409f9a5e31b469a84250211023e08581c3011e036c04f81111a75027e2b38727024e027c3c640db9012023e0508565011e046c435408f8142070c2b285670aaa04cc07280e702c6294c46989f914a2195c2b680db14ba007c04f8135011e05020b1c0a10c5e058c4fe868514bd058e050862f168a2114424882f10e2111c2249015003e10bc434808f11ae027c09a814194d20032099c1c30aca159c2aa838d0ad22114417819915d218bc224842f0b05046e1e081c3168a21244388845105e159c2aa819507ee18bc22384490d12007c21785ed126626ba02fc05f14f1041e7f4809680bf06640ca819b131626e4013810714b6046c502805f0c0e039c54382c114cd017e08d8a0514fe041c52d84a70ab2066c0138195137206644c588ef147a04cc02f8b63026a039c047852514560314455918f14ce0a1405d823f0cae05ba099ca870e22025a08dc19b004e065407289b8820f06544dc819b004e03940ca89b90336009c08380e714cd041e5028a7f020e007c0e38096820f29fc24f8a050336009c0ca89b90332262c0e188ef011e334448c84bb0252093c5384101875208c4135859681f703fc58140e18a4a007a060c2c701a902d62d2842b03e1029e0e180a1012e1e3407080bb135a26cc4dd89af0ab214641da86cb11d101fe05081c301c2181202bc5190a2a29aa018c41514c100be265800c80471094100801e80231d743c6400d805e075c0068031219e004401185bb132a17f400a87fa8063003408f8166801b0034018899500220034018860313ba002c79885770b8e01cc0d384fd106a02ec007878d074a0c42018c01103ae008a00ec5c7034e0bc42bb8f5911521684188400d8022007400680230222095c6d2401d801a37ac12a85c1034e02ec007cf250f1a3b44030400d800e02d40078011001a015c07d80310182170479880ff1bd602ec00e82b512220ff441387ab00fe058c3c7878d1e0e333c188401d838637ac79885c1000e069c053862f0c063c943c680971da212ec030801d075226b2060c007016a003400780c103c60d2a07dc1b10432068a07cc34b01260282060c0c70432075205acf31022200440998022801f03ec08f81b905da03042e3809b028203e426b8f590236003c8e9817f0c1a37ac122825b016a030408382c503ea1f943cd828f195a04020a0cf31023e03040dc82ed01f60594083816d0282135c08d414182021a3400881af0b6a171c1df8037023a0adc0a084d3087204c484f87bd02fe1834781416d823e0bb465681b882cb047c17681b9058e24320a0c011035e040407f809b006e434c1e7411f84ae37aa008cf31005e0044050890b0222059c00382970cfe19e4121811f0bb20ab412c80dd16f9047e0ba821f02d9004648585c503c2427479890cf0022074c050811f07b2007c4f080970bde070208fcf31014217140f0909d0022131c1a381cb03a6433c48581651dfa427c4d0900d0a4202ec3918c79023e0f0c0bb8141029e07e420391db02f747ac18641778a42131c79583c102f605dc1dd91eb062107861a390cf002217141ed8f59002907763c380ba8023074c2e281dd0f760f8c1ee801108b6078430b820704a60d2c3018328840b01ec1a541e1803e07e400a82ed08021fec2ff81c083bb07740ebc1111e6105960eb8165042207820eec20503ba02ec867824c840b17140ee83d51eb1080e2a485430aa219620f6c261075507760e985c5213e) (ReplayFast.packedGroup 6 0x131c35a84e11042437c17e82d3162a0104429842d0061004608f8081034a1a4c2b38109000a00840a282fd05a6048402682cf02a247ac23980550a8e150421883371cd60042010c0c5029a047c0d28693000a437c04b906719de3b2c2f780a900aa008404a817b02dd02565d181d105722efa040c1a50d2612442b3834d09ea13dc040871703621b0c29181b3024a19740b2914d085a1694018c0970d36070c1a6814d0f1a17bc36f887f106200c40da8665012a45fa0dac14d07d211e448f8657155106ce0d2809701021a6c0e184911dba2c640a6878d0bde452436f8651192d06c60d280810e2e13ec27b84f50d2600142c4858b0b960154010816f024a0cfc76e416f8ace00148a6878d01de05dc3b1866d066e1d6a040c6930ace0424002812704fa02040ff85cb02da089c02a4081823e042400286c302de136c040816c834b0424011878d031505e62e486c282673b2c02a404d826601341cb82d2811b02340bc41a3844e08cc00a419d8c0e005a0cac02d06e105e6044802882d71f0400b41638a7215340ce412b8256005a094c5c702c608ba08dc1910a9a047a083cde30bba176436340f984c61432067c355002d02fe0678016812300141138259030a333c3c68024811702d4014408582c2024200bca370332005a037c0050192057200bca3712f6066c00b405b8212062a00bc10714360c2c00b88ab068d005e51b806f020e286c0ca89a9002e28fc019c6d702ae06dc1d3899902f20c2401980e70d29005e0838a1b012e282400b8a350d4a055c02d800d146e070c042839d1bea28c424888810192057441c84d4802f041c50d80971412016c0068a371192148c0ca89a9011628fc21b805f0aca02fc4b480170f1a1b9c07c81ff0d6a173a045c06316c502163658559224a2f7409481ae80df0b9c07289a8801b046c006405b8232022c0428a09069605fc03781c3146e05ac04b85f500b628cc24c8b311be220ac51a88871eaa1a6c568405b8862039c4d4805b00be064600280c90269022e51b8a3102fe145c2ac84a3038615a44218831032a26a40738493146502164648a37020e286c172808501160a4c0c4c0d9005102460488510820f28dc0cd81a512f6041c02f8a37034628d40c481c3012e065436686a1135241446a7815302520a040d74107946e0b640d88a37038606544d48153032228c40d780f1108e20fc083834a835f03840bf8170832328dc0ca89a90312068c51a855702360bac0e18567021203240c8869b01ca053404b89f50d9a1b840d7849f1f5628ca0d8ca37034628d428982eb038604a40cc897b036206544d481910d360a7441c8881036506460848023049606420d8c1a3146a28dc2ab8a370386025c1a5814d145a2db20d1c2eb146e068c0cc8c2d12f506be0ba8027038e28ca0d1ca3700be156c0c488ab038606640ca897b1352054c291813d02e2025c0bf834b0bea039c3c88b3e8313068c51b81c3029a062404b8519068e02ec3c683bd1a5a205c34d884b0046423c51841a5833228da0d1c2e5146d06467d980e5075906261758f15146e066c072414d8c4e053207fc09f017a1382077c0ff01dd061607f84be81ef03fc07b418381fe2ec2057c0ff04fd009e0578026814f029c013417f8312009a064c0c9004d05de13a802682eb12dc01341118222009a085c10b004d046608c80268227044c01340e581ca009a06fc0df004d038e071802681cf039c01340d981b2009a042c085004d022e045802681bb0374013410d821a009a0b9c2191fa905be264900480fb01f4804416d8ace0cca0b4c69108a905962cf86f682c7001419e4025800a00920aec0050511050600282be826b042457e4133800a23ca097c0050c9104ae00289d8824f00144ef411f82120b3208dc0051135045e002864c822b0014159410f800a1fea084c0050c8903e6002864081df0fe426040e987f20f8a00fc429003d036e211801e81af0f6400f40d5896a007a069c40f003d02f61e8801e816b0f5400f40af8976007a053c4b9003d0296209801e81430f4c00f40898112007a046c08d003d027e290801e81230fbc00f407f87da007a02cc33b0f99014e1b0800c809b07dc06a404986b607ec0f288908083001437a812f002d00ce184830b054d008e00285670c8a061200ecfe300a2173485581491e11006e2b986d50a21006686f8b14801f1b6c77e80b4800b008c08f80050032003c00a82470439003e011811f000a006c0208049001e007c00e80330031012670e8e99042e040a020c019001e014c08b84c08033006c007801f000a047c01182b5003200341918f31003b0d2c2f980a08037003c002811f004617b400e807f034a0054123400f9e62001408f8023001e006c15a821d0226010200dc00f000a045c08f8119001a03e4191400f800a047c02980230036007408b8deb083225ac0b385c11eb2013400981a7001e2a9c1dc819d0dde029a00ec2b5034a087200dc023002a12ec0d282b4800b047c002801500e63fbc00d800b003a3cc40248577121602f2024c01d000a3cc425d811f002a18fc2788f58803b3cc430180a1003e006c155811f000a00547f7800d08720d2c26b890b0be6010c10a81c31c3632846ae8e2b040a05a43918e288037047c002811500290016007800500e6268447185c70d2e01247f7811f00a6)) (q (ReplayFast.packedGroup 6 0x1e3c03780750036059c0d58191215610d4025801880f7070c1a5806f023602ec02f807b10d20d5404181fd002d02160e1813f0696042431e805f00fe02ec041886900f73c6403d4083810244a43354081a222033a03fc1090f1d01f60e1813f069605742378b59046a3d3c2ed85df0f1e1d54434807b9bb237ec0ef8ce080cb01e41a5807500de070c03d8065028e006c138804906520ed413983ae80cb0fcc5e185d90c762b4c032846e80f710c405880e301ce03740c8805f0f1e02ec1aa835f07823e3400b80c500ee2054045407980de37aa03ac075019101be04b806f038605dc0a680050696017c3c785f106c202ca037c06f02ed01de070817f01b501be03785bb1da204ba037c17700de01d6002805f0226014a037c00500be11bc21e805280cb006c0b3404b8bb617f2022c0050322042400d90f902cd0006130800102ee03ec0188bd480030974022804b029a05dc026801b00de17b40e1834b00ca000403b8079012e02d406b8057011e095c0b386250d1221d4437884b107e423c3eb898514d628948ac809c80df05340bb804d00360d2c02286ad00cb12c425584b3016a295202dc35501e901661ba8f151ede459c4d3837f134501562108c7d088a366a026c04d00360444057825701e6061422d845d02cd013607d81108063066c47040298696009e049814c803b0d2c0ed804880373c2402885cd034e006c7f1801d01a2027c01382230386017c0268097061600c40bf808900b2054c0ca8029117e03b407b8055075a180202cc19b0fe900c6185815902a60b1c014801703da00c202ac81b015d013600d801d0f1d00a616382e90291009e428801b1fc6173402880d1013e002c0f48149062214f40ad81a70782057c0c680d906020ce40144021829a070c3c78059068d006e16e801b002e008405d805b004d0086010878e804f0d5402f401b8446006c16382e88037009c40a804d001607a47c185cd00a2006c0d3802902aa0564046805501d1009e428802680ab45d488e8c94804f04340268055004e032411a82230a660302013c8150b9a014400d81a7004e11640748065027a05c202ac04d001607a402a8459089a154c0be83c080ab032402a804d0446030202ac2350a65013602a806f004e0132037c0750dea1bec3c3814d00de17340d3842b00aa01fc05e86fd0a9a18642478fa50386017c11a81eb0966128203ac6f50df61e1c0e1814d05ba0d2c04b85f1016608d402c406f80aa1bd437d845b01a605340e181dd0f0e0b7402cc34b00be025c2f8910480ab01542e685070dea1bec051834b029a17cc1638787069610e41558cdb1c9601e403a807b0192350c00187b10f6e464c88e8d7880ab173402880e90a7601540c189031ed1015608c804d819208d42d440438f621eb476a8ecd0afa06ea018c23d005702fc0158926802b06b40d5820f002e08f400a802b86320c5c7004015835a06ac1078017124e08f2008c011015e004a008c1090022008c09a814302ba3c2400a82590b52125a011c0050345004e00281770025006687c85410a8e0ce407e82390e7a0132009c34d002201bc084819102c61724219811b1e1201540098cef01060c4a009d0f9122e00c2008c013000a088c015834b034a1a6c248814d0022025c00c875f0e2e450444388711862194424b80ae8033047c37881a500260424002801909ba008a008c02b034a004c00885670212001401380c9016e11cc012817721f200c6124878d07360c32015c0c5034a004c0088567000a09040158175038608940bb87170f1a0c4c18690df00c601f4055906716fa4524105402b834a0044248814d018a0d2c34d81c3044a1e3404b830d2282221c4388c310ca2333c0574023844e161a00dc0e10a4603a2009c567021200540098163017200140e28f090466183a009c013002a159c084912f1e1211cc21880ef0221004e00a85670026027c05e80ff223647ba009c01300360086011878c803705340e18027002a1244002870308721a6c00d802b00a20d2c49180af012e45042f88245110e010c4388c310d1218240b986371c35006e871801480270054084811f2076062a008c567021206940088013024e0aa407f8133034a004c34980198212050c00286c303fe089c30740138022004c0708851004d004e0d2871700220354002801b00aa008422880130032437c22f902b0f9647ac34981f7066e1e3436183f30eb900860d282fb0212159c01084730a82151c00d8055034a004406a8027000a00c4285878d009a45fc04890f8809b153c2a0854703ee0cdc735900080631a4c28891eb054607dc0574021834a004434980bd02f1006e00881a50ace0424010801b08e602f4765401b804200c40d285cb00221a4c2b3834d089a10cc21a85a500fe1e34765801b211213840b082d28063159c084854703d211ca010c1a50e2e004400284510026006476540138196030c1a6854b0a8a049458c88b523d60212008c1a50ace0424008854f024a3b7419f80550172438a008c081034a159c08480050022152437a86f30dde05a4154917f1dba048c062801302da03240e1814d01de30ac02c80a90b96025c2f7832b1af20ae46e8401380221bd40d28edd002645fc379834d0b9203a42b583128023047c008844d003206942e490208023047c04081a50d2612442b3834d0022) (ReplayFast.packedGroup 6 0x3b40c7807e80131a6c00485ed00be025c02086df11021f4443f87e10b7a02e42fe834b000640242ef82dd000a05dc005802d06aa023c08083790169002e04b805f0016021406b8321020100b60048ed10b7a3c1c894878f00b9002e02f809700821e246eb8df903be043466f40098072017c1a5809700820024005802d0d820c3429181570f1e15fc024402d80be025c02082dd00f9002e34d805f012e01041a5808b0dbe21fc3f08039005e0dd417f8fb5061a0b74165800b0f12035c0598807008602a40ec400b805e0bfc18682cb001609bc02f809700820d2c045878f016631441aa804300d600b2017c0470f1e00ba023c04700be025c020830d05961e3c2f382530055011e02f809700821e24017830d059600ac1298a96805f0d2c04b808b00be0104629800900720c2c17c83050d8200bc01585230446011a004c34b06260c4415582df05ba0b2c0044047816631440248303008601b2004c2eb001100e6001810c8013017c04b804101161e3c03c8d791ba2392c01c811d008e3a9407485c30146020c2678617026238ac3da831b0011011e02f8085019100ae015823d017d010e129825b0055008e021807b0031004e75589fd011229ca001c19b00050016002802300bd000e00c8047012e004c53d800313fe0e1c028c0bd0695000e009885101f61e3453d80970032011c0e18061180611f444e889f018a1f4441f809300be3cac02b8003065e0e8c028400381e6000a028ca25008b02dc1a54013815e01140098002808b02bc07d80450256019a022c0af0032011c07d83a9008a2894032805106ee04ea022c0af012e006402381c30dae0e943ad86670006214404f805f0f1e0b24022406581f61bbc04b8019008e23840e180f307522984428809f144a41945ed80eb00ca04e4132834b0eba0d0c0468ff6813f333c18580630ca20d2c062809f14d5016e02d814c8007000c0c2410580062972081c003143d040600189f881ff000c1fb40fd829a000c0a740f7829a000c30240f591ee0532077c267029903b600189ac81d3000c08b40e3873e053206ec4ed0299036e44c814c81af000c42040d58ada0532069d06b029903461ef814c819f000c46940cd972e0532065c6f9029903260018ae881871e840a640c1a086053205ec84d029902e6001918c816f1f5c0a640b592260532055c6e5029902a60019106814b45040a640a380064382050c00321fd027e480814c812b2f140a6409389b20532048c003218d023e4cd814c811717c40a640898caa0532042c62b0299020e00186468103000c529407f800625fa03dc4a5029901d6253814c80e7000c528406f8bde0532021c4ad029901063b9814c806b195c0a640318d0e0532011c003029a045c0c0401980062952006c1af0296025a001c041001a017c001834700860d5401a80ae801b003400180050046057400080ae801b003400c80cb000602bc018819501f501064288002802f010400b4033862a00ca033c101002d019618a82a080c31c7400b405d93f6005a029c28b002d014618a80cc809f092400b4045a26a005a01ad045002d00b68888016804b30cc00b401588ca005a008c399002d003600c800d009a190c2c38015002204543c74011801a0054008878e802b0064026802500be053400686430386000c1a5802d0b82172c0498014805b059c12b80ae80231adc0084015a20a02ca006c00d015e000a006c019009a000c006833b021200440a0802506ca2fd400586b302ca1e3403083a901f500360e18003001a03ec3c78034801b09840e180030f0e005402780ef01f6214400680eb005a2f540a98044809f004c001404581c202340b881dd027222aa021c0fb000500d640d83a900290076351809680330d24001401381e603ea006c71d01f5000e088801d001a053400c807b0006006403a806f0212017c0a684391bd60d2c03282290be6370c70e8d35020600d40d0809b06be0d540214003801a053400c807500de10e4237801d1bd60d2c2f9804f0e06004c02282ab062a01ec69a81030006202c1b1404f80de0064006801d00ea05341a585f31bd6019421c805f00f63a6469a81031b8618a4001835f006a123200ec50700310036006801900ea007423785bf020d007600680190b76041a006c4310322017c03a800d08de043402980650c860072006c10d01c615c402785c508c600740d3801b00e6043c006401d81ce070c218819101c6053400c806f003a0d2c8e986ad06520124256878d0ea201741e088e1019a197c1d7869900b10076218819101c601bc36383f103861e3c00e404f80ea039c07180191572019c074804f00a201fc36384f9078101fe0e184310322038c1a591d300fb1e3c02440678386053403785890b9a0d2c00e8f0f06521e3403387510075003e3dc8016801b171400d812900a22234007800c80f712b424d8a608033043400c40798386053404b878f0be202ca032c01b02090066032813f00f20d2c03781c30032051c00d80a100f6046c05d8aed0092017c03e88691bb233840f28ea680fb06a4146875901020bfc035407b80fe01e43c68019028e006c032834b029a01d429980670f1e01d40378013008a1dd454b401980ca04fc03c807500de01f400d80a1010a059c03d878d00f2019409f806f00ea01f400d80a1016a02140b3807b014a))) (q (q (ReplayFast.packedGroup 5 0x1a015c0cb000d00a64ce8006804f030c00340239fbe001a010cec1000d007e04a8006803b4244003401b8ab2001a00cc075000d004e0018012802b001c03d80aa8027001c0c9834b01ce042c0e189b301ee1564009809901b603c428b80d30ca2211c3128829012e141c0688b8701dd004e00380e7032603dc1e089b30ab2070c002810d0ae202c403b80e1001a17b42df8ff10026012c2888157134e2cfc04b401389fe24d2006c01f009a0732005c0990809001e001800700be002c03f800d185a03fc07380fd001a040c00c81c301022d14423883f012e00462898044801b03fc005807f003203940b5810106f2003c08280cf01b2054c06f80e700e6003406a81370101003e0b580e50065002e0cc80188013039c07e40078e06000600080c50386017c004878f06be007403440018f1e00140018177001e00040e1805f0012141c003808500b6002c0298311002a0044015804f079600bc4348eaa802300441e0400b812e3ab435085071da244a41a5830b01c205fc58e831d1bf2077c6eb85c10036073c463805d0025001e04b878f000a000c0bb800f069617b400081c300be0024080800700160c2c58e81030392021c6fe870b1bf1002e04b831100fe005428f81050dd20e1c0c34007800a000c0bb81010f1e0d2c00081c300be0d541bc800701c60ef401f80d7101e204c3fb883f019a040c18583a70015003e0048021000300040748234800302e401680a901d2017c01480230b8a00040418617001e06fc050801d004d003e01185c50106185c074800f000200a405c802d0152028405780370576009a01bcd9b19ea026c08691ed190a04b46c54027815e0d2c2db8027021a47b463781df1a01009e54a809b021a47b402a4023800600a405c802d01d2017c11480a10072008c1aa80a101d208a401680b9005200dc001800f0152070c01340378b6e16d46e04027804e370469880411c35009e01d8cf51b36026c01b8f8f004d00ee01e87c51d9a009c3c78e2a804f18340f781f3013647b46804023833e06fc063804303a9003e016805f003a003c2e28091014203a411480b9005a017c04b869f00060d2c0458e271b9e010469f400f800602e40078027004604340a3400f81d20d2c0bb8229017200b405481c300be0464023803b03b20bfc17c8097001e022c1aa832680772e2c0248329012203e401d4027805a017c0138047803a0312013c0a101d208a401682ab004e02447488dc71c4234e4021c5b50081009e15580e90696028411480b90b4e009c70e8d351b86010604d8a948073017c00e802c805f029c038402d869602e400481c3012e1e3c0458ea88017) (ReplayFast.packedGroup 4 0x25c00381c3130a00b44248871108e20fc28b819312de01bc7c58979001a26348d086510055003600080070386261401688430fc200a40c9896f0182300c0958974800f064c00081c3000e003c4d988b3001a00b428b8847107e025c0378f8b134e005c4d8802101390036003800f136603dc0e1800301c205fc0028003003226bc00d809715aa210c424883110e200444d180350062008c2f683e7001900460028176801f000c0a98025033a039c43480fd0222079a003c003001e001c008801514c2025c01380e513fd005600180e68023000c0738005038600b4423883f0036000c0bb834b01b6194443491a1012e03d44f980351441001e00081c3001e26cc0168847000e26c42b28523002a025a003c1c3005a211c414801b0696026400384ef01a2025a007c1c30006006407e800f005e26cc04b80011e5626c45a28847107e0c2c00889a6805f000c00c80fd02fe03840e1815306161efc0d78097069604e404580df03122384462801b167d003e00080c506a202ec3c6800f00c60c3200cc0a70025003e05d81c3012e1e34017801900362b54423883f001e26c435280a50695003e00c81c300362b5442788190006003c0728059077900be02b81c3000626cc535800f01ca1a9402c8d2d1449007e418801e800f1d94003402d81e2)) (q (ReplayFast.packedGroup 2 0x2f404b4009800a065c003800d00120c42005c491002603f2004c001000a025c1a5808b0a361bbc0e18fcd00121944018886d10ea21bc418884b105a20fc00e86e309de002c23f801914c1003600383c0800b001c001800d003200144c2898112ea006c01481c3012e2b5400f8842800b00140018176801b) (q (ReplayFast.packedGroup 1 0x40048003001606641e080970a1e02b41c1800d025601444ff400d800a03741a54003800a0664006816b001a0024001800b14f60d2c1be80e513fe) (ReplayFast.packedGroup 0 0x5000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29249 : (runProg 6 (evenMask 217) (s29249,get4 s29249 0) p29249).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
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
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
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
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h71 h78 h84 h88 h92 h96 h112 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29249 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1083,(R (R (R Z5111 u14 14) u78 78) u120 120),Z1083,Z1083⟩,⟨Z1856,Z6498,Z1856,Z1856⟩,⟨(R (R Z2678 u84 84) u124 124),Z7587,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z164,Z3859,Z164,Z164⟩,⟨(R (R (R u88 (R Z1253 u84 84) 88) u96 96) u120 120),(R (R (R Z5189 u14 14) u78 78) u120 120),(R (R (R u88 (R Z1253 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1253 u84 84) 88) u96 96) u120 120)⟩,⟨Z2028,Z6785,Z2028,Z2028⟩,⟨Z2854,Z7798,Z2854,Z2854⟩⟩,⟨⟨(R u16 Z364 16),Z4392,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u92 Z1393 92),(R Z5660 u124 124),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u107 Z2233 107),Z6954,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3153⟩,⟨⟨(R u109 Z664 109),(R (R Z4914 u14 14) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u32 Z1578 32),Z6078,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u49 Z2495 49),Z7292,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u32 Z3282 32)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1115,(R (R Z5131 u14 14) u78 78),Z1115,Z1115⟩,⟨Z1884,Z6594,Z1884,Z1884⟩,⟨(R u113 Z2726 113),Z7620,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3884,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1301,(R Z5244 u124 124),Z1301,Z1301⟩,⟨Z2059,Z6813,Z2059,Z2059⟩,⟨Z2958,Z7841,Z2958,Z2958⟩⟩,⟨⟨(R u65 Z440 65),(R Z4632 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1489,(R (R Z5843 u112 112) u120 120),Z1489,Z1489⟩,⟨(R u107 Z2270 107),Z7003,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3193⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5058 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1614,Z6210,Z1614,Z1614⟩,⟨(R u113 Z2518 113),Z7421,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1140,(R (R Z5157 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1959,Z6652,Z1959,Z1959⟩,⟨Z2778,Z7704,Z2778,Z2778⟩⟩,⟨⟨Z277,(R (R Z4138 u14 14) u78 78),Z277,Z277⟩,⟨(R Z1329 u28 28),(R Z5309 u120 120),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R (R Z2100 u112 112) u120 120),Z6858,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z506 u78 78),(R (R Z4733 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1510,Z5972,Z1510,Z1510⟩,⟨(R u109 Z2319 109),Z7029,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3220⟩,⟨⟨(R Z931 u84 84),(R (R (R Z5075 u14 14) u78 78) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6332,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2552 113),Z7469,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u71 Z1182 71) 88),(R (R (R Z5173 u14 14) u78 78) u112 112),(R u88 (R u71 Z1182 71) 88),(R u88 (R u71 Z1182 71) 88)⟩,⟨Z1985,Z6710,Z1985,Z1985⟩,⟨Z2828,Z7777,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4170 u14 14) u78 78) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1350,(R (R Z5503 u120 120) u124 124),Z1350,Z1350⟩,⟨Z2203,Z6882,Z2203,Z2203⟩,(R Z3075 u28 28)⟩,⟨⟨(R u107 Z558 107),(R (R Z4767 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u32 Z1534 32),Z6020,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u45 Z2337 45),Z7239,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3265⟩,⟨⟨Z993,(R (R Z5094 u14 14) u78 78),Z993,Z993⟩,⟨Z1780,Z6400,Z1780,Z1780⟩,⟨(R u113 Z2612 113),Z7500,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3602,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1093,(R (R Z5116 u14 14) u78 78),Z1093,Z1093⟩,⟨Z1866,Z6526,Z1866,Z1866⟩,⟨(R u49 Z2682 49),Z7600,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z176,Z3863,Z176,Z176⟩,⟨Z1275,(R Z5197 u84 84),Z1275,Z1275⟩,⟨(R u71 Z2035 71),Z6790,(R u71 Z2035 71),(R u71 Z2035 71)⟩,⟨(R Z2866 u24 24),Z7816,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u71 Z380 71),Z4492,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1412,(R Z5749 u120 120),Z1412,Z1412⟩,⟨(R u107 Z2237 107),Z6963,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3173⟩,⟨⟨(R u71 Z761 71),(R (R (R Z4918 u14 14) u78 78) u124 124),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u32 Z1582 32),Z6090,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2506 113),Z7405,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3654,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1125 88),(R (R (R Z5135 u14 14) u78 78) u124 124),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1888,Z6602,Z1888,Z1888⟩,⟨Z2745,Z7625,Z2745,Z2745⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3980 u14 14) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1306,Z5257,Z1306,Z1306⟩,⟨Z2064,Z6834,Z2064,Z2064⟩,⟨Z2968,Z7848,Z2968,Z2968⟩⟩,⟨⟨Z459,(R Z4656 u112 112),Z459,Z459⟩,⟨Z1495,(R (R Z5864 u112 112) u120 120),Z1495,Z1495⟩,⟨(R u45 Z2299 45),Z7008,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3199⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5062 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1618,Z6230,Z1618,Z1618⟩,⟨(R u49 Z2523 49),Z7440,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1161,(R (R (R Z5161 u14 14) u78 78) u120 120),Z1161,Z1161⟩,⟨Z1967,Z6664,Z1967,Z1967⟩,⟨(R Z2782 u120 120),Z7722,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z289,(R (R Z4146 u14 14) u78 78),Z289,Z289⟩,⟨(R u92 Z1336 92),(R (R Z5348 u84 84) u120 120),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6867,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2999⟩,⟨⟨(R Z510 u78 78),(R (R Z4754 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1516,Z5994,Z1516,Z1516⟩,⟨(R u109 Z2323 109),Z7033,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3236⟩,⟨⟨Z941,(R (R (R Z5080 u14 14) u78 78) u84 84),Z941,Z941⟩,⟨Z1742,Z6340,Z1742,Z1742⟩,⟨(R u113 Z2556 113),Z7477,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3823,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1187,(R (R Z5177 u14 14) u78 78),Z1187,Z1187⟩,⟨Z1989,Z6722,Z1989,Z1989⟩,⟨(R Z2834 u120 120),Z7783,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u71 Z336 71),(R (R (R Z4176 u14 14) u78 78) u120 120),(R u71 Z336 71),(R u71 Z336 71)⟩,⟨Z1358,(R Z5561 u112 112),Z1358,Z1358⟩,⟨(R u43 Z2212 43),Z6932,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u92 Z599 92),(R Z4878 u112 112),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1554,Z6034,Z1554,Z1554⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7247,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3270⟩,⟨⟨Z1042,(R (R (R Z5098 u14 14) u78 78) u120 120),Z1042,Z1042⟩,⟨(R u43 Z1789 43),Z6418,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2617 113),Z7535,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1101,(R (R (R Z5122 u14 14) u78 78) u112 112),Z1101,Z1101⟩,⟨Z1876,Z6574,Z1876,Z1876⟩,⟨(R u113 Z2708 113),Z7604,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3874,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1281,(R Z5207 u84 84),Z1281,Z1281⟩,⟨Z2049,Z6797,Z2049,Z2049⟩,⟨(R u113 Z2924 113),Z7820,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u88 (R u71 Z389 71) 88),(R Z4604 u112 112),(R u88 (R u71 Z389 71) 88),(R u88 (R u71 Z389 71) 88)⟩,⟨(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124),(R Z5797 u112 112),(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124)⟩,⟨(R u107 Z2241 107),Z6968,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3181⟩,⟨⟨(R u16 Z784 16),Z4935,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1589,Z6100,Z1589,Z1589⟩,⟨(R u113 Z2510 113),Z7410,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1132 88),(R (R Z5140 u14 14) u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z1918 109),Z6620,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2754,Z7631,Z2754,Z2754⟩⟩,⟨⟨Z251,(R Z4108 u120 120),Z251,Z251⟩,⟨Z1314,(R Z5281 u120 120),Z1314,Z1314⟩,⟨Z2068,Z6850,Z2068,Z2068⟩,Z2978⟩,⟨⟨(R Z484 u14 14),Z4692,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1499,(R Z5868 u112 112),Z1499,Z1499⟩,⟨(R u45 Z2311 45),Z7017,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3204⟩,⟨⟨Z894,(R (R Z5067 u14 14) u78 78),Z894,Z894⟩,⟨(R Z1622 u96 96),Z6300,(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u49 Z2528 49),Z7455,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1173 u7 7) u24 24),(R (R Z5165 u14 14) u78 78),(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,⟨Z1973,Z6686,Z1973,Z1973⟩,⟨Z2787,Z7731,Z2787,Z2787⟩⟩,⟨⟨Z296,(R (R Z4157 u14 14) u78 78),Z296,Z296⟩,⟨Z1342,(R (R Z5385 u84 84) u112 112),Z1342,Z1342⟩,⟨Z2174,Z6871,Z2174,Z2174⟩,(R u107 Z3037 107)⟩,⟨⟨(R u107 Z542 107),(R (R Z4759 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u32 Z1520 32),Z6005,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u109 Z2327 109),Z7193,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3246⟩,⟨⟨Z960,(R (R (R (R Z5085 u14 14) u78 78) u84 84) u124 124),Z960,Z960⟩,⟨Z1768,Z6372,Z1768,Z1768⟩,⟨Z2575,Z7482,Z2575,Z2575⟩,Z3498⟩⟩,⟨⟨⟨Z147,Z3829,Z147,Z147⟩,⟨(R u71 Z1193 71),(R (R Z5181 u14 14) u78 78),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z1993,Z6727,Z1993,Z1993⟩,⟨(R Z2838 u120 120),Z7788,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u71 Z344 71),(R (R Z4184 u14 14) u78 78),(R u71 Z344 71),(R u71 Z344 71)⟩,⟨(R Z1382 u28 28),(R Z5584 u124 124),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2224 43),Z6938,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z613 u80 80),(R (R (R Z4905 u14 14) u78 78) u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1569 u78 78) u96 96),Z6050,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7271,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u32 Z3274 32)⟩,⟨⟨Z1065,(R (R Z5102 u14 14) u78 78),Z1065,Z1065⟩,⟨(R u107 Z1827 107),Z6428,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2646,Z7552,Z2646,Z2646⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1105,(R (R Z5126 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1880,Z6582,Z1880,Z1880⟩,⟨(R u113 Z2718 113),Z7612,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z194,Z3880,Z194,Z194⟩,⟨Z1287,(R Z5231 u120 120),Z1287,Z1287⟩,⟨Z2054,Z6805,Z2054,Z2054⟩,⟨Z2942,Z7833,Z2942,Z2942⟩⟩,⟨⟨(R u88 Z398 88),Z4624,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1468,(R Z5819 u120 120),Z1468,Z1468⟩,⟨(R u43 Z2248 43),Z6988,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3186⟩,⟨⟨(R u32 (R u16 Z796 16) 32),(R Z5025 u120 120),(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨Z1610,Z6190,Z1610,Z1610⟩,⟨(R u113 Z2514 113),Z7417,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1136 88),(R (R (R Z5144 u14 14) u78 78) u120 120),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1943,Z6634,Z1943,Z1943⟩,⟨Z2768,Z7700,Z2768,Z2768⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4130 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1324,(R Z5300 u124 124),Z1324,Z1324⟩,⟨Z2082,Z6854,Z2082,Z2082⟩,Z2991⟩,⟨⟨Z499,(R Z4704 u112 112),Z499,Z499⟩,⟨Z1504,Z5954,Z1504,Z1504⟩,⟨(R u109 Z2315 109),Z7024,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3208⟩,⟨⟨Z907,(R (R Z5071 u14 14) u78 78),Z907,Z907⟩,⟨(R u32 (R u16 Z1635 16) 32),Z6320,(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨(R u49 Z2532 49),Z7459,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3795,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1178 88),(R (R (R Z5169 u14 14) u78 78) u124 124),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1980,Z6698,Z1980,Z1980⟩,⟨Z2807,Z7772,Z2807,Z2807⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4164 u14 14) u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u92 Z1346 92),Z5418,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2178,Z6875,Z2178,Z2178⟩,(R u107 Z3045 107)⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4763 u14 14) u78 78) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1526,Z6010,Z1526,Z1526⟩,⟨(R u45 Z2331 45),Z7201,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3261⟩,⟨⟨(R Z984 u84 84),(R (R Z5089 u14 14) u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1772,Z6386,Z1772,Z1772⟩,⟨(R u113 Z2602 113),Z7487,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3505⟩⟩,⟨⟨⟨Z160,Z3847,Z160,Z160⟩,⟨(R (R (R u88 (R Z1249 u84 84) 88) u96 96) u120 120),(R (R (R Z5185 u14 14) u78 78) u112 112),(R (R (R u88 (R Z1249 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1249 u84 84) 88) u96 96) u120 120)⟩,⟨Z2017,Z6758,Z2017,Z2017⟩,⟨Z2843,Z7793,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z350 71),(R Z4284 u84 84),(R u71 Z350 71),(R u71 Z350 71)⟩,⟨(R u92 Z1388 92),(R Z5622 u124 124),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2228 107),Z6943,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u109 Z657 109),(R (R Z4909 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u32 Z1574 32),Z6068,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2456,Z7286,Z2456,Z2456⟩,Z3278⟩,⟨⟨Z1072,(R (R Z5107 u14 14) u78 78),Z1072,Z1072⟩,⟨Z1837,Z6438,Z1837,Z1837⟩,⟨Z2651,Z7563,Z2651,Z2651⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1089,(R (R (R Z5112 u14 14) u78 78) u124 124),Z1089,Z1089⟩,⟨Z1858,Z6504,Z1858,Z1858⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z7597,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z165,Z3860,Z165,Z165⟩,⟨Z1254,(R (R (R Z5190 u14 14) u78 78) u124 124),Z1254,Z1254⟩,⟨(R u71 Z2029 71),Z6787,(R u71 Z2029 71),(R u71 Z2029 71)⟩,⟨(R Z2862 u24 24),Z7803,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨Z366,Z4400,Z366,Z366⟩,⟨(R u92 Z1394 92),Z5662,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2234 107),Z6958,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3158⟩,⟨⟨(R Z665 u78 78),(R (R Z4915 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u32 Z1579 32),Z6082,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u49 Z2496 49),Z7398,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u32 Z3283 32)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1122 88),(R (R Z5132 u14 14) u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1885,Z6596,Z1885,Z1885⟩,⟨Z2731,Z7622,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1302,Z5245,Z1302,Z1302⟩,⟨Z2060,Z6817,Z2060,Z2060⟩,⟨Z2959,Z7842,Z2959,Z2959⟩⟩,⟨⟨(R u65 Z446 65),(R Z4636 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1490,Z5852,Z1490,Z1490⟩,⟨(R u107 Z2272 107),Z7004,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3195⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5059 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1615,Z6214,Z1615,Z1615⟩,⟨(R u113 Z2520 113),Z7422,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1146,(R (R Z5158 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1961,Z6654,Z1961,Z1961⟩,⟨Z2779,Z7708,Z2779,Z2779⟩⟩,⟨⟨Z283,(R (R Z4140 u14 14) u78 78),Z283,Z283⟩,⟨(R Z1330 u28 28),(R Z5310 u124 124),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R Z2101 u112 112) u120 120),Z6862,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z507 u78 78),(R (R Z4751 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1513,Z5974,Z1513,Z1513⟩,⟨(R u109 Z2320 109),Z7030,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3232⟩,⟨⟨(R Z932 u84 84),(R (R (R Z5076 u14 14) u78 78) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6334,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2553 113),Z7474,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1183 88),(R (R (R Z5174 u14 14) u78 78) u120 120),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1986,Z6712,Z1986,Z1986⟩,⟨Z2830,Z7778,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4171 u14 14) u78 78) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1351,Z5530,Z1351,Z1351⟩,⟨Z2204,Z6883,Z2204,Z2204⟩,(R Z3077 u28 28)⟩,⟨⟨Z565,Z4814,Z565,Z565⟩,⟨(R Z1544 u14 14),Z6022,(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u109 Z2360 109),Z7242,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3266⟩,⟨⟨Z999,(R (R Z5095 u14 14) u78 78),Z999,Z999⟩,⟨Z1781,Z6406,Z1781,Z1781⟩,⟨(R u113 Z2613 113),Z7517,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3603,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1094,(R (R Z5118 u14 14) u78 78),Z1094,Z1094⟩,⟨Z1867,Z6530,Z1867,Z1867⟩,⟨(R u49 Z2688 49),Z7601,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z178,Z3864,Z178,Z178⟩,⟨Z1276,(R Z5199 u84 84),Z1276,Z1276⟩,⟨(R u71 Z2038 71),Z6792,(R u71 Z2038 71),(R u71 Z2038 71)⟩,⟨Z2893,Z7817,Z2893,Z2893⟩⟩,⟨⟨(R u88 (R u71 Z382 71) 88),Z4592,(R u88 (R u71 Z382 71) 88),(R u88 (R u71 Z382 71) 88)⟩,⟨(R u92 Z1442 92),Z5789,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2238 107),Z6965,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3176⟩,⟨⟨(R u71 Z764 71),(R (R Z4919 u14 14) u78 78),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1584,Z6092,Z1584,Z1584⟩,⟨(R u113 Z2507 113),Z7406,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨Z35,Z3656,Z35,Z35⟩,⟨Z1126,(R (R Z5136 u14 14) u78 78),Z1126,Z1126⟩,⟨Z1889,Z6604,Z1889,Z1889⟩,⟨Z2748,Z7626,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z237 65),(R Z3986 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1307,(R Z5264 u120 120),Z1307,Z1307⟩,⟨Z2065,Z6838,Z2065,Z2065⟩,⟨Z2970,Z7850,Z2970,Z2970⟩⟩,⟨⟨(R Z480 u14 14),(R Z4674 u112 112),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1496,(R (R Z5865 u112 112) u120 120),Z1496,Z1496⟩,⟨(R u45 Z2300 45),Z7011,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3200⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5064 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1619 u96 96),Z6232,(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u49 Z2525 49),Z7442,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1163,(R (R (R Z5162 u14 14) u78 78) u124 124),Z1163,Z1163⟩,⟨Z1969,Z6670,Z1969,Z1969⟩,⟨(R Z2783 u120 120),Z7726,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z292,(R (R Z4148 u14 14) u78 78),Z292,Z292⟩,⟨(R u92 Z1337 92),(R (R Z5349 u84 84) u124 124),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6868,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z511 u78 78),(R (R Z4755 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1517,Z5998,Z1517,Z1517⟩,⟨(R u109 Z2324 109),Z7035,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3239⟩,⟨⟨Z957,(R (R (R Z5082 u14 14) u78 78) u84 84),Z957,Z957⟩,⟨Z1754,Z6346,Z1754,Z1754⟩,⟨(R u113 Z2557 113),Z7478,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3825,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u71 Z1190 71),(R (R (R Z5178 u14 14) u78 78) u112 112),(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨Z1990,Z6724,Z1990,Z1990⟩,⟨(R Z2835 u120 120),Z7784,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u71 Z340 71),(R (R (R Z4178 u14 14) u78 78) u124 124),(R u71 Z340 71),(R u71 Z340 71)⟩,⟨Z1360,(R Z5572 u112 112),Z1360,Z1360⟩,⟨(R u43 Z2213 43),Z6933,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u92 Z605 92),(R Z4879 u120 120),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1563,Z6042,Z1563,Z1563⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7261,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u32 Z3271 32)⟩,⟨⟨Z1044,(R (R (R Z5099 u14 14) u78 78) u124 124),Z1044,Z1044⟩,⟨(R u107 Z1815 107),Z6420,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2626,Z7537,Z2626,Z2626⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1102,(R (R (R Z5123 u14 14) u78 78) u120 120),Z1102,Z1102⟩,⟨Z1877,Z6576,Z1877,Z1877⟩,⟨(R u113 Z2712 113),Z7607,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3875,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1283,Z5224,Z1283,Z1283⟩,⟨Z2050,Z6798,Z2050,Z2050⟩,⟨(R u113 Z2928 113),Z7822,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4608 u120 120),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124),(R Z5798 u120 120),(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124)⟩,⟨(R u43 Z2243 43),Z6969,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3182⟩,⟨⟨(R u32 (R u16 Z785 16) 32),(R Z4944 u84 84),(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨Z1590,Z6174,Z1590,Z1590⟩,⟨(R u113 Z2511 113),Z7412,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3684,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1133 88),(R (R Z5141 u14 14) u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z1924 109),Z6624,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2756,Z7632,Z2756,Z2756⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4122 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1315,(R Z5282 u124 124),Z1315,Z1315⟩,⟨Z2069,Z6851,Z2069,Z2069⟩,Z2979⟩,⟨⟨(R Z485 u14 14),(R (R Z4694 u112 112) u120 120),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1500,(R (R Z5869 u120 120) u124 124),Z1500,Z1500⟩,⟨(R u45 Z2312 45),Z7021,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3205⟩,⟨⟨Z898,(R (R (R Z5068 u14 14) u78 78) u112 112),Z898,Z898⟩,⟨(R Z1623 u96 96),Z6306,(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u49 Z2529 49),Z7456,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3378⟩⟩,⟨⟨⟨Z87,Z3773,Z87,Z87⟩,⟨(R u88 Z1175 88),(R (R Z5166 u14 14) u78 78),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1975,Z6688,Z1975,Z1975⟩,⟨Z2795,Z7732,Z2795,Z2795⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4158 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1343,(R (R (R Z5408 u84 84) u112 112) u120 120),Z1343,Z1343⟩,⟨Z2175,Z6872,Z2175,Z2175⟩,(R u107 Z3041 107)⟩,⟨⟨(R u107 Z545 107),(R (R Z4760 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u32 Z1521 32),Z6006,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u109 Z2328 109),Z7196,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3252⟩,⟨⟨Z962,(R (R (R Z5086 u14 14) u78 78) u84 84),Z962,Z962⟩,⟨Z1769,Z6378,Z1769,Z1769⟩,⟨(R u49 Z2576 49),Z7483,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3500⟩⟩,⟨⟨⟨Z151,Z3830,Z151,Z151⟩,⟨(R u71 Z1194 71),(R (R Z5182 u14 14) u78 78),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z1994,Z6730,Z1994,Z1994⟩,⟨Z2839,Z7790,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z346 71),(R (R Z4186 u14 14) u78 78),(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R Z1383 u28 28),Z5586,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2225 43),Z6940,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3139 109)⟩,⟨⟨Z618,(R (R Z4906 u14 14) u78 78),Z618,Z618⟩,⟨(R (R Z1571 u78 78) u96 96),Z6052,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7279,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3275⟩,⟨⟨Z1067,(R (R Z5103 u14 14) u78 78),Z1067,Z1067⟩,⟨(R u107 Z1828 107),Z6430,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2647,Z7557,Z2647,Z2647⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1112,(R (R Z5127 u14 14) u78 78),Z1112,Z1112⟩,⟨Z1881,Z6586,Z1881,Z1881⟩,⟨(R u113 Z2719 113),Z7613,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3881,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1290,Z5233,Z1290,Z1290⟩,⟨Z2055,Z6809,Z2055,Z2055⟩,⟨Z2946,Z7836,Z2946,Z2946⟩⟩,⟨⟨Z406,Z4626,Z406,Z406⟩,⟨Z1471,(R (R Z5828 u112 112) u120 120),Z1471,Z1471⟩,⟨(R u43 Z2249 43),Z6991,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3188⟩,⟨⟨(R u32 (R u16 Z797 16) 32),(R (R Z5048 u112 112) u124 124),(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨Z1611,Z6198,Z1611,Z1611⟩,⟨(R u113 Z2515 113),Z7418,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1137 88),(R (R (R Z5145 u14 14) u78 78) u124 124),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1949,Z6638,Z1949,Z1949⟩,⟨Z2769,Z7701,Z2769,Z2769⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4132 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1325,Z5301,Z1325,Z1325⟩,⟨Z2088,Z6855,Z2088,Z2088⟩,Z2992⟩,⟨⟨Z500,(R (R Z4712 u120 120) u124 124),Z500,Z500⟩,⟨Z1506,Z5956,Z1506,Z1506⟩,⟨(R u109 Z2316 109),Z7026,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3209⟩,⟨⟨Z908,(R (R Z5072 u14 14) u78 78),Z908,Z908⟩,⟨(R u32 (R u16 Z1641 16) 32),Z6326,(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨(R u113 Z2549 113),Z7460,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1179 88),(R (R Z5170 u14 14) u78 78),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1981,Z6700,Z1981,Z1981⟩,⟨Z2809,Z7773,Z2809,Z2809⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4166 u14 14) u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u92 Z1347 92),Z5441,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2195,Z6877,Z2195,Z2195⟩,(R Z3047 u124 124)⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4764 u14 14) u78 78) u120 120),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1528,Z6012,Z1528,Z1528⟩,⟨(R u45 Z2332 45),Z7210,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3262⟩,⟨⟨(R Z985 u84 84),(R (R Z5090 u14 14) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1775,Z6390,Z1775,Z1775⟩,⟨(R u113 Z2603 113),Z7488,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3506⟩⟩,⟨⟨⟨Z161,Z3848,Z161,Z161⟩,⟨(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R (R Z5186 u14 14) u78 78) u112 112),(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R u88 (R Z1250 u84 84) 88) u120 120)⟩,⟨(R Z2018 u7 7),Z6763,(R Z2018 u7 7),(R Z2018 u7 7)⟩,⟨Z2846,Z7795,Z2846,Z2846⟩⟩,⟨⟨(R u71 Z351 71),(R (R Z4300 u84 84) u120 120),(R u71 Z351 71),(R u71 Z351 71)⟩,⟨(R u92 Z1389 92),(R (R Z5643 u112 112) u120 120),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2229 107),Z6944,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u109 Z659 109),(R (R Z4910 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u32 Z1575 32),Z6070,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u49 Z2490 49),Z7288,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u32 Z3279 32)⟩,⟨⟨Z1076,(R (R Z5108 u14 14) u78 78),Z1076,Z1076⟩,⟨Z1849,Z6442,Z1849,Z1849⟩,⟨(R (R Z2675 u120 120) u124 124),Z7565,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3598,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1090,(R (R Z5113 u14 14) u78 78),Z1090,Z1090⟩,⟨Z1862,Z6506,Z1862,Z1862⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z7598,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z172,Z3861,Z172,Z172⟩,⟨Z1255,(R (R (R Z5191 u14 14) u78 78) u124 124),Z1255,Z1255⟩,⟨(R u71 Z2032 71),Z6788,(R u71 Z2032 71),(R u71 Z2032 71)⟩,⟨(R Z2864 u24 24),Z7807,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4456 u120 120),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u92 Z1395 92),(R Z5701 u112 112),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2235 107),Z6960,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3169⟩,⟨⟨Z724,(R (R (R Z4916 u14 14) u78 78) u112 112),Z724,Z724⟩,⟨(R u32 Z1580 32),Z6086,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u49 Z2499 49),Z7402,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u32 Z3284 32)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1123 88),(R (R (R Z5133 u14 14) u78 78) u112 112),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1886,Z6598,Z1886,Z1886⟩,⟨Z2734,Z7623,Z2734,Z2734⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3886,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1304,Z5247,Z1304,Z1304⟩,⟨Z2061,Z6830,Z2061,Z2061⟩,⟨Z2962,Z7845,Z2962,Z2962⟩⟩,⟨⟨(R u65 Z449 65),(R Z4640 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1493,(R Z5856 u112 112),Z1493,Z1493⟩,⟨(R u107 Z2277 107),Z7005,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3197⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5060 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1616,Z6218,Z1616,Z1616⟩,⟨(R u113 Z2521 113),Z7435,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,(R (R Z5159 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1962,Z6658,Z1962,Z1962⟩,⟨Z2780,Z7711,Z2780,Z2780⟩⟩,⟨⟨Z285,(R (R Z4142 u14 14) u78 78),Z285,Z285⟩,⟨(R u92 Z1334 92),(R (R Z5324 u84 84) u124 124),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6863,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2997⟩,⟨⟨(R Z508 u78 78),(R (R (R Z4752 u14 14) u78 78) u84 84),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1514,Z5976,Z1514,Z1514⟩,⟨(R u109 Z2321 109),Z7031,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3234⟩,⟨⟨(R Z933 u84 84),(R (R (R Z5077 u14 14) u78 78) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6336,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2554 113),Z7475,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3817,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u88 (R u71 Z1184 71) 88),(R (R (R Z5175 u14 14) u78 78) u124 124),(R u88 (R u71 Z1184 71) 88),(R u88 (R u71 Z1184 71) 88)⟩,⟨Z1987,Z6716,Z1987,Z1987⟩,⟨Z2831,Z7781,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z334 71),(R (R (R Z4172 u14 14) u78 78) u112 112),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1352,(R Z5538 u120 120),Z1352,Z1352⟩,⟨Z2205,Z6912,Z2205,Z2205⟩,(R Z3078 u28 28)⟩,⟨⟨(R u16 Z576 16),Z4815,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1550,Z6026,Z1550,Z1550⟩,⟨(R u109 Z2361 109),Z7244,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u32 Z3268 32)⟩,⟨⟨Z1005,(R (R Z5096 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1782,Z6414,Z1782,Z1782⟩,⟨(R u113 Z2614 113),Z7521,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,(R (R Z5119 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1870,Z6532,Z1870,Z1870⟩,⟨(R u49 Z2694 49),Z7602,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z182,Z3866,Z182,Z182⟩,⟨Z1278,(R (R Z5204 u84 84) u120 120),Z1278,Z1278⟩,⟨(R u71 Z2041 71),Z6793,(R u71 Z2041 71),(R u71 Z2041 71)⟩,⟨(R u49 Z2902 49),Z7818,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u88 (R u71 Z385 71) 88),Z4596,(R u88 (R u71 Z385 71) 88),(R u88 (R u71 Z385 71) 88)⟩,⟨(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124),(R Z5791 u112 112),(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124)⟩,⟨(R u107 Z2239 107),Z6966,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3179⟩,⟨⟨(R Z773 u80 80),(R (R Z4920 u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1585,Z6094,Z1585,Z1585⟩,⟨(R u113 Z2508 113),Z7407,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3658,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,(R (R Z5137 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1890,Z6612,Z1890,Z1890⟩,⟨Z2749,Z7628,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4050 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1312,(R Z5265 u124 124),Z1312,Z1312⟩,⟨Z2066,Z6848,Z2066,Z2066⟩,⟨Z2971,Z7851,Z2971,Z2971⟩⟩,⟨⟨(R Z481 u14 14),(R Z4676 u112 112),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1497,(R (R Z5866 u112 112) u124 124),Z1497,Z1497⟩,⟨(R u45 Z2301 45),Z7012,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3202⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5065 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1620 u96 96),Z6296,(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u49 Z2526 49),Z7443,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1166,(R (R Z5163 u14 14) u78 78),Z1166,Z1166⟩,⟨Z1970,Z6672,Z1970,Z1970⟩,⟨(R Z2784 u120 120),Z7728,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4154 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1340,(R Z5372 u84 84),Z1340,Z1340⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6869,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u43 Z522 43),(R (R Z4756 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1518,Z6000,Z1518,Z1518⟩,⟨(R u109 Z2325 109),Z7036,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3241⟩,⟨⟨Z958,(R (R (R (R Z5083 u14 14) u78 78) u84 84) u112 112),Z958,Z958⟩,⟨Z1755,Z6348,Z1755,Z1755⟩,⟨(R u113 Z2558 113),Z7479,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u71 Z1191 71),(R (R (R Z5179 u14 14) u78 78) u120 120),(R u71 Z1191 71),(R u71 Z1191 71)⟩,⟨Z1991,Z6725,Z1991,Z1991⟩,⟨(R Z2836 u120 120),Z7786,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u71 Z341 71),(R (R (R Z4180 u14 14) u78 78) u124 124),(R u71 Z341 71),(R u71 Z341 71)⟩,⟨Z1371,(R Z5579 u112 112),Z1371,Z1371⟩,⟨(R u43 Z2214 43),Z6935,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u92 Z607 92),(R Z4884 u112 112),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R (R Z1566 u78 78) u96 96),Z6044,(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7263,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3272⟩,⟨⟨Z1063,(R (R Z5100 u14 14) u78 78),Z1063,Z1063⟩,⟨(R u107 Z1818 107),Z6422,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2628,Z7538,Z2628,Z2628⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1103,(R (R (R Z5124 u14 14) u78 78) u124 124),Z1103,Z1103⟩,⟨Z1878,Z6578,Z1878,Z1878⟩,⟨(R u113 Z2713 113),Z7608,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3876,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1284,Z5228,Z1284,Z1284⟩,⟨Z2051,Z6800,Z2051,Z2051⟩,⟨(R u113 Z2934 113),Z7823,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z392,(R Z4612 u124 124),Z392,Z392⟩,⟨Z1466,(R Z5802 u112 112),Z1466,Z1466⟩,⟨(R u43 Z2245 43),Z6970,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3184⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(R (R Z4948 u84 84) u120 120),(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨Z1591,Z6178,Z1591,Z1591⟩,⟨(R u113 Z2512 113),Z7414,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3686,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1134 88),(R (R Z5142 u14 14) u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z1925 109),Z6628,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2757,Z7697,Z2757,Z2757⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4124 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1316,(R Z5287 u112 112),Z1316,Z1316⟩,⟨Z2076,Z6852,Z2076,Z2076⟩,Z2989⟩,⟨⟨Z488,(R (R Z4696 u112 112) u120 120),Z488,Z488⟩,⟨Z1501,(R (R Z5870 u120 120) u124 124),Z1501,Z1501⟩,⟨(R u109 Z2313 109),Z7022,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3206⟩,⟨⟨Z904,(R (R (R Z5069 u14 14) u78 78) u120 120),Z904,Z904⟩,⟨(R u32 (R u16 Z1628 16) 32),Z6314,(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u49 Z2530 49),Z7457,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3412⟩⟩,⟨⟨⟨Z88,Z3774,Z88,Z88⟩,⟨(R u88 Z1176 88),(R (R (R Z5167 u14 14) u78 78) u112 112),(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨Z1976,Z6692,Z1976,Z1976⟩,⟨Z2796,Z7770,Z2796,Z2796⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4160 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u92 Z1344 92),(R (R Z5411 u84 84) u112 112),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2176,Z6873,Z2176,Z2176⟩,(R u107 Z3042 107)⟩,⟨⟨(R u107 Z547 107),(R (R Z4761 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u32 Z1523 32),Z6007,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2329,Z7198,Z2329,Z2329⟩,Z3258⟩,⟨⟨Z980,(R (R (R Z5087 u14 14) u78 78) u84 84),Z980,Z980⟩,⟨Z1770,Z6382,Z1770,Z1770⟩,⟨(R u49 Z2579 49),Z7484,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3501⟩⟩,⟨⟨⟨Z157,Z3831,Z157,Z157⟩,⟨(R u88 Z1230 88),(R (R (R (R Z5183 u14 14) u78 78) u112 112) u120 120),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1995,Z6750,Z1995,Z1995⟩,⟨Z2841,Z7791,Z2841,Z2841⟩⟩,⟨⟨(R u71 Z347 71),(R (R Z4188 u14 14) u78 78),(R u71 Z347 71),(R u71 Z347 71)⟩,⟨(R Z1385 u28 28),Z5587,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2226 107),Z6941,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u45 Z634 45),(R (R Z4907 u14 14) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1572,Z6058,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7281,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3276⟩,⟨⟨Z1068,(R (R Z5104 u14 14) u78 78),Z1068,Z1068⟩,⟨(R u107 Z1830 107),Z6434,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2648,Z7558,Z2648,Z2648⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1113,(R (R Z5129 u14 14) u78 78),Z1113,Z1113⟩,⟨Z1882,Z6588,Z1882,Z1882⟩,⟨(R u113 Z2720 113),Z7618,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3882,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1292,Z5234,Z1292,Z1292⟩,⟨Z2056,Z6811,Z2056,Z2056⟩,⟨Z2947,Z7838,Z2947,Z2947⟩⟩,⟨⟨(R u1 Z414 1),Z4628,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1475,(R Z5833 u120 120),Z1475,Z1475⟩,⟨(R u43 Z2250 43),Z7001,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3189⟩,⟨⟨(R u16 (R Z799 u14 14) 16),(R Z5053 u120 120),(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨Z1612,Z6200,Z1612,Z1612⟩,⟨(R u113 Z2516 113),Z7419,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1138,(R (R Z5146 u14 14) u78 78),Z1138,Z1138⟩,⟨Z1955,Z6646,Z1955,Z1955⟩,⟨Z2770,Z7702,Z2770,Z2770⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4134 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1326,(R (R Z5304 u112 112) u124 124),Z1326,Z1326⟩,⟨(R (R Z2096 u112 112) u120 120),Z6856,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,(R Z2993 u124 124)⟩,⟨⟨Z501,(R Z4716 u120 120),Z501,Z501⟩,⟨Z1507,Z5962,Z1507,Z1507⟩,⟨(R u109 Z2317 109),Z7027,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3210⟩,⟨⟨Z926,(R (R (R Z5073 u14 14) u78 78) u84 84),Z926,Z926⟩,⟨(R u32 (R (R Z1647 u24 24) u28 28) 32),Z6328,(R u32 (R (R Z1647 u24 24) u28 28) 32),(R u32 (R (R Z1647 u24 24) u28 28) 32)⟩,⟨(R u113 Z2550 113),Z7463,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3800,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u88 (R u71 Z1180 71) 88),(R (R Z5171 u14 14) u78 78),(R u88 (R u71 Z1180 71) 88),(R u88 (R u71 Z1180 71) 88)⟩,⟨Z1982,Z6706,Z1982,Z1982⟩,⟨Z2810,Z7775,Z2810,Z2810⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4168 u14 14) u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u92 Z1348 92),(R Z5477 u120 120),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2201,Z6879,Z2201,Z2201⟩,Z3073⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4765 u14 14) u78 78) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u32 Z1530 32),Z6014,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u45 Z2334 45),Z7222,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3263⟩,⟨⟨(R Z986 u84 84),(R (R Z5091 u14 14) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1778,Z6392,Z1778,Z1778⟩,⟨(R u113 Z2604 113),Z7492,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3512⟩⟩,⟨⟨⟨Z162,Z3854,Z162,Z162⟩,⟨(R (R (R u88 Z1251 88) u96 96) u120 120),(R (R (R (R Z5187 u14 14) u78 78) u120 120) u124 124),(R (R (R u88 Z1251 88) u96 96) u120 120),(R (R (R u88 Z1251 88) u96 96) u120 120)⟩,⟨(R Z2020 u7 7),Z6780,(R Z2020 u7 7),(R Z2020 u7 7)⟩,⟨Z2851,Z7796,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z352 71),(R Z4360 u124 124),(R u71 Z352 71),(R u71 Z352 71)⟩,⟨(R u92 Z1390 92),(R (R Z5644 u112 112) u124 124),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2230 107),Z6945,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u109 Z660 109),(R (R Z4912 u14 14) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u32 Z1576 32),Z6072,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u49 Z2491 49),Z7289,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u32 Z3280 32)⟩,⟨⟨Z1077,(R (R Z5109 u14 14) u78 78),Z1077,Z1077⟩,⟨Z1850,Z6446,Z1850,Z1850⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7566,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3601,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1091,(R (R Z5114 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1864,Z6518,Z1864,Z1864⟩,⟨Z2681,Z7599,Z2681,Z2681⟩⟩,⟨⟨Z174,Z3862,Z174,Z174⟩,⟨Z1258,(R (R Z5192 u14 14) u78 78),Z1258,Z1258⟩,⟨Z2034,Z6789,Z2034,Z2034⟩,⟨(R Z2865 u24 24),Z7811,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R u16 Z371 16),Z4484,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1403,(R Z5734 u120 120),Z1403,Z1403⟩,⟨(R u107 Z2236 107),Z6962,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3171⟩,⟨⟨(R Z750 u7 7),(R (R (R Z4917 u14 14) u78 78) u120 120),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R u32 Z1581 32),Z6088,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u49 Z2505 49),Z7403,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1124 88),(R (R (R Z5134 u14 14) u78 78) u120 120),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1887,Z6600,Z1887,Z1887⟩,⟨Z2743,Z7624,Z2743,Z2743⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z3978 u14 14) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1305,(R Z5255 u124 124),Z1305,Z1305⟩,⟨Z2063,Z6833,Z2063,Z2063⟩,⟨Z2965,Z7847,Z2965,Z2965⟩⟩,⟨⟨Z455,Z4648,Z455,Z455⟩,⟨Z1494,(R (R (R Z5863 u112 112) u120 120) u124 124),Z1494,Z1494⟩,⟨(R (R Z2294 u112 112) u124 124),Z7006,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3198⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5061 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1617,Z6222,Z1617,Z1617⟩,⟨Z2522,Z7438,Z2522,Z2522⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1159,(R (R (R Z5160 u14 14) u78 78) u112 112),Z1159,Z1159⟩,⟨Z1966,Z6662,Z1966,Z1966⟩,⟨(R Z2781 u120 120),Z7721,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z286,(R (R Z4144 u14 14) u78 78),Z286,Z286⟩,⟨(R u92 Z1335 92),(R Z5343 u84 84),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6865,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2998 u124 124)⟩,⟨⟨Z509,(R (R Z4753 u14 14) u78 78),Z509,Z509⟩,⟨Z1515,Z5978,Z1515,Z1515⟩,⟨(R u109 Z2322 109),Z7032,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3235⟩,⟨⟨Z934,(R (R (R Z5079 u14 14) u78 78) u84 84),Z934,Z934⟩,⟨Z1731,Z6338,Z1731,Z1731⟩,⟨(R u113 Z2555 113),Z7476,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3820,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1186 71),(R (R Z5176 u14 14) u78 78),(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨Z1988,Z6718,Z1988,Z1988⟩,⟨Z2833,Z7782,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z335 71),(R (R (R Z4174 u14 14) u78 78) u120 120),(R u71 Z335 71),(R u71 Z335 71)⟩,⟨Z1353,Z5541,Z1353,Z1353⟩,⟨Z2206,Z6916,Z2206,Z2206⟩,Z3105⟩,⟨⟨(R u92 Z594 92),Z4868,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1552,Z6028,Z1552,Z1552⟩,⟨(R u109 Z2363 109),Z7246,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3269⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R (R (R Z5097 u14 14) u78 78) u112 112),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1784,Z6416,Z1784,Z1784⟩,⟨(R u113 Z2616 113),Z7534,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1100,(R (R Z5120 u14 14) u78 78),Z1100,Z1100⟩,⟨Z1875,Z6572,Z1875,Z1875⟩,⟨(R u49 Z2700 49),Z7603,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z185,Z3868,Z185,Z185⟩,⟨Z1279,(R (R Z5205 u84 84) u124 124),Z1279,Z1279⟩,⟨Z2043,Z6795,Z2043,Z2043⟩,⟨(R u113 Z2921 113),Z7819,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u71 Z386 71),Z4600,(R u71 Z386 71),(R u71 Z386 71)⟩,⟨(R (R (R u92 Z1462 92) u96 96) u124 124),(R Z5792 u120 120),(R (R (R u92 Z1462 92) u96 96) u124 124),(R (R (R u92 Z1462 92) u96 96) u124 124)⟩,⟨(R u107 Z2240 107),Z6967,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3180⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(R Z4934 u124 124),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨Z1587,Z6098,Z1587,Z1587⟩,⟨(R u113 Z2509 113),Z7408,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1128,(R (R Z5139 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u45 Z1892 45),Z6616,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2750,Z7629,Z2750,Z2750⟩⟩,⟨⟨Z247,(R (R Z4052 u14 14) u78 78),Z247,Z247⟩,⟨Z1313,Z5267,Z1313,Z1313⟩,⟨Z2067,Z6849,Z2067,Z2067⟩,⟨Z2972,Z7852,Z2972,Z2972⟩⟩,⟨⟨Z483,(R Z4680 u120 120),Z483,Z483⟩,⟨Z1498,(R (R Z5867 u112 112) u124 124),Z1498,Z1498⟩,⟨(R u45 Z2309 45),Z7016,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3203⟩,⟨⟨Z883,(R (R Z5066 u14 14) u78 78),Z883,Z883⟩,⟨(R Z1621 u96 96),Z6298,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u49 Z2527 49),Z7453,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1172 u7 7) u24 24),(R (R Z5164 u14 14) u78 78),(R (R Z1172 u7 7) u24 24),(R (R Z1172 u7 7) u24 24)⟩,⟨Z1972,Z6674,Z1972,Z1972⟩,⟨(R Z2786 u120 120),Z7729,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4156 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1341,(R Z5384 u84 84),Z1341,Z1341⟩,⟨Z2155,Z6870,Z2155,Z2155⟩,(R u43 Z3018 43)⟩,⟨⟨(R u43 Z531 43),(R (R Z4757 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1519,Z6002,Z1519,Z1519⟩,⟨(R u109 Z2326 109),Z7191,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3242⟩,⟨⟨Z959,(R (R (R (R Z5084 u14 14) u78 78) u84 84) u120 120),Z959,Z959⟩,⟨Z1756,Z6350,Z1756,Z1756⟩,⟨Z2574,Z7480,Z2574,Z2574⟩,Z3496⟩⟩,⟨⟨⟨Z141,Z3828,Z141,Z141⟩,⟨Z1192,(R (R (R Z5180 u14 14) u78 78) u124 124),Z1192,Z1192⟩,⟨Z1992,Z6726,Z1992,Z1992⟩,⟨(R Z2837 u120 120),Z7787,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u71 Z343 71),(R (R Z4182 u14 14) u78 78),(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R Z1381 u28 28),(R Z5583 u120 120),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2222 43),Z6937,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u92 Z611 92),(R (R Z4904 u14 14) u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R (R Z1568 u78 78) u96 96),Z6046,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7264,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u32 Z3273 32)⟩,⟨⟨Z1064,(R (R Z5101 u14 14) u78 78),Z1064,Z1064⟩,⟨(R u107 Z1819 107),Z6426,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2645,Z7541,Z2645,Z2645⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1104,(R (R Z5125 u14 14) u78 78),Z1104,Z1104⟩,⟨Z1879,Z6580,Z1879,Z1879⟩,⟨(R u113 Z2714 113),Z7611,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3878,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1286,(R Z5230 u112 112),Z1286,Z1286⟩,⟨Z2052,Z6803,Z2052,Z2052⟩,⟨(R u113 Z2937 113),Z7826,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u88 Z395 88),Z4620,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1467,(R Z5818 u112 112),Z1467,Z1467⟩,⟨(R u43 Z2247 43),Z6987,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3185⟩,⟨⟨(R u32 (R u16 Z794 16) 32),Z5023,(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨Z1609,Z6182,Z1609,Z1609⟩,⟨(R u113 Z2513 113),Z7415,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1135 88),(R (R (R Z5143 u14 14) u78 78) u112 112),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1939,Z6630,Z1939,Z1939⟩,⟨Z2759,Z7699,Z2759,Z2759⟩⟩,⟨⟨Z270,(R (R (R Z4126 u14 14) u78 78) u84 84),Z270,Z270⟩,⟨Z1317,(R Z5288 u120 120),Z1317,Z1317⟩,⟨Z2079,Z6853,Z2079,Z2079⟩,Z2990⟩,⟨⟨Z489,(R (R Z4700 u112 112) u124 124),Z489,Z489⟩,⟨Z1503,(R Z5872 u124 124),Z1503,Z1503⟩,⟨(R u109 Z2314 109),Z7023,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3207⟩,⟨⟨Z906,(R (R (R Z5070 u14 14) u78 78) u124 124),Z906,Z906⟩,⟨(R u32 Z1629 32),Z6316,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u49 Z2531 49),Z7458,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u71 Z1177 71) 88),(R (R (R Z5168 u14 14) u78 78) u120 120),(R u88 (R u71 Z1177 71) 88),(R u88 (R u71 Z1177 71) 88)⟩,⟨Z1979,Z6694,Z1979,Z1979⟩,⟨Z2797,Z7771,Z2797,Z2797⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4162 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u92 Z1345 92),(R (R Z5414 u84 84) u120 120),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2177,Z6874,Z2177,Z2177⟩,(R u107 Z3044 107)⟩,⟨⟨(R u107 Z548 107),(R (R Z4762 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1524,Z6008,Z1524,Z1524⟩,⟨(R u45 Z2330 45),Z7200,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3260⟩,⟨⟨(R Z983 u84 84),(R (R Z5088 u14 14) u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1771,Z6384,Z1771,Z1771⟩,⟨(R u49 Z2588 49),Z7485,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3503⟩⟩,⟨⟨⟨Z158,Z3842,Z158,Z158⟩,⟨(R (R u88 (R Z1248 u84 84) 88) u96 96),(R (R (R (R Z5184 u14 14) u78 78) u112 112) u124 124),(R (R u88 (R Z1248 u84 84) 88) u96 96),(R (R u88 (R Z1248 u84 84) 88) u96 96)⟩,⟨Z1996,Z6755,Z1996,Z1996⟩,⟨Z2842,Z7792,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z349 71),(R Z4280 u84 84),(R u71 Z349 71),(R u71 Z349 71)⟩,⟨(R u92 Z1387 92),(R Z5621 u120 120),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2227 107),Z6942,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u45 Z637 45),(R (R Z4908 u14 14) u78 78),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u32 Z1573 32),Z6066,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u16 Z2455 16),Z7282,(R u16 Z2455 16),(R u16 Z2455 16)⟩,(R u32 Z3277 32)⟩,⟨⟨Z1070,(R (R Z5106 u14 14) u78 78),Z1070,Z1070⟩,⟨Z1833,Z6436,Z1833,Z1833⟩,⟨Z2649,Z7560,Z2649,Z2649⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,(R (R Z5130 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1883,Z6592,Z1883,Z1883⟩,⟨(R u113 Z2725 113),Z7619,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3883,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1293,Z5241,Z1293,Z1293⟩,⟨Z2057,Z6812,Z2057,Z2057⟩,⟨Z2957,Z7839,Z2957,Z2957⟩⟩,⟨⟨(R u65 Z437 65),(R Z4630 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1477,(R Z5838 u112 112),Z1477,Z1477⟩,⟨(R u43 Z2252 43),Z7002,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3191⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5057 u14 14) u78 78) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1613,Z6204,Z1613,Z1613⟩,⟨(R u113 Z2517 113),Z7420,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1139,(R (R Z5147 u14 14) u78 78),Z1139,Z1139⟩,⟨Z1956,Z6650,Z1956,Z1956⟩,⟨Z2777,Z7703,Z2777,Z2777⟩⟩,⟨⟨Z276,(R (R Z4136 u14 14) u78 78),Z276,Z276⟩,⟨Z1327,(R (R Z5307 u120 120) u124 124),Z1327,Z1327⟩,⟨(R (R Z2099 u112 112) u120 120),Z6857,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,(R Z2994 u124 124)⟩,⟨⟨Z505,(R Z4724 u124 124),Z505,Z505⟩,⟨Z1509,Z5970,Z1509,Z1509⟩,⟨(R u109 Z2318 109),Z7028,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3211⟩,⟨⟨(R Z930 u84 84),(R (R (R Z5074 u14 14) u78 78) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6330,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2551 113),Z7467,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1181 88),(R (R Z5172 u14 14) u78 78),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1984,Z6708,Z1984,Z1984⟩,⟨Z2827,Z7776,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4169 u14 14) u78 78) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u92 Z1349 92),(R Z5478 u124 124),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2202,Z6880,Z2202,Z2202⟩,(R Z3074 u28 28)⟩,⟨⟨(R u107 Z557 107),(R (R Z4766 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u32 Z1532 32),Z6018,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u45 Z2335 45),Z7226,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3264⟩,⟨⟨Z992,(R (R Z5093 u14 14) u78 78),Z992,Z992⟩,⟨Z1779,Z6398,Z1779,Z1779⟩,⟨(R u113 Z2605 113),Z7496,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3517⟩⟩,⟨⟨⟨Z163,Z3858,Z163,Z163⟩,⟨(R (R (R u88 (R Z1252 u84 84) 88) u96 96) u120 120),(R (R (R Z5188 u14 14) u78 78) u120 120),(R (R (R u88 (R Z1252 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1252 u84 84) 88) u96 96) u120 120)⟩,⟨(R Z2021 u7 7),Z6784,(R Z2021 u7 7),(R Z2021 u7 7)⟩,⟨Z2852,Z7797,Z2852,Z2852⟩⟩,⟨⟨Z353,Z4379,Z353,Z353⟩,⟨(R u92 Z1391 92),(R (R Z5647 u120 120) u124 124),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2232 107),Z6950,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u109 Z663 109),(R (R Z4913 u14 14) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u32 Z1577 32),Z6074,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u49 Z2492 49),Z7291,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3281⟩,⟨⟨Z1082,(R (R (R Z5110 u14 14) u78 78) u112 112),Z1082,Z1082⟩,⟨Z1853,Z6448,Z1853,Z1853⟩,⟨(R (R Z2677 u84 84) u120 120),Z7584,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3579⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29249 ok29249)
