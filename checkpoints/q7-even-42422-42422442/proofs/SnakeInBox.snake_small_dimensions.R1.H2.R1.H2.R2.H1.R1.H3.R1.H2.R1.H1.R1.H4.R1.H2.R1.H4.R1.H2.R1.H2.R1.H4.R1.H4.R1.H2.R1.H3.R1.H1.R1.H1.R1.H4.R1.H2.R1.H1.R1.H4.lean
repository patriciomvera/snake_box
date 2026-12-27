import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s32033 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144050111280365750) (lf 57349) (lf 57349)) (node (lf 7969714099905612644488) (lf 139651063988252) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9076653869361651925158) (lf 100066832859176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 679955) (lf 936839992696242214) (lf 679955) (lf 679955))) (node (node (lf 22541666230281) (lf 3187075) (lf 22541666230281) (lf 22541666230281)) (node (lf 10773096719422698307588) (lf 1135023667417153620) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 69823216705567) (lf 116560447045686) (lf 69823216705567) (lf 69823216705567)) (node (lf 679963) (lf 7010591500505180471332) (lf 679963) (lf 679963))) (node (node (lf 112711552868493) (lf 3424567) (lf 112711552868493) (lf 112711552868493)) (node (lf 8560118005452542083208) (lf 918817891967795224) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1630279) (lf 116009886548010) (lf 1630279) (lf 1630279)) (lf 1876163)) (node (node (lf 7674638256168252850316) (lf 3178857) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 35737416605737) (lf 1144014369366392860) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912724082885) (lf 1044923083876270092) (lf 114912724082885) (lf 114912724082885)) (lf 7315742763))) (node (node (node (lf 1335435) (lf 8523833451) (lf 1335435) (lf 1335435)) (node (lf 12550627475) (lf 837764099630121004) (lf 12550627475) (lf 12550627475)) (node (lf 12953526455) (lf 116559507521576) (lf 12953526455) (lf 12953526455)) (node (lf 9003002017000365523092) (lf 855780696961564720) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 92918464454789) (lf 3375377) (lf 92918464454789) (lf 92918464454789)) (node (lf 1035927981128999074) (lf 6715299469142098378768) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 9371810785588751548574) (lf 138550948364346) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 9224371956932425629850) (lf 9002803834970951778346) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 113809185431687) (lf 3178821) (lf 113809185431687) (lf 113809185431687)) (node (lf 24741897609229) (lf 92369177608216) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166948361) (lf 950357389318963242) (lf 48933166948361) (lf 48933166948361)) (lf 7852630117)) (node (node (lf 46731190542357) (lf 3408249) (lf 46731190542357) (lf 46731190542357)) (node (lf 63225610002451) (lf 14227767324) (lf 63225610002451) (lf 63225610002451)) (node (lf 100949364644900102929465358) (lf 8707718963693170966540) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13429720636300764741676))) (node (node (node (lf 9463472261) (lf 1711436586065756268) (lf 9463472261) (lf 9463472261)) (node (lf 88521357615247) (lf 12214362166) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819325107) (lf 109962706092076) (lf 12819325107) (lf 12819325107)) (node (lf 1728711) (lf 1044936279357980728) (lf 1728711) (lf 1728711))) (node (node (lf 1812045835) (lf 3522841) (lf 1812045835) (lf 1812045835)) (node (lf 26940786647049) (lf 7527028265980833103888) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575601) (lf 116561655005256) (lf 12953575601) (lf 12953575601)) (node (lf 16980353229) (lf 9003074054247129382960) (lf 16980353229) (lf 16980353229))) (node (node (lf 44533509398543) (lf 3440975) (lf 44533509398543) (lf 44533509398543)) (node (lf 15906218149) (lf 105563317338136) (lf 15906218149) (lf 15906218149)) (node (lf 128107668971721) (lf 738678308946083848) (lf 128107668971721) (lf 128107668971721)) (lf 1892455)) (node (node (lf 1677910035) (lf 3383707) (lf 1677910035) (lf 1677910035)) (node (lf 2007219) (lf 9371720695450234617886) (lf 2007219) (lf 2007219)) (node (lf 44535523156041) (lf 765699907515662356) (lf 44535523156041) (lf 44535523156041)) (lf 1144045712696983758))) (node (node (node (lf 4764852231) (lf 17114816703) (lf 4764852231) (lf 4764852231)) (node (lf 123705863905425) (lf 1135014321366990912) (lf 123705863905425) (lf 123705863905425)) (node (lf 1564735) (lf 8264979114614571089974) (lf 1564735) (lf 1564735)) (node (lf 5973286937) (lf 1099005863165591656) (lf 5973286937) (lf 5973286937))) (node (node (lf 15944059559947) (lf 3260709) (lf 15944059559947) (lf 15944059559947)) (node (lf 128104984289447) (lf 7822284257551779889168) (lf 128104984289447) (lf 128104984289447)) (node (lf 46734412128261) (lf 9372081013107238862932) (lf 46734412128261) (lf 46734412128261)) (lf 15101304993)) (node (node (lf 97317584773263) (lf 3539287) (lf 97317584773263) (lf 97317584773263)) (node (lf 7449600043) (lf 1134993975837704220) (lf 7449600043) (lf 7449600043)) (node (lf 13893197963) (lf 6494001586253917896712) (lf 13893197963) (lf 13893197963)) (lf 15503777959)) (node (node (lf 1253401) (lf 878307490654584856) (lf 1253401) (lf 1253401)) (node (lf 31339772796951) (lf 109961766567966) (lf 31339772796951) (lf 31339772796951)) (node (lf 114912858316945) (lf 765702107344224292) (lf 114912858316945) (lf 114912858316945)) (lf 16443662549)))) (node (node (node (node (lf 155659) (lf 7852597305) (lf 155659) (lf 155659)) (node (lf 7969822190145161560200) (lf 878307491057238046) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 9076653868811560468630) (lf 9371783751342576058408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728659) (lf 1098969579281874982) (lf 1728659) (lf 1728659))) (node (node (lf 79790579942186610048679940) (lf 3293443) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10773348923200854310916) (lf 1135030264486920288) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8523341855) (lf 139650191573046) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825608356753915930) (lf 8707718976887310499876) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 918828891648401546) (lf 3359035) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3020251147) (lf 1134990677302804504) (lf 3020251147) (lf 3020251147)) (node (lf 13893181639) (lf 116010423418930) (lf 13893181639) (lf 13893181639)) (lf 1892515)) (node (node (lf 1812111379) (lf 3178861) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766697) (lf 954865381221548060) (lf 106114751766697) (lf 106114751766697)) (node (lf 121509793800333) (lf 6272631652368769122316) (lf 121509793800333) (lf 121509793800333)) (lf 15906726091))) (node (node (node (lf 7158066364012550996100) (lf 17114833147) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1279038238836817932) (lf 1008900885470511148) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 101717107875993) (lf 139649252048936) (lf 101717107875993) (lf 101717107875993)) (node (lf 680007) (lf 1062946279820984368) (lf 680007) (lf 680007))) (node (node (lf 92919001391241) (lf 3522833) (lf 92919001391241) (lf 92919001391241)) (node (lf 1384489) (lf 774698303697944592) (lf 1384489) (lf 1384489)) (node (lf 1581121) (lf 109964048269376) (lf 1581121) (lf 1581121)) (node (lf 6510321693) (lf 7010564485504485965872) (lf 6510321693) (lf 6510321693))) (node (node (lf 711647915559436422) (lf 3293509) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 59926672416805) (lf 94568200896536) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135164195684672269221896) (lf 950373881993625642) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7852564517)) (node (node (lf 10182981044251920580612) (lf 3506553) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11289920815357025861650) (lf 17046683676) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 131405666967751) (lf 765699907113009166) (lf 131405666967751) (lf 131405666967751)) (lf 139104127590605))) (node (node (node (lf 10000375941) (lf 2072827) (lf 10000375941) (lf 10000375941)) (node (lf 8191075032088930599054) (lf 1008908582051905594) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 138001528610987) (lf 9371873825534146887724) (lf 138001528610987) (lf 138001528610987)) (node (lf 1630359) (lf 936853186835775550) (lf 1630359) (lf 1630359))) (node (node (lf 5033287691) (lf 3473693) (lf 5033287691) (lf 5033287691)) (node (lf 57727112224777) (lf 94567664025616) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953460897) (lf 116561923440716) (lf 12953460897) (lf 12953460897)) (node (lf 1040479) (lf 7674728341350577111096) (lf 1040479) (lf 1040479))) (node (node (lf 44533509398537) (lf 3293521) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288686607) (lf 112160387203096) (lf 3288686607) (lf 3288686607)) (node (lf 7969930299079227113608) (lf 801728703729385480) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7047274535)) (node (node (lf 2080563219) (lf 3506559) (lf 2080563219) (lf 2080563219)) (node (lf 1515669) (lf 9297978755151535980574) (lf 1515669) (lf 1515669)) (node (lf 44535523123217) (lf 855771900063236116) (lf 44535523123217) (lf 44535523123217)) (lf 139654017630414))) (node (node (node (lf 11208302727) (lf 9408965512754617893054) (lf 11208302727) (lf 11208302727)) (node (lf 1008911880453079192) (lf 1135017070347386952) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 69823350956091) (lf 7379562420672666271798) (lf 69823350956091) (lf 69823350956091)) (node (lf 14564368537) (lf 6789149506826970382372) (lf 14564368537) (lf 14564368537))) (node (node (lf 42333143965709) (lf 3211559) (lf 42333143965709) (lf 42333143965709)) (node (lf 101716705222821) (lf 109960827043856) (lf 101716705222821) (lf 101716705222821)) (node (lf 117111747322053) (lf 116009886015530) (lf 117111747322053) (lf 117111747322053)) (lf 8302034753247350751392)) (node (node (lf 97316510998665) (lf 3490139) (lf 97316510998665) (lf 97316510998665)) (node (lf 7449403407) (lf 1134999473395925020) (lf 7449403407) (lf 7449403407)) (node (lf 42336231399437) (lf 8560117987306438590472) (lf 42336231399437) (lf 42336231399437)) (lf 13282128667113555558440)) (node (node (lf 31337759285257) (lf 10939990040) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407855638) (lf 113260301500446) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085556937) (lf 855774099891798052) (lf 123709085556937) (lf 123709085556937)) (lf 2023543)))) (node (node (node (node (lf 1204357) (lf 1693418338862694456) (lf 1204357) (lf 1204357)) (node (lf 1946378251) (lf 1008898681950502947) (lf 1946378251) (lf 1946378251)) (node (lf 4362543159) (lf 9298023796645367906344) (lf 4362543159) (lf 4362543159)) (node (lf 102762974726248130400632900) (lf 855777398426681386) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 79791760605869320014209030) (lf 3547567) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8412490009117514285188) (lf 16913031292) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200686117047) (lf 109963645616186) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056413) (lf 7010555472807673069606) (lf 2056413) (lf 2056413))) (node (node (lf 2080514063) (lf 3350935) (lf 2080514063) (lf 2080514063)) (node (lf 1053944578930204834) (lf 86871619387416) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8486430125394151096454) (lf 107762877620292) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1990851)) (node (node (lf 10134659219) (lf 3285391) (lf 10134659219) (lf 10134659219)) (node (lf 864788446778294416) (lf 1144016568389681180) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8707800064226900869260) (lf 6494019602851450667020) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16846250155))) (node (node (node (lf 2483101701) (lf 17114816747) (lf 2483101701) (lf 2483101701)) (node (lf 10478164980977407000588) (lf 11543273516) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115288604825) (lf 8264961094718503436332) (lf 106115288604825) (lf 106115288604825)) (node (lf 581655) (lf 882803394237464626) (lf 581655) (lf 581655))) (node (node (lf 6198790635083801870468) (lf 3277077) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727112241189) (lf 6346391609265000529936) (lf 57727112241189) (lf 57727112241189)) (node (lf 175926223028280) (lf 9298086860234290741312) (lf 175926223028280) (lf 175926223028280)) (node (lf 8389369933) (lf 8560118009296671146032) (lf 8389369933) (lf 8389369933))) (node (node (lf 927828394321764486) (lf 3424585) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 97318390292621) (lf 7822239225953552613400) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147973) (lf 1098994318964588586) (lf 128106595147973) (lf 128106595147973)) (lf 15638241477)) (node (node (lf 117108257235091) (lf 3375485) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550824083) (lf 92369580261406) (lf 12550824083) (lf 12550824083)) (node (lf 131405532717199) (lf 855771899660582926) (lf 131405532717199) (lf 131405532717199)) (lf 1135037413930598572))) (node (node (node (lf 13221666949) (lf 2072797) (lf 13221666949) (lf 13221666949)) (node (lf 8191210140077751713934) (lf 1144021520219095098) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980123835) (lf 9371954890327439704108) (lf 16980123835) (lf 16980123835)) (node (lf 6510288981) (lf 1044942876427747396) (lf 6510288981) (lf 6510288981))) (node (node (lf 13624254603) (lf 3408159) (lf 13624254603) (lf 13624254603)) (node (lf 57728185999369) (lf 100065222246416) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953526449) (lf 139651667968076) (lf 12953526449) (lf 12953526449)) (node (lf 2089183) (lf 8560226106682844512324) (lf 2089183) (lf 2089183))) (node (node (lf 10035389090457605750792) (lf 3473749) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 7449485351) (lf 116558433779736) (lf 7449485351) (lf 7449485351)) (node (lf 8560262142083443753096) (lf 1044923083607834632) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 6912794663)) (node (node (lf 10671562903) (lf 878307490117713936) (lf 10671562903) (lf 10671562903)) (node (lf 1351829) (lf 102265185058846) (lf 1351829) (lf 1351829)) (node (lf 53331750395921) (lf 1062937482922655764) (lf 53331750395921) (lf 53331750395921)) (lf 2007157))) (node (node (node (lf 13355835527) (lf 16980385985) (lf 13355835527) (lf 13355835527)) (node (lf 319523) (lf 13691805772) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 9298023804341949300790) (lf 4362592287) (lf 4362592287)) (node (lf 1008925627771322520) (lf 7010528450110397169700) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 81000834017446539126980612) (lf 3457327) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128104447385737) (lf 9298113855443775946768) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111478853765) (lf 950352989393338382) (lf 117111478853765) (lf 117111478853765)) (lf 876647)) (node (node (lf 114910844559501) (lf 3440993) (lf 114910844559501) (lf 114910844559501)) (node (lf 11142328850567661928462) (lf 11543085084) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 59928820162573) (lf 738678309214519308) (lf 59928820162573) (lf 59928820162573)) (lf 128108541542568)) (node (node (lf 10330573028832560988180) (lf 100066497314844) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015777091751) (lf 138549069316126) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008921229322191048) (lf 1062939682751217700) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 974903)))) (node (node (node (node (lf 1204359) (lf 8523849851) (lf 1204359) (lf 1204359)) (node (lf 3959676955) (lf 11275624488) (lf 3959676955) (lf 3959676955)) (node (lf 4362543145) (lf 7822338313941447966760) (lf 4362543145) (lf 4362543145)) (node (lf 9003002018649834406084) (lf 1062942981286101034) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 110510650499207) (lf 3326217) (lf 110510650499207) (lf 110510650499207)) (node (lf 88859811120682653817520134) (lf 1144052854756982908) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551866527) (lf 113262180548666) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056403) (lf 6789194546121779052586) (lf 2056403) (lf 2056403))) (node (node (lf 5301854223) (lf 3473729) (lf 5301854223) (lf 5301854223)) (node (lf 1417261) (lf 7379454317788934766616) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 134155385176180) (lf 57729796874311) (lf 57729796874311)) (lf 7315726437)) (node (node (lf 15944596496403) (lf 3309941) (lf 15944596496403) (lf 15944596496403)) (node (lf 864788446778294416) (lf 954875276826345500) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1695823) (lf 8707655913298387664908) (lf 1695823) (lf 1695823)) (lf 68726792478797))) (node (node (node (lf 4630618117) (lf 9372081034555501134010) (lf 4630618117) (lf 4630618117)) (node (lf 10551960982613777399830) (lf 954870335600754742) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11585104751532957909034) (lf 8264979109117012951084) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1827033) (lf 1071954578587369522) (lf 1827033) (lf 1827033))) (node (node (lf 7379454317793767399558) (lf 3408153) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 31338833174537) (lf 86871082516496) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953575601) (lf 139650862661696) (lf 12953575601) (lf 12953575601)) (node (lf 15101305037) (lf 8707718983484380266544) (lf 15101305037) (lf 15101305037))) (node (node (lf 26939175854093) (lf 3457357) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879686285) (lf 8264979098121896673304) (lf 11879686285) (lf 11879686285)) (node (lf 128107132035269) (lf 7674476113383164837896) (lf 128107132035269) (lf 128107132035269)) (lf 15906676901)) (node (node (lf 14295441557) (lf 3473789) (lf 14295441557) (lf 14295441557)) (node (lf 12416606357) (lf 7822194193255813709854) (lf 12416606357) (lf 12416606357)) (node (lf 8781650092566125297806) (lf 7674674275065304383502) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8523735143))) (node (node (node (lf 1006706695) (lf 14093884496544902398014) (lf 1006706695) (lf 1006706695)) (node (lf 106113677910161) (lf 12885426211) (lf 106113677910161) (lf 106113677910161)) (node (lf 1581229) (lf 7084387493895012302902) (lf 1581229) (lf 1581229)) (node (lf 6510288969) (lf 1062963872007028816) (lf 6510288969) (lf 6510288969))) (node (node (lf 11476885643) (lf 3522847) (lf 11476885643) (lf 11476885643)) (node (lf 92919941079177) (lf 102264245534736) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630403) (lf 139651802185806) (lf 1630403) (lf 1630403)) (lf 1585320401457348696)) (node (node (lf 114908697059469) (lf 3408215) (lf 114908697059469) (lf 114908697059469)) (node (lf 4228210727) (lf 138548666662936) (lf 4228210727) (lf 4228210727)) (node (lf 13893214411) (lf 6125057697579801018376) (lf 13893214411) (lf 13893214411)) (lf 15638257831)) (node (node (lf 12282159251) (lf 1135014318145765392) (lf 12282159251) (lf 12282159251)) (node (lf 1098979476094877844) (lf 7822284265248361283614) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 12396644407632502259728) (lf 7010555462912068419604) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 8389566549))) (node (node (node (lf 1122313) (lf 139654889996480) (lf 1122313) (lf 1122313)) (node (lf 1368227) (lf 14227767331) (lf 1368227) (lf 1368227)) (node (lf 34638576148511) (lf 8265060179407863906358) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007711) (lf 7010555471708161441828) (lf 1007711) (lf 1007711))) (node (node (lf 112709673787531) (lf 3309875) (lf 112709673787531) (lf 112709673787531)) (node (lf 128105521160329) (lf 9372080975723843518480) (lf 128105521160329) (lf 128105521160329)) (node (lf 7822338331541218279556) (lf 116009483894820) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 106994141370981130044981282)) (node (node (lf 114910844690577) (lf 3162467) (lf 114910844690577) (lf 114910844690577)) (node (lf 3288702993) (lf 954863182198259740) (lf 3288702993) (lf 3288702993)) (node (lf 100344237589254090412032012) (lf 801728703997820940) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 128108407095464)) (node (node (lf 88520954912905) (lf 123158389325852) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015642841239) (lf 6863008542915004121128) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008921229187940496) (lf 792724804620124198) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16577880247))))) (node (node (node (node (node (lf 155653) (lf 7986913385) (lf 155653) (lf 155653)) (node (lf 7969822190145161576596) (lf 819744752982736926) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9076653869361651925142) (lf 8264979106917989695528) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1745107) (lf 1044926383753330726) (lf 1745107) (lf 1745107))) (node (node (lf 40133852274697) (lf 3227907) (lf 40133852274697) (lf 40133852274697)) (node (lf 10773348923201055662114) (lf 1144030866671910996) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 4228309023) (lf 9298113876334496874550) (lf 4228309023) (lf 4228309023)) (node (lf 1007691) (lf 8560118002699601379364) (lf 1007691) (lf 1007691))) (node (node (lf 774698310208405636) (lf 3506487) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8560118009301034107016) (lf 954846689523630104) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5302198343) (lf 122606956314666) (lf 5302198343) (lf 5302198343)) (lf 1876131)) (node (node (lf 7674638256168252850312) (lf 3211625) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 35737416605713) (lf 900822184887795740) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306155323589) (lf 1062937482385784844) (lf 130306155323589) (lf 130306155323589)) (lf 7181262891))) (node (node (node (lf 1597579) (lf 8523833403) (lf 1597579) (lf 1597579)) (node (lf 12550627467) (lf 954857689941966892) (lf 12550627467) (lf 12550627467)) (node (lf 12416639145) (lf 9298113868637915480104) (lf 12416639145) (lf 12416639145)) (node (lf 729159) (lf 882802294725836848) (lf 729159) (lf 729159))) (node (node (lf 110510650499205) (lf 3408145) (lf 110510650499205) (lf 110510650499205)) (node (lf 1035920284480454790) (lf 6862873421732043227152) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1144019871287689374) (lf 139650460008506) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 6510321749) (lf 8707691958588081111082) (lf 6510321749) (lf 6510321749))) (node (node (lf 113810124972175) (lf 3195205) (lf 113810124972175) (lf 113810124972175)) (node (lf 59926403964965) (lf 6715389545532692463640) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259970569) (lf 950360687853895722) (lf 57729259970569) (lf 57729259970569)) (lf 7315693637)) (node (node (lf 46730922074117) (lf 3424633) (lf 46730922074117) (lf 46730922074117)) (node (lf 11289668611578869858322) (lf 1135023662652096540) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 100949364644900102929432590) (lf 8707800028486463782924) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13429788191944442740780))) (node (node (node (lf 10000343173) (lf 1711436586065756252) (lf 10000343173) (lf 10000343173)) (node (lf 105014166282395) (lf 13087719478) (lf 105014166282395) (lf 105014166282395)) (node (lf 16845889723) (lf 112161729380396) (lf 16845889723) (lf 16845889723)) (node (lf 2023635) (lf 1062950677867495480) (lf 2023635) (lf 2023635))) (node (node (lf 2885787659) (lf 3375389) (lf 2885787659) (lf 2885787659)) (node (lf 57727649128485) (lf 8264898028930557345808) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953526449) (lf 123158724870216) (lf 12953526449) (lf 12953526449)) (node (lf 1135030266232471756) (lf 7674701319752812838968) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 26939175837705) (lf 3457359) (lf 26939175837705) (lf 26939175837705)) (node (lf 15906218125) (lf 9298023787849274884120) (lf 15906218125) (lf 15906218125)) (node (lf 128107132035209) (lf 747685508200841224) (lf 128107132035209) (lf 128107132035209)) (lf 7449944167)) (node (node (lf 2080579607) (lf 3408255) (lf 2080579607) (lf 2080579607)) (node (lf 12013838485) (lf 7084369466302363254814) (lf 12013838485) (lf 12013838485)) (node (lf 53331750412365) (lf 792721505279934484) (lf 53331750412365) (lf 53331750412365)) (lf 139654017663206))) (node (node (node (lf 4765048839) (lf 17114783983) (lf 4765048839) (lf 4765048839)) (node (lf 123708011454617) (lf 1144021520621748288) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738356244535) (lf 102266795671606) (lf 35738356244535) (lf 35738356244535)) (node (lf 729113) (lf 1071986464424575084) (lf 729113) (lf 729113))) (node (node (lf 42333143932939) (lf 3309861) (lf 42333143932939) (lf 42333143932939)) (node (lf 101716168335497) (lf 105562780467216) (lf 101716168335497) (lf 101716168335497)) (node (lf 97926681079912863791333380) (lf 138553498501216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15101272273)) (node (node (lf 114909770817679) (lf 3359067) (lf 114909770817679) (lf 114909770817679)) (node (lf 7449436175) (lf 837761893560287260) (lf 7449436175) (lf 7449436175)) (node (lf 8634004080183119200394) (lf 8560036922513145774088) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1908841)) (node (node (lf 13745439023113) (lf 900827138058944536) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424767508531) (lf 7600977379558972555294) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709085573321) (lf 792723705108496420) (lf 123709085573321) (lf 123709085573321)) (lf 16980549845)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7852466233) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1269787) (lf 10603749406) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 7822284270745919422504) (lf 1515577) (lf 1515577)) (node (lf 1744981) (lf 792727003643379754) (lf 1744981) (lf 1744981))) (node (node (lf 79791760533807327459983364) (lf 3318163) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11611218085) (lf 1144037463741677664) (lf 11611218085) (lf 11611218085)) (node (lf 106115691405471) (lf 9372080996614564446262) (lf 106115691405471) (lf 106115691405471)) (node (lf 1827037) (lf 9003056033251550101540) (lf 1827037) (lf 1827037))) (node (node (lf 918828891447050372) (lf 3391803) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7181131819) (lf 6346391613663047041048) (lf 7181131819) (lf 7181131819)) (node (lf 13490512007) (lf 122607493185586) (lf 13490512007) (lf 13490512007)) (lf 1990891)) (node (node (lf 3422724115) (lf 3244397) (lf 3422724115) (lf 3422724115)) (node (lf 97318390276241) (lf 1008908577555300380) (lf 97318390276241) (lf 97318390276241)) (node (lf 130305886822541) (lf 6493992581253686394892) (lf 130305886822541) (lf 130305886822541)) (lf 16846282987))) (node (node (node (lf 1089541) (lf 16980599027) (lf 1089541) (lf 1089541)) (node (lf 10478164980977407000588) (lf 1008900880973979692) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953526441) (lf 9372080988917983051816) (lf 12953526441) (lf 12953526441)) (node (lf 679959) (lf 1071953479075741744) (lf 679959) (lf 679959))) (node (node (lf 110511187435657) (lf 3358995) (lf 110511187435657) (lf 110511187435657)) (node (lf 26940786663461) (lf 837748699420655632) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738356228145) (lf 112163071557696) (lf 35738356228145) (lf 35738356228145)) (node (lf 6241820749) (lf 7010591507102250238000) (lf 6241820749) (lf 6241820749))) (node (node (lf 7600770206283894702214) (lf 3342661) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 59926672416781) (lf 9371720692151699734552) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135754527523827993837576) (lf 1044951123436044330) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 6778560549)) (node (node (lf 10182981046450943836164) (lf 3539321) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550856883) (lf 1144052852273938460) (lf 12550856883) (lf 12550856883)) (node (lf 114912858267791) (lf 792721504877281294) (lf 114912858267791) (lf 114912858267791)) (lf 130307497500845))) (node (node (node (lf 11074117765) (lf 2072821) (lf 11074117765) (lf 11074117765)) (node (lf 8191210140627843104918) (lf 1008913531397734458) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9224227823600260169882) (lf 116559775957036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023575) (lf 1044939577892864062) (lf 2023575) (lf 2023575))) (node (node (lf 9597722763) (lf 3490077) (lf 9597722763) (lf 9597722763)) (node (lf 31339370061833) (lf 9371720687753653223440) (lf 31339370061833) (lf 31339370061833)) (node (lf 1581233) (lf 123158993305676) (lf 1581233) (lf 1581233)) (node (lf 778271) (lf 9003056044246666379320) (lf 778271) (lf 778271))) (node (node (lf 10035244958226898321416) (lf 3375445) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 7449485355) (lf 113259898847256) (lf 7449485355) (lf 7449485355)) (node (lf 8560226109437932765320) (lf 828750301493657608) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449927751)) (node (node (lf 2080563207) (lf 3539327) (lf 2080563207) (lf 2080563207)) (node (lf 2007225) (lf 7084387480700872769566) (lf 2007225) (lf 2007225)) (node (lf 53331750412305) (lf 882793497827508244) (lf 53331750412305) (lf 53331750412305)) (lf 1144045712696983758))) (node (node (node (lf 13355786375) (lf 17114833121) (lf 13355786375) (lf 13355786375)) (node (lf 1008911880453079184) (lf 1144024267454660680) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4362592311) (lf 7527136373262611120182) (lf 4362592311) (lf 4362592311)) (node (lf 15101272265) (lf 8560036937906308562980) (lf 15101272265) (lf 15101272265))) (node (node (lf 42334217707533) (lf 3424553) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318121808009) (lf 112159850332176) (lf 97318121808009) (lf 97318121808009)) (node (lf 125907840344261) (lf 950352988990685192) (lf 125907840344261) (lf 125907840344261)) (lf 843877)) (node (node (lf 114908697043081) (lf 3318163) (lf 114908697043081) (lf 114908697043081)) (node (lf 7449600015) (lf 819749693805658140) (lf 7449600015) (lf 7449600015)) (node (lf 59928551710733) (lf 7674728314962298044424) (lf 59928551710733) (lf 59928551710733)) (lf 128108608430249)) (node (node (lf 48932092846101) (lf 13087473688) (lf 48932092846101) (lf 48932092846101)) (node (lf 93696104703966975552176150) (lf 116558836432926) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 114912724066449) (lf 882795697656070180) (lf 114912724066449) (lf 114912724066449)) (lf 974963)))) (node (node (node (node (lf 1335429) (lf 1693418338057388088) (lf 1335429) (lf 1335429)) (node (lf 3959660571) (lf 1008898686447255592) (lf 3959660571) (lf 3959660571)) (node (lf 31339772715033) (lf 7527172394363048755240) (lf 31339772715033) (lf 31339772715033)) (node (lf 102762089264516544363790356) (lf 882798996190953514) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 79791760605869320014209028) (lf 3178761) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1368103) (lf 17046683683) (lf 1368103) (lf 1368103)) (node (lf 140200686117023) (lf 112162668904506) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810587) (lf 8560081975002093977638) (lf 1810587) (lf 1810587))) (node (node (lf 43432789811215) (lf 3375425) (lf 43432789811215) (lf 43432789811215)) (node (lf 1053936882281627786) (lf 9297870665461944008728) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1646665) (lf 129756533358700) (lf 1646665) (lf 1646665)) (lf 1990819)) (node (node (lf 10403094675) (lf 3482023) (lf 10403094675) (lf 10403094675)) (node (lf 105564995944616) (lf 12885426204) (lf 105564995944616) (lf 105564995944616)) (node (lf 8707854109071898132620) (lf 7010528436916257636364) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15772246187))) (node (node (node (lf 4630585349) (lf 17114816699) (lf 4630585349) (lf 4630585349)) (node (lf 1279072873654419468) (lf 13087637548) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 864792845495894168) (lf 100067101294636) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 974871) (lf 936846589766008882) (lf 974871) (lf 974871))) (node (node (lf 7379382255801213173892) (lf 3293461) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31339370061863) (lf 6715326490739862650896) (lf 31339370061863) (lf 31339370061863)) (node (lf 175926223028272) (lf 116561118134336) (lf 175926223028272) (lf 175926223028272)) (node (lf 6241755165) (lf 8707691961886615994416) (lf 6241755165) (lf 6241755165))) (node (node (lf 927828394254614662) (lf 3457353) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11611234445) (lf 100065759117336) (lf 11611234445) (lf 11611234445)) (node (lf 110514274869385) (lf 828759094029910064) (lf 110514274869385) (lf 110514274869385)) (lf 15638241445)) (node (node (lf 14295408787) (lf 3391869) (lf 14295408787) (lf 14295408787)) (node (lf 16308986035) (lf 9297915704756752678942) (lf 16308986035) (lf 16308986035)) (node (lf 131405532684431) (lf 1044923084010487822) (lf 131405532684431) (lf 131405532684431)) (lf 1135037413930401964))) (node (node (node (lf 13221798021) (lf 16980549869) (lf 13221798021) (lf 13221798021)) (node (lf 88521357598865) (lf 900827140743299136) (lf 88521357598865) (lf 88521357598865)) (node (lf 1532077) (lf 138550008840236) (lf 1532077) (lf 1532077)) (node (lf 5973385289) (lf 1062957274937262148) (lf 5973385289) (lf 5973385289))) (node (node (lf 10403045515) (lf 3440927) (lf 10403045515) (lf 10403045515)) (node (lf 89462576903014139050622984) (lf 9297978747454954586128) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 565315) (lf 116562057658446) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 9002947964452679057476) (lf 1826975) (lf 1826975))) (node (node (lf 79724190736521) (lf 3490133) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228259855) (lf 9371900836136794882072) (lf 4228259855) (lf 4228259855)) (node (lf 1663051) (lf 1062937482117349384) (lf 1663051) (lf 1663051)) (lf 16040927463)) (node (node (lf 10268893319) (lf 918841536031588368) (lf 10268893319) (lf 10268893319)) (node (lf 2007205) (lf 9297996769550045495326) (lf 2007205) (lf 2007205)) (node (lf 53331750363153) (lf 1098966279941685268) (lf 53331750363153) (lf 53331750363153)) (lf 8389566579))) (node (node (node (lf 11208417415) (lf 17047716064) (lf 11208417415) (lf 11208417415)) (node (lf 352291) (lf 1135019269370642508) (lf 352291) (lf 352291)) (node (lf 8523358271) (lf 9371810780636921724982) (lf 8523358271) (lf 8523358271)) (node (lf 761931) (lf 8707628904894762926116) (lf 761931) (lf 761931))) (node (node (lf 81000834017453136196747268) (lf 3211569) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 101716705222793) (lf 123154966773776) (lf 101716705222793) (lf 101716705222793)) (node (lf 125908377247941) (lf 116009215361044) (lf 125908377247941) (lf 125908377247941)) (lf 942183)) (node (node (lf 97317584773257) (lf 3490145) (lf 97317584773257) (lf 97317584773257)) (node (lf 1450033) (lf 1144008871808172060) (lf 1450033) (lf 1450033)) (node (lf 51132458639373) (lf 747685508469276684) (lf 51132458639373) (lf 51132458639373)) (lf 1049465172316979368)) (node (node (lf 10330573028832560988168) (lf 107214597963804) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717107859607) (lf 139648580960286) (lf 101717107859607) (lf 101717107859607)) (node (lf 941365585509941392) (lf 1071946882005975076) (lf 941365585509941392) (lf 941365585509941392)) (lf 7986896951)))) (node (node (node (node (lf 1335431) (lf 8389615731) (lf 1335431) (lf 1335431)) (node (lf 10671579283) (lf 11274838056) (lf 10671579283) (lf 10671579283)) (node (lf 4362543129) (lf 112161460944936) (lf 4362543129) (lf 4362543129)) (node (lf 8117540287063797563540) (lf 1098971778305130538) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 92919001325703) (lf 3244301) (lf 92919001325703) (lf 92919001325703)) (node (lf 100616656707719) (lf 1144052856904466556) (lf 100616656707719) (lf 100616656707719)) (node (lf 140200551833759) (lf 116560715481146) (lf 140200551833759) (lf 140200551833759)) (node (lf 1728667) (lf 7010555475006696325162) (lf 1728667) (lf 1728667))) (node (node (lf 87420906365067) (lf 3506497) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941055131685) (lf 7527028270378879615000) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259986953) (lf 950352990869733412) (lf 57729259986953) (lf 57729259986953)) (lf 7852597349)) (node (node (lf 46730922074131) (lf 3342709) (lf 46730922074131) (lf 46730922074131)) (node (lf 1466419) (lf 13690830876) (lf 1466419) (lf 1466419)) (node (lf 61028331806735) (lf 7010591487311040937996) (lf 61028331806735) (lf 61028331806735)) (lf 68726792233005))) (node (node (node (lf 2483200005) (lf 2072701) (lf 2483200005) (lf 2483200005)) (node (lf 10551960982613777399822) (lf 1008913531129298998) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11585104751532957909018) (lf 102266124582956) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1777863) (lf 855785095008075832) (lf 1777863) (lf 1777863))) (node (node (lf 7379454317793767399556) (lf 3424537) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 57728185999399) (lf 9297870661063897497616) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953575585) (lf 112163608428616) (lf 12953575585) (lf 12953575585)) (node (lf 16980386013) (lf 9002866888664269963312) (lf 16980386013) (lf 16980386013))) (node (node (lf 44531361898509) (lf 3539277) (lf 44531361898509) (lf 44531361898509)) (node (lf 15906250925) (lf 102264782405656) (lf 15906250925) (lf 15906250925)) (node (lf 114912455598217) (lf 720654014831771656) (lf 114912455598217) (lf 114912455598217)) (lf 16443547845)) (node (node (lf 14295408773) (lf 3506557) (lf 14295408773) (lf 14295408773)) (node (lf 16443187379) (lf 8264916051025648255006) (lf 16443187379) (lf 16443187379)) (node (lf 8781650092566125265038) (lf 8781587005880947834894) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8523735119))) (node (node (node (lf 2617319431) (lf 14093884496544365527102) (lf 2617319431) (lf 2617319431)) (node (lf 123705863954577) (lf 12886237248) (lf 123705863954577) (lf 123705863954577)) (node (lf 2072769) (lf 7379535399074901999670) (lf 2072769) (lf 2072769)) (node (lf 794713) (lf 1071971071261786192) (lf 794713) (lf 794713))) (node (node (lf 13624500363) (lf 3178789) (lf 13624500363) (lf 13624500363)) (node (lf 128104447402149) (lf 9297996761853464100880) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663171) (lf 123159530176596) (lf 1663171) (lf 1663171)) (lf 1585320401457348688)) (node (node (lf 88520417992841) (lf 3424599) (lf 88520417992841) (lf 88520417992841)) (node (lf 2886000655) (lf 139648178307096) (lf 2886000655) (lf 2886000655)) (node (lf 15772262603) (lf 6493992579054663139336) (lf 15772262603) (lf 15772262603)) (lf 16040911047)) (node (node (lf 10671546503) (lf 1144021517400522768) (lf 10671546503) (lf 10671546503)) (node (lf 1499191) (lf 105563719991326) (lf 1499191) (lf 1499191)) (node (lf 12396644407632368042000) (lf 8707691946493453205524) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 7852564565))) (node (node (node (lf 13745036271623) (lf 17047486656) (lf 13745036271623) (lf 13745036271623)) (node (lf 1400995) (lf 14228414548) (lf 1400995) (lf 1400995)) (node (lf 69823216705591) (lf 112162400469046) (lf 69823216705591) (lf 69823216705591)) (node (lf 778267) (lf 8560081973902582349860) (lf 778267) (lf 778267))) (node (node (lf 112711552835723) (lf 3326259) (lf 112711552835723) (lf 112711552835723)) (node (lf 6789194545579406164104) (lf 756688302966538264) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412634141899923931268) (lf 122606553661476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1892581)) (node (node (lf 6493974569610265067656) (lf 3260771) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4362477609) (lf 1008906378532012060) (lf 4362477609) (lf 4362477609)) (node (lf 100344827939109294114947084) (lf 828750301762093068) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1925227)) (node (node (lf 119307280490633) (lf 286748) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015642742935) (lf 7084369471799921393704) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728595) (lf 801732003874881574) (lf 1728595) (lf 1728595)) (lf 17114783975))))) (node (node (node (node (node (lf 90119) (lf 7986913337) (lf 90119) (lf 90119)) (node (lf 7969822186296669536392) (lf 878301993499017246) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076626847213796245654) (lf 102265856147496) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728707) (lf 1062940782262845478) (lf 1728707) (lf 1728707))) (node (node (lf 40134926016521) (lf 3260675) (lf 40134926016521) (lf 40134926016521)) (node (lf 88255274378863047984037892) (lf 15033720928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341879) (lf 123157516910646) (lf 8523341879) (lf 8523341879)) (node (lf 614427) (lf 8707691955289546227748) (lf 614427) (lf 614427))) (node (node (lf 918813498284261508) (lf 3178809) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1400875) (lf 1008889885857382424) (lf 1400875) (lf 1400875)) (node (lf 6912811079) (lf 116010289201200) (lf 6912811079) (lf 6912811079)) (lf 1925351)) (node (node (lf 7674638256168252833928) (lf 3309929) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737416572945) (lf 918836583665713180) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912724033677) (lf 1071944681640542220) (lf 114912724033677) (lf 114912724033677)) (lf 16040960235))) (node (node (node (lf 1335443) (lf 8255332411) (lf 1335443) (lf 1335443)) (node (lf 837756402512576650) (lf 954870334929666092) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12416639129) (lf 123156577386536) (lf 12416639129) (lf 12416639129)) (node (lf 974937) (lf 936845490254381104) (lf 974937) (lf 974937))) (node (node (lf 92919001325701) (lf 3440913) (lf 92919001325701) (lf 92919001325701)) (node (lf 8486322021408760414342) (lf 83572547584016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1144019871287656606) (lf 9372080998813587701818) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6510321741) (lf 8707718980185845383210) (lf 6510321741) (lf 6510321741))) (node (node (lf 113810124955787) (lf 3227973) (lf 113810124955787) (lf 113810124955787)) (node (lf 59926403964941) (lf 6862963498122637312024) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874249) (lf 950363986388828202) (lf 57729796874249) (lf 57729796874249)) (lf 7315693605)) (node (node (lf 46731190509573) (lf 3449251) (lf 46731190509573) (lf 46731190509573)) (node (lf 11289920815357227327522) (lf 15033171996) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 100949364644899552838074382) (lf 738678309348737038) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 139104127639757))) (node (node (node (lf 11074084997) (lf 1711436586065690716) (lf 11074084997) (lf 11074084997)) (node (lf 105014166282383) (lf 1135014320695902262) (lf 105014166282383) (lf 105014166282383)) (node (lf 12550824091) (lf 9371864818334892130348) (lf 12550824091) (lf 12550824091)) (node (lf 1728663) (lf 1071957877122252856) (lf 1728663) (lf 1728663))) (node (node (lf 5033271307) (lf 3391773) (lf 5033271307) (lf 5033271307)) (node (lf 31338833158153) (lf 92368640737296) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953526433) (lf 138551887888456) (lf 12953526433) (lf 12953526433)) (node (lf 794719) (lf 8560145035292481929272) (lf 794719) (lf 794719))) (node (node (lf 44531361882121) (lf 3539279) (lf 44531361882121) (lf 44531361882121)) (node (lf 8707655931444491223180) (lf 7822320290746845429784) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668906121) (lf 765699906710355976) (lf 128107668906121) (lf 128107668906121)) (lf 7986815079)) (node (node (lf 1677910023) (lf 3441023) (lf 1677910023) (lf 1677910023)) (node (lf 16443138213) (lf 7822239229252087496734) (lf 16443138213) (lf 16443138213)) (node (lf 44535523155985) (lf 801728704534691860) (lf 44535523155985) (lf 44535523155985)) (lf 131407344877774))) (node (node (node (lf 9597689991) (lf 17114783935) (lf 9597689991) (lf 9597689991)) (node (lf 123708011454609) (lf 1008916280780783688) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362592315) (lf 9297996782744185028662) (lf 4362592315) (lf 4362592315)) (node (lf 15101272277) (lf 1099008062188847212) (lf 15101272277) (lf 15101272277))) (node (node (lf 15944059559941) (lf 3326245) (lf 15944059559941) (lf 15944059559941)) (node (lf 128105521160359) (lf 9298023783451228373008) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681115941660810297348) (lf 139653010145376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15101272225)) (node (node (lf 114910844559503) (lf 3391835) (lf 114910844559503) (lf 114910844559503)) (node (lf 4228177935) (lf 1008898681950502940) (lf 4228177935) (lf 4228177935)) (node (lf 1679437) (lf 6789167505832317108232) (lf 1679437) (lf 1679437)) (lf 7047274569)) (node (node (lf 31337759301653) (lf 918841536568459288) (lf 31337759301653) (lf 31337759301653)) (node (lf 34638441930791) (lf 112160789856286) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912858284177) (lf 801730904363253796) (lf 114912858284177) (lf 114912858284177)) (lf 16443547861)))) (node (node (node (node (lf 1106053) (lf 1693418338862825560) (lf 1106053) (lf 1106053)) (node (lf 2080612379) (lf 13087522846) (lf 2080612379) (lf 2080612379)) (node (lf 35737953558569) (lf 8265006128515753967656) (lf 35737953558569) (lf 35737953558569)) (node (lf 64327672045637) (lf 801734202898137130) (lf 64327672045637) (lf 64327672045637))) (node (node (lf 79791760605864921497911300) (lf 3326211) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95119098552453) (lf 16912449571) (lf 95119098552453) (lf 95119098552453)) (node (lf 140200686117051) (lf 105565599039546) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810643) (lf 9003074047650059616292) (lf 1810643) (lf 1810643))) (node (node (lf 918828891648401540) (lf 3506491) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102815948431499) (lf 6862900447727854010392) (lf 102815948431499) (lf 102815948431499)) (node (lf 15503843527) (lf 101165807853624) (lf 15503843527) (lf 15503843527)) (lf 1925315)) (node (node (lf 3422740499) (lf 3309933) (lf 3422740499) (lf 3422740499)) (node (lf 106114751766673) (lf 12482723868) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898132676) (lf 7010501415318493364236) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040943819))) (node (node (node (lf 872488965) (lf 16980598971) (lf 872488965) (lf 872488965)) (node (lf 1279072873654468628) (lf 1008913530458210348) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12953526425) (lf 7527091331768779194412) (lf 12953526425) (lf 12953526425)) (node (lf 778263) (lf 1098975076840013872) (lf 778263) (lf 778263))) (node (node (lf 110512261177481) (lf 3178773) (lf 110512261177481) (lf 110512261177481)) (node (lf 31338833174565) (lf 9663905808) (lf 31338833174565) (lf 31338833174565)) (node (lf 1441187619047669808) (lf 7822347334334842257472) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389369941) (lf 7231952435987167510576) (lf 8389369941) (lf 8389369941))) (node (node (lf 927820697673220230) (lf 3293511) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 59926403915789) (lf 6863008534118911098904) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485877768) (lf 1062965521945559082) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15906709733)) (node (node (lf 10182981046451145187332) (lf 3187075) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12282388627) (lf 7084306415907579953182) (lf 12282388627) (lf 12282388627)) (node (lf 131405666967695) (lf 801728704132038670) (lf 131405666967695) (lf 131405666967695)) (lf 139104127393965))) (node (node (node (lf 13221601413) (lf 16980484317) (lf 13221601413) (lf 13221601413)) (node (lf 8191210140627843104910) (lf 13087752250) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1581243) (lf 9371900847131911159852) (lf 1581243) (lf 1581243)) (node (lf 9076798002143725928598) (lf 1062953976402378814) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 10403029131) (lf 3522845) (lf 10403029131) (lf 10403029131)) (node (lf 57728186064937) (lf 7527091316375616405520) (lf 57728186064937) (lf 57728186064937)) (node (lf 1581217) (lf 9298167931624653324364) (lf 1581217) (lf 1581217)) (node (lf 1843423) (lf 8707746012778725933118) (lf 1843423) (lf 1843423))) (node (node (lf 10035389073414974177288) (lf 3391829) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4228259879) (lf 9371873814539030609944) (lf 4228259879) (lf 4228259879)) (node (lf 8560262138234951729288) (lf 855771899257929736) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7449927719)) (node (node (lf 3691241495) (lf 878285499884830736) (lf 3691241495) (lf 3691241495)) (node (lf 12416491669) (lf 7822257243650597011486) (lf 12416491669) (lf 12416491669)) (node (lf 53331750395977) (lf 936836693356052500) (lf 53331750395977) (lf 53331750395977)) (lf 7852679219))) (node (node (node (lf 10134610055) (lf 17114833089) (lf 10134610055) (lf 10134610055)) (node (lf 1008911880453030032) (lf 1144024269602144328) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 35738356211743) (lf 7822284278442500816950) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272217) (lf 6494019616045590200356) (lf 15101272217) (lf 15101272217))) (node (node (lf 42334217805837) (lf 3457325) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104984289445) (lf 113259361976336) (lf 128104984289445) (lf 128104984289445)) (node (lf 112713432342661) (lf 87970326142988) (lf 112713432342661) (lf 112713432342661)) (lf 942181)) (node (node (lf 97317584773261) (lf 3375457) (lf 97317584773261) (lf 97317584773261)) (node (lf 11142112670088564097038) (lf 954857684640038940) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 59928820162629) (lf 720654015100207116) (lf 59928820162629) (lf 59928820162629)) (lf 128108474212521)) (node (node (lf 10330428896601853558792) (lf 1135014318682636312) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93696104730989123407757334) (lf 9298113863140357341214) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085556881) (lf 936838893184614436) (lf 123709085556881) (lf 123709085556881)) (lf 1040503)))) (node (node (node (node (lf 1597573) (lf 1693417238545760312) (lf 1597573) (lf 1597573)) (node (lf 2080595987) (lf 1008898681950724136) (lf 2080595987) (lf 2080595987)) (node (lf 3825655849) (lf 7600959370658021179432) (lf 3825655849) (lf 3825655849)) (node (lf 102762974726248130400632852) (lf 936842191719497770) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 84122371432583) (lf 3211529) (lf 84122371432583) (lf 84122371432583)) (node (lf 3691323431) (lf 17046986878) (lf 3691323431) (lf 3691323431)) (node (lf 105015911309471) (lf 9298077849736501100602) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827019) (lf 7010591501604692099110) (lf 1827019) (lf 1827019))) (node (node (lf 5301739535) (lf 3408193) (lf 5301739535) (lf 5301739535)) (node (lf 8633913990596238000266) (lf 6715371531134182948888) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729259987013) (lf 130856044986478) (lf 57729259987013) (lf 57729259987013)) (lf 8929278100447367282850)) (node (node (lf 7748434236364146507923) (lf 3178869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995944592) (lf 13422362652) (lf 105564995944592) (lf 105564995944592)) (node (lf 8707854107422429315212) (lf 8707628891700623392780) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9224444023324234301610))) (node (node (node (lf 1409392645) (lf 16846315707) (lf 1409392645) (lf 1409392645)) (node (lf 1302559) (lf 1144008874291871788) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 9371765739143089799212) (lf 1531963) (lf 1531963)) (node (lf 103367511432038938879508502) (lf 1044932980823097394) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 7379454313395251101828) (lf 3326229) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786663433) (lf 6862900443329807499280) (lf 26940786663433) (lf 26940786663433)) (node (lf 1441187619047669808) (lf 123158187999296) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389369885) (lf 9002839867066505691184) (lf 8389369885) (lf 8389369885))) (node (node (lf 1187857) (lf 3539273) (lf 1187857) (lf 1187857)) (node (lf 11879686309) (lf 9371765728147973521432) (lf 11879686309) (lf 11879686309)) (node (lf 128107132035271) (lf 950360688256548912) (lf 128107132035271) (lf 128107132035271)) (lf 16443613413)) (node (node (lf 10268876933) (lf 3416479) (lf 10268876933) (lf 10268876933)) (node (lf 8929061901273685835922) (lf 6862963501421172195358) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8781650092566125297862) (lf 1071944681774759950) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1135037413527748780))) (node (node (node (lf 7231862348606289805445) (lf 2089087) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 106113677910169) (lf 954870336271843392) (lf 106113677910169) (lf 106113677910169)) (node (lf 2072763) (lf 139649520484396) (lf 2072763) (lf 2072763)) (node (lf 729173) (lf 1098986071956291652) (lf 729173) (lf 729173))) (node (node (lf 11476787339) (lf 3473695) (lf 11476787339) (lf 11476787339)) (node (lf 97318121824421) (lf 7084387473004291375120) (lf 97318121824421) (lf 97318121824421)) (node (lf 581699) (lf 123159127523406) (lf 581699) (lf 581699)) (lf 1843297)) (node (node (lf 88520417992845) (lf 3539285) (lf 88520417992845) (lf 88520417992845)) (node (lf 7449600049) (lf 123155503644696) (lf 7449600049) (lf 7449600049)) (node (lf 5302231115) (lf 1071944681372106760) (lf 5302231115) (lf 5302231115)) (lf 16577798375)) (node (node (lf 12282175639) (lf 1008913528579162128) (lf 12282175639) (lf 12282175639)) (node (lf 2007189) (lf 9371783745845017919518) (lf 2007189) (lf 2007189)) (node (lf 12396644407632502292552) (lf 6789167512429386874900) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 7852679253))) (node (node (node (lf 13356032135) (lf 17047716032) (lf 13356032135) (lf 13356032135)) (node (lf 417827) (lf 13826023502) (lf 417827) (lf 417827)) (node (lf 69823350956063) (lf 109963377180726) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007709) (lf 9002776810074652622884) (lf 1007709) (lf 1007709))) (node (node (lf 81000834017453136398098436) (lf 3162419) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 128105521225897) (lf 138548129792016) (lf 128105521225897) (lf 128105521225897)) (node (lf 117111747289221) (lf 122606285127700) (lf 117111747289221) (lf 117111747289221)) (lf 942187)) (node (node (lf 114909770817673) (lf 3514795) (lf 114909770817673) (lf 114909770817673)) (node (lf 3288703017) (lf 837769590141796380) (lf 3288703017) (lf 3288703017)) (node (lf 59928551661581) (lf 765699906978791436) (lf 59928551661581) (lf 59928551661581)) (lf 1049465172316979368)) (node (node (lf 10330573028832560971784) (lf 107215269134364) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 135802102669479) (lf 9372080983420424912926) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008921229322190992) (lf 1098968479770247204) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8523800631)))) (node (node (node (node (lf 1597575) (lf 8389615723) (lf 1597575) (lf 1597575)) (node (lf 10671579275) (lf 13087604776) (lf 10671579275) (lf 10671579275)) (node (lf 3825541145) (lf 113260972589096) (lf 3825541145) (lf 3825541145)) (node (lf 9003002018649834406036) (lf 801737501433020464) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 110511187370119) (lf 3293453) (lf 110511187370119) (lf 110511187370119)) (node (lf 127005875314855) (lf 5829855753602429288464) (lf 127005875314855) (lf 127005875314855)) (node (lf 864796144299327646) (lf 9298113878533520130106) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1663131) (lf 8560081977201117233194) (lf 1663131) (lf 1663131))) (node (node (lf 113809185431691) (lf 3522881) (lf 113809185431691) (lf 113809185431691)) (node (lf 26941055131661) (lf 7822176175558769311768) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729796874309) (lf 950352991003951142) (lf 57729796874309) (lf 57729796874309)) (lf 7047258181)) (node (node (lf 46731190509587) (lf 3252619) (lf 46731190509587) (lf 46731190509587)) (node (lf 32439284424723) (lf 1135019264605519900) (lf 32439284424723) (lf 32439284424723)) (node (lf 100949364644900102929465414) (lf 7674674273965792755724) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 13429788191944845590604))) (node (node (node (lf 4630683653) (lf 68727732084845) (lf 4630683653) (lf 4630683653)) (node (lf 10551960982613777367054) (lf 12214255651) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11585104751532957843482) (lf 9371783753541599313964) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2023641) (lf 882806692772347960) (lf 2023641) (lf 2023641))) (node (node (lf 1138699) (lf 3473689) (lf 1138699) (lf 1138699)) (node (lf 57727112241161) (lf 9371657637358869921808) (lf 57727112241161) (lf 57727112241161)) (node (lf 1581247) (lf 113263120072776) (lf 1581247) (lf 1581247)) (node (lf 14832804045) (lf 9002947953457562779696) (lf 14832804045) (lf 14832804045))) (node (node (lf 26939175854089) (lf 3359055) (lf 26939175854089) (lf 26939175854089)) (node (lf 130304007577741) (lf 9297996766251510611992) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107668906181) (lf 6789041405042750504968) (lf 128107668906181) (lf 128107668906181)) (lf 16443547813)) (node (node (lf 954846693886673028) (lf 3539325) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1466533) (lf 94568603549726) (lf 1466533) (lf 1466533)) (node (lf 8781650092016033906830) (lf 738678309751390228) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140203773485263))) (node (node (node (lf 4764803079) (lf 14093884494345342271550) (lf 4764803079) (lf 4764803079)) (node (lf 123708011454623) (lf 12885450816) (lf 123708011454623) (lf 123708011454623)) (node (lf 2072749) (lf 7527109351664846848054) (lf 2072749) (lf 2072749)) (node (lf 6510288921) (lf 1098992669026058320) (lf 6510288921) (lf 6510288921))) (node (node (lf 7453250302387237781643) (lf 3195173) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716705222823) (lf 9371783738148436525072) (lf 101716705222823) (lf 101716705222823)) (node (lf 1613893) (lf 138552693194836) (lf 1613893) (lf 1613893)) (lf 1585320401457315920)) (node (node (lf 97316511015049) (lf 3473751) (lf 97316511015049) (lf 97316511015049)) (node (lf 7449436199) (lf 9372080980121890029592) (lf 7449436199) (lf 7449436199)) (node (lf 13758980235) (lf 8560027915313891016712) (lf 13758980235) (lf 13758980235)) (lf 16040911015)) (node (node (lf 12282224791) (lf 774708756306296856) (lf 12282224791) (lf 12282224791)) (node (lf 34638441930803) (lf 9298023791147809767454) (lf 34638441930803) (lf 34638441930803)) (node (lf 114912858317001) (lf 8560226080294565445652) (lf 114912858317001) (lf 114912858317001)) (lf 13724936101522781798484))) (node (node (node (lf 40133852209159) (lf 16913268928) (lf 40133852209159) (lf 40133852209159)) (node (lf 1466531) (lf 14227767363) (lf 1466531) (lf 1466531)) (node (lf 4228341791) (lf 113261912113206) (lf 4228341791) (lf 4228341791)) (node (lf 680011) (lf 8707655926492527198244) (lf 680011) (lf 680011))) (node (node (lf 95117487743109) (lf 3359031) (lf 95117487743109) (lf 95117487743109)) (node (lf 8560118009301034123428) (lf 774702701744455704) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8412670170696942895236) (lf 116009618112550) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1925349)) (node (node (lf 7674566190327676371080) (lf 3309923) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3288670225) (lf 12214255644) (lf 3288670225) (lf 3288670225)) (node (lf 100344827939107644646129676) (lf 855771899526365196) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7449976939)) (node (node (lf 101715631349897) (lf 1335324) (lf 101715631349897) (lf 101715631349897)) (node (lf 135802505322663) (lf 7379517376979811090472) (lf 135802505322663) (lf 135802505322663)) (node (lf 696403) (lf 828753601639153702) (lf 696403) (lf 696403)) (lf 17114783927))))) (node (node (node (node (node (lf 155655) (lf 7986815033) (lf 155655) (lf 155655)) (node (lf 7969822190145161576584) (lf 864780749256523806) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9076653869361651826838) (lf 9297996775047603634216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990867) (lf 1071947981517602854) (lf 1990867) (lf 1990867))) (node (node (lf 40134926082057) (lf 3285391) (lf 40134926082057) (lf 40134926082057)) (node (lf 10773348921001831055364) (lf 15033983072) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 69823216672799) (lf 138550679928886) (lf 69823216672799) (lf 69823216672799)) (node (lf 1007643) (lf 9002839860469435924516) (lf 1007643) (lf 1007643))) (node (node (lf 7527046280383705464964) (lf 3277113) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959791659) (lf 10200776728) (lf 3959791659) (lf 3959791659)) (node (lf 98531217785703672605851654) (lf 122607358967856) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1892547)) (node (node (lf 1204243) (lf 3342697) (lf 1204243) (lf 1204243)) (node (lf 11215908654132547092496) (lf 927843783054671900) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 130306155323533) (lf 1098966279404814348) (lf 130306155323533) (lf 130306155323533)) (lf 16846266603))) (node (node (node (lf 1597587) (lf 8255266875) (lf 1597587) (lf 1597587)) (node (lf 15944730714125) (lf 1008900880973791267) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115288719513) (lf 138549740404776) (lf 106115288719513) (lf 106115288719513)) (node (lf 729111) (lf 1044931881311469616) (lf 729111) (lf 729111))) (node (node (lf 110511187370117) (lf 3457297) (lf 110511187370117) (lf 110511187370117)) (node (lf 1035927981061849222) (lf 9297843639466133225488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1144019321196298398) (lf 7822320312737077985344) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 8389402717) (lf 9003074050948594499626) (lf 8389402717) (lf 8389402717))) (node (node (lf 113810124955783) (lf 3260741) (lf 113810124955783) (lf 113810124955783)) (node (lf 26941055082509) (lf 8264916047727113371672) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527527676485877828) (lf 950367284923760682) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7852564549)) (node (node (lf 10182728842672787832836) (lf 3473785) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11289920813158002606098) (lf 16912449564) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 114912858300559) (lf 747685508603494414) (lf 114912858300559) (lf 114912858300559)) (lf 130307900154029))) (node (node (node (lf 13221568645) (lf 1711436585663037532) (lf 13221568645) (lf 13221568645)) (node (lf 105014032031887) (lf 1144021519950659638) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015911211163) (lf 113261241024556) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023623) (lf 1098979474886524984) (lf 2023623) (lf 2023623))) (node (node (lf 2885804043) (lf 3440925) (lf 2885804043) (lf 2885804043)) (node (lf 57728185999397) (lf 6715389541134645952528) (lf 57728185999397) (lf 57728185999397)) (node (lf 1581241) (lf 139651399532616) (lf 1581241) (lf 1581241)) (node (lf 778319) (lf 8707718987882426777656) (lf 778319) (lf 778319))) (node (node (lf 44533509398541) (lf 3244369) (lf 44533509398541) (lf 44533509398541)) (node (lf 4228259883) (lf 109961363914776) (lf 4228259883) (lf 4228259883)) (node (lf 8560262142083443769540) (lf 792721504474628104) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7047274567)) (node (node (lf 3691192343) (lf 3473791) (lf 3691192343) (lf 3691192343)) (node (lf 1515685) (lf 100066161770526) (lf 1515685) (lf 1515685)) (node (lf 53331750412361) (lf 828750302298963988) (lf 53331750412361) (lf 53331750412361)) (lf 139654017663182))) (node (node (node (lf 10134560903) (lf 17114718399) (lf 10134560903) (lf 10134560903)) (node (lf 864779649745617040) (lf 13423370312) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 35738356244511) (lf 9371783759039157452854) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564368585) (lf 6494001601647080685604) (lf 14564368585) (lf 14564368585))) (node (node (lf 24740957921293) (lf 3162407) (lf 24740957921293) (lf 24740957921293)) (node (lf 128104447402121) (lf 9371810759746200797200) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681115943859833552900) (lf 139654889193596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15101206689)) (node (node (lf 88520417976457) (lf 3440987) (lf 88520417976457) (lf 88520417976457)) (node (lf 7449600039) (lf 11274616860) (lf 7449600039) (lf 7449600039)) (node (lf 59928551710789) (lf 8560081958509419560968) (lf 59928551710789) (lf 59928551710789)) (lf 7047028777)) (node (node (lf 31337759301641) (lf 954870333587488792) (lf 31337759301641) (lf 31337759301641)) (node (lf 34638307680295) (lf 9298077834343338311710) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085573265) (lf 828752502127525924) (lf 123709085573265) (lf 123709085573265)) (lf 1135041812513980628)))) (node (node (node (node (lf 1138821) (lf 1693418338862825528) (lf 1138821) (lf 1138821)) (node (lf 1946378259) (lf 819747502097350696) (lf 1946378259) (lf 1946378259)) (node (lf 35737953558553) (lf 105564391079976) (lf 35737953558553) (lf 35737953558553)) (node (lf 64327135043605) (lf 828755800662409258) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 79791760605869319544422404) (lf 3350935) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11342749829) (lf 16912769148) (lf 11342749829) (lf 11342749829)) (node (lf 106115691372703) (lf 9371810782835944980538) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810635) (lf 6789194543922755797030) (lf 1810635) (lf 1810635))) (node (node (lf 1171471) (lf 3522875) (lf 1171471) (lf 1171471)) (node (lf 837764100167843978) (lf 7084261376612771282968) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893165191) (lf 104464342736958) (lf 13893165191) (lf 13893165191)) (lf 1925283)) (node (node (lf 82814444134824463330082835) (lf 3342701) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106114751733905) (lf 1135009369000722460) (lf 106114751733905) (lf 106114751733905)) (node (lf 8117504253868195217548) (lf 8707601870102859120652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040943787))) (node (node (node (lf 1409359877) (lf 17114816755) (lf 1409359877) (lf 1409359877)) (node (lf 1279072873654468620) (lf 11543085091) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12416524441) (lf 7822239236948668891180) (lf 12416524441) (lf 12416524441)) (node (lf 974919) (lf 828760198708920370) (lf 974919) (lf 974919))) (node (node (lf 110512261243017) (lf 3227925) (lf 110512261243017) (lf 110512261243017)) (node (lf 22542605918217) (lf 1134986279256293392) (lf 22542605918217) (lf 22542605918217)) (node (lf 1441187619047669808) (lf 113262583201856) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6241820701) (lf 7674674293757002055728) (lf 6241820701) (lf 6241820701))) (node (node (lf 927828394321764490) (lf 3408201) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11068532859376786292748) (lf 7084369463003828371480) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 99135754527527676485861384) (lf 1071972721200316458) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16443580645)) (node (node (lf 10268876947) (lf 3219847) (lf 10268876947) (lf 10268876947)) (node (lf 16308953267) (lf 7379454321087469649950) (lf 16308953267) (lf 16308953267)) (node (lf 113813078204559) (lf 828750301896310798) (lf 113813078204559) (lf 113813078204559)) (lf 1135037413930598604))) (node (node (node (lf 11074183301) (lf 2072813) (lf 11074183301) (lf 11074183301)) (node (lf 8191210140627843072142) (lf 1144016570873266234) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953542829) (lf 123156845821996) (lf 12953542829) (lf 12953542829)) (node (lf 1777753) (lf 1071961175657136190) (lf 1777753) (lf 1777753))) (node (node (lf 11476770955) (lf 3359007) (lf 11476770955) (lf 11476770955)) (node (lf 57727649128457) (lf 8264961079325340647440) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115288670369) (lf 138552156323916) (lf 106115288670369) (lf 106115288670369)) (node (lf 1827023) (lf 8781587032269226901566) (lf 1827023) (lf 1827023))) (node (node (lf 10035389090457605750796) (lf 3424597) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3288653839) (lf 8265096191712208519192) (lf 3288653839) (lf 3288653839)) (node (lf 8560262142083443769480) (lf 936836692550746120) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7986798631)) (node (node (lf 10268893331) (lf 878301992559493136) (lf 10268893331) (lf 10268893331)) (node (lf 16443187349) (lf 8264979101420431556638) (lf 16443187349) (lf 16443187349)) (node (lf 44535388905489) (lf 1044923084413141012) (lf 44535388905489) (lf 44535388905489)) (lf 9224480056519836713138))) (node (node (node (lf 11208351879) (lf 17114603713) (lf 11208351879) (lf 11208351879)) (node (lf 303139) (lf 1008918479804039244) (lf 303139) (lf 303139)) (node (lf 69823350956087) (lf 105565330604086) (lf 69823350956087) (lf 69823350956087)) (node (lf 14564270233) (lf 6789167521225479897124) (lf 14564270233) (lf 14564270233))) (node (node (lf 80999653353768227677749252) (lf 3359023) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 128105521160357) (lf 116557896908816) (lf 128105521160357) (lf 128105521160357)) (node (lf 125908377215173) (lf 950352989259120652) (lf 125908377215173) (lf 125908377215173)) (lf 827459)) (node (node (lf 114909770817677) (lf 3408225) (lf 114909770817677) (lf 114909770817677)) (node (lf 11142328850567661961254) (lf 1008900880973791260) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 44535388872717) (lf 720657313635139596) (lf 44535388872717) (lf 44535388872717)) (lf 128108541542600)) (node (node (lf 10330573011789929414664) (lf 1144021517937393688) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101717107957927) (lf 123155906297886) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085524113) (lf 1044925284241702948) (lf 123709085524113) (lf 123709085524113)) (lf 974951)))) (node (node (node (node (lf 1138823) (lf 2056315) (lf 1138823) (lf 1138823)) (node (lf 2080595979) (lf 11274616867) (lf 2080595979) (lf 2080595979)) (node (lf 3825655833) (lf 109962437656616) (lf 3825655833) (lf 3825655833)) (node (lf 134704470204565) (lf 1044928582776586282) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 92918464454791) (lf 3293449) (lf 92918464454791) (lf 92918464454791)) (node (lf 6912663591) (lf 17047249022) (lf 6912663591) (lf 6912663591)) (node (lf 140200551866551) (lf 9371864826031473524794) (lf 140200551866551) (lf 140200551866551)) (node (lf 1728715) (lf 8560118003799113007142) (lf 1728715) (lf 1728715))) (node (node (lf 2080497675) (lf 3440961) (lf 2080497675) (lf 2080497675)) (node (lf 1053944578863022218) (lf 7084306412609045069848) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 40136939708425) (lf 134154579869812) (lf 40136939708425) (lf 40136939708425)) (lf 1876069)) (node (node (lf 1220629) (lf 3277173) (lf 1220629) (lf 1220629)) (node (lf 105564995911824) (lf 1135017065582231580) (lf 105564995911824) (lf 105564995911824)) (node (lf 8707854109071898083468) (lf 6789194529629104635916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1941613))) (node (node (node (lf 2483134469) (lf 16846250171) (lf 2483134469) (lf 2483134469)) (node (lf 10551960965571011592206) (lf 878307492667850806) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11584834533905444192282) (lf 7527109346167288709164) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1777875) (lf 1062947379332612146) (lf 1777875) (lf 1777875))) (node (node (lf 7379454317793297612932) (lf 3375385) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57727649128487) (lf 7084261372214724771856) (lf 57727649128487) (lf 57727649128487)) (node (lf 175926222979120) (lf 138551351017536) (lf 175926222979120) (lf 175926222979120)) (node (lf 15101305045) (lf 7674701315354766327856) (lf 15101305045) (lf 15101305045))) (node (node (lf 9346855575561) (lf 3391821) (lf 9346855575561) (lf 9346855575561)) (node (lf 97318390243469) (lf 7527109335172172431384) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595147913) (lf 720652915320127496) (lf 128106595147913) (lf 128106595147913)) (lf 15906676933)) (node (node (lf 117108257235077) (lf 3441021) (lf 117108257235077) (lf 117108257235077)) (node (lf 1515699) (lf 7527046288075924013086) (lf 1515699) (lf 1515699)) (node (lf 8191291231262545068174) (lf 1098966279539032078) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1957999))) (node (node (node (lf 1105927) (lf 14093884496544902529118) (lf 1105927) (lf 1105927)) (node (lf 123705863954585) (lf 1008913531800387648) (lf 123705863954585) (lf 123705863954585)) (node (lf 16980074669) (lf 9372080991117006307372) (lf 16980074669) (lf 16980074669)) (node (lf 5973385241) (lf 1044949473497514064) (lf 5973385241) (lf 5973385241))) (node (node (lf 13624270987) (lf 3490079) (lf 13624270987) (lf 13624270987)) (node (lf 101716168335525) (lf 8264979093723850162192) (lf 101716168335525) (lf 101716168335525)) (node (lf 1614019) (lf 138552290541646) (lf 1614019) (lf 1614019)) (lf 12986944728738600517712)) (node (node (lf 97316511015053) (lf 3359063) (lf 97316511015053) (lf 97316511015053)) (node (lf 7449485327) (lf 9298167903037351002136) (lf 7449485327) (lf 7449485327)) (node (lf 5302214667) (lf 1098966279136378888) (lf 5302214667) (lf 5302214667)) (lf 15638257863)) (node (node (lf 10671546515) (lf 13087408144) (lf 10671546515) (lf 10671546515)) (node (lf 16443023509) (lf 7527136360068471586846) (lf 16443023509) (lf 16443023509)) (node (lf 12396576851988690042896) (lf 6789194534027151147028) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8389566565))) (node (node (node (lf 7305658333200028598407) (lf 139654889996480) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1351843) (lf 1008922877850550356) (lf 1351843) (lf 1351843)) (node (lf 4228341815) (lf 9371846809433940754486) (lf 4228341815) (lf 4228341815)) (node (lf 761883) (lf 6789194542823244169252) (lf 761883) (lf 761883))) (node (node (lf 95117487743115) (lf 3277107) (lf 95117487743115) (lf 95117487743115)) (node (lf 128104984289417) (lf 139647641436176) (lf 128104984289417) (lf 128104984289417)) (node (lf 8412670172896167502018) (lf 950352989795991572) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 942147)) (node (node (lf 114910844559497) (lf 3539297) (lf 114910844559497) (lf 114910844559497)) (node (lf 4362477613) (lf 864791188308672540) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939109294114947140) (lf 792721504743063564) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 128108541313192)) (node (node (lf 84122774184073) (lf 109962102112284) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841255) (lf 94569274638376) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008921229322158224) (lf 765703206855852070) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17114783987)))) (node (node (node (node (lf 1204363) (lf 8389615675) (lf 1204363) (lf 1204363)) (node (lf 12550660251) (lf 819749701120606252) (lf 12550660251) (lf 12550660251)) (node (lf 11511056563710617518104) (lf 8265096200508301541416) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 9002984002601856041108) (lf 828759099197292592) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 84122371432581) (lf 3326221) (lf 84122371432581) (lf 84122371432581)) (node (lf 819747502366670982) (lf 6346364587667236257808) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1144019871287689398) (lf 123157785346106) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 2056347) (lf 8707655929791062081578) (lf 2056347) (lf 2056347))) (node (node (lf 87420906365063) (lf 3547567) (lf 87420906365063) (lf 87420906365063)) (node (lf 59926672416811) (lf 8264898033328603856920) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535120437257) (lf 950356289807319082) (lf 44535120437257) (lf 44535120437257)) (lf 7047258149)) (node (node (lf 15944596496389) (lf 3375481) (lf 15944596496389) (lf 15944596496389)) (node (lf 63225878470707) (lf 13825064988) (lf 63225878470707) (lf 63225878470707)) (node (lf 100948774286038799349235726) (lf 8707691942095406694412) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 13429788191944845590572))) (node (node (node (lf 4630814725) (lf 14020088513050675347548) (lf 4630814725) (lf 4630814725)) (node (lf 86441664369572064459407374) (lf 12215148598) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11585104749883086422042) (lf 105564659515436) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1777815) (lf 936849888300892216) (lf 1777815) (lf 1777815))) (node (node (lf 1006739467) (lf 3490073) (lf 1006739467) (lf 1006739467)) (node (lf 31339370061861) (lf 7379454313390888255504) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115691323553) (lf 8265096218100487585864) (lf 106115691323553) (lf 106115691323553)) (node (lf 16980353237) (lf 9003056039848619868208) (lf 16980353237) (lf 16980353237))) (node (node (lf 44531361898505) (lf 3408207) (lf 44531361898505) (lf 44531361898505)) (node (lf 11611185293) (lf 9371783742546483036184) (lf 11611185293) (lf 11611185293)) (node (lf 128106595131529) (lf 720657313366704136) (lf 128106595131529) (lf 128106595131529)) (lf 15369543845)) (node (node (lf 1237015) (lf 3359103) (lf 1237015) (lf 1237015)) (node (lf 1466517) (lf 9297933719155262193694) (lf 1466517) (lf 1466517)) (node (lf 1712209) (lf 747685509006147604) (lf 1712209) (lf 1712209)) (lf 140203773452495))) (node (node (node (lf 2617368583) (lf 115457101795695841518534718) (lf 2617368583) (lf 2617368583)) (node (lf 106113677861009) (lf 13087801408) (lf 106113677861009) (lf 106113677861009)) (node (lf 138551351525548) (lf 7822257256844736544822) (lf 138551351525548) (lf 138551351525548)) (node (lf 729161) (lf 1062977066146562152) (lf 729161) (lf 729161))) (node (node (lf 1155085) (lf 3227941) (lf 1155085) (lf 1155085)) (node (lf 97318121824393) (lf 7527136352371890192400) (lf 97318121824393) (lf 97318121824393)) (node (lf 46734412161093) (lf 139652204838996) (lf 46734412161093) (lf 46734412161093)) (lf 15101305041)) (node (node (lf 114908697059465) (lf 3490135) (lf 114908697059465) (lf 114908697059465)) (node (lf 4228210703) (lf 10603446300) (lf 4228210703) (lf 4228210703)) (node (lf 15772278987) (lf 9002749773083725561864) (lf 15772278987) (lf 15772278987)) (lf 16577781927)) (node (node (lf 12282159239) (lf 878301993096364056) (lf 12282159239) (lf 12282159239)) (node (lf 31339772796967) (lf 9371810767442782191646) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085573325) (lf 747687708834709540) (lf 123709085573325) (lf 123709085573325)) (lf 16980549875))) (node (node (node (lf 13745036271621) (lf 3162371) (lf 13745036271621) (lf 13745036271621)) (node (lf 1351717) (lf 14228676692) (lf 1351717) (lf 1351717)) (node (lf 8523341883) (lf 8265096208204882935862) (lf 8523341883) (lf 8523341883)) (node (lf 1007699) (lf 9002803831672416895012) (lf 1007699) (lf 1007699))) (node (node (lf 112709673787525) (lf 3408183) (lf 112709673787525) (lf 112709673787525)) (node (lf 8560081976655523119240) (lf 837753097467166744) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8412670172895966150788) (lf 122606687879206) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1990885)) (node (node (lf 7674638247921714299016) (lf 3342691) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4362477585) (lf 1135007169977434140) (lf 4362477585) (lf 4362477585)) (node (lf 100344827939109294114897932) (lf 882793497290637324) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7315742795)) (node (node (lf 6789122479188201341064) (lf 1597468) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7010591510958326464662) (lf 8264961092519480180776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942163) (lf 882796797167697958) (lf 942163) (lf 942163)) (lf 16577781943))))))
set_option maxRecDepth 524288 in
private def p32033 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23f64e088fca09b2684408504b9fba267a824c50312af27044ab8634a0171fdc3fd87149f4311b47d0900a9fc73f8c25a4fd38d0e3f4a48ec91f1239411e4e389439326250a822c08303e5410e23584b0a08306840f8501d8d96121c80e503f841a1b2c32d86a90db225b44e088cf207b120c76b503b81d2360a81cc42d03fd40de32d86a90db140d636287f1104611ec42c8fdf0db140ce23184b0a0631b4c24c8ede8c3b06e430e502f8c0e1a82816c7590ee5409e3699026a0571b4c247902900ca093a814c6d3091e3fb47c7821b0051407640c901d1dad409e2458edea04b1aa47e74ff79226246c4e08975119e25cc7fb82389edf180c7b750239f9e070c4bb823911b3247c46c50218d7217b43744901934a240280fc9a5117540767758fd2a0373e8411c5019936a26cc42250179226246c4e08975119e25cc11c86770db13f2e2378fcb1fa93e767ce89be9fdf3fbc46748318b5a1f12417c831105e1c5280ac01f02153f86303882f0f9d235e46b8fe10965404e3688833093221a2808c6030d7a1872807c6030c3940362748618a01707347e2500992363e9411d50078e5a1ec2802c6030c31400e4ba8972a003084c1164fff845a3ff646288b89ff708340e18f95047102ee77881f0817302e400680ba9ff30dfc2594ff78c4e1b627fac0830a513fce0d08fb18bfa3ec27f8c81f10853ece3648fb29fdf27044b64fed8da6123c7f5c1dd04953ece36c896d1382233c4df8fb29f6b1ad47da4fe9843a046c1244fb98cae17f47dc4fe79db23f962588fe392e63f864ba891a9fbf25b47eec9c1137d3f6e4cd8e529fb30eac2014fd7826e08aa7eac6c90fea11bc42c4fd38d921fd424388589fa312540ee8ede9f6b11d47da4fcf8cba1b627e6c8591f9726fc4e0891309613f26284854e9f8f26d44d94fc58d96119c10c82389f8725bc76c4fc192a625d44dd8842929b25344da892e929f26944a74fbf8d9220647cb88591f7b26cc7ddc9b513853ee630a81f11f6f25344da88b89f6b1b2440c8f97136626d446889c31f6708e431988589f6318547d7c94f134a231c1164fad90861b6477fceff13653eae0ea82029f531a1c4214fa78fa2210a7d2c97511ad23164da88c49f4711b47708fa189623e7e4678f9d9382244a7cdc1d50ffa100a7ccc46d082238ea7cbc81910853e5611688cf1382230a7c9c1d11dbd1ed636687b49f23140c2944f8f843a092a142c03f05093e3635e84e90c353e2e20d866303e53e260678f348ebf1d843af864c9e2b09e43b08f148e1f1c3c382806905453e1e4d48f8592ea22fa7c1c8f511b53e0639687709eff1cbc3b84f598e623d62199c27b019e0ccc18a4f7d82ae040a7aac7591ea9043606c86a082130424007810c9ef71cb43ac82e10ee13de6427845e87f307441fc849c9eef1d641708f489eeb035c2d7812900da19327b9c4c1072d3dc6122849c9edf1adc30e4f6d81aa0c4a7b5c2f5072d3da6269857509cd24a64b58928909b21343d94f6791ce236a7b2c2dd07253d8e28580289ec3134c30784e49ebf1df43cf4f5d817e04e40774f5b8cce19327acc5310ee53c5603a82a49337014478a488f911e266a7abc223044200a27aac06f054d21fe43f800a9ea709c41ef83a48b171e4435044ff89ae162c27f4f5189a61c9c30784e69e9f199c30e48f5935a23d2448c89111813d363ee81ab1333165c4cc4f4b89ae13fa4cbc0750c99221e4c889969103062c3e682751242249c440888711ea22c41d3841703513d2603782a2931f223c4c748e7935a239a4bfc7530ee11e2637c888f12fd16ce26c80710b661d6c28847878f0e1e243504f4783be101a7a2c7590ee13d0e0c583a291ef221c47b4f4189820e4a79fc4d700a61cfc27d48b389ae014c39f84fc911706a42cbc88b1165154613a82bb07be154400383a68b23165c3478590913b25ac44e4f3d913624964ce89249e7709dc029873f0521262e4c588df933a237a79cc72500760a2279bc79301b60c5279ac78f06251ed635b86650dd11ece3d986fd0f693cce4e088ce9e631cc43b741318d3a163a097c12f002e04c258ac4190822106c58a4f2f882a10745974f2d8fda204c795c4b51e53268c4d289168ef31de45f04f27934e3c964c989329e471b3433585ef0dd11de63b38bb08eef1de437d87769e430de461f4f1f8d9a180c332864c9e3b0adc1558d5c8a7b1b342ef85590b6d14c629e85310c993c6e3c787c4906f20dc41a87149e333b9c1288f17843a00a22a8c7490531152e2a8863b0a953c5626b86170e7613fa3c5c78d0f161a82789c66f04093c4633782069e1f25bc786c9b512993c2e35786131e1308ac783c94f1e0b26944634f038d5208ac36b8f01918a3bfe4da896e9dfb15542bc4ef78cd6178c2848ef51dee153c2af87530f853bee21781b9040918b6319862d10b13be636785090ab217742db4ef78d9a178c28485ba9deb1424779c6cd0bc616da3e4c78f062d1f1e3e487050f8d3bc646789c1116d3bbe3658219104608ec776c8591dd7235c4ba89c89dd3084c21d42098f261a820ffc2090c7e07fa773c1d704360942772c7bd02593b8e397876e8f4b1e943d487149dc31b2c1068eda9dbf087c1254edd8cc6105c4084edb88da3b5a76cc6c50ca21a8c36c4ed7839a08e2068c0cd01a21a8276ac26f0509) (ReplayFast.packedGroup 6 0x258e4bc86f892c325f437c468992ce1a224afc9690d1125764b1868892b72594344463592ba18d24acc9610c6924b64ad86349157257c31a488d92b218d2283c92d0a0d063e455818e801722340054885910a002a441c883001544b63f6908b90460864845512b8e920a661388298a253073411cc6cb047143be32e86d78d8a1b5a806c6670d7a403242ec6c910b93b763f88edc9db71b2c76d50218d9a408283fc66f21dd3e3e3698f8e9f271b4c7c94f51807a3d427aac2791ea93db613d8f6c9e9309e47a44f8984f63e2278dc75d1e351f2613d87c889ef135c27b44fd89ae13f23e7c6070f9d06563048194852309dc14842a584f20a92153c279054d0c3e13d830e8dd31b3437442a384f20a8a150c27905410a7e13c829e8c43180c310461b8c06186a30fc6030c3d158e26d856289f3135c27c44fb89ae13ea2dbc6cf0b6d144626c8510862f09ec18b431184f60c4218ac27b06290c4e13d83128b731b3c2dc45b58d9e16d22ddc6cf0b7516f636785bc90d31b4443443b584fa0ed2127c6d3049d092636982489dbf1b4c76f424b8da6092a126c6d3049925ce33589729fc3125483f47f78fee3f827bbc2791eed3cde13d8f369dcf1b4c77342518da60942893c2370d0a167a892c5090bca153a891c5590b2544868258810a23f0104058510f89361a2a30cc7670c31409636785090c993fa682788d09f9f1b4c7f449738d9a1ae42f486e8929b1ad4800493392a626ea45fc94d0a4d22ee3628fcf12e625c44ba89a5135222ec87848bd8d8a409230cc603010e198c20e910f0c6618bc0f988bd117e264c4ba8933135214ac40a84dd0fa2186288ec11b023e00a2833c6630d6a419a878c663083a021c3b390f0919f2704467903ca237074481846d98d8a1b6288cc20d2079445e20a87f11021445640f8faca2273ffc0f6509b8386426a887c6030cc610743b3910f102618c44d389a9132625d449988bf0a5607b426e81970c3544462448eeca21f198c20e80870ece07cc7c38812a21b095c101510b84ae3f42884c6cd04ae3e4a883c9a11019441636a8876a0db10940dc906ca2071b2c0e18238a2031abc0d09000a1ef2ca40d08c4aa15b30fc87b90ad10d6313a856d0ad17ed43fe23284b2a1fb065c80750f7987e2fdc20c90f6a1f3065c10150f7987e43e487b50fb8c4e438287cd06318a943de22a8c3a9e0f244c2594931934a24c2309c5fd034240047838612a1eb22ec4d28935922e12c2460c8c10a52247c49a48cd923e2332879c6af034207b47fe9000a1e3437c0f950ef83a2094c0558200a0c71b244119062a16b204c4cf89bf93821b244df88589f77208c364847b0fea2162485d07d1f76242a7d9c6a91046084c2408fb30c4e189477650838d92208c3f688132106267a042c085216943b620a90eb8fe2204a30ec6690c3941f641186c920f943a607f8028a1cf17f430950858fda208c84250e581d208ba85dd0bb096d438e35781a11f7141863659060a1c31b2c25a8913122e27044d288cf134608e486fc633102543764628914a16b42d40a88931134a229286dc76718814366281852ca1af24f445050d58d6641ea869c2611e453ec63578fb0a13f137c293507588ea1fb420c86cb0386198c84f90749113002c4b58888a153125c85450d18d520834811c6cb204518763f1861c9e6b09ec79a50cf838607c2866c55d0d4142ae20c84712155432e56380e918593b5e36584871dad40f6365903ca19319bc05581850306032c085804d00921524863c6490401254e4ba89529153247c45450c580e204b249ec9c11279430e1c28ac883eb010408141ed83ea189c0f650c1832e42f285fc8fd122542f63438675045942ee0f890b9a03e245a856c41921594036301900ca16f03a42e2814e9f1b180c7c650b58ece197c04285030b9214b2859c9772163247425b50af88d612b2856c6c5206e25cc4ba891b214542ae1bd8fe2a1530eac8494fe38d8a3f8a7a7c6030d7e1f8c7a750418cae410230ec6030d7e1872852c1d10da6094c12482070406046c85250a78da609246fc806f053d42960d79050a1470dec25b509d88324272850c0790a9d427e4e08913133e22dc25a8813059e07ca7f1cfe3206d42761bd84b491e3264c478509b903e1fb48455099834208b284bc1c3212b11c480dc6cb2035424e2128f9aa123180c30e49b39022100620089b29f3f119c0e184b11f3e3f12804c6cb06fe044480484b2a11f3f1c48a508d9046422e2408eed8d923bb2839c66320e53c160f786b301d222ec782822aa113198c35a85fd03421f6430a9087a0a620427e6c6c91f99421632d86c50d521b644b69083938226fc83e50678bfa06848335081837606cc014507f8da6077410f8250a0fb11fc42c507b81d208aa83cc5590d4141de0da8028a0eb233c4df82390d0e2162839c1f11f0e2042838c8c3045d10064da89a087ff0ffc3258400a0df232c4ba89ba9ddb3bb411c506d83aa41ae3348202a0d317f4833c7d90c293f463698fd0a0cb1ad433187d91fe5418e3f684691f99418611c905f9f3e12d282ec5ad025d416e7ce84b2a0b311942584feb8cd24042345c6930d163faa7ecc4971fb1415e23884b0a0ab02ac78850539e1a2682828c09f012a00a27dfc7ed1f7d3eb6362865b0d4e3eb247fc3e9087623fc827c9b51215)) (q (ReplayFast.packedGroup 6 0x11b40e68efb0961496e354897d1e02479a92cc0af085207547884fbd903212048778fbd10b142363f681c3041a423292bcfff03dd3f0e4628fc2a4ab1f6440852538eb20a9a81ac1c3041a40d2928d0ef249f3f1c468524d801e02ca7ebc1c3041a195c0d086af1f6e18544a589551e6623347eb8236a49721bc5e0524992ba230a8aec65322b9491e91588c281c303a4070924589c6002e495800aa487012c08152419e1a419a91fc5ad0bed48f6467896ca4773c0445e523992ca3b7288fc069223d48de3de85b4a46b136c3505233823208da918c61109ba163a917c6a30dad48b63ec917ca4573ccc8e552298c960942913c79301b60c4a912c219244711f411d5221920624047d28ed7938a3b5a90fc7ed20f91db63b5876d0e2948763c2871492c3258449484e2a393044c8e485a0a437044c0a65219822608da90bc21908fa440a90ac291001a0a8a909c92b11c91ef63df87bd0e29484639b84faa41f00a4906c21d024a0922905c8c3045948261068238a40f1444326513d839a44f28adc9b1107d15fe308915b0afd414e30890531019481640f895ca40722ac4d45201925a27128ffc4dd0b2947f64618f33127a47368e68236a3f7044411d51f98e7613da8fbc43b121f243c4de51f5a3ce47ce78086d8a3e3032c08151ef906621a28f6c079040d47ae0ea8206a3d314242da457b8d0615ea8f3c20d045947962aa895ca3c7013427c51e18e7613f28efc5032051477635186510b9a137c8ac5161a2c218528edc4fd0e6e164a8ecc06f054d475e3b390ec8eff1dfc4ae51d5815207fa8e9c63b0c9208128e8c73f1e95473e0e88206a39b18c42cf51cb88f2086489451c98d0a08da8e3c54909ba439a8e2c06905f9470e26e87d12009464e0749192a383070c10691a4a37f071c20b9040a37b126c12551bb8226264a8dcd0870c2946de02684faa36b24cc41f518ba316271a8d9c59d208e215a78cd01f1e3146c644889bca35f032c0834fb79f6e18528d6c1dd0ffa126c201517b8cc21f4431084dd0a5e45ec29451ab8dce09b28d4c0df0b29469e3fe849b10d146960888236a34724e446451a1929625547ee88cd10ae467e343822aa27b086489e519d80ca02ca8cdc94311a946662d68868a32f18cc40851958ec615328c9c6b3118a24dc11586850af11fe60248102875f1fe41d787cea3231a0c42b518f8d0e21627e9cf331fba3b5e7e98ed6a31b270c7e390eea317250c2d0518990321fb442b51878222122411e8eeb10b146162fe854f0a96140426e888d1e1a18428c1c21f04a1460602180b2a28707648a1517f81aa3cd278cc8d312823c628bed1751f0e3b728bdc631101207ca8bcc82321fb1fb442c478b8fa243f22d8c78b0b62158a875c41721d545de2ae858ea2eb071c20b81f2a2e7011c27c51718e6a1ec28b7c55b0d4145b6065810a9e3b077c78e4f098d6a06847849066a2d7070c10682369e1f3c3c30851698d521b64106916792da3ccc11b51658c6607ba8b1cfdf0db14586786896f0db1457e823859ca2bb137c873857722b724e44a85159a1ce3c348abc96f0dad22fe35584df117e439a8aac95f1391454e0eb8028a2a31fb48a7c81910b1453624c8878a297092410f849ea29303740145147936e210a8a2c7e30c41450e1d68194a2831cec27d513fa0a61842826c5590b693ee632b87d90d5a18547dc8f0d0c66413289ec82308f23bb289dc7f10cae17f43ec86ad1dba267c4d089571e1a145c30851398d0a167a89bc6a30fb21b5c7878614a26b1184128513391122582898cf83074d44be39884faa24f199c80750dfa03e259433190df208143be35a8ff0a18710d422f509b8cc606848338fb79f6e07ba81bc15b014226ba7a3c29b1e8d40d63f68819222140ae43f88aca05315542ce50178a36204a7fdc6a921dd3fde1d583fe9fe7401480781bb09f53da602884fa9107220c0784f5f8ab216da7a1c5530f2e164a441c88311353ce602180470c353cbe0ef8f2180d6193278ec1d900513c663639126810b17240424f0b83ba40a2781c1dd20553bee36290169ddf1b2c7fd49c18d5e3fca4dac6c51fed26be3698f18935b17f478549a58d8a3c0a4d1c2192135267632d90349327120477749918702430a142c72b0509261e35a8f9692fb1b1481b497b8e323d7a4bcc7231ed125d620c8f2e856b0ad478e496b86fe3c824b4c2751e85259e1378f38923f19a477d423b8d9608ea36ec6c50db90e9e13a83a6874b09d41d243a984ea0ea21d1c2750745138e26984e289cb134c27244e789a6139a141c26f05050a2613782888b3f1b1c2cf46158bfa1852308c5fd0c211b6e36286da90b31b2442c423f8d9608fa11bc6cb046d08f6365823c90b71b2442d48578d92215a42fc6c910bd169636385a48b471b1c2d1459d8d8e16722d0c6c70b410a1e1378286850309bc140490f923e243a4afc97512bd22ae4ba88aa919725d44654883933a220a457c99d115d248e4d7892291bb26bc46e4939932624e2476c99311d9229e4c988a6925b269449648eb934a23aa4b2c9a51345256e4da895a926f26d449b495d938225720c7c9c1031d24264e0890891df270447749119222261a495c9111255141e4b58506929325ac4a4489792d6225a483c991120d22c64c888b092c726b44b1487f935a21fa37cc97b0df1) (ReplayFast.packedGroup 6 0x18fc2db869d04914a4e3559268a2fb0b0c94950e58d664392804c66322f916c634785b0917f194c45f442b88e240221c4c42b07114b0e23792f4a3cf1c7c961448390aa120a875c66321d545d633191748c031aa48f3418f8c02063a283c4d50a0d3ed61068fb488731cec21c511f85be447a8abc1d122ad2d163318b44a6c3035418751bd83ba46f2142c26f050925e601c8978a2b319443519158a6b707449ad49c18cca27023fbc82308d243f21d9c3b30fed4d7e21381d525a54d762088fa2a53f235c11d45bb8b7616e4287929ea6b709548134f5b8c063d6a9accf330d96207c7e282190c5625727ecc6a10b63035c2d849b38ffa3f62299c7ed13663e5a035c06b0a6614429abc21f0da620b436086a0a6ab087c124535384a607441038fcf20a14d462aa92d4a69b4d34548534f8e0e1c043b84fc18ca23f029a6ca710f3628ca9a5c6650d6e40123e1c4db0e1a136438385e70f854d2626b84db0d7217b42c6534789ae136438387010cd617bc2a38549015a1dc299ec4d70cd206e430d51b58fb246d299dd33d14cd1f0e3e185b49ac70bac1484d598f762a5a15acd5926760ad473582c11ac5153626b84d90cde15329a2c48110b24d0e3198238888f111c3504ea39d663a8c1948e989d670c6c1918eb2a6831b4430284d9266b1ff499a533f905a1a8299ec4d709b202ac3378548a67735646b38e7b055e3a4a99cc6a31d1a48ba99bc2ed26494cd60ea864ca6670774203438985160e24181533188364a82997c11d0ac216da8dac6ad236a18524e0c6b70c35185e07380e9176d10e630b84fc886f10e43438436908f195c4e04841908219d442351378cb644da7efc8bd1fbe3eea996c6db1fde08ea811c6750d0e408a97bc13d25ed13fe026873709fd48563ac82d50e664852995c47d17811e563ca8714a65305a41c8511f82d2447a7cec4b51f3a2172993c37717ed0c5613d83150e1a00a2067c0cf061d4c96399932380960a42990c161025d4c7e3ac82a0a63b1f341d4531b85860c9c5fb53198eb20fc415053178432440a98ac73305e20114148530985ce4c22989c8e3112e0222987d30f1d954c46046930f912e238a986c2f707314ba625492e8a617120423d8bc8a5e34bc45ef4c5989023162984c75900d20a92983c75d05414c16037829ea60701a4151530180d20a7a97fc06925fb1d6415152fb80b2023297cc13725ef0164044513d8fea44f2653c659194d4bd6243847b17954bce2518402a5e311e464752ef85be01a4976c75d05454bae02d8298a5d31b44366887aa5271c7c3a1929305054b9e3a18768a5cb11d460452e3884a081a970c7a70e2948be328922e982715b460952df8eba3d22765c03705013a1e7438ecb05863ad25dac47f09122ed296ec4151865262e4c587a0a5b71d0c38f929325b120c63c2875d10614b6601b8ed4a5af19b41309020a5ab140c2e3859ea5a719b41318202a55b01040a992ac8f5f1e143d752c580ce07dc96252d18a7e1cc402384fca437171490d457f8ca615fa967c6590b8e1b5a966c19301a600a2965c06f0ff54b260ee848f04b2093a95bc669013e06dc1004fe58d523f9436c4d618f9a3d4a6adc295090a3a52042c113010935666ad82c3056e0b3c6ac4d5b9ab60b241588d609ab74adc6ad52c79aa2380c1578deea1b7436c5fb52c5808602da961c2b105054b0600680190379090612080d302514afe11286a0a017006c00e900aa1972a1c53385cd14e12dae8658b6aa57b22a44bb515784aa092a566c0ed01ce2b323fcc0d10ff13a36780822e9cff23148ab4e759cea3a3418f8e7e8f1f1e3c18852bb814a026c01452b98646374295bc2bd1ccd233e8f388cf118547660689299020508ce3ae91d8845308a433b8232a56b168433986d6a5671a9436b52b189264472957c04d255b032c08252ab930a1da2954c04f0c414a9e02780530c354a96383870d0f894a8e37e87c48ff70a9c3fd875d10d11e2e488876887d7259480f878a84e309c413a83ea8cfb23544a188d30d96044c281892d0cfa167a950c66303e11e2e3318edd0f1607c294fc56100513e363338f8ca53b05240f9529b869e381a94cc049009a186a8afc7bb0a0615548af885ea23b075c88e8f1783ae093c12681db1e2d4a5e050809700514a56065812ca5271da448888e4a523087c12651199e664462947c63f0c921532946c9711ff54a2e28781210b6d4a261948e7083af086c0eb824aa2c31a8c8b05287a426138a942c48b04994a0e4088401108d038607280e0a50325bc45e527f8b5a17d293ec041020949ee2aa85a0a4f31454308515383b6454a05dc1a10cae083405d4b458caa197c5a24b818fe21fb45c05203a406204a93bc5e717d144a633585ef0a9d41263639048a10f1f6484386108aff1aac26f857e8177073405d91289f831ab43ec8fc10c2949d609985e7025149ce3f8926291bf237c44d52718f362112645c7f10fda322a241c48308ee12145ea4b4f8cb62d3a937c1c30176440a825c85d2096204a936c901138a3eea5a7c6550cc62d3a2a0c6ab0c2914d62a085350c991d5e3ab87550c99129e36986d1094d49ae0e381f0a4d3137c873526792663e5a890c81922422162932c66312ca407c409863303e1498e32a87d90d5a46e2930c63f0495497e10986b5045d47ce32d91f2a4bb))) (q (q (ReplayFast.packedGroup 6 0x245448b88c51f8e4ffc4b2822f232e20f4a2a546392da518c776547d8cb6517aa30c20d28c151ee3569068a8f31ab42fe8ff1136226ec902923192a6154c91854778d5a3fc2a3accbb0ece306aa39c41b24dd51c60cb925aa8df10447d05391903e4e4442150f9837e43e2a36cf1d219b3d5c866546b8bbe1ba2a34c5ef0f69519e279934aa8cb11b49fe8f290961518e33b86d8a8c31ad4116545f8d4e1b62a2ec9650c49516e17a87768cfb044c32f87f108da073433e823ca813070ca0450b1a16226aaa2cc7671cc1515e3e291ee9e33070c2df8b9b172a2ab42ef80831e322e7a8cbc627232d4d9e9b3901aa8a708343588913122a4d64462945327fd5156358895d0ad62112a29c56b045d4ffe49b8fc70aee4ffc420545188e208ea2bbc6b1108a1a0c2bb544fa0de08ba8fec1130aaa47f41175367922e189c9b3544d895221d2a25c20d085551262388e4aa88f12cca22c3490879510e2388238a88312a443e543f841a50f620d9096a8773ffc99854398daa21f2a1bc467096150d632d841124b950ce205901a98b3121c62c40938316024aa18c8a7029d50be6378415181d50b665493b9181d2ffe20c841117fd4de6088848926f150ae3fe849723dd50a639b84f6a84f07542148204a84b1fc49415017925a259480b542388524752a10c6b11fe1507e32f86ab09be18444048526a0a71954829541d86ee12baa0dcf2b1021423e2338ff1211e12c2a0cc7930ac53bf62e28efca80308642338ff113623ccc9ac8553280208ea82fc37f0822073482f536792ca465a916d367108115f69ff857ca27744ec91654178cca3dbaa0ac66b0a12178c2a44f6389b23d8aa09c51b125942860f9876321413fd62e78ff4a823065c4e0540f8cca4a649eb51558aaa4552a06cf33242d470e4b28931102a470c293540b922e12d2a04c0831e33044c2818f191f153e1e7c38f8aa80f1d8c9c6518f8836198c3f68475231d34e669c86e71a6d50162f3928aa8070f2c7215401821e3bd29ffc4dd0fa24d2a10bc5e70f6908560308215042e221445881a6a7fb1fc42088810a7f71cb43b753f98822073480d53f78aaa27ca9dbc6b1276d4fd61bb8c4ea7e70dec61253f18fb2210a9f7c6b10f3612c480d89150d0e40629f6c48922a14ed640f86b127694fae1bf905ea6f73ccc7ee937aa7d3106c7cf51f7a3ee3fc29f3c7070e22200475047098e061c243b753e58e021c1c3b747578eae1dba9f1c2fb1eaa0c0a9f0c7030e1209e413b876f05f946e632a91b8a7bf032c0328128a3a3014c8e84ecd89023b329eec55513e6270a344c92d0d114f6e3f68823090242d28c7c811133e3ccc7ee918f22054f66065812890731bf437f8838a30f070c8c353d78cca3dbc8a089c089f714ec79c84faa7ab3dbc4e0873b09f646dc006800f1e7249d40bd53d3a72a32829e8c0db062d3d6e2858f5aa79f3f7487e53cd8c423b8e18182fb0eb23b8a897c539225d41a632a9068a797169c35053c98f362ca29e3c79b18a94f1631e863f08054aae31f863d080a4b8c95553c38226167a9e0c06501611c2e37e870b0fcd4ece32a866316a14c8e3f893b2866f1cf419b9322a77f37440f48d52a74b0bf49d28302a77b207c40c8ca2a2b7207c8ad92058d96481265fc6550cbe32fa9ddc5c3256541ce3f88417039a41ca9cdc7ed09124e6a91cd239136d3b5e4698ed6a72b1fb49ca51b1a36207ca9dcc7670d56137c1d852ab853600a2283c507255547168e28302a76b4edc18393b4a76f207c93851c5a38a02ca9dac90f087945e62409178a7671fb464453b1824609329d7ca3f148600a241fcfc71e1a1ac432a87d90c2220fc4f94f0f8b9a137c78786d6a75b020c8bd53ab8f3621029d4c79b1cc94e9e2aa8b4a907f159c41f53a580d20a9a9d1c7670a5d4e86183843ca73f065c949539d901214ba9cdd02310b14e6679c8200a72f100431253958386422a9c9c21908554e4684784b2a71f00340078128a71b19ac2f18fc8a0bf0444238905f04794e2e23a937f0c4e3cb287dc21908ce43ec9c1538993220e0c5fb5387a336167a757ceaf1c3d42fe25a90bf07d14df67998fdd26f94e161c184b69dbb11b40e1841b20123b744cf89ab1e66247411e813d09693af671686e71d794e0e10c846720c14e06422857b8cea15ea9bfc7ed08ea12d483089130d0e26fa9bec47526f743f434391029d5f1b9c7574ef188ce070c98b8ef11f154de67998fdd04761a1c87e513f8cc6106c4094ec18fe21fb46394ea788460a2c17d4ea189b2181432640fd972a1d9c5b340f781ee03f401443b18caa44fa0cac3b1032939d673a8ea106520c6c7534ea19d820c8c7504195839e06529bbc6370c8a080a971c27d04f21012863c63b218d1536055934f0a99153e2a785490e623d2a4f9c5fd0d56256a4f8c9f313e200a237cc1b91409024e3ed87d5075223dc37c409181220004049480f83aa4b8a312c80f0c4a205289fd13f1029481610c9204a6eb07540548429040d46d632a91b4940b10bc8ea4a0394062814014409d83a602741005373815e10bc0ff53718cd6178c374536f8f362ef29b6c6b109be421a9b5c24f049a18fc34986e8a6d31ac43ec84df1fe24d9e49986109e4f403c4e087d109ba20547938526a6cb0e0c25753638d923f744ab867f21f94bd62f386e90c76) (ReplayFast.packedGroup 6 0x1547d18c869f5712a47d5887500aa42a46504fab9e3212a47d5847110ea083402a84971c76108c866906103862d62866c37b184d431e2f687b4a11f258c4ca50698d6603b41174fab80aa328278cc055174d3af6444843d086e23e45fec825074d2e1e8548b8e9707119c7f24aab8d5a1f647f8488ba6ce12c240ac18b11151d963b291328f9f0dfc0a8467d88e243421d8c7e509e6188210ac7e10f9d02162ac85e10b250156254887d010a015440a866d03c20ec410a867d16ea1f643568ff1211e26c44dd840b1e66254c7e290f920d119f63ec86ad0cda27c40cb9069129e26dc7f88b8c8763021440a83b10cfa51bc5be467d9d7a205433686b90dd2177c2df897300aa02141d88bfd16ea2e1c555867d17053af60428ebd102a02141d88f190432119ca378b790cda1adc0dc89c1201e1cec27d820103fe06fca194f1980aa02145c64bfd97fa3af63da8ba097fb17bc75e946f17124b5c5fe4ebda5ae3af21d8d06d1741021602a86b526ba083440a866d010a1ae496b86e90bbe0ec432a87d91f62065c4f88ad118c64e1c63e43b18cda1ae437485df25ae1ad49ae820d076232045688c6318fa06e4808846702261f4492743b1a0da0ec2042c20d102a19b404286550fb23ec40cb89f10caa1f641068fb1032e4d7478c93730d6a4d746318c010832423a78cc65518ea318c9b48c7a810b4d7440a80852276320275ec5ef19022ff633686b703724f5c8078f391e31021640a866d20da27c40cb9461118a24541d8906d01090ec664d939315dd02169ba8c9b18421064a1b4055902a078402a8085042a12a41d88874842b1f6435686550bfa1b2c3f8841108da07349fe908724c6267c269803d1e6623f44ab8edb047a09c410a43b1902a42a45be408580aa1f6432a8815095208349ae8fb1032e0ec443a88330cda1ae437485df0b7e4b5c4b989f10fb24ba42298bfd26ee080c0ff81cf03a602140528991947e290c86693ae810b300463e8c7515a226440424bfd895210bc1e583991d7a2b364c8938915890ec640a8055041a4d743ec93ff0cda19547d8819713e22b347d5860b27fe19b44f88a05076207fc055809f09f2114c63d89f71c86394c20c84df17f927de3cd8c32876328143ec86ad0cda102c4fb80ab218e152489484dd0ec60ec2566c7d927fe19b432a8fb1032e27c456681ff27523eae22981091f554ea633689f102d64ea29ffc4530f654ea62298fab986631ec3cd80ed1b052b36336819713e210bc4fb85ef0796114c0848d87159a2daa4fbc7770796398422994750f664ea486d49f1884a3eaa02ac05517420154a0045819e4a232202ac8150cda4ba425486030f6a1adc0dc93ff0bd221d499e89c1106613d42c285810d42500c11082230372403c3e8906d0796080c0e9805513e227dc208865f28c9500e11082230372270427a866d0d6e403c836935d0796080c0e993aea80312a443a935d102a42a464053ff902a44ee0dc87b50d6e19b44e0900f0e7613ec78cc3cb03fd222e44588f8968b0dcc0c0493590aa21d241ec8552899205641e84a910ea2054a0093ff28022c1a40ad40112e624d45a28815160d3b7611e84b5021e0dcc0c1481583861b2c89d88151e321f645568edd16f93c660e1841b27d62bba40ac6cb038644ec35c89730aca3c645d086e90fb218fc7c38814a27725cc810863f172a2e843ec88151f0e44ec5be4f87884626ca40acb95083603f45b38815010e3e1aa00c935041a500ca00841b1f3e419464d5401a80624d4a2c8973168a1ad410686b9154a2d44a2a87d90bbe5002a2cc6b9126a25cc5a294030bda515635a8b3b16a2207c3ec94791086037c4dd88cb24bd500ea1f9402a8a742e425b5403a806514aa04c0e7045d500e9ae893512e64084599863f1366108c1e58777168e2d4459087d928b124d64b985650f6a17b4a018f192806106c7cf86630f6a177c2f685bf0cca1ae44b992e928aa065c7b79481126a3264648940915b152069ae8ad118ea502463e4935879624d2a01cb070f6a17b4a29540196962cec9c3c11308ce493e7f8924f047524d641986030ffa26cc24b83ab23de077c1ff82791e36112c229869d23b20154380870d09ae1ec42ca405584463d5c84084f51e72015241ed44d126a20f45cd4935a70e20f449a93ff88364ece7cf8b8c926b4e1c41e8934a6b301bc0944935926a106c5d087d908a62dc43d9879b26b124d69d986b70cca2df40e1841b08da0fac49a52a789e23ce494c8055a54e01529e4c37b16cd4ece24b87fd23de1edc0e1841b27664fac55653b38f6a16fc2f385ef173e2e548ef893f27fe1e6c9d3c45316e14e1e583883d841a50f441e8b4891af235c11c5359a806399241ed3c9083620f435a935d16a24ecc59987d9270e2ceca10936913622d1c9ac9401274d4f269e49097841a425a8efc5c123bd514e106842b15494f2641e86b526ba2d4459987d9211e2cec9c3c49708e24f2241ec83d270e106c5a45387907a083484b8b48907b20f420d93870f6a16fc9ae820d08e2520459d94530966520e1bf8aa4a9034f2424b842b15414f2622993c8a8ff15548d18578a70f20f420d84710f6a17bc2f385bf041a2d2c5a385550a0604649c3823aa7931ecc9e48e4c907b1ed42df8471107951568678ffd28c120f635a820d0d96406c258862b1226)) (q (ReplayFast.packedGroup 6 0x7fc30e81bf032e31fc7e286af1f292dee9ae8467043219bc80d84b1037e245448b8201118a25940cb9001232e1abc35987d118fe403463c4b7988ce08649fc8b7a89c319bc055880f09c11f5648a88c5217913865c5935d18c10f0e8c2857b0a320f0c270865b0c3a1f54205841120aa06fc7e28f3312da25f45baced916f11f565c1925d08ce08645bc86a30a8113869b4857a878714642bd93690cb619bc055861d078613842f58b7512da25bc4bb8f331e1a247462f86a30faa102c82a81ff0c92065c8e347d589c217ac23887d5039a3b725bac97d1db22e223eacb75041a1aa42a0c9b5096113865c2937318b90f0e28c857b26d219bc0559377032e0f0c208925b16e90f0e9b4861d0cb61a9436c896d1e66317c4b78f0d032e439c27084dd0a821f6c3ea897112ca02ac0f0813527060aa421790551a964a3c04887631126225440988f511ba1fc41d282871c5e0f0c6f353838cb61a9436c8977123a25c44b2896d11fa3ccc9b48471096a318c0e687f11dc20fb440982b716c54dde32d86a50db225b47998201037e4ddc11c820d17194dde2368c6298bf2e247708c5ea6e73b849b6cfef12f94da6055866f101d4d9e0df912ca30b4614661857b08322e5492d8197140a305a8c2cc911986196c5c18b948af715ec28c86bb1e462d1c28c841b0cc615ec35d8f2308e22e54106926f032e06846608e498fc6505a2f2c7d1282d15ee2f28b550a32179420d86630af611c45d2820d24de065c0d08f4f19b52c067cf8c9e8bcb48f48c2857b0a322c044b6896f12ee3ccc462891d16760864233823b021e119c10c8b070d520464259822f16960dcc06f85e503012c0e4338e489603196c4be8ed90db22c0c35287e3201a2c028c2d185247b115428c518588363e7c23890d1171915ee661857b168d414e4d9887a8af719f45ca451980aa32dc28c857b25ae21f2793c40b102535ae32d923d28bd14ae244823a8a3301546558f2710fa015436586b10af614ac9b985fd0fb219548c2937709be31bc30881cd0fe2252c9b6905312ae102ca1785030a3614640548c07195e13e42f38d6aa30b1f643588c6f015617bc32a85fd0cda1b2c0e687f1230a4da43b19366a6ef015465449518e621dc2295c87d0af619b4358805503aa4dd49bb85130cbe4dcc3ec84df181e50b43088767081625441038f2500f214aa9bbc87d0af601543368ca90156203a9b9cf2700aa32ca9b4c0ab10222034205876320aa1924894452b8cbe414c317852a8af715ec02a8b409e4f21f43da85ef00aa3c9c32f8ca89e4f01542bd887d16821ed42f385ef0b7e1adc33286f903724f5c79c81ff081632a435b8665195e303c28187671e4d4d9e829899f09ba255c2808548a5d3037c11852698e6e1cd48025255a07a31ba658ccb1021e14f22bdc0550af632da8d1c049037916064a288d9046d15ee02a887d234608342bd90210cca16022bdd1a3041a01542bd8581a0ca32ca2bdc0551956468c106887d0f6a16fc2bd8c3f0b023dbe2298c8c8b031ed42f78ca90bce32bc281820d0b7e198c0e192550b0243bc4d88f332465160633287d110123dbc9a5819709ba25342c08526a4ab083465587b50b7e15ec61f86650d6e17bc6548619181e0e2c331823524aa065c9ea5255929a3ff4867524f8e6e1ec28d1c055172515ee076879b245a41a48d1857aa45b1ad491651118fda4442916c79b20d241bc4224f5f8bc23d7a901c767181d479e66191e38ece30928edc7050f61475e64885c71931437666085c719a52e7638182770e262e72866c79709ba48b27d1c9bb200651f264ec4f50b1d20863f083ae8a0b3fa421e40938d5619542fe81cd0fe21b2c3b393b917464f6c901899f1342141447e8fdd1e1a0fa487e92691042024a478c06500510db646888d5209e23c421b836d07360a4c2024c2b8caa4952611c65508031ab43ec93fd08023fc25d1c65f23ad2e763f383d8972f12cc86e822e970f08d42528e3a96d300c41434139827208ba49acba3172e137c5ce41958442065202ac4a9126a0152557c4a910ed0156557805516d210446434b69955e2e1c233821900aa406c0e68c8695e3476c2c74aaf985610645c384670432510402a8c9d0cda41b44f8880f032e3e8c5b480a908ce08642598915118a2abc11686af08562bc2557c42b155d2da66118b691f571abc11690dd09653e8e336880f219a02a4670c37f15e93276615841b00aa2d62615cb8708ce510402a8c2b193a19b483689f119c22eac0cb86af20023c6686e84b0993b3e7c5ae4c2b87b62e1c2338219288212a4615866d084a07544f8880f1c76065c4338e45193a43ec9c184b51c3e072c48a88c51e320aa405482df05d60e546fe8de70632479c7b3912a9e3312a41cb92d720aa51d407e86b304593276233821900aa2e9c2588913122a242446290bd069610f2615cb8700aa3e7c5ac4b8780aa3c642088b87190d301e05281b503fd2e1e78c841b0832102ca208055170e08346038c2b16ba19b49ba842b15f1301e10680550ffa2d64336906d03aa42a44f8880f268232749718c07032e06d40d780790152026c32a86af00522b6c088847106fe08ec46888d5118a3c34453822b21aa439c0a880df192a13742df86b922ed2e1e5848b8717553c6678c8fab1f4544ee2c291e2a1f311b40e690609f47) (ReplayFast.packedGroup 6 0x31ae0cb8600980f024c76b92d71f2914be2178c06812b203c4f8809f012a06bc014855d01f22bc2049c3c3195614bc28c86bb1dae19b437485e707863e644358ec118d6197c7938cb3197231bc52e8a59195e121c0e6850301264d8c607894b273e28127cccc6b1e4e3b5c1e185190a5e1aec33686e926ea16fc2f38cb3181e32bc4f887670a0622fe0cb88be98d70f0c28c852f0d7631aa793c5190c3a3b5a635cf2319512fee324854f00a215225c1c6d912da3ccc92a4093882a024a297c3c3196a3e5432f8681041a1aa436c896d1e6640f434086a91f2a197c36c8971126225942898ed70a3218741e18f9918da31ac8ee84df0b9a065c5028bfb0ece14bc5c180790c5e3c9c0ff4f998d021aa47ca865f0db225c449885191dae18741e18f9900f202a465585cd0cbe32cc60784df27453e6676b8425078632ac76b81ff032e146430e83c323ba32ca7cac68107863e5465a86a90cb61b644b68f331dae02ac337880f041a0f0c92a4f8b839e06bc1004b4590d62d12778c1a10c293b5e1e18b411de2146422a8f8b03860f0c76b4f95878632a27c5c86b0a313bc61e18ef116813bee068810a9de31a041e18cb5247a0f0c868847d19193b7680786210cce3cfa76bccb9225a3232757c4f50c4131fe827843c98d3171c6574b8398d2427c6364b4599724e5464647d5882e2fea340c3c3172519f60188725050d15ee7e687d509610f0e5c183c30d0215ec33e80a9085e31fc50281970a321874106865f24b62d1464292d718f632043598faf25252d1611a8455085e2d1263fc65f0d9607343f884111dc2352c686901711a52e0e33e851910d615ec50281970c3a1a0492d8471170608342598915118a08b43578cda970721ac4c9c45d27e919f6340851918fe19f420d847116b6083472587ed132519f628c8b8318fe1a041e184710cfa2d6c8318e4b88aa2cea33ec20d0cbe19f493781970342392466f49938fee208c4c989c31396413c48e944698ff14644358b8397061a04106943d16a92e0e340897d12ee247428c8b83083611c42598c5d88ba317a5c1c97d12ee247482b46818af60f0c28c8b830d02317432f8ba517521aec96b866d0fda11d45cd93750dd22df42f381cd173e140c9b1894b0c3a28149cf8ba098f303dc0bd46818af62e0c340840b23aa065c20886d5078614645be861d26ea2e8431d8ed923ba25b45cd8f3310f642a45c68471043208ec08781191ebe2e7a340c6d50af62e0c05483c30cbe146430e842f140a2e846a581971db21a8c43d896d12de25c47998f0d12ca439c29188130c661fc47e28b7d21522e3221cc051087119f60e1865f0d961fb423a937d14da267c45b86810d0e19f44094c77865a38a262fc37716512e0e28c8b8308362c1a62ec86b17492e0e22a8b8297170ddc5b84b83a7662c1a5a2d3750c7a07548ea83bf25e52bee39f84fc8cfb3e2c87e851b240115ee91e83c30a261ddc57d867d0af6146411a8b45171631745c18c771c96317c0ea84a098ef144c6028c29184a18743fb912d0d764b5c33686e91842270c4e2863128ea16fc7868931283d317e20585130eee21ec35d866d0dd2081c0bb816b1c4e36044278e5f065611748564c5d90d630925c5cc2510d630148318c289707119c9724b45878619f457d8b830af6146430e8b451715316e36a887a968b1aa44be896f118a25dc48e896d1e66083462d823b021e2d142f081191839316e2338c04971725f44b8893112de3c344b68f33041a11c411c863118422e1460d4b8395f60f0c33e865f170630125c3c61b2282403a5a2c22f0966037c5a24b858b9a507a5bad0a910f52bee5b3867d8cfa083420c83c30ece197c57d467d878619f420c876717524f249c54b018fda42d233ec41907861d9c32f8b010cf929ae36081010f5a021233ec57b0a320f0c33e841910d6197c30e90a916ea2e9233ec41907861d9c535457b8cfa2c841e1865f0ece10642bd8b01841a2bee238837b21c119f61e1867d15f62c041068a6d18512c065b38afb8786146433e9075010e3bc422a8ca294db106c0e1865f0d961fb49be84751dda267c45b91030cfe204c7c5941311a519f628c886b0a3220a457d867d08162c544d984970ffa0eac0ef886925da0ffa33ecafb0786144c3bb867d23c6390453684328cfb15ec580867d16412c062bd897d12e225944b68f330786083432f8767102618cca214afb95f6106420d8b2095f715ec1e18afb16022d5257dc65f170642ac6024a6d892e51222bdc51908aa0f0c289857b01fa29ae9e490fb171915ee20c841b15f50f0e28c857b078619b443586bb1e462e1405493751716316c416820d0d9a10bc6038195040e19140e98a6b08ea2e1c2088c7494d729b45358c771eae00a420890f90d4203441b98b7a98b708d4250842f040e3e640df8c5b225a31da5c5c3c30a321aec7918b94970b0f0c28c86bb0af63c8c5c58c1708321aec7918c170d7619b43748f2310d616fc3368b85101e10940bb837b1d5d2e1666384750fda33045c28c749717146430e857a970b19545c24195835e06525c2c1cd1dae48849bf896507da0adc8764b7b81ae05ea1e1c51908aa0f0a5bac471279212d448d8efb200607345ba4b798cde06dc95344e184fa09e420443c38af646141e184e1043202ac28c936916f24d745bd840b20aa)))) (q (q (q (ReplayFast.packedGroup 6 0xfd41e38ddf0076191c70387250986062c13a840b0f9a1dd446d88e111ca23d4458941f07520f6c21981e1034e50b4109860f1bfe1cc43be8cfd19fe1ddc3b885310e8207443c48a0b21f229723bac3c71bbe1d56261896706320e4a323c7531c010276a008df9013a1ccc7a242a59e2a0a94039864c813b370c6f18df90eb20fd4a0086470eaa0a94219809d0eed1d563ac8d071a0a0f6c1f983ef1eb2387471187551efe38b23aac72b031600ec30787cd283e23e447d88f51252223c46d8f5109ca1f7414485130f361dd43968e288c8f50046fc875908420a821fad4010eaa191c1fa82a08c8f50046df8df9113e350c01787551f023814323863d0eee1dc428987170e661cc43978ddf1bfe1524704860f09ca24a4471896706320cb46b9817109860e62700cf811c0a1ddc3b885130e2e1ccc398872f1bbe37fc704860f09ca24a44718967288e0c641968df71f1235ca44fd4010eaa37e46df914b1bfe00f4a248755229637fc7c08e05026a05740b481771b4e35cc70080bf0ade1c8c3bb87710a261ccc2718ddf12560cb444f80f0a89313441cb540185ea0b946fc514b8a7e5002252d14b09494a6ea248e2b253636d2a24d44906ae0da46fc54499b560d446d354478646259aa21cd6f133235e2560c575158150f619d8398a86f040c0668248a867005c00780b4a85f005c00780b0a85b062c0d4541f8f9a0e9aa09c72900760a1aa01c71f050d4e661ef93989d9f0ab41434e4f9d9e1b9c727525583ba495434f8250a4d7103c93554018e621dd2822c66120894ffe0329294a6a70744103935327b7057c10d8248a39b24f4799820d0a3145de35994172696065c26e947f04513d8e2f391cc96f3074c129811f049106c6055866f0d7a13a47c685eb16f215240d88f6301f245da9eac1ff09f61ed28dbc33f264926660c5860f0f9a06a44cc87dca07b06a481e84e6834f062c0d3473b8e7646da9e8c019003e04b29dcc1930449459e10691670db5333635986b519994ece3438844a75306e40ff53a38cb645a2996c20d265940e612f80ab20714bd612d8f22a57b4af40a74fa79f4e505a979d2f325e94c9e1bd9326a733239c47a92eb0de60e9a966c2070406019402192cc836f19a40db9398a73f219c715538b81fe061211fc219039a11e411f53898d6203a473f925ea70f0164016813701194e0e38c87490a4a1da206ac0d5062d4dfe8409416a6fb0194059800f02594dee1e883c905f91fee3fd92cb03b609423bdc0bd0ef60c4a9bbc6610c62079c29650918cd24242953c667254d26fe40c8475041a235c2598633137d4da68548266a32324f47ee9190a68b198c20d8810a6871ad44628fc7129a16e47f845e5918626c44a690ef0b73065c2f2450f8b6a16e42878128856f39dc74182b71cd14bd66f18de7059a37ba979d2f305860afc72052f39c4e0b1c70f52ed9bea36f43078deaa40f1d7c90352e58fea0fb23c8c79106211a9635285d10db54ad636386a523c9435e82d87f6a16f15542e281150b42435c85b529384ae07448a5924ea51f12a4049525d88ca3f9292ac7fd10d146462d185a10c5e46428e6c123239a096c34786930b6e19241245185884e41527cec85d208e1692311c7bb08e60dfc7ce45818b96188c4b691850b0108f611e823b0c6218cc34286870b4a411c42f524f83a2095c127523d805a1c642ba92358a46138a911c4cb1c3d4296852821b26a548860d0926e9fdf472c7f7947c933b1aa44ce52018fb244528fac06905be0a8a8f1c6a90db14766084903a9e4f077c20146738432119c11d4623927a3ccc79341fb91aa07ec4a186230b45160636d86dd0ce616028a1c6a70db543ee87d896d2285473612d92f48b631a742d84cbf8cb632fa329c65325250276337809c8f271e4c9e843eb882e0faa8e4c60323b1457e2e0915e9f6f195c7db51c7a49e163a8cdc2191fba3ccc4119344a287044c2e591430dba19dc33986230476466c9e145818c4e16028c2c6770db5160608985810b41301e08985cb22861b6c230896d10d23ccc49e87b7180d450e2e586db21f625b24dfc9bf1225216e7998fdd10b621743439342a283136c26b8594881b103425a512d823231f2634cc691951440e040841303e543ee49e8f33022608f411d8631227143861bf8ad0a047408c0e1865b0fda4deca315017885e405a86cc47121391ea63d487bca16b181491a50ab86ee12ca83cd0791951427e2ca85910ab217da83cc5d315c52b86572861d15c141d62ac85b89dff3bfc422503d9162249a817c3831865406e2e58c7c870b0e0c1c28bf6a02f02bc7894fcd882e31c27d7c6cf20f13e6627a861a9f2b174c9d68fac980f301c2e591c89e4f044c8e48c078c62168a04ac219012917762ac85dd23d12e0e03c94268d031c5441b902e8a33155408991cc83f72354799894312da4ad204ac1112445024e76b809325ae0f0c65a8095180e197c1e18681041a1aa45c140959dae024c96b83c3196a3b5c79380a900f210940ea85190c3a301c32f851301261b0496b83c30d021aa436c8971126221ec3fe92e31f2a02542df85e10cbe303c657876721b1025604f8af109b61a742ae809520a207ec8a14f958d521b644b788c5041a037c1174f279dae024c96b83c3196a1a0476b842503fe065c603865f0d5247d263fcc7f1385) (ReplayFast.packedGroup 6 0x25f44b78977118a24741179001032e496c5688253140a300420c90a2a4b72df48fec0e708ba30ca8f1cd5f0952450e41d887c9abf04740e88b7d0cda095c4359031190e318c35a82131abe2b448a186e90d261ae41258c7b08c203a48708b96a2872df412b866d03a21b7c81589bb137a232c48e894d032e080c2059320a0572df40e790ee9abf4b5c63d811d1ec631f42aa86c703a2095c5be903118c6084c4358c870d6a31ac6409469256e06e49eb4c6b903e17f43ec895f137651da441cb7d1362179487787d9190106c64358c86823b04745e381b1110631ba5c2c20d01d217148fe488396fa512c568411d978e06c4637811d190a09841c6c86b00a906c608e886f190904765e3811d2816220ca3e81b112da3ccc1c68ad1012a10aa1c6c42d04be40e450281ff18ea300498087770ece39047308e030fb20acc1568c811c4e37bc334861f071a3cea441c7d1222a10ae2268c62839f1f443ec9091190106c65be947d12de2314635411d978e50046378b7d178e1aa41068a41147a0474643847112fa25b44da8f33213a18749048c01190206fc80b8c75041a25f44b68f330476045c90481cb039218c48fd8971126225bc78688c50d5226d492d84b1096608bc0d28b8506ee220a08ecc6f178e04742388c6f16fa3b644b68f3312ee2474354820d12de231411781b115a208b40ce81a503c2290451e8fe70966482411d840b06e606fc0e580bf10fe236c449837b06ee30040448c331d9602a480b828b0fb23b8c6af41b1a8962df208ecc6f16fa2f1c106811d08562b4208ec471190219a45be86a9041a28fc4da84b10966102c1b9902b11a23ccc462896d045e478c8a180df0cb216fc63a81b1015631ec8e9820502fe170c2a481d3039e31f4278811d275d40ae5be86a9041a07845208a3d241208ec31381c90396517c4b788c5045a08bc01a80bf205606a2a05c86d190d5006a388b7ca797115463153b3815208128fdc47123f54cd60a184b6a643438425b478d8f1a158a98fd01f28153fa67f48d16a5b303ac6c144ed8d3a1a4c2f584ed01fe163a964c96f118a400295ac47f0f76208c42f4e959d023a541558eaaa567161495752858b5a1f1a4b0c1d112c148d613e827907fd48a638e9234a3ef002400283df074e1bcc14c51db8fda2172825c4730f761fb48254f11885e02bc78851b388ca42aa87cc197282d3f2e10690f8937310447e5493b927624e446689b91f533ea4117402180360084096518b84fa09ec22551718eee0bd417b81fea2df01545de516380aa2ec28a5c0551571035e06b812ca0eb1b4499a50438ffa1932790c1d31e41408e432864c9eff3dfc6f14e6d864a39b27c0c6fb23b53dfe70583211aed3dee385917096d31ca45b44ab180aa2ac27b3c7bb188d3d6612393ca97070dfc1068111253d052e07490d50296065c5c14f358ab24134287864104463eba78ac5fd2202256646689589dd319b413093749c7305b40ab82489c6f048c9644e338fb243bc718c93328f5381e08486c101a13816129911a9c0309149904dff80624bac7b38ed49bf71c9419692d89bd309749424dcd83a2095c9aa4dcb8f7604548c588569b7f1e6c6254dad8d7251aa6a9d3b320d1352624490229a7f11f490b8fe91a31242e23f890b1a2d346610993a09a2f207c9d04d0b903e3ba2684cf331212341ea22867291af083446b4cff8822410a67ec8190f2933d68b7871499e7177c83a4a5d9fb221a24b0c2570cda258492745ab84ae19b40ee86cd0ffa126c8de910f249e3e3c34d86e90c9a16ac8624a0b80ea0a8a4b0d2cd0495227e2089032911f207c8fb485b8cb6458c3fb41f1838e105c0f84795881e3f2a3bad22910d11dc63dd91b28eab11d442d8f068c8f400c4be45d79e722e1a2cdc6b71e724f5a1fac5c325664ad44b643f389a6258219dc8670f8d0cc63ac8f4884eb181430386970d321e520d3c73109f902762b6851f09c5021ea0083f5013a0f1c04381a70676166c3ac82a104ea3ddc3ac83ef07e6342c6f28dad06623d6401d87251c6638c42b682a3002e01a46a4851f027e138c494892511c6251c4b3944702160c647068f351c71166e1db8dfa8677166c19d42758eb209d4684459b8eb23dec71b827587de0a820d3cdc51b7e0fbc98f4087a8020fd404e83c7010e36f46df81a71ef637420d3ccf319ea1d643238725054601a469f803106623d646e68dcb0a3e15b4271892911c61dd41444087a8020fd404e83c7034e09d404345359b4a37a41af8de084eb1d647bf410b8b36175a043c0871eee1d640c582750216345c6fa8db71a32191c7ac803b0e4a395426983311cba15b497f8d5700b2147c2718921125223d443f88e3017a031c4b38e1b06320c3c150843507b625a2198c5350eed042e0438f770eb2062c39082a105464c641ed83f3001a005c034941f11f223d449488db0eaa042c4b3831906261bf43b8410b99f633e46a08f59005e4bb46f584e712f215946b8833102151d563aa94471b4a0d7c6f447558eaa37823bac3190e2f130c1c946478c7e0fcc152453182e20422043cf450eb21c5c398872f0e5a394c7328df10c1e00f40c582a105460f6c034941f1aa623e447a89290b2e236c272942d010e504a0d3d401013a069c19dce0506761cb47c08705109e1ec20d3c1a7079638220d3d401013a)) (q (ReplayFast.packedGroup 6 0x2df45688a3f148614f409382288a7b1f449a584dd02a22b4451f8a430a7a049e7c88c7d024a049c9bf453d8fa22b445be80e918f6403463a9417032e029c59988c118c62534643887118de106c29e48c195a22df40738c331182113c63748c195a21f440538b3316fa03a463d900d18ea020c460453d95a2029c59980830a7923063e89417032e029c599841b0a7b07b40d8d01f122e4c820a8c7d116fa029c5998ad1147e290c0a890772696505c26e81970cc606c4631821f1bd231bc20d8ef7045203a463d900d0a7a31d463e80830b92140c46081ec9feb505c0cb8b7d15a2478c1144ef7814e2ccc0d88c63043e37a4637841b282e065c9a584dd118e3e4480f8c7d266207b40df80790106460c63a84991ded06c69a5941700a2029c5998ff518de106c8318c890362029c599841b16fa084ca0b81972696137435a894d2226231c7c880790106499463e940718e93fd651f8a4304ba21bc4388f171912321c23088828a03029c59985010a1231d43308ff48a7b1adc301946719e63ebc29e875b106d3e464648939118e24c40538b3316fa453c63d900d18ea198404185c91f21453e35980e91df9428e3ec8c86a0ef0544640842b18de1f6464380a71666357e20d886b1912418c9e5442b8fb221c4643415195a232140a88c8108562b446428d5f107e318c5be80a716660684354865d0dae25c480f8c6f04da4d540df93308857357c640842b107f2df40538b3303421aa432e92c90dad05466428ad11abe2df40538b330d52197436b8971203e24c43e8815118c620fc46a8c7b201a40be63a80831f4b45ec0cb81ed03de20249bb48d596fa029c59986a90cba1b5c4b788c50426439241fc0a7166619745be86bf0d7a321c9c48c7a82a30544637848b043e133412641cf98f6403463a4151990a2b446af8b7d014e2ccc354865d0dae25dc48e8971203e24c44b788c5095209b40a88c63043e09348708461014e2ccc20d84b482a31f445be80a71666084c80090e5032e31ec80686bd275a31d2053c1cf014e32243648b7d107e3e94642815118c6084c41188d525ae179c63d8c7d0aaa40bc30e8c8113e6270c3fb502f814e51340e748d5839e054463180a7191211a47d28c8511aa321c441d1511fba220a46ac1cf15a2054463180a7191211a486b845d205d05460e7815121c2073c46a8bc71f4a3214815c261251d23560a88fa5190a19b40e78a3f14860dec8708c01085e42920a8c1951f4a3214336883f147e290c0a8826111aa2f1c0e88dcd1f9e1efc08f907704012356130902a82a33e94642883f039e029c6448ad102a22f1c23a811116fa08342df823b11aa23644a188a71396053c0748c7b0bd2177c63a8c7d0a064f0c34190fc82a3073c56881951f4a3214336883f0b7e12a40538c8903a2095c6e6810f250a428c0a88c7ca1473e94642825703a2073c5be8ad10cda20fc2548a3f1486177c092812718f600a407481b50a5e08041cb92ad1aed05463dd91911c5622841cb8151085e47b2815d28f039d3e9605381cf0daa2e0a6afcd5f0ba631d241fc1cf107e029c5c1c4a910f520fe0e784a9014e19b441f8ad104c215fa41fc83f04ae2f1c5be80a71912073c23a8b8290c7083423a822f11863ccc7ee92090c66453a41fc1cf0cda12a4053857f8dd2146635d8874839f31bc7d18c850cda098c8158ad10a3231d40e786e90d7231ec2e7857e839f3e8c64285bf0afe31ec35c85df18de21c464381cf014e32246378fa3190a21c4643881910c62df441f846121fa270c4e48fc71f4a43bc631935b178e44b411d483f907e029c9918c8918de3e8c6428871190e2df451f8a4312c22f1c7de842a8aff146463a8c6f1f4632144388c8720562b445be856501d2428c64087d90afe11644fb483f885a31ba28ccc6f085a31bc7d18c8504c625cc63d80a7191221c4643902b15a2206433688630d9228fc521925b0dd21ed43478c81107e234449f89c321fa462423087b712c247a45e38c7d0b8a146292dcc6f1f463214131897318f6029c9918c8910e2321c8158ad1103216fc2f191fd98fa15546e550b3a5ae428e131866d085a06e42cd81fea05731bc22c8fa3190a4b5c63d80a7191231bc4388c871032218c5be922d18653e8e36a8c6f014e116c4394ef9822214aa6afc5d120363be463d486396fa08341098bc726b6318a340c19721a9196683e8c62823b208c83e847f1386413c68c40a7823a07440538c6f04aa4d6c249886d10de092c6318c87190a1a4c7d1902a89d725f420c90b2814f2df46af8c850d52047451f8a43014e16fc36d896f118a13ac56882531c0a318c800819720fe31d432c87bf0d0207fa3dfc1d104a63f3c9ed90508d03102c92e44eb8d022df46af8c850d5213ac63180a70b7e1b6c4b788c5042647f411746819abe5102275c13521c204740e884992306043c5be8d5f190a1aa405385bf09524adc0738c3308ae21f2053cb7d1abe321435490a318c6029c08e81d10932460c0878e0515a2496c87092b6814f04747028ad103a212648c1821f147e290c2e9901b18ea049409380a70ba231ea053c5090cde1b442ac85dd1dca218c3df90250d1a1824340802909d6029c2a452b7a57a1b6a92dc11d2146318c7028d5f095221f456891e396fa039c22b8c32a1472df46af8c850d52047410991e3190e) (ReplayFast.packedGroup 6 0x65c03c8c8713823e349c686b51276137463d8efd18f907be0408c6f024e01ec5be80a7166622e444888c51f8e26ac9a2932310d606c664386b51f5104960408c6f014e2ccc20d8b7d15a203a463d81ef036204920f7cad116fa03a463d808118de029c599841b024e01ec03c8083028631d425b85e9122e259431291970ec6438c2a584e9190104960408c6f014e2ccc20d8663024e01ec5be81ed03e6065c0d08631232e32044d38f8d13823c9463a84dd0a510206093808118c621bc4388c89190e11fc4414081841e049c5be8ad1014e2ccc03d8125178e3f5c64081c30456020410888d111a63f1c80f81ef032e392464386b51f2e21bc644408196fa2b440538b3300f63f5c64086b70cca180c3668a3f148601e4041808118ea30047c685e9201a13a42a585490e5e1dac2858837037606cc4c8422b814e198c599421196fa2b4405391c11665083e5be8ad1014e2ccc03d8125178e3f5c640820d0386049c63d80e9041e31d433080831e0a1adc33281970b36503c69c420f95a22df463d80e90d6604945e3812708a2113c5c28c8702121ecc4fb8c7d0bc6368a0a8c0e9239a228490d4125824e01ec5be80a716662b4412e9027037e21c464386b5024a32040d086570c2a3edc4aa8083119a31d44b988c118f50496093886f19120974813863f10e2321c40c81db0916087c1268ad10d6e4c8c0a88c7b024a4dc48fe412595a22df463d80e90f6a1adc0538b33147e290c63a85f301060494840859b281e34da0a8c7b51912029c5998ad112e6177c63a8c7d01064df494287bb1aa9053603d87e31f5a321a093c07b014e2ccc5be8c850d523fec4b78fc7118a2b440938c63042608bc0738c3308ba3fc4643412796fa1aa403d8ad108a611546198c8701ce3ea203fc197045101ee5be80a716662b4403d8bc703860834093814d00fe32143548ffb12da25bc79988c5046e04dc117407f95a2029c599814d010631d403c812700f62f1c3e8807f18f640344b98c810856099a03fcb7d041a029c59980e902a232040d08657135a01fc26e88c3282a473463e415196fa03a4359820d014e2ccc0e1934b282e13740cb919321aa23444648f91046e24e463e810f0af2154c77a414d824e2df403d8bc7041a029c59981c30fa22b440a68c8102a231ec35980e9041e4d2ca0b84dd032e464c86a88d1125e22e44648f91046e07bc49c8c7d021e19842bc850118ea154c779420f95a22df40a88c7b01d21acc093807b178e08340538b33190a3a347fd415195a201ec5e38127029a32040538b3303861f445be900d18ea19840a881ef032e505c29e8c8512624a320a8cad100f62f1c5be820d014e2ccc0e188b71e6646920a6cb7d041a029c59981c30d5e068432b81ef116e22e480f8f33118a3c344b8921900fe43548738ffb18fa037c63d84dd190a156435c85df0b1d049e5be807b178e08340538b3303861f445688127029a32040d0865703de22dc45c8f33118a08dc09d807e829b2b443e8807b178e049c2df8b7d041a029c59981c3039e321433286b7282e1ba40cb826710e2321c33186b503de22dc45c8f33118a08dc09d822a824f2df410680a71666070c0418145027e31d411b88d1118a01fc64081cf201a321463d8681282d01fe35781a1045501ee56880a71666049c640814d02a201fc041807b028a428c10785571909083e0538b330cae2df40d08a41147a174494086af118a3c3411590e7041e084439392448aaf029c59988711abe31ba0a8c14d014e2ccc0938c810cae2df40d086af15a2054463787d9190e155c4388c848aaf21b464485bf0ba6174480d8c7518f615648f487b70aae11446314557814e2ccc5be8213045a208c23f88c3118e3f7480f916510bd05460938c812146029c599812719022df422a855718c505360938c81029a32140a8842b18de167c85147cfa58246022cfd3cb16fa029c5998557883643ca0a8c14d190a049c6408151085631ba0a8cad1014e2ccc0418c7500f601e40a68c85024e320432b8b7d03421abc0a8810f148228f42ab859f1142228c452893d1e1a407c87387cf09ba1c9c31881c1282a038463e91390455155e0538b33010631d403d807f00f2195c5be81a10d5e290451e88c3118e24f480f894f0f9e439c31881c10aad167e56880a7166601ec04181271902195c5be81a10d5e05440878a41147a167c3e788b9118a3c3441f90e70e4e3bda2cfcad1014e2ccc0418c7500f601fc03c814d190a049c640865716fa06843578151021e290451e86310382079c454894512aa439c2abc4dd0e4e505463e859f0aaa155c92248a995a2247499a883f95a243840a747cf814e2ccc5be81a1266105360538b33024e320432b8b7d03421abc0a8810f15a2290451e922f22b220fc4b789770e4e231445488d5029a039c61989a518de1f3c041807b1def0384107822c934b113c631414d829a269403f808300f6083c108924491ab2df40538b3315a2049c640922f12de23140d088c181d208a2093c151021e1f445be80a716662b440938c850cba073c7fd88c112e225dc6378931203e22a4870853d029e03a463d41cf8ba617440e748c1814e2ccc32e8b7d1ff625c44bb8931203e22a429e8c7b01d223540a78c6306f2113c619453d8fa2029c599900d0d7a40ba093c7d12696505c0cb84dd02a2))) (q (q (ReplayFast.packedGroup 6 0x65c0d08c8100fa392464288bd12da3f74436932319121afc3f1900f0c7e01ec12c90270cb1053603e81b3190a053403e81b3190a08ac4358c88845721545be80a71666106c99184730af506ce0d98c6308aa01f2108c377096d06ce0538b3316fa1aa491d900080fb321c03e8c8116fa029c59981a10cae06cc64287d922c106ce5be80a7166601f464081a1190e1f6483389551e1a22444d081cf18de21bc643807d19022df40538b3320ce253c4db87d90d6a3e5c64441b1929624f48ef4121a08e40a2040c6b5042625742f2407d836231ec040807d190e01ec09087b528d216fc2f38c7518fa140c2aa81b319124c8c40c87708367048435b86cd0c0601ec0538b7d10de3b5c5e381b30416084c63181efa0621264419864b14ba09320d9c0a7024201ec4378ed7178e2ccc637841b0cca1adca348c750c3230041c58b7d0d6a28fc52181ef051a06ca0f7d46927ae44740cb84611e3208b20d9c0a700f6199459986b728d231d430c8c01147e290c006800f01424dfc1e58ee28243029c5998b7d024201ea0d8c0a7166601f4332807b03622df2040c0a7166601f4332807b16fa020463d81b1a0420486132825b18de50fc5e340e3841a4252040cc8716fa30cc03e86b50aca27dc07687b30102026646488cd127226f442288410d0615f2040cb7d01da159435b807b20d208a41068197178e2704a0b825b25ea1cec6c1407d96fa321c35a80a71666321432e807d0d7a31eca2f896f118a3f1c0408c3313ee354a040c45910f901f60408c7b014e2ccc642865d190e517c4b789371f8e01f463180e30132114c5be86b503dd02660538b33036606ec32e945f12da3f7463d807b147e290c2df85cd0b8631d463e86670a124cbc8408099251604842a491250abe16ec4cd84ef0f6e1d4c8c4871507663222071c0a71666321c642808118f601f4631865d28be25c480f89650362403c30d87d10fc21f9407185bf0b9a170c63a8c7d0a120844600841d0c4a465c85042118a1201ec51f8a43015a44943b1876d101a157c91b932281c713740538b33190e321432e945f12de3f1c49b80e283df30cc4fb80ed270106c60538b33190a321c32e945f0cce31d40408c7b0b9a01f4631896f1f8e24dc0d887d108a627dc42041b18c421374071cc7b0aee114c4fb407d814e2ccc5be865d28be25c4498896f1f8e23144b686c50d6a290451e8213103e253492f90ef108a065c0cc819f01c61f443e987d70ad615c42ba8799201e2574333862918ea149c294807d0ec90206040855918fa157434e8553014e2ccc642865d16fa07bc0d88bc683df029c5998b7d190a321c32e945f12de231403d8a3f148608440cb81ef129a318c245914c8423029c5998c85190e1974a2f896d127a01ec7c6887310fa31d4249825925aa043c12641ef837642048a9811f04a106c60e1912d22d1049620d925c8103029c5998b7d190a321c32e945f12e2407c4b2896f118a180c35a807b01021a1c40b90bd1032207c11781971912318c06f8f8d0da221f463a86a121e2087c110822318022f1c1c784c7038645a409293af09ea0a3c05093cc824b043c03d809702fe17848964081814e2ccc5be8c85190e1974a2f8971203e24c44b2896f1f8e231436286030d6a01ec42188450fa21e5c8068c750102065c807862110e621f431c863d09ba13cc8788c01071e131c0928c6324be037c2c985bf0bc245ec63e807903d2078c28185270ec6200c1c4892d18660cac6994125814e2ccc5be8a3f1486123441983b323de1a843de821f18fa2f1c2e381190386459a040cb7d190e1ad40538b33190a1974a2f896f1f8e210c3e8900d18ea21143cb88c512da24f4301807b147e290c4a68229045a180463180df04161a145e385950b261b4c27a85e10d4231f441992d510f2043c24582591e2d01ee09289a116fa084464380a7166626a480188bd190a3c3404085bf15a2419c64087b503de02042df80a716662df409289a9200622f464287b50422321c35a89a11f8e231403d84a904ce06c44214211814e2ccc5be81251352400c45e8c8513423c34462899f1fba01ec331887118de083c640886b19121fdc63187e31fe9083e3578ef083df31bc437825d19124c8c5e38819230d05364388c6e824b01ec5be80a716660534642812518de07bc64086af0342195c77889551122073a0f7c14d190a0494637807b014e2ccc5be81ef0d6a321c4359323268907be0538b330cc6083c0a68c85024a31bc040807b014e2ccc568841b268a465c991886b190e210c4dd89bd1f0a24740f7420f829a321409280a7010216fc3da826718de01ec5998ad10362231c462901f122a106c8cb81efa53a12da0e7c41b232e4cc20d8c8170d0e1adc301808116fa2b4487290bd18f6065c7248f8d190e31d440f85c918c631f410f8fae829b020403d8b7d014e2ccc56886a90cba174c2e888bd18ea31ec4b788c51e1a3bc464081cf1f1a43040a64127929e1a1c8a34125810216fc03d8b7d014e2ccc568886f10e2322464386b51f2e26c44dd8f331196254c8338c810f6a09745e381c3041a08bc09d82368103049c03d8b7d014e2ccc0928081134223147e38229032e06846408e49036102060f7808118de029c599841b0cc6049c03d8b7d15a218949a291970ec64c8c8719045254207cc4358c8118ea) (ReplayFast.packedGroup 6 0x182c21c83c51b82383401781e9031650b49cc88ac8a8b0b3c0438de105de0bb470b82d51bee061c6a2805b05d2383c15480330a46202470d83d7078a370470681e90316023c9cc88928a7f0f441e9853f1b810bbe0c38d45010e378418c8f3b1c2600cc2a28e170e664c941488d75009e0f4c2ba8dc11c360bbc7a84545810e37842a283d71c360f3439d4545830e35140438de106323cec709852300660b3c6e085451aea48f479d8e1305df0f4c70d860f05dd151679d8e130e460cdc29fce1b0c1e3d84177c3bd078e38344408e0e859f061c6a280871bc21e5c18c86311c1618b417791b71e76385c70983d1078e148c1678dc11c1e07fc0f48b1885df021c6f083d10552021c6f087970c6218b402583d31c36061c6a28dc1005e0bbc7098afb0c160ef41e38e0d1c1e062c0f481a9115a4e641fccdf705b61a02177c02f010e37841e98e1b0e42183c1fc8929130a0bbc70788810a6f0ef470642ef85520b5c1778df71c2e1d24291876887f300bc0438de107a6386c3908f611ea2148c3cd8e1705de383c1de81e9133238320c3c087030e37820fbc15323e1061e18c83d31c364c5470b83c70e7503360b48882810f0c641948323065a382c6ba80871a8a05a406684c3020f0bcc1c840cd86520c8c705832d1aea021c6a2816900821e5c13f831910be033401f803b105637041ea8103109a228c17b853f2865033613f885f06520c8c705832d1aea021c6a281690082340c3928797107e0c640838dc1077e0424081855d019a061c70b82f7286650bc29f85450a8614dc33e81f70c9a163449486910d82238c7678df726120ff422581918996117a0c3c7970646041c6e083d5109a09fc404885e820f09fc42f8323010e35141968d750652382c39287970632065c0c888db11ca239c48881070ee20b1c1fc8513030e1da21fcc169008222a41fc849d8166005c08143f985be37dc0b48041020603340658da900be44ac1ed83df07ca3834708844109720fe4124849c915305a40208883a866040a083c72506460ca4705832d1aea021c6a2827f10be0644471892902d21e5c17b810722e219f619180871a8a1c9413f87970a2614fc2a188831c2a15b4271410780820c6405c942f0a2614fc08388830aca138a0c8c16900820a1c76782a9058e37dc70b930900d2447c0ea80b50a8a080a0c3c7410e9247d46fb408784fe021c42f82c50f2e0644441803106460cb46ba83291c161c9418c867d11b623844718907110e24a404e8e1502e222a427192290a26385c4658dc100920f541df884d1c1a061c46a82e11bee24be1ef841f09520e5246ac4cb0731232e7a88e1b0e5e0f04706818b273237dc460c2e1205922a618c87998aca0422043c79704fe064444183230e4a0ca41e583c9076e21343cc80871c1a504c30787cd11c2238c44389290fba1e6c7a843a585ea0e4a0c8c3190f2e0ca4191832d1aea230445481e11c1606443cc81e91c1e130c1e5884d2826236c47288f512220edc706818b283e0f6c21982f505ba1dc46fb93831c2a05c41ca419383164c720c8c31906520c8c1968d75118222a402680311c161c9413f828711b6238444383c910be061c1ea8e1a830f23d40f083bf1c1a1f341d2860b037a007c0c381930322040ca0f83a91c720f6c1ee84351c2212e424e43a58f9a1f7420b883b074a132c86148c185520b241578e171bee1cc47a248a986460cb46ba83291c161c940268031063222a4143408785920b141578e17010e383a454c8e3112e22a40448135009a04248f885851b5204fc70a48a980b236a4452c0cb1ef9228e4048770910720ac6f5485f9bce0c8c707484d9c360c8c732483f9a020c8c689482b9ca60c8c7094799a57237023b8ce170646397a01cc60f007222044bc476d808a358a3b5c04724211d964048e1a8e77202470746858d0a35d418d8d708d0b0c9c18e8de08d03202470b40eb8d0a1a0418c8e0b109a35dc1908de307a61ce41e88dc301d60ef41e38e1d1c3e1cec7a591271e7d1cee7168dc3006a388c310873a81d738b427780531c46183c57780e701d62e6239dc60f11022bbc0758f508d0b0c640844681863218c4084862c8cb3183c01e863983161f347a646318c620cac1928e0a8c63386418e8e288c5b35dc6c1831f1ae918a613080928b9b11c4a3945bb852a429a2d1c1d10a5e10bc7888207040617cc04d81af241d167e0d08fb88afb245c67f457b841a47ea2bbcf3b0c3d15ae12d8fd08abf26f448e90588aaf41bc4a6453d838e0faa293c6a90426039c74686da8a17270c46888230c5a3f12280c72b09ca484c14244f380de04b20d8c1b10ca513be02992a889d346f434f91a6817711b420780ba891b1abc0d084671ddd114621387fd080d113e28185c90b4510ae3ec87ed22410ebe41583ae87671ad493843898d52039c1c192b6851f1044235837f1fc506ce0d090e6829b01f49e58b7d029a065c0538b330342320403e8e49190a06cc637828d8836198c92e423780f605340cb807d16fa029c59981a11902392464281b318de106c35f87e3201e18fc331823724ba318a11bd03110f501ee0a6819700fa2df40538b330342320472481b300f62f1c115c2691dad06ce0538b3316fa05340cb81a1190201f47248c8510da22f4644896d1fba06cc9cd8bc68367029c5998b7d029a)) (q (ReplayFast.packedGroup 6 0xf46bd8d811012361a063ce571c7e202472e404b86323cec16a82ed0e7e1db41de82a907a60f443c0804b1b9e398471a8d511c82380c0f4802f03161c84177805b1312224c4568089011e06a42e787d90f39012e18c8f3b0e7e1db41de83d307a21514154804b1a9620246ab404b8e92149402d93831302261447388f5112e0a64183804b07be371c0c98e46809738bc6e281e9005e023a01ec171007900ce0c38325063e021c18c83c71bc600cc6b8403d8b0a0422019c03309860e52019c1571b4a0d6c6ef82dd0e2d002e0c3831f010e0c640058033078e378c6f784c3074900ce01e80790016061c043804b10be37bc08381ff1b7a07a41928d71063e378c019872309a60c6406383c10e5e37940c580cd120a248404e8ded02e204242b284e30a2623046ef82b9063224ba066c0571b4a3ddc6ef82b92731031e1928d71063e378c26e831925da031c26e92ed1b7a07a41928d71063e378c0198319124e24ac45888990352001c5a880eb0199041e0058087009637bc42f8187007a0c6418f8de3064a35c402488a51b4a016408388d505c20d6c6ef410780661c8c09a81711bda147c04e892b1132022c20e808c81d704d40b8808b0a3e37b2063c0330e4602741e284e680af09cc063805910fd012e01e800b00960f441e98e611c8200cc6e781e900ae0ef471a40578c1e1c8c02b404b807a00cc3918187064a0c7c1e880eb1af635bc0f483d3077a361c6bc860f2886062c02540eb86320f440198723264a0f4c17683bd1c3e370c7168e1d03d2183c02bc18b1332012e3cd903c807b002c0c38325063e021c18c804b00ae00f46a38d37266e354201ec319262a389c6c08e4107a605a473083d1077a373c01e8e3480af021c6a08087001637bc18c8187063e378c1928d7105ee05a446a404b878e378c6b88d4109860bcc994400b830e0c9418f80870632002c291851d00ae0f1c6f18d711a82130c025810680af021c0c380570016147429183251ae20c6418f8de300961542066c6210d7a042202bc00b0a46144c0c38325063e0c641e980cd1c5a355c02b8d86819b002c2918513030e0c9418f83191012352c70f8d7b00af0bac02280cc807b183c01e8723063222043cc84e6809705a40b88d4e8017061c18f80870016378c1e983c70acd002e075818702160c9418c814f00960cdc14883d1077a0f1c37d88d506121d8c39184dd09a609cc0b4815702e2152c0ff818f06b607dc1518057057a352c71f8dc71c5e00cc04e818b00150af64048dd31aae07a41688b1883ef0b3c6fe418f9b6e20246d7414f829e3d046be414f86b20d841af8d731b0a4b7c6b6410b81d61d8c26e8187064a021c18c8d71029e377c0c78da502160d8c29a8df309724c1c1c883f102d205c442f8d411bda152c1688c12821715940c38087063203ac1928d71029e377c0c78da503ee04d40b481711a8237b40198059245224ac4928899128e023408582d11be6379c98383f10a6907de18c80eb11a9063e0ab88d4829f061c1928781063e09cc0438749031e07dc6a082bd06b60c241ae814e83ef021c0c383251ae205a41928d7100820c6416b418f810e061c1928d71063200ac01982d881d7061c1928087063203ac0158033031e14fc0fb8d7105b335040b482d7a3e20d6c6d241f7831e14fc192831f05d60d6c1d0418f864a0c7c6f18d4705b207dc1ad8df881d7061c18f808701d61d2416b80eb0e9215140c742cf901238220c7c087030e0c7c3c0832501d6063c3a4853f00b20aa439183191ae2377c16e885f059e138c04e83c58aca14c46f642cf9256226404781e91b7a0f544048df4831f1d0c3a48723059e14fc0c78d711b4a377c6f9815700de4a542cc85ad1bda15b404e8929124a26344a3879d0baa20ec36a84cb10f9063e3a4831905aa35cc0c78da6859f1d2416b40eb830e0c7c04383c505ae0f142a2808701d6061c19283191ae236940ab855081d70aa43918187064a021c18c835b059e260c4c28923112e138c2b280eb0a7e016404681350b420b540848d708b4304246b940eb8552061c18f80871bc637e407582d9026a4bec6a342cf85520b3a16bcde31bf20b5c1e985679c3e2024716455189960e522a2c2e905aa37f440483d31c1114fe29f8d4305aa350229fc2df05d6377a0fbc3191bc635dc6d5804503ed0f161548723030e0c943c0831f04e6021c18c830906b60d740a783a10ed2260c49184e30aca15b41e280eb1aee05ac71245379b5638ac7108e25273e4a121e2c2eb1ae236940208169235d0e8618c8d411a8e34dc69d818f809622920a7c72309a6016c167898113062614473896310fe248c44b92eb0bfe027491484e5011e02340e383a10fe6159c32b819b029e2284453893d031e168433d85070c690b3e3918768830f0b3c7098723030e144c04383c51bc10fe601e8f60878b14fc1e8803d1b810b3e0c38513010e378418c8f3b05520f1470782cf1a8a4c5416c8e171bee1c643a4876913020f4c1de88e711ea386c70687cd0aa10b3e1e28e0f010e378416783d31c350f1604383c71bc10b3e0438de106323cec1fc80871bc20c6479d82a9030e144c02d82cf1b8200bc0f4808f112614dc177c18b27310b3e04383d11bc1061e0438de1030e351416782ef05520bb416a82e91c2e37dc70785451c261d94029873f09fa) (q (ReplayFast.packedGroup 6 0x55e0ab8871082230fa0abc871187630fc831850e80c7097461f8257215a21ac56482a918aa1fc42088b2906fe198c0e3846f02ae12d4796941b12261c6c47e8fdd26c6188c97291db0e96018c2834359838e151219dc46f038e41149b188b682230444619405398a621c45de833b0222014c09a8267014e417c61f407b8f6e043c679405380a60cec088807b158e0984591407b95922ef461f833b00a601ec1308c5f06b101ee57e82611551014e088807b177a070c0f08c53022230fc35d805316e2312c770866507d515160418661081e4c7c0f9433b98a60cec5de887101250cee62981110676029c5de8871187e4d745b8433b98a604444388081187e21ac5de8c5515922ca403d81c31fa6103c19d411198a60444287453f8836042a29bcf2f1e7202c2298c2ad1d610ebe3ef83ae8223314c2988111165221c477490ad16e104465948b7110e230fc239811122162b2461d814b86fe435a088cac910e242b461f86bb177a0dfc1d484730cda08349bc81111df2228446188d90296272c8ed90fd0f6e3d9c40b8c3b1886177c79a453198a614c429ac871187d14c622a8c3b0a33106c83144438886096c12283951c9e4a1475b4443821e14dc1ca8f6302ca1f1c72d408b9fc2087ca15883301150fae1f588d2878b423c3ee43a186fe43fa1c6c7972351089611286a4870b06e430f4361884e47aa1acc4111f950cee45b9044866f1b643138fc482a3466c783408ba2fe0eac2254081810231040458b7112e60fc408488710f66054419b833b10de311219dc0e91b0621bc9e38c56866f21bc565415187e22b244b983f1021221c40a8833726b60cec62186b301d2155467686c918a630ec40c82132492497a19dc97310e20cdc0e88c4726e21a4c25e824a82a325cc438866d041a0cec21381d526be081c0cb807902a2311c2f1937118a61a343478819204a47a43f487b710ae270c46290d51885054662185c502a10cee4b98358811731044b98081187e0e3419d8b7106c20e1435d937101150e16106823512e6314c4df86b5203a218c5b59259070a2ac21b0c3a106772dc41e28ac906760f144b9836103a22ef21b0cc3f06c23c445664361821230fc5de821f088603a41b04443875230da19dc973078a042422185e315920cec0748c4286772ef40e8824b06763d9c6c2444390aa19b42bf43c590aa0e4628c90d2871b3104040839116e20e3409a8c3f177a110c1e243918722143e4358c54872331040408ac912e60e346218109187e143c51a8bc103a2117c885821f1e2230d45fb8385072216ea287c9730f662dc40748d830a62143c5df4531a6de143e88d845e871b30fc1c68c548887110c35d90d31591110e88d887487e351a44b9866d0bde432405584d1040e2fec0ff43c5a1a61aeca34916f1876312c629907f032e38ca1d4c46921ad02060408c4087430f0c61f43638caa1f64a124361872a35da1aec049202a06f2139c41b0b3d02065b88973010230fc6218b29083609cc62586b70f6a51a49b885bf02122b2462380e91af60f2c8bb4273810230fc594841b0b3e314c35d886b26e23c8c62a8c4715921fb4311408198822dc44388c530d6a2ca44b98c4304e621bc62a87ed0102178c7b193710f6a2b243478c4b21ee03a48f490670f6e4682040c86f18aa21c462987ed10321b244b98c430f66311c2aa80811fda01f420b908918961ed42df835c810325cc62186930416087c7918c3b02122b24074903b20ca33b40408dbe86bb25cc6218c470aaa1fb440c8dcb1ece2b248c4946913864904625427396e22ca41ae924b10e225cc106836104e621bc3d98c45278e2b2c2f794691cb231340d08f090fb237442b78fdb1cc909ce1b0887112e621bc3d98c45278e09ca1b0c87110de315a1aec871177a40d4629435b841a070c888435998a6083480e8c2d0f6627dc1394337826a04245df8617176e1ecc9b78d82861316647b38c5485ef2064178c7f5090a457a085c47102150bae097917303fd0b6620d810a85af1abc84c42cf932e481a15ec503188d09ce09a91d8848f083442342259e024392104c20908950646207819083ef140c0e38f148323071c0c7d1011ffa41020c3c491080d055e98f9044829f3a5c1618e8e825f014427c410b841a195c9104107838e440a075c2a1260a0a7c383800d1e2d03360118027044a42d2063c25d1fa102ee12c91bc81172dc45648c43188e1acc5c24087841a49ba02bc37f0f7642da029cb29186602ec5b8403d848e034c287812e80671614897400b810e061c192803d1ae2002c6f5804d0066217c18f8de30632014c09a816902ae35046d284cb060e015c6fa835b1bbe022c4048dee81170b841c9405780b20f041ea8de51b7a062c0f4802f06c60d6c6f98ddf00ae23e444b85970112022c0d482d10a26182c0d38dee80af01641d183a907b61bdc98380570552224c0444053810e061c192803d1ae2002c6f5804d063e378c67d8cf90632229408481030b12034402988490321014e2218534807b00cc0058187064a0c7c18c803d1c4635fc71e83d31caa4cdc4048e50807b00cc0c3831f0632014c79d83d107a60aa41de803d1c3e38b46e18e1d0316202471382f105b6351c6fc81e9005e0bbc02d8893115a023c0d485130c162bea025c8091c4d00f618c8f3b07a60c94176804b018e) (ReplayFast.packedGroup 6 0x2bc9a7401584c61aa453a80150cb60e341fa85891392400c36b92cf0b7e4cec03e458990da198454b43f5802a29d4131838d10da2a5c3f689eb0b1222f21c6ca75002a098c1098a91103e0fd4538838d0c3e2a421fac65b09ae4eec1fa896e871b27ac88a838d0d7a123230fc691240229fa1c6c8bd071a25ba131ca87002a27fc30f826310e22a442098a7f091a38cc877819713624d7c7ee82371f7621bc54b461f802a27ac30f88711521187e4ff84d70cfa29fc4e0934b032e1f442ab45c78fb229da2ddc1010f610e3635a84d709b623147e3822f071a21121facfc7118a1aa4109881f24be0fd44228575099a34422c4c96d1fba4ad22a6c49322ad14a626b89e513c627b44f385c10fb2137c769448d94fe1f6454844019ab236d203ec5cb13ad009e3ec85c4802b100452f807d091a27fc00a802700460074109897d0d5225b44b789771e66231448e822d113e065c29491010b12277c2a6907f202e280c0df8fc48b131aa4109897d12de2314116819713d619bc05594270a9914a653f86a9042625f44b788c5045a065c26b86670c36187c35f87d1222a2a42246c40100fa4d1c543410584a6074482a407d8802297c53a84d709b2171c29489ff042601f44ea866b091a04144e6841b2202068487988c724ca01e48ca448d8d8e276c2dd88230fee4f744e94105a68221ac4e78c2313b101f654389ff0d5e084c2fe86c70c0a1364335807d020a27ac83a8a970d46208c8aa87f6820b123428c8a0d152e1ff41f5407d8caa05342089063152e01f4506810513d6071c2c4410584260054011886b04ae2a444b9881f020a29c2294c9ff14fe14a443e84d713824d2c0cb87d11522155e2ab90ee8d472a1c2dd8a708a53100433384d70d7e14a2347c915113d171e2008a5f09ae171c4ff897d0d5225bc4629001032e1a8c36e86670d1d1b762f88aee8d471aa44be896f118a40040cb8977123a3f1c35183a115dd1a8e10984d70cce3e3430f87d121de27648728a728b8f297c20089ff0d46181426c897d10b625bc4bb88c5123a440444f85f1139a276c2e389ce8be325f44bb891d0741171e33790748a531f8c802440194ea100438b85290d7e135c5338a870cbe171c36e896f118a27fc3549001032e4512294c4010e32432c2f88cbf27ca29d436384d714ce2a1c53f8a710a0617f491786a323ba137c787896d12e23b44401880912621d9c4ab8ec90a5228740f1842f13d51c6653f8a6713fe1c5c52f8401150e084c3608a750b8e25f499c897701be24748a087ad236628ca38bc87d0803297c20087188def135c3f1934a88034f9430284d914ce197c37b866d10d641d42098a91029a100453f46f793fe084c32f8015004e27ac20d872114fe06f435781a10e2e184c87986f714e2147c29189d70bda3772390c4d70c4d01f64ff821309ae119c03e89eb091a51cca088a7e80fb27fc30284d90cda21ac83a935d00f91c6652f8a7514ce2a5c3f6846910461c6454b851913d61fdc4e5891d25ae0e844eb4719a2be29c238bc6b309be184a37bc41b0106444a0a5c46902951a9623293a08d231af499e468f8d7e186a340c119244919f60d08e328cf7096c863466190461fb43dd88568c4f27041ea934a8bff1b5413445d5893649522e7c7d1201117164218fc7220d16ee26b801509b6008c35c85e910ea163c2c687ad0205169e09682508b43084c3548ffb0b33039c7464105826a1b1c2b285550d6643940748105118633b44ae458993fe0534207818e8aff198c44f90b924d5159e1068fff219d154641685348a9709a402a454598561f644d08fc728ed14d6369821f2169143e952942a88871f14a1544138d6e4cf21c2c66907090fae36981dd1d410cee07f80a303090c2694c91f084f705bc08441f7882e10aa0abd1510fb24632075c1b920d502065fb808107b607dc12c80eb082a0a542638dfc81032fdc2458c3b082a124c2308bf7052a055c12c827b1656071c3f883ed120623f4801899f1746020462888bd16e509ee5fb82950fea11847dd89c512020fb40ab81c7165107de0ab8bf713ba071c20987f1052a07dc230849309160fb451a926d144107de5fb815713ba104c13b827904f6288426581f684f72fdc0ab89dd082609ec13c827d043e112c41984c71ab628d20fbc477098e3a520abc1571076074412c842d20aa1ddc86d8bf707b60a540fb84151d2d07de0e8827901d64c0424982070cda21ca0abc1d104b24d6c629805310da31545fb83db085a415486d8c4f18764b7432d908282230bec929830280a7314c029811100c62dc44358f6304b6055c184866d0cca193c040853518761fc40fb88230f2a2ca20fbcc49189a2cac36381f6861321c461f886b204231543648c3b188e310c10987f7104615544e1879513e62ca430e8c4a82af096c0408f6310d61fc44388c3f08d6055c8108c551ece476c6238c43057b271c4a191de82af096c435821f105a02047b186bb0d9a18dc31f86a126aa154c0878c551ece311c2818f9c80c704440298c5316e221c4031815710d620b435d86cd187e0af433691091b9a1ba41ca84610b7e2b241bf84431a0a0c247ac8f6718910af661f806302ae2b24040865f082221ac3f8821f105a1aec36683eb1dbe093431f86450dd21a845948c550b4e0af419d43eb810211841bf83591651)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x182406588f0897f180c30481f983f206f2251c6030c12468a22bc2af006207a49898ece88931124193832b063a39ca224c06d1b1e0c6c6ca406d863e0ca46c4403d848a12fc01e8161072a128c22b8874807b12fc0b0824504d61b9c37082670cda3804432803d0d9e1a5c7ba403d82c2219c01e8e0110c204a44338161048a1b9c2da869700d904a636786410b5e1a82036c06d0ac204a2036c06d00e21b9422445bb8dce17e2224c6cf2045111e22484468b6300b42d3c1450119166e3428f7e89e7032c0ac85ad09e5160612c92b08af317449c444618d5a1182123c03f048d15de01692f883e3198c0f8433b8bd60cea2b8c7270cb1140601f850088a3075422841b38cae06ca2a8c6650b350276391809c8a971e14803453182b24aca295c15327bd083e32b820e87f31c9c1fc452985ca4c62287c6a91999015641d805489d71f0c00a44db8d2e16c206dc0db2831129e7a487051ed9123632f91c281c3134c07044618caa421a221c6ab22b910ae23a8c5888030bf40fe82fe87eb49448e54073894e0a9c03989968787086404a838588fa3fa21c0c0e9059b1ac44628fc721ca08a434382bb832e3e9a15bc20d28110ace02091f0850b07a4047426387a615da123c72b250e0a1211ec23d11be37ea11ec0370ae204ec078423786520cac6b842278d7a3e620a7c14f044e0adc15982bb1cf5053e11b814f057e0b1c74942379cd2399c1668e6a844f0aac158853083f71b4c3508645049507de9b0824d043a0c3a0e7c6a9265904e6818864b202504ae1c184b28227119c4da897d096625b44b78f33118a04e4339401d84b617b49b54015803a169ca1c801482170464a2840a7870213aa03ec42f2765005600a801d13fe169c106807d014e044c53089ed083604ac0858a80825727b433184d71382065c2e64113802a00744ff85a700fa029c26b811313c204ac4e0934b032e1f440e79073146d073e53a801513fe169c2a8870d0e0e198446c89cb27da110c531412b93c229543ec82468227005400e89ff0b4e01f40538a75046a015408987110e021f9c13386e703f6015c294827314fd044e00a89ff26ba1ad400e85a700fa029c106855109ae27049a581970fa208b47da88c712ca407c0e789df0a1e27ba053c2350a96295a03ec015003a27fc2d3855109ae029c52b8a8926ba28ec8548a8b1f6a1f441c2807c814f005400e89ff0b4e297c548935d082619b4053848d26823ed454b407d8b8e2a2202bc70d0e0216ea011c52b1dd6199a00ec551105a005453a8057022600744368a8714be27fc1e186a913ae01f460390fb0ffa11b411b401d80ae1c3438387c1002a08d453a8023003a04cc6ac87188227015c435811310e2297a089c70d0e0e1f0400a823514ea008c00e928f0256275c089840080af07dc02b886b150d015e11381f700ae154400a823514ea1c340118707003a1f045438a970e2e082c37381fb14ce29b44f58261025610ac4eb81130479089e02b8a5e83f74d1c131826683ef015c2a88015046a1b542ff887b14be50d48548a4280af21c4543886d002a29d402b89eb04be07dc4ed8d590b0107de03e81fa80af21b402b8d491401015e0e181192745005600a8a4d044e2a1c5068023003a015c7e881f71fc1015e02b844d14bd015e506821f0e2e015ca2643cf93820f3c9a54057941a015c325870d0e0e1264a2b4057941a008c00e8057093240c48c181f784b604b202bca0d043e1c5c02b86d327ce193c335866507ea136c8138edf13c2298451b8a5514c611840fb44db84b609744e889e114c228dc52a8a5313ea020c0e3909a87eb283436993e70dca0fd2215c5c913ad0fd650686d327ce1994335864f043e1c5c02b8a751dbe11841fa84db1472277c523841b0855136e23084a9043e1c5c2fa8411085633f44f343f58d8e27b45408a45191629a454d85fd038e1eec281892d138a476a02bca0d0da607442a8857900ae19b488593e680af15e4506855126b6074411386d314ea136c3028a5715161fb402b8fd11f2628ec9f384610822193c334866f0cce1eec53b8a65138e10ac4a18a8923be1a8a02bc2270af22a2c506855126b6295c53a84db0c0a094c4fc89d500ae089c50682530aa24d6c52b85791516008c00e881913720fd451d4579941a15e42a842278b4e089a2e1c7f1038e255a1ebd00507ae186a2d3c44d0aa1089e50682270aa3005452642278daa089c2d388770d7e15422d3c5c30aa2169a333c7bb08e621722e1c5c30daa115436145f594c62a0c54d8a0104e627ba2e1c4db0c0a4d5c2d3d105044f089ca1c45798932087c011801d03a238142d344d98fb22102113c4db0c0a4d5c53888330932087c3868707044e1f143ba422794ea196c9dd896d127a170c26d860526ae1b54087935124f61edc809863d0c9640c453384d709b2089c0b1815b0a91089e2fa826304d906c68ef893f126e1acc2aa86c709be06c44f982270af116ee9a485bb0ccd1c6608c8db48e2f1b3426d86050d764cfa11dc20d0475015e544935700ae29ba36bc00b1c511a8e9ab8a6e815702ac789423d9ab236ea0fdc1190f7612240fd823c8a5704642954691834249aa333c4d709b617b435c858e8cc3070c10692328c3f087c6f4458988c212c21fac12d1fc1005600a89fe871b1aa484c42638cde135c26c85470a92) (ReplayFast.packedGroup 6 0x140444007800234743ac80370502238c44b8929113a238445888db11ea00240f48089000a001c07884df0351002628f851319d217ec67b80c507aa0efc6988d21001225e49fd8d2c8013145c290860d09be03c4002800901820224a0f822d03ce0f8c4ac40f382864e1c048808d19e207a40038cf707aa0efc6988d21283e0f6c7aa40dd8eb2347c677832704fe180c17392d117ee349c1a2872d0ee6144c2a182470ade34a205eccef006e347c15f83270502238c44b8929113a000468e827908161a5c3468d2b017a133407981f919ee0374693814703123d441238d310a3a212c69481750dce09ac0cd85950b75066e37386990d2e181c30286410c861cd42fb88790f7a16f41228868831315942b78d2902ea16ea0a3cd271a5600dc193828111c624a4289917d048e0fe469785650aea34c469688530e6a1eba06ec0011a3a01a46778037057e0c9c14088dd11e609e434d86970c0a1824023802901ba056c01585130a7645f46948d2f028e4b7c1c380af290500ae0238603005503ce6958d1f19de0c9c01b827f0c0633ac1818143263602240488345000a144c29180f11a4e1594a1440bd9a56347c05e8ceb03d233dc077c3d5069902f60f08cef0002347413c869b0d2e1814301860900d207e467b81e5017a03bc6938047005203740ad919d15de14ec0a38d2881df07e467b871f19de00dc15f83270502238c49488e1110e22c467485fb0c06140427385130a2a14742b28d2902ea2bbc07481ab031606245b68d2108ba114c1e08935171234c43e98298817b07e467b81e503d6078401b82bf064e0a04471889d11b623d40008d1d081633a42fd81a103363d74678815b017a011c693860f1a620f0469080ef1a5e45f428a84df082e201c07983a3074e22ac060882506aa243421e40ef8c8619141198403048a4e3a05ec037057e0c9c14088e3113a3d7467880011a3a01a413c86050c1200a48ce80bd0a2603bc079917d028e34bc694853b1062349c2ba8d2c8067180c02681a70066144c0c6cd290292024202fcd3100072024695400180020ab4301800311c6225c02f872b0e4a1ca438f8d271a5a34c469584ff25a233bc675803700b604dc04680890a2607a421c8cf682d3059c68040f58982219c252405f8002017c1ef8d210c0e0f6c30484410769017e07a8cef00060634693803f11c6225c46d88e700020ab4149840b04fe017c0b48ceb00b64bac3a68d2f050a33c41a78d1f09720ce41ca813502e20f92142cceb1a4e110c1b382851a3d0d9e1b982fb08ae0d9c82e445799d6349c32086371a52152428f8149157d110e09a815907cb023428f8d2882d305a468f834f19e214ac1b3c2451a0105a625c833902d24c3202fc2930c861914695874922564bac02f8ceb19e215840a992e3141e0bf4142c4b906720e5207ac003031a349c01f88e311c222c446d88f511ce0004156826f01ea0a14680429989ce15a42b987dd103e20144058688850b01e4269892919d2181c2fd8609097607e467b836708820f041da8d3107b63d44307828501d215bc0d681ab03ca07ac003829922561d443a786351e4a14b41fc43678526102c3218645080a34841ef91f7031625a4444843500be3dc467842858c063d44307856f15de05d469441f98c06182402181f881eb000c46d88f511ce000415682930816190c3228ceb00b604dc22b8cf71a0212ec1ea83bf1a62101469083df1ac20a6421a874d093e219c69740c59a52180c07780f5017e03142ba844319e2058c577418d91c6225c0c68cef07ca180c142836719d64b4429d802b1a550d9e01b8001055a180c304805b026e115c0448cf703c206f209bc13706cd0f9600082ad008e01446758cf700b607a422b857706cf050c6788d01007a347a142c18d19de00dc1568d29050a011c0288ceb19ee016c0a28456850b34a467788e51222238c44b86970c061a341428d2b0e921da42898af109f10a1630192d1034e33ac289805b0b4d0636472891111c6225c1568603009a063469592d1034e33ac289803100b6023c14281e1094633da1a6c8091a610636301804d0e921da4289802b90124784698400380060ab4301818c80030ab4301800111d22374015818d8e561c943948d271a5a34c427f8cef1d960c644298f7a8057000447488dd00073b3c0158031007633ac67b84bf1a01000669283e5055a180c00188f511b6000489582991a561bac767803f0062349c9688cea80030ab4301800100b63b3ca018ceb0e5634ac9688d2680073494001834d1a3e16bc68040039a4a0f94321840b0c8a0a4c20382ad19d217ec37586f30ea21d3c1b38d21074e3d4c001818d03163b3c470834d06ca119423e89071a3e33c420f8663111a3c34265869b0c0619146368bc328f6092c638816108ba0e521b3c7491a561bac69283671a5e190c20586450526101c15686070c1209f41da83bf0782113422a845319ee34c42a594131a5a238c49485c7069a0d9468f8cf1072a04d40ae845719d5171e301805f00b633c467592d10ac2349c67785751ea116be2648d2507ca190c20586450526101c15686070c120a649758001000e33ac0b985af1a420ed42dac453072916be69283e50c86102c3228293080e0ab4301941f074e0e8c69886ed08ca3b3c63688e107aa241c67b841f03422dda2b0c0410c0a)) (q (ReplayFast.packedGroup 6 0x34a4374825b02c233c42db8009005634ac8948525182a04645d7402b8eee144c9879386801333ac320863705920abc6958d1d0eee1d640c440078c8218dc0158167000e002415480f519d60b241578d2b1a3a1ddc3ac83990bde06264a8854881eb0024154800702ce00ac1cc868d0c6e05cc0bb86e880130004691800900760f2467b400982ce00ac1ca8009026a0004691802b02ce001c1d28d2b031a032c3948645187e2fdc76a82f305ba238c6758d1d112e016c6ff808d07b611ac2928d251a521b9c0b280f519e20da469740098056001c0b88cef0002348c0b38189074a34ac31b832d1a5a1ecc81085ed02e605846948ceb19e214949c380bf00b200220c4c007005620ec02981e319de06240b8c68d0c6e05c40b686e88313059c1ca802a81bb180c06e40078002348c015818f05ba347417a8d2b031233ac06587290062066c14388e3112e016c0b38395026a023429280068313066c0c481670056000469182f317ee078c9948cee83c70cb44278d2c83370aa40c7c167072600aa0c6c7491eca34720c4c16710f905be0b08d0082cf00ac0a3c0011a4603ce2678d00819734c400083cb1a4503163a48768807b07f4680402b8002348c01583cb1a6100ae68f803d064e0ca46778d2d00560aa416182ab058234ac68e92ff19d500ae0008d2300561314680402b80561ca40008d23050e236c47088f5110e032c41d83b7079234840628cf68197180c27f8d27076e0f246908cf70f9a183c3ee403d9a3e03cc06580010e520a0c46d88e111c623d4443889701f633dc01d814717ee348c69582e51a3a0be46758053098e30fc1db8d21007a1f340c5819303c61f741d3818f08c63f9c5b741478e52347c079828311ca24444c788e1110e2fdc0658c53109e34b40008d2304fe180c3b1879f0f461bc437a85650ed21f7428984df1a4e13e427b9173001a1bec17f8423054d03ee00083c91a4503ce0658c530002348c263860305520b0c15582c1215a34ac68e8ceb25a24c2469383ef1a4215c468081f919ed032e39480011a46032c1db83c905860aac1608d2119ee34ac68e8ceb0f9a00ec0c5930905120f6c89840cb8e520004691828311b623d406580ef876e3482065cd23079233dc41d84c7018b430c0c940c186a234ba01ec05b12d6022201bc6070c0a1cb490e402b8c0600fc01b8d2709fe33ba003cd29000b05e468040019a020014000833902da13241ca4001800a000468e840b0c8a18dc6778037000e33ac162802b1a56500c4718897018233dc10281e90aee33c468084c9007a03141e0834c818b349420586990c861914690840307ba4b2c59a8473165d03060778d2a8057001c67582c519de00dc00280011a3a180c3ac82e11eee33c402c80bf001215dc0f081e919ee4b04151400984de224c44a88dd050e2da43778d3110fe0f041ea8d21031633da003c0050002347403482df000e0b1c97e8d2a800f00140008d1d05be4bbc67782790d2e180c3468d0102e613240fc8cf7000e0024695875925a250f413a8d270b2a34b4397857501823062004c0011a3a00149778d2f05be00dc301871f2806238447288b1131e50f4696832d0efa00243d08c0b083603a40d64007800a000468e8d01099205cc9778d2f05be33bc3018aef000e34ac004943d1a59002601b940311ca24444c787430e3e180c196877d0ed21e8428988090aca137c69891f91a4d001e67786970c061a34968943d1a4e34b42ca8ac0800b340468f82bf000234743018005000e01a40fc804102ce33dc01d800906320ca40848d2d0aca161c27f8d291a4e1cac14388e31252138c289851d016a0b9c695400983f233dc01d81670002347413c8561008201a415f8603050223744798009005634ac17392d117ee02d469383430a86091c696856d1a5100ae67882bf0002347434b86030c8245f4697875d005634a42db8141070e12ac4048d251a62219c425870b0f9500ae4048d3110961334373887c801307e467b803b057e0a04472898f0c0a18240008d1d04f201a4020802902ce158434d86450a2602d41738d2b0e3e00ac2668d270a3a34a400486e70b7634b4135856501f609443d1883b229a117a003c0051a3e0afc205827f0c0633ac06280071a560c0c06580dd8a26148c2928d27227634a2065c031057e0a044718897000234748be80bd1a5e4b7c67840c58062180c18c83291a5a13fc0048d271a521cac28f828711c624a444b84e3017a159467881550211001e6758031057e000468e82790c0a182414088e31252225c00380bd19e201bc0658029009233dc06281e903190316302860904f201bc0658029009233dc3ac80091a5a1c9429884f31a4e09d4272872f0183183c69840bd80b204f4046400799d600c415f828111ca263c4718897000234743018513000e33dc1ea84a3009234c40f081a71a4e147c69480091a5a02f469784f325ee33c205ec16f0e521df43d085650b75001e6758031057e0a04472898f11c6225c0008d1d0816180c3228637032e07a410280331a4e1cac28f8d29000e04f467884f31a5e0024696877d0f42137c5a840098686161c13d40078a3e34a40b78a9f08b246aa002cd1f057e000468e860319de00dc193828111b6238c47a889d112e02f406e8ceb028603cc28980071a4e1cc40d384f700a2159467b80f103d2) (ReplayFast.packedGroup 6 0x347c0a182cb03d2022444980031a3e0b2c0008d1b077a0bbc69040058002346c67580031a3e0b2c20586430c8a18dc19f91b707a20b6c1de8cf7040a34742028d21005e07a4177805b07be224c4828b2301120e0c20f40038002346c19a80011a360f4c0008d1b1a62001400482e905da000c69140098002346c0278d31079a0a446918733000500160008d1b000a001e1e38d22800b001467b80011a36191431b840b040a001c1768002800f001467581e90002346c3018f3b1a4e183c58e82b905a2347490a8d2a800b000468d8335000a348c0008d1b0eda4c5439e805e800b00041e38d1a8003000407d8cf68003032c0028001000e056c68040078002001c18c803b005634ac38f828911c624a400280090062349c1fc851d1a5205d46804031800a001c34d86970c0a182402380371a3a09e403480f7229100260008009000900060038319007600ac695871f051200140008d230066349c01e8d1d006e0bcc0184037805634ac002804711ca2444003827f0c06347c1a78cf1007e13f42898036807f1c0c39b8561068900c60188cf1069e347c1b28f731a4900c60028047000200c4691403d800a011c0008d2305c601a401e80b0806f1c7c15880c48067001c18c803b005634ac38f828911c624a447088b1000a000469186030c1e3d441fc8aef0a2600cc17982e31a3e34741a78cf1006e46740208cef01d206ac0c580ee806f0004691800505c60bcc015827f08023402019c5650c0600cc577402b800a001c18c80011a46180c17c92d11a4e00fc395802b01f633dc1e58d310c1e2bbc14488e31252165c7a883f90aca144c019c0b9286607840d680e924fa33ba018c03d278100ae002802b0c064b446938d010002348c0038005079233dc6778135007e0c640ba815b1a5233c42b783cb017e34c40788f3d1ea100ae0b48004801305cc6804005800a34a4675803719e204fc02c8031011a144c004931102cd002601580050066347c0008d2305ea0022046c0331a3e0004691945b005500de0198d1f02de00ac0198d1f006e00047b58d22806f00cc0a38d1e800b00cc68f80011a4603cc01580331a3e000469182f5072e00cc0028d1e805700cc68f802b19d600c40008d231a560b240b388e3112e023409a80370a26149406e80831a5233bc2bb813719e2130c34c864310f646642fb40379a5633ac01882c902ce2394488871f006e34a404792e71a5d00de0468ceb00620b240b388e512221c7c0198d1f000e00046918145027e33bc678833d1a5a4e0c01b408f9a56023409a8ceb00620b240b388e3112e00cc68f802b0002348c0488cf100b2023c68081e1099e09b2048c0331a3e34ac046813519d600c4164816711b6239c01580011a4649fc07a8cef026e3494261839705ba347402d912b07ce03ba046cceb00620b240b388e51222238c44b889d0e3e00cc68f802b000e0c640008d23013a34a40488d2f017a023402c805b19e2347416e92de817b33ac28980dd19de02f42b280f1017e33c40b2923e817b144c00285f8812300046918ceb006200cc68f871f0592059c471889711ca244404e8d29131e00ac0038319012205c469684c3228625ea04ec5250123023402c805b19e200de68e82dd1e921d043b4403399d600c40008d230582059c4728911018234a40198d2f06a234741aa8d250a5234ac38f852525cd00ce67580c11a52052401882c102ce237447988e51222238c4a48897000e0c640008d2319d217ec0198d2b0e3e14940c48769070e02f404680910cba1d243a3874519e2071468e89570466267c45b896d07de4d1495088bd28be3b6431c8d20806733ac0608d29029200c4160816711c6225c3018753006600dc13c80131a3a016c04685130a3e069c693403399d60304694814900620b040b388dd11e6238c44b892906e600ac003831904fe180c32086371a5a0d1404e8d27070e1cc40268033095213f42a781e1020209b468040c199d60dcc0ac851302c634ac0608cf1069e066c68e40c182b20634289802b0b5a03042fb418d99d60dcc0ac81631a56063c697415999d600c4160816711c6225c1b980070002348c13f80bd19e2056467783450286023402d8d1d03c634ac39682e51e89056667582c10062059c4718897017a33c4015815903ce03d493f8d2b0002348c6978351031903d6003831901e9079e160803102ce238c44b80bd19e22394488871f25ce34bc27980c51a39078e003831904fe33bc1a2883125b634ba0b1c00704fe03740b883448183058c680402b8056030467540f58aca16141238d268183347c07a80c08337000469182e50eed063e0008d2306a23474172875906ae3d2467840c180620b040b388e51222238c4a488970daa33a434b85fb0c061a3469481891a56063c289851f1a4e1cc40d384f7009a164c9fd87590ea6030468e418f8002348c0a480310582059c4718897017a0234678805b031b347417283308313052416080310e3e149405e87690bb2023404885db0e861d1c3a286630aaa071449689410b4900ae6758031000e000469184d100560aa417a82dd02ce34ac68e88e311ca016c44b891101ea34a429293830b6234b419e8cee82e3180c28985231a4e160ca14402b80560e5a0b3c00706320a02015c02b01eb1b9c680402b82e233bc0038ceb06321a5c320868d0c6e))) (q (q (ReplayFast.packedGroup 6 0x23147e3803a85a32d44164c8bd12da3f7490f8cde809f057c164814d16a2013c65942c9829a0b245a888bd12da2424109847710da116466e8d1718950b2e8e58bea85930b240a68fdf19bd0b26598899d16a50b1e48782c2858b345c01791b2858711dc68c416799ba059c66f42b9851e053215ac0a718410ac634d82ce854b4dcc0a642a18f0a0d12119c471136a12cc1bb8c4a833b21b466f40bb8ffa077436985811c6e02ec276869b054106267ab80ff0b25057e069815f287103e607c90e882bf113464d40d388aa326a068c0e7045103260738d96817b11f401d40b788ca00ea021c2570cda0d84781804326bd00ee68590ef129a00ec92f406b8426207c9164019885a4292003c19d1631000e13294690cca1adc0c482b309960994a3486b7000e0624438866500323ce494c817b0006131c22c87770f66129c0b78bf721b603246b38d69057e3572001c6b70cca006479c8265253205eca3480070eee062443884c708b21ecc001816f089a4d82028c0db088d0066132946903124f5c1ea86b704ca21bc27587b50bce0624438866528d2180c3669417200a04dc02886fd0e060064035844d107202dc06986a10ac603445bd40b7891e4472035c665003209943da85e710de0624a3481370df61bfc003877710e2180c3668801054a0ad40a68c1b1852309c60e82f7182d006613287b50bce21bc35b818928d204dc37d86fd0cca1c0c37f9005282e014400382b109d621c436692c5016e01ac78f8017003220042b18f030c06113441c92be800f1adc132886f09d61ed42f381890cca51a41c784c727c20acc31382c3282e04dc02886fb0dfa017c3e0823302d6057c162844d08b23c0c3da85bf10de21c43d9831102de0ae40038e4f017a3882162c38f27490b0e15987e509f63b8a15cc86f0cca180c36687c725360fec1fe82ce85673cfc1eb42b184ca51a485942af8cda095c0e8820082531ae47d740d780e21904350812901ad0ab670d82ab9bea0c6c71642a78c064a6477d42a18ce20b3a11fc6c727ed007e00f823e853348d471b8015223909d61058284847f08fc73b426b84d609d2148c00b1c3108de14882371be20c9c6c142919bc631dc6bb428980820acca1b416f889205ba143c213050d0366187936101b20922143c7ed050b208c183847f18fe41f2141c6bf0c4105be0b7828185020cb473642819b160c8c6c8427584ea39e200fcea31cde0c7c7424011803e0044081427fa336230a13dd1f3045d09d675c83231d3509be10c8505239509ae1358e8906363a92135c31f2511098e086830e848f3aac76383291d0108fe7598e98847b375c6ed831f1ba908ce263830283fb2d9c5908c05184e19f461041f996e2312c61d8c5502af053423d815683d7124422841ad9fee50ac1d5875d0359079e3fe81dd080e078e27492df049d06b615082a30ffa3c9a0d5c213111d067658d84df1639027e12f809f03fd032606482c5059639ea064ceb105823a0a030cbb1029a01846018b63041a35aa030c14d03562d949ae8c0d0d6a284450a847900c2307c0ce8eef163e06e41fa87d123960324468839b209e342a0ceca151422018460f935d181a1fc435a84790432207c0e6819707ea1f443e987d7033a267c45b88c3136221148e588d111a6413c4808d0b087a0e6c1ce878101922c7c20b917521d6067c92f83ed0186016c0d3c749226506767998909262e342c58f839b019310b433481a680c31fc435a84790432207c0e686cb0bfa19543ec8e3321de171444781a5033a26c44dd839f1e662424902895712a608fc21e8783019201843a386110e3a44ca0d5cfef0299069e1ec845904c5066e3d0898f116901260248f891eae05c2069c69b27720344069817a82fb1a7434980ff0bc2048c2c7804702f9063e21892bb03fd062e354940902560e24105818a831b20743bf88448317043c89a418984ca431a0bac6b5287505c6419844a82df112473e8e9f064236620b4c37f08d642fa0b3c47320b645420b1c1d126aa4d5c2ae812d00ca473a0adc313244e0c4411186a082b318c43164147865a08f20a0c141028e39c41928d8c828f0cb41918d928283368474483211d4900fe231803e827f08642338540826f4d2c7b4941681f7514c0f940f581ea05040a48d3a81eb351c09f8daa81e703cc58a8b1681e72c543ea40ef8b5a17ca06ec6c10b25035635e91228197124c12c93b0818b1f9480740c18ba64eb205ec34b06ae384406a8db08163133471d409d84261ad4a2790ee81234e5c877408f853a101a046cfc3071902260ea82cf0811017e398872f2009016612f81d52309013e32e840f08c63f9201fc411007b196c7f2403b831600d440a941e807320a443e403788e211945e94033a38e1eca018c915096500be4848912805b4dbc5db402b88ce4e42004c7251316259a003cbb5265630f2002c4250409000e17e814f17ed000630180011a36000c002931525a20cfc1a083d3078e0f441de8d2719de34b46988d2319ee00e469040058002346c69583d3078e34c44048d228007000468d8007000634ac0008d1b07a60d32001cceb0002346c20583d119ee07a431b8645040a000c68f82cb04ee1a5c30386050c061a34399800519de002416d8759163a1c541e98d310c1e349c8e888b31e7614e43d385928013347402d802d0006) (ReplayFast.packedGroup 6 0xfdc08f807681a7084c11740c78b5a4312004c25d16a200240638cdf0a32034a063c00910d6031a092d35d0299031e12e8009169e034c66d812516a1016e12d90310c7e4082004cb5104ba0024331841b14f229f466e814d038e1fc49ae8cfd17d6337c0618c9b043e20cc24c846b19fe244c48b88fd12ca407c1f683e927fa43ac0f8917500b61d241cd87cd03261f5c0cf8199089623e447d845311121dec3c440c38fe2071c35a841b0426207c81984630afe23fc4898915122e067c0cc839f11fa24244628fc712ca407c1f6843d24be43bc42290eb22ea016c06187d70f02069a004c01928720064004825d018e21d400c849719ba03745f580f188a6022a06ec23504ce0152063c25d0012006443e856b16a250fc5f540bd9e361f140b8855b0f0a0622004cc9b0032002465980c715de084c35980e9017a08ba063c019001232cc43a8cdd0032031c24d82130d66207c5a88cdb0836096c7b18cd308ca416436385551a1e257c48d40c7818e2faa004cc9b19ba006443a80f1003233243fe80dd15de09745f58cdb03ba126c0ce800902ca0e6c1bf846508063adc21183968013126c0ee8b5108362bbc3fe86b5103e084c0b2839b06fe0e8423284030812244c48a8917058a2e5c211829311de23147e388eb027605140fe82d306e22534422877d0011097600c8cb2833b126c0ee87fd0da217a437391bd09d2093c34d85b30dc6193206ec6b5103e00646648cb316a229ec53f8beb19b6106c12d849b237a1ae42f6911d0d3a03fc82c859301ba2452078c019018d03763cb9018818f32cc9f48b5080332e8422680188087196c2bc4019803221b466f887119b6421464d40199936031c07880dd1992067453f8a7b008605344378cdf0cda084c0e886b31f76270c2168019118a4b4c577819720f5067666d8c9b19ba084c06380f101ba3324254865b0af22bbc12e8fa308ee067212ec255084e123c14c809f836a027a0e7c27f24bd03c607881cf10e2326c5f58fb319b5073e07880dd19922fac64d8cdd09020b740ced3b5039d03c60ce8c9b19be031c5f580f110de336a078ccdd08fa07847f780f083f311641f8415f884e3e6a063cba102be09bc06e8cc9059621bc245825d0c3e031c76f81db03f22bbc0748b5119be053417084851afa4ab49578d4d282a020c66042e185be1f1c94a8d8483f32d4413780dd02be0b2c43784eb1ec609742458edf0c92031c4388cc919ba29ec66f814d1032447420b84850cc607e458080a30ec644a2165c26f10e20b2a16fccdf0f76334a165cb5104de21bc66f8cdd206a2faa0afc26f10e2057a0fcc14d19a60bc4660415f84de057c66e82cb10de326c06e8cc9029a3eec4e18fc7276e11640fc423388fe457a0afccdd04de057c165826f01ba09747f6820b19922064119415f82be2d4216ec20d04262f320afc2dd02be326a16ec26f059721bc66f426f889a09ba164cfc7118a41a434383b284df326c5d08b5119b609bc16582c885a30eb494b42cb90da337215ac21320d109be5d08c9b01ba3324109881f046748b40e7c4591895061e183836c81bb113464d8ba101ba337c10987ed08b20a14625415fa72a2faa06ec86f0aca013c66d408188f20c1c137404f80762e82017c02f274100ee0af8cc9009e020401d81870daa037443e41658426337423283a1103e00bc21d40dd9966316c36e849b01ba07443fe84e10d52094c8de824f0246005488e84ed21ba1b6c4b788c52002065ca1182b52159037621a86dd0f5a20a48d3849b03a21ff427086c10202094c7e79141237a093c3e4911d0d3a03742ca84ed02ca0b720d4d47d03373c04146418782be02040a6803f196504fe0738383172d025621e843b0f02066ca16403b82be020404a804f05a20f6c0f08cb3027e2fb44be8465007504fe0af804f01020b4404a8cb307b60784233811399ba03c601d897c812b057c04082130d520254659823305950256664815f009e0204168809517d60c640ea81e104261aa4664813f08ce061c089840b200208bc5778197006a29ac05590dd0db6073c4b680bf1e6603c47e2889b039222bc0d4409597b225f44b68f33012a4894577811914d632b2168c15f0102053401f82df17b10b2e5dc897d12ee24748d9411384261aa4089418791862314799896f066d02f646280bb922a0e82040c04f02be1aa417080bb03a20954249854d10da075c7c7824f0d3602043fe8427030e13a491a81e324b216cc83a864f017a2bbc36c896f118a0a3422c8cdd144a25340cb818e817b109c12a852f05310206354845901022bbc4be896f118a0a34625408183a20954249824f10da1aa421a936119ba25f440f808112de002c80c408183a20954249824f024600546178a23010214bc2c040bb82be013c17080bd0922109c7cd886d0736084c3548459059625f44b6896f121223147e3822f19ba207c05d884485972ee4629897d12da242423e8d0a817b07844368647137624344be896d12de3ccc46282d1059602f45e242e182be421466f42dfa6da472a16ec8b306890b4664191cb17d90a36109940881770c9421f404f82be013c5a8828d1965013e027815f19920b443fe84910daa21b45a888bd12de23144b68f33242e2fac0ee8421030e138453f8cdd0176253492f8aef01ce116487b42db88fa00ee4b6896f1212)) (q (ReplayFast.packedGroup 6 0x4d7435a80d70cbe2f847c68be506fe11ac67f80e900fd035e9fe89ab123a33fa018c0bd0952035c13082570062512c19ec0bb17a100c656c8ab90426207c01885e486731ad47cb90ef17a90bd655d935d15a509067ab832c81af095c130936880bf017c3ab40bd895221d405e82f501ae2d6405d8b3a81af02f41208ca104260bd406b8ccf21ca231448a841b096e04d467042df87423282166c6b70cca0cfa120c0bd05ea035c05d841b192603a41bf84b7059a245206bc41b09520bd409a82670d6e199406b814d03fb14f448b837f096d035e332822706461adc36686030ffa126c0ee83eb1e3e138406b82df03fa067a06bc1dd0ffa108c0cf8f47053a26bc417824101ad0bd605e833d017a106c19c80bd05e90cfe29e8917113d0cf65ac8aa51676096c109881f0bca2c44018cf33121200c42338d068673096c56c833515e90bd617a8bf1066f4fa465042f588360bd419ad343122a416217ac41b212e2f4210ac96524ca16e431240bd895202f443a404f809e053205ec4a9017a04d413382f50d6e04d43668603043e20cc254821509321fec21a814d08220dfc23585b505290bd60388266817b12a443a84a9017a099c078814d02ea2a92038c499043e20cc35b860300e23ebc17a4215843e20cc7f08fd9285502f605e825b04290cc635b86650a7a234c7708bf0842b4d740bfcb1102eb1adc33280e38a7a15f205ec14d04b61b9c05e86cd0c06199418d81bf01c611c4099c8d708a6317a05ec6cd0c06199405e831b03be19240df8497063e20cc1d587fd042a50ac5f88b1110661adc366841b0266065c0ba820b216a0cb49979080826720cc35b86651382505c06284d70fa21ef419682231eae04cc79c9299254e05fc1b984b7122a245c7e38965108218943bc838b26de2f9205ec497063e015c05e431f863e48d2071c41b01c50cb635b86030d9a1a8406d844b06530efc1e0941680e31b3435b8603043e20cc350855b0aba12648c585350cca089c8a98029230601c478f900b06471f94a3342bd8f760af433341ef843e07ba18fc3c9063d0c8602f876e83fb10240fe83bb282d089e0dd8226863f0f2ca0b40998d6a03b404c90688063119c9a18030817b20cc09484970bda1adc33286030d9a0c6c0ef80bd035a0f3c27a946c817b0eaca15849708463fdc14e80bc86370eac24b87fd1f0e0b7c20441298bda1adc30185590252501411080f9193a3d5a189c49b03ba096c97a84e90b66093a03fcb97122a1a1c35a88c51f8e01fc7d341158f760452186c6b301da0ddc5cb402f842600bca0e42959d563a441e583c7076e0f2414a8ebb1cf23aa46ec81931f06504a17fc38b18f10bf60ef829b080906ae35a81aa842f098410b422595de089401d42f99eae00a4186817085ef180c29b40bba68602ea17ad3d11dcd0bce19c810885e311949c842ef906e33d2176c7870f61047e08f82e584c207447e78f63002a0b92174c42f0152473a173c6c723c90b968288029036a0aba171c45d0725054623a815085c311cc7fc4063827e018a16fc64d0ebe282a093c6af024d0b76165840f263d03460688062841f037c5cb4127908e049c10742d3847e270a168d2670c290b2e32b8690858b068432b80e48547075421287fd25c6126c0cf8253049e078c091801500ed0a661a48436851f1eac970427f84ae446a137c46b06f6103212ec25323a907f60ee849b0ffa067c1dc840881e3126c07841f18bbe448a0d8c909086d05ce270842308060b44181415d82e6057494841a7876e10220cfc7fd09364cca0cec84f10f9066622a887c804b1ff424d802480731d4c951897e804b00e4434401384fa004c0128277037a0f6203ac1d10da2101c03a91a70baa1a643af8f4880eb126c0e8875d25be0a8c12880750d3641d20c4c061176505a6207926b203e245c8574167a1fe2cea0b2c46b029905168eb8c9e82272d2c5a38b591692207c0d8410782463d7a072c40f21ea49aa04ac40b20b1013e1bf8663083611ac0e387f106b212d40b4941b1226245c47e8965203e0fb489f926b020e0a5c38d81930f1623ea004c019001232cc027866d0226095c04a8cdf08e60394577837f02ce0ea435d8c9b0dd2442c6e685bf029a051408784111b5a12d4664891901d250c2072ccb319be1fb496b8f631992334c16f8667138e250c8ef83911981025612b81d119660784818886b1936337410984650d6a207c0b28aef06fe0e841628b972722244c48a80e901ca1f5c48488c51f8e253404a884482cb095c0e89031193619b44358cdd103e119453f8a7b25ae3d8c6648cd30d8e15540b1814d0fe21044852842f18420a541bd84af122623f44ae862b07d9058e12b866d09361a2c8de84e9249e434c34d85b320e9044e6598beb0c52512c577404f803232cc0048cdb009e044c5f5887b02c62bbc2f8828f193642a40a6416392fa25dc48e896f118a1aa41298e0519361194800909d032e281461041139966336c4be896f118a25b479981e1041a11c476d920920d206fc625887b12fa25dc48e909d184205347c38c9b08ba044a08ac115089d051633686cd03a24f9c00c929304ae1f1c16f80211c56345443a83970d761ba421785a312c2058c24f413b8d720674374407b8eaa01ec94f407784a64dd431d9423085202a40ea8fcf0a5e06bc88e92ab0052) (q (ReplayFast.packedGroup 6 0x400446489390426106c8898079118e1adc33287e3200a1374041914f006233642f18fc90ec608520a5c0e30836003443581211946052c33d8f9f17e5052e006886b0fc6403466380e3083639240cb883b15ee034604181ed1172231422e80d08243115400640e3801a39240cb80e3162221ac5ad8e4b08ea083441d919b02a202d441188c3209e08a421e845d063a014a071c00d0d6e21ac5ad87ed01c63d8c97a867b16962d1c15e8b4881c72a94006886b16b611540a58b3a80cb140c33387bb024100c666390631921006e2588f292689003625480310036038c006887500ca024c0b1c16317e10196071806515e900360718031003612a443a800d01262fc4063c7fd0cca1adc30186cd03ba0c4c326400d803600c42548065001a1ed407188750ffa199430186cd154e2b6c20d8f9f1576077406340e38062006c83680e30836102c0188055003612a443a8b110ffa1ed433286b70c061b340ee91bd093613a40a3821d049e19347a385a9062604b2071c031003641b401880550d6a1ed400d86650d6e038c0f385e71e4640840fc8213103e2c442f29343134222e45f08be917ca43c41738bb1084634320fcc03101c601540068bd083cf038c0188055001a019419a8ab481c7006c33286b70c061b3425481dd01c621d4189904281c7006c0ee80310f6a199430186cd0952038a0efc03f0299076612982e8836f058c2d541478936079a036c281065601b205fc0bf028d02ee35780ba82bf12440af409f885a027a0d9c6af036505fe34a84da82f7197c7d2408b892a022a0bac6ad06c504ee129935281df198c2e140bb8cae184a05ac4810a15022635a82b680e309940fc401b806212a400d808901262fc40a68071003602d4044c01b00ca00c48a5401b80621adc332807103a206dc00d90c728d206e45c3401b806201c420984a9003621d2038c0710112053400681d881132d64038c00d00e205d40a64071829a0cfc59d400d80e200c400680bb0f6a1adc33286cd0c0612a486394690bce21d441987fd2856125c83a80890eb6144400b878d088a1a8205dc031001a3f4403284a90176106c0778093162103be5538055153902ee018800d1fa212a4038809317e200c40068fd100e2431ca3487b50bce12a4049887528561edc5888497106600542df86b70cca1b3430186b5065a0c7c18d82230442077c78e927526fe3ce494c87d102f60dcc25b8913122a245c49e8fc712ca08544208843268a1de4341862f05fe16749b78be280e300c40068fd100ca452a006c4a9001a01c405d80ef0c522fc2077c06505e902ee0068071006212a405d809317920cc458940bb80ca2b4c55d834b154d02d63f88217006251a403286b501de015435b866517d22f8436385030cbe1be484881b922c61de43e885510402445c2e281bf135219fc455400d806202d4a34806500e202ec07780550d6e199437c81b90566458c3bb877927ae1544963800d053d02d6018806500e202d2077c05525ae2ae205dc03100aa01c40bf814c816b015455c407180621adc3668603095201c40f7887480e31ed42f6807110e9019605a8065006241b205ac0b500ca104c254803110ea04d400d40b5824a02d2032c0bb01de01946678ca10d6603a406988c5122a0b7a05dc0ef095200c443a8665017607f409d8065066e02d20fec065029a07661668ca081df0194077841b16b103be25488750cca1b3430180ef03b20c6c0df93ea83b301945ac834b029903be2548031026a21d41a880b4817701945ac40b580ca2fc203fd091079603aa032c135006212a402a807f0176104c43a906d00362f449a18915113e053200dc1b913821ed435b86650d9a180c0e882af036e03ac29d842f016a006c790806510ca3c5a05dc03100fe02ec02a833c817701fc01884a910ea07f409a86b70d9a02ec9b880ef03ba1ff424d824f1f1e3d6c09640ef83b20dfc0778915096e0826208814c81df4d0c1c08b36817704d43da80bb03ba13a424d80ef049d07f6332813b017702ec0ecc14d08361adc33281fc81770dfc0ec841101762cb20ecc4b7122a4d0c59d40e390ea1ff4063c4e9237a126c326821d018e093a03fc031026a12a4071906d10ea0d4403f814c81c700c402a81350cca1b3430184a910ea0d4407183ab0636125c0ef81d9063e082458882410846106c09a84530c2e04246bd42418756125c36686030cca0c6c0ef81d9063e08243da8135285641743fe88330d6e06b41cb82f7079e135c17c937109e2090217cc7790eee36cc6a8813d1c4d082641986b70cca1b343018dad044e00547ab82f902b705c4104815a86a31adc366860300e207ba071c4a9006221d402a86b70cca1b34301835103de038a1a8c4a9006221d402a81350d6e199403880e39622038c0a6434f9f1a0f54806434d883612dc48a8917118a259406885b9268901767ea867f0fda11bc42e841b096a071c3648663213a199c3dc835125ca240c47e8f851156267c8ba805d227e4d1428d871b0a0d0d2e35b86650a7a234c77040998f360262177c3ab08460ffc14e829b1eae0bba1a1c83510410d06331820d231e11d43e890f924dd02f62398465194900c6254803110e900160ea8004806302f412b803117e20984a258af4806302f412b8261006205349ae807f15710cfe9a1868e80ff1adc84887d10372) (ReplayFast.packedGroup 6 0x3f44015406d808a1464032800d001200e456c8c910cd6146420d86550fda0dfc23986231e5a12d464c8763122a14242f185471e1a13740d9404580ca001c35d8b4725ea0112032c07d00da146420d806504b63d8c00680090caa215464c802b0f8e1eec8258e450ece108c602407d801a002403680650ad600aa036c039000e2cec62e83a880cb011428c806500722b62032c00d0012011420d81a1000e20ec0684063800e20ec029806302561a1c9e78912808b00e459d9483075100060038001008a021c96b800710d63344006800904c221ac27586bb0cda1ba42f385bf21a62a546638cd903b21efc2818c29055e1d9c45f4045808a013e4358006808b2fcc0038001008a21ac00386bb25ea00340048b5b198e068420d9101017643cc463852324c90116003886b0072328a000c00710d600e400386bb10761b34254804f0cda011402e839500a6019456e8abd03a2095c232830701b23a6c000849f109e21244f88e9f0ff20f44036406580ba001c41d800d00121abc01c8ca304261194031405d88ba001a027caf7008a00340048b5b15260382022c37f15ed00e622a8006806f19543ec82d0800f20f4003402b829a46fc45b901f1fba245c02e40078056001c2548629006d001e0158007006e51340b18007006e2fc401580070072434c83f869316f22a3c0d782e4807300ac3368007029a3314208846b03b2309c1bd8f2b174500de027800715e900ae03280070072011404a87fd00fa00ac00380650d9a00dc12d81dd09d246f4887869b25ea0c4c32686e316b2106c6508cc521e602ec232851f160500de5898bd30836440401b8f18812b0534015800700ca32840c88b5880fb00ac003804f00ca2a9c56d841b2202119478c40458056001c0328b5d194a02f420d8f19220100ae0158045095218a402780070056011403e90a908e22b4c2088ee11e66244ca0e845300a501f68158af8808b001c0158045221642a45fa40458056001c02784a9008a09fc5f8404595f22fd454c811f252500ae015800700ca00e629f8b5880575134003804f005600e42b58bf0807303c455d402ba89a001c027806500562d640a6800717e21fc403282cb112226ac89f8763203e245c0d08833000e096c24c821f0ff60544235826f06e637249bd8c2680572a9c670815115a5001e0328007009e12a40228629007208343ec86af08e200ac56c4039809e001c0328039008a12a43148055046a4da4092404580ca001c022820d0fb21abc238802b04e62cea022c00700ca013c01c87d904e60494238820d1116102c4d981bf026500e625480390c522bda01cc20d04e61f64357847100722cfc015c81f155600ac68489b0807309cc10687d9095203742298b2b061a42ac66889150bda00e47e3879709b100e610686af0caa00e4308845309ba2cac2c88377041d00e635c820d1296255479988cd021608bc5a680df03e1001e032804f289a001c01c80450cda06dc03e826117a238cc0cb89f080fb0194027944d000e00e402281b715710116032804f289a001c01c8273008a2c443fe82730fb21abc32a86cd03ba126c7b1825b09c200548de84e9221e447434d869d0f6e4bd4189864d0dc601f459d8b4916962d1c2e0811280fb03fc2c790cd0b2501163fe82730fb22a7455181dd0936119455581ab137a0e6c48e8095080500e601c804500fa05343f884110a8a2f4203ec6af029a074433687d90caa1fc420891b90a8a065c03e846b02960dec6024045829a1fc4208854515b100e613981c0800f51340328273009e001c85480390ad62c4201cc0f11539001e13987d90d5e0034003827f007209840a687f1082201148dc8197140a0dec5d840458fb219540904039801a09cc003827f0fb2195406b8ab2800f1f6432a8195162220cc3ec86550952126410f8f6304b6016c3fd918b002a04e4818824d03ae44740bf81db03f61b7c0a687f108220484230837318be03dc0c280a1014601142198039029e001a0cacaa108d6520c0a5c4110295047e0ca811e82973cac9fe404fa8960194a26814b009e2fc41bf81c5036e3284109825703a219b4357846507422e5c48a891701d223144b29001032e080c0a68ccf085e25cc6138ba31989069e0d3819e838b2d6454680e0809f2fc4078827f086a013a0a8c46b05b9013e0278b588297513403281c506fe05440a587d90d5e0bc45e841c580ca51340a890a90fb2195406b814c829706dc0a5415182a209cc588415184e61f64357815106fe0bc459d41c19676308c0a6415181e2052e32a87d906fe0534090c7f10822038e858881081c3106c0d086af0caa42ec25b86330382071448a891723722314786901f21be1f6c11481b303da148c070406580120036006861d00c901ee23a807a810f21ac5f9406581c6106c00680870a320d04032845517a1019607180870a321fb442a841b0d6e052c0908c9302a24bd412d8f6300621ed464c85bf00c9054607180870a3204843f6800d10762b6422e805307060d320a5c0e3010e146442a841b001a39240cb87e31076403422a867b0062034456c408781c6198c20d800d1c92065c0a5886b17e611c4043414b8296038c20d800d1c9206ec0cb86f710d62a5466886b308aa328c80088c5122a054457b825b0b1244720a8c0e3001a39240cb814b10d6334435984551946))))) (q (q (q (ReplayFast.packedGroup 6 0xaa421187b7033e38ec7558293072a0b54427817906e205b47408ec71d8602fc6cd403d88ca001c331841b0fe2071c06193fd00460fa41f6871b0f9a0a5c1e24035806a003622a800c805f11940174035800e00046728519193d00ae0ee849b0ffa069a011c7f10822204a00fc7d10fb242440044007803e0834003897d12da3ccc011800108e208e40df802b008a00f401c800712fa25b479984710476045c1068239039607244bb891d21563b844b788c512121aa45188a2f1876034c80090ff007e00d41a48885009e10f201fc97d12ee24744b68909053243fa01ec42f0952414a015c01f000e25f44b68f3308e208ec08b820d0472072c0e481bf12ee247486c8ee112de231448486a900460004254802b007e00f4069900121fe00d41a48a1714363af201fc42520a500f686c8c0480570a94003401f800e00f401f897d12ee24744b78fc7118a25b4484801f236600ac5f8845d177900f600f8bd1007a001c4be8977123a007c0328453177900f601e8023003e017201ec1650046001c4be8977123a007c855803d2152114c5e0403d841200f4003405da1522fca027c8f717f901160318007800201740278001000e01dc02280b51326033c04a80230c3a0024854820d08e23eac0cb83af03aa1ff421480a90156474c971820d0d5e00042598b97122a037c4628a87014e332c834845d189d02ae238845d041a000466a8c9f189e042c08c8186812b083401181d50002187400486af084a11c404a84191849025600093f3095212b448a88c5045a065c055877723ce0252067c00115e502d60008ce4814f1b042f091230f52413204ac2e31d6101de092804480eb00045f7406da0be0532027d44b008b00045f7801f809e008c04a801f12fa029c4bb891d008a01b409a807703a20c64022806d04a60364005897d12ee2474053800100ea02d203bc2a3236601da05accff23662fe2036c04512fa25dc48e806d23662b62036c97d12ee24744b788c5014e1aa40e880e703160a3411485d3032e301480b8c90808b00042548b7512fa25dc48e82090421007e04a8023008a007c15181d10632381412980d9001600040368075885e5104104884f1c8501b60e882531c0a0c6406c84a9264e0e4c7bc86d6803f011404a83190046000425480a300da10bc00f849b212600943c7831909520e5400084a9033a0ef41358465193d007e2548319072a00041bb86d3288220a430e8009003e2b3c56b80d1060e104474c8e1f1a6a3aac3c9824310a21a8200fc6af00020c641bb944109520e54073801f082231842328213027d01b6000837700460744254806d084a126c3fe819f00ea0a4c334802500121edc96f86af04a2082c05a8913122a23bc462940915ae1194183836e80db008c06b861d00121abc0008af300da2454462828d193d007e18c8d351b2e04240678e070d82490c08187f9003e01346eb88531d5a183c75a40d7863212a422f40d188d62b3a05bc1090d7a472204ac095016e0114070897d12de2314354802301ae40040cb803f01a225dc48e8fc712da242432d90ff24ba00ac205811319c21174564411384a609740a340e18046077c06bc0d100c60a8c56c40d192fa25dc48e83a1017b001c22e8c3a80ef293c5288add00ee302205bc023016e42a402240b7843e025401180451c0a446c24c88330ff60ae40a68ac912fa25c44b287f10cb61044409876312ee2474137846b158a3f8c1b980b681771af484840b78516100205ac4b3096e10642328c02814711540034095800e11740008c4e810f000464f407d904e0c2c21e407b8ff60a52036cbff096e0dfc1bd8ac280cb11cc855402380ca01b4254800104d2008c0498039161625f44bb891d236606645864065800200e45aa897d12ee24740328c5f02cd0196000803900ca11540458aae80db2a94011897d12de23144b68f330d5201b403d9409041a2c4203dc0390af62c2a036c065000212a413680391fa22d54354897d12de23145948aa5051a2cea032c02300c725f44bb891d19fe053202ec8551705013e42a804580022e0a01cc45d000d00c67a381dd02e60c0c81b8fce80572aac05b402380022d52006c001155d001ea208001801a12a40008007004618a400486af107600e4018847505b20174029802b167500c600684a90002008c3148009009e14fc5ad402b88ea083441180b50752231482780d3063a10f2011c0230056018c0184023800200c40158475041a001c41d802308a6014c1868aea8047000401887ed041a008c015800710762bb4229805306ee01ea018c00710d62bdc015d44b0003000401580070d760034022866d007200245e8821310461fdc4e1803125ae09845f286e9047e49da018c001005600e45e88469001a0024357800700622ae2022c001005600e4588851917a100ae015804525ae215400384eb1ec61aec97a8039001a002412b866d0dd201b40328c91197a32ec109882305a61fda036c40b0832473c09d80a914310196015804525ae001c7b186bb25ea00e400680090d5e19542fe866d0fda1b240ec80650426208c3fb84691602270ca3a876712b6155460e406599320af46494045808a00e4031c0070fda20ec56c8213050a11740294045800e003400486af08e600c622e806280570194006800910aa001c35d8045083601b497a825b0062) (ReplayFast.packedGroup 6 0x1164029845b0202004433286b702d22bd2008c45908b600640d08af503c2039c6bd80111b8d0406226845b16b232843368157040e4d9c5f840d188b211340808175155a11645b883792445033e3d980d107aa033a0bac175005e006433286b702d22bda0bac7ed2112006433286b702d22b2408e8ad882d3488c6a58143027a35ec1848dae82030404583866d06c207fc5c081970372498c00c4101889a04045ad81518cda0d840ff81970372006471992630fe2319a080c459089a1fb4080814b9676047459440d396762a940698b28820307fc0cb81b902ca006207ec1c3041a1abc0d08fff208103ee2f6938a81ef502406ed1191185036e9618bc2818f3dbc61f406d8cda061a00dc06d003605e4254800116be18a4583800127d22e342298b710386106c331800113f611c41bb9061096242ec07d86770d0e24540cb8151174101ce7b1801504b615ac01581dd093613a422f82790eba078c14d8f1b03ae1f141c5828b01ee0a82036c0010036096c0bc883b095221d40ab8b07083601b42f6805b0cf6117c5c68ba102022aac0c289bd06e6247423284ae80db00040ab8b070836006c12d8179107612a443a86cd173601b40a680c71742180c35b81ef171a01cc06d92392841036e1b987b50d6e035c3e8819126960f240dd912f0606036a039c179107612a443a801b00022e6c036814d0d9a055c583841b018e2e8435b825b0c0607bc5c684631ec62e7ca348b950a061ed42df80d70cca198c4fe8015029612bc3e88191122e4d2c7f983c90376123489786fb223a03f4180886500e5031e3f8883b000215140ba8b8d08a6042a036c0011ec62e7c2aa86b10d8e096c2b580c7237a2e345d0820b18d5006e0bc883b095221d400d80dd00ab0004254803516be01549b4806c81bb006c0bc883b095221d4000803516be2e3410c846701ba4fe40ca814c8037064c0bc883b095221d40ab8001095200d45838663083605a40008157160e106c3318b8d003600045c684a902ae2c1c01a87fd03ba126c0c6819101c7048420d8663000212dc0718915122e18cc7e3901f155641145d0834f1729064e0bc883b095221d400084a9173600d40c98b0702ae2d7c0ca814d082211b40e68fa127de4e9c5c64195800242a49c98b8c832712a401a800103c2198c20d80dd16be03940b4c45301e22dc40a683830fe205a40ca80e281cb106c3318001171a064c00dc14d0fe2118c072801b032b065c0c8419380022e3420d87fd03ba126c0c681910abe50820c8c7d10fb2505c5d0418d87920efc201418784c2203a0bcc18702ae00045af8187095218a40bc886b00022ea40a9c4a902a600d20c5c39502dd061e0bc886b08aa04cc20d817f80022ea48318b8c82f300045d341498d6e199420b853d118e08a40cb94170fa20f2c8048d9d0292365a0abc25702ad05cea0685e482db230c46388cd12ae25944a789bd101a18440aa818d0e8e1c7428a881b07e5059e0cb800482cb19543ec86ad05a103ee20d8fb903461ab43ec8663096e03ec0718915122e1fbc3f58f0d1f8e259430881552756189438e8523103a0fca0b1c1a10169055e33682af0792473a0aac6ad27e1054e9bc891305c103ee331841b038603ea0a8cfc71f4d04fe35687d90caa14ca09dc15327fd005e00b924c826b0554037824527b100d601a8aac826700045834117996a00045d240dba7922e4a028c0db00a2045a095c12b06f60df4571412b958a0dfc6074127a2a60942092d3611eda4d6410f858a82432ab41bf8b92823f2ab45ca8083160d045e0868316822701d461f410b96e22e6c3cd8ba682071e6c668400f8006113418c83d1001e027c92781f722da05ba007c1d7063206f41ae800f061e05ba070c15717a1035e1e983d11db9013679b858d0b26013427e86fd0665008633680211b5a0052067c0cf269500863368961249e36b401040d381ce073a068c9c1019f160c3da40278fda206401340c381262f2a05fc00b1cc502f60498bdc807f068435788c525d200fa05ac6af28f625544a788cd136e08c434393f08157002c6e840a39c6630f204ac19700a61ad401b8c54802300448d1408f8cda01f2043c9c10cca1adc9ea407d83a24432020c041093901ee93482ec80ef252c4aa8fdd119a467c42c4075996e1e6c65540658002039c0768ade80c719d4777405d8912070c1068eef0cea1fb4776404f8c522b8a022ce33194500fe35785fd1e1a256c0d9855323fd00f63f68c8d195232ac6578823046500e63dd8cae806b0004571402f8fb2049a012ce310671001e35a8fbe8003001ca1f802512fa25dc48e8007083612dc1bb803900022ef2012c00100e900361bb846b00f50006003841b000225f44bb891d0422003400386630836497405e40238ffe023a006c00d01e2018a000c02308ca00040518c9e8047008c0008035095200943db80a3000e106c01f8377096e244c477802b05260dbc1838086804705340008007083600fc1bb84b7122e2594489890911fa198c25487f1038e11ac13882c501ca4ff401183e90e361f3443e883b0fba265447a8193042600bc03e86790cfe00f426a892c807f00e400080a3006a001c20d8c39144e28ac10984650962244c48a891711fa24244628965220201f401e8c3127ea126c003841b0962244c4778039000212a443e90ad004a)) (q (ReplayFast.packedGroup 6 0x2d22022c86f089a0014001801910e21334008840b01f201dc036804480ef21c443780d2808b053422c86af089a01c40ff8197012a01145f88ca1199e339c6628c8b08f203b403b8652808b1abc01b804481f3000c00c886f10e24b5c069c12b16b1022e31f863d246a4f1420383ad00de03e2002c01b01a62e4c00280d30022006c0ab81010232115422988751686022c7e641198202034c00d811910d632da08cc0d30036046443a410181a620ec43a800502ae004400d80b588162d0420b802f029a002419491ac800b006c0698b93016a034c00d8101000a2f6a080c455196d001606980b50036001422e8cb6800b034c002801b168a117a05ac0d3000a006c41d887515c60784133802f001202d406ec02517b502d635b866510761b342298833187e472406780e71b0634dc03a8083020100960b98c8c800b034c008840b003600943728267016a03745728ab715c221ac22a845d041a1abc5738ad5187e00148cd819724150376069801b17b602d4069802504ce1b84008801b041a037465b8c8d10d6117430e8cb9187e00248cd813c81bb102c22a845310ea30fc9b480e718e2105460880dd0012424448f83d303a60e5408840dd841a1abc06e822e827b039c3579070816b034c01286e10dca006c41d887515c6099c00f8bdb016a32342299369187e053406e8088816b0fd42ab81670299009606980110816006c09e884f10922144435845508ba2d0461f86cd0cda3e2c0ff8207101e06d41e8864503a6128401287f9016a050209ec0110816006c09e8bdd1686083433693a903fe203c004819718e21abc467413d88162d049d481ff0012065ca3d8955129e23344db90bd02a9036e33691ce81a7034c438886f099a00440ab844d08b2036c583813d17562e3c02984170fda2dfc13a8fec827b133443780d302ae036c5838459089a00445d48b8d16e2105c3f6814d1fda082c485412583d2351a06dc459089a21c443780db00a6339c1438ca081b7004409e841708b2034c438886f0996133425e840b0d9a05340ee8fed0d16093c7c7820b0d361a7434f80db005e315400c86650652033c8e483ff024a056206dc459089a1fb406d8ac9050a2b6206dc459089a1b3401780190cca0ca406791c907fe036c092815908fe30ea09ec0d302ae21bc5ad87ed08b2113406981570295034e09e887110de113406981508287050c67340d388b2113409e886f02924ef4069816115ee2fcc65183c318a905863f6835b177a04745e840d396b6034c588413d827a1334008840b275104f6266801108160064226887110de04f40a4812b02a3339c5ac8143a7a62fc2095d3bd0256050a0a4cba916be2e349ca8b0682871f648338b5b16222cec3f68fbc827b21c4437866d06c207fc0a68197027a339c5f8913d194104f643793bd28f604ae499815481b738846be81431a99009601292f118e501ee301807a804b10ac06d4011803600445c980250022006c65b812990d6115408cc45d19723234086c287187d04064b98ca881fb0a741904005840a00140df8ec121162b9c63980b7a48e0a3205acf37021a0c52012c011003620ec43a80b5004a0f2c1e49417016e00240648b41211203f43f88bdb00e60532064c1570c522f6a012c011003600945c940b7803600445c94025816a004441d887500361ad405b80090cca1adc52f8a5b004a1b9c130825b16822f6c331820d0ace065ca0b87d107a605cc646883308a630fc04c8cab069e04a46548caf0c32303c77181610232198469e8db911a61494a2e40258d6e180c35a883b0d9a024c01294690f6a431c5ed86631952179c655807303de32bc0a68c8d0d8e155428187f1038e207c1098d0d0d1102de05a8011107621d400d80b704c2167c5a040b79076024c0128bdb211201cc3f8814c816b004400d80b50dca02dc5c983cb0792505c09e8008816f004400d8b93016a1b8437286e7002220ec43a801b0d9a2b8c09e8009065203245a08267235a05340808c8d1066114c05b8c3f01ce16d40a441018a7a26dc35a881f05760402064cae30d9a055c84881b917b61f441e98205000a074c0a683f5191a20cc22980b7187e0e54088812b019104f657186550fb200bc5a0815717b608347d88197000a05343f883f5185632344d08453118a022461f40b58022006c05a8b9307960f24a0b80090fb200bc09e8b410cda055c407842f17b605341cc845307ea323209ec3cb0792505c00487d9078e2d042178c0f1c5a355c1608df481a31fc461540b58022006c5c98011003602d40128ae31a96020c6548973195603a41798d7a816b004441d887500361b3405a802f0012199457180d11c3e352c64681431066114c05b8d7a820314f4463894c81a31ed470f8d4b028604f404e8d7b1b5e1f44298934a816b006c012cb410cda203c0ff93a9029a065c9398008802312f422d844d08b2133426584c710de00440128ba708b2116c226802509d6339c00180190d5e1164029845b0fda02d40f081a101fa46e43e8801317e21164226845b223a03ec3d9800f03ee08f205ac459089a116c5ac8ca100a64b5c0ab806d03fe1ecc1e8930b048d00960018019027e2ea40018019027e1f64275815116b6068407e867d004a02d40518a4f223a03b407d8c96802321bc26384cd08b6034467384cd098e21bc068845b174e) (ReplayFast.packedGroup 6 0x19941e586b7018a3ce452f80490049001e1068003009e001c65986b7003e004c65580e9013202740634013841a000c35a801308a642a461f80f70299004e1a786b721220f2c0dc83290cda000c52f883b08be32341fa814d03aa004c4f840078006013c106883b0fb2001c65580e921ca02744668c8d137a114c0898840800f19543ec820d0006013c7d881a50bfa1b2c52c86b50aca001c6468453215230fc0a694090fe207340b640078d7219543ec820d1f62065c33683f5000e053437389f0807320ec0018874804f3d8c00a825b000a1b340134037a17245d2013c6030cca1adc79c94690f6a035c2eb816b02ee0f549a581370ed61bf43818345223a2184028402184ae00140e88289000610bc05780a50136023c2f983d1035e483418a818a803b074412b86b700fd006e000846702424e42009c6b921221f8430186e70cda1b343fe907521264b8c202876110ce0b3c1478cf3026a0352003c6550bfa1ad4877809d1362037c9028f430035000e438886f098e132c26684bd000a11340038ba7175227f44ff8b8d277a004c583801d0006006409f841d082e2d9c0a689a3012e02847858b5e803b001c266887108b22dc4556801d02121ecc08592d91735007600384bd099a132c263887110de2ea42268ba7277a004c58386630fda1b240028973172a00dc00c85fd0d5a04fc3ec816502aa009c0f289b11376255c4a99278802711345c689ff08b22dc44fe8ba712c22d7c8bc84810432270c8278fc7087a055418280190d6e033c84883d304d5001e22c844d10e221bc26384cd097a001401080030032001c6738ca3277a38cc0aa867d032e26dc5ad935f12ca02a40a6932318561054614400790e21fb4009803f0fda000c00c80070071004e001801910de13ac43892d700260074095807717e24234650402188b221c443784cd004204243d9803d18aa33446738af7020640ea01ec87108b211343f6803d007f328408e8052807b008422c844d098e132c26680050d9a001c01e80190cca1adc3da80d7007e14ec313403f9e72180c05c80b3238a019c02f403d8fda182c01cc165034243dc08e8b3a800f00e400c87d902ca001c0cb803c80431164226887110de131c26584cd000a25cc0108c5519ce2bdc65180e7007e00dc5ad867d003100fe35c801f0139008626689730d72113443884c7099612f400287ed007e006401b8021212241b43e8814d0906001c0228ca0807f1fb4266897308b2113443884c7097a0014305803f19422bd402980e7008a005c5ac81f503421f3c6b7404595ea19b40108dad17e246ec66b403f8fda116422684c70fb2059400381970342052c01ec66d00fa4d7c0a6848701c10076810863f0bda1ae47b1801d223a092c09d8047026100e633686b703720314043403781721b3430186650646089c05980670eae47141e983d1282d006e40f85fd0d5a1f640aa915b246226ea008c04b1c59003e0268b40800b006c00280371725001601b8005002212f426684cb10de21c40018019007e2c1c2268459008a042c3d993bf032e0d740c285ef025e00e401e800f00a5011658384eb0bda40840c281830816022c026403f80060064205866d239e4b5c03881ff05d6065c22c844d007b042c01e803916c100f608587b300722e3c49a8ecd175500e60b291b5103e2e4201bc005003600dc022803904b600f44358bdb08ba30fc22a8057034200fa02bc0091c92065c01fc05d191e11f40318d3e807b001401c825b0dc21b9402280370022006c01e803f196e015c41986cd0126105c017845300da2f0c004820b0756125c301815a81270834036c453187e00bc00480991955015e20586cd00ae01b45ee820d083a105c6088c711f0e192404988d1118a0b5c0048323044e0122049d16b0cc232c2036c40b0d9a00bc0048323044e0124026c417029901263018497068648d417781ac807f00dc00d8cb70036001401b80450072096c01780dd001100f601b88748073011401b80050022006c01c886b007a00fc02d821f093204e49488453187e1ecc8bf8075277e0efc0b8403f8816114c61f803f0f6601d49df83bf0126107420b8a09140e2f5c5d68bc301da1ff4a15849705fa01246c1403f8816408431f89b30126105c5e1403d800a00dc022803910d60784008840b0d9a117c01e8f6300e600fc079838b05160bec08893e303b6093c0c1824910ca1b8c2f782b0807f07844ba403d806e0014022803910d6117c008801b017a030c2058093083a105c33e8bad178600241c5828b1d4e199435b946901fa0c0a01cc01b10ea213c428845508ba3c8c01c803f1ec600f465c403f81262f6a01ccc3f1e4617b4863804d1972431c004803f1ec600e43e380be807f030c109809317be1b24411803f1386487a022c037000a0044205801b008a096c06d8b40808b00dc002801b00da0324022406d84c22d02022c093161d00de0028011081612f426684cb10de21c400184eb0032113422c86af008a07840d0806d0026447407d87b3012a314c01b80a2812b03ec001801903421164226800f03ee02aa009c7030e261f9c009406d808a0784437844d000a000c00c88710256050a022c0050006006435785fd10de113427588710996133425e8011081601147b180db16962d645ad89e916761f649de8987223a084c4d880fb05ce))) (q (q (ReplayFast.packedGroup 6 0x1602003c259098e132c249845918a64d342c08021000d008e20b8477016100863fe91ad03ba051c88783bd00464a9c3108f31006100760058010802f002c22c801121a2113423e8c3a802311640018c4e8017002c0088b588027480400c40118d6a002c006844d099a132c2638011002627a44f58b3b16221604109881f0cb600745a58017121a400c96793bb168e0cec5a44017860e084c161843f002e053200ec9e913d6160471b80cb029a05f423b93b51691005e1cd91ac8023002c226801700222cea00bc00b0027000c5aa4011a8fa48047f782da801f3bfca3e400b801a004400b84cd002612f4265844d08b21aa445e896f118a25c480f86d1003a006400581f717e1002e226845900421af4005800f0416084c03d926117a5003e35e822d045e065c06f800f0b361ec413b83d309de1c3488e8bf080431ecc00581f717a60ad45f3400b80161b5c14883471c9900768df838d0416084c5e991bd18c9004e26680170da2004c00c86030386083432e86a908b2113426588bd22d225b44b7810f1e6623143009069045e065c06f8181003a1af40108f370f22098a010c6bd01be18c42cd85830041007690b8c94802708340464011801a004c35a8459089a51f4017896f003223147e38011097a1334265801d17a207dc005884510821a1c3e8822f01be18c42cd87b304ee1ce435e87b109de1c3488e401d8cba116422690d1038645a400e836b06be382c3c78e2a803b197486881c306a645a200dc0df0f2e0cac11b83bd1c390046a3e896f1f8e23144b689090d6a11641099115103e497c4a687d1108a0c940cb832b087e131c1cd83d90996131c2669223024a4c540084013889a000c64f806b089a000c64f800d103e000c009801d01fe2a1c542858100350076109906500321af41a7881f08b2113400184bd099a132c263801d150e34fc5f7858103ee06ec27a859b00430f4c310401d84f209dc38493e1029e284a00dcd3f17dd004e0018cca801b11642268003001a004c629801b164e2c940218a9e8037000c627865d159215e461d401380260034359844d0006006c5ab8aa7167a196c2e88e7f0569006e00d800300d62ce200dd47d059225ba009c01b00262bd200dc00d089a004c00b85d10b42328200bc00319c5004e22c800d0aca1ecc07681090f3613346c1400f8d7a0ec2006c459089a000c006800f18a62ca45648c3b189e51f4017911512de25c400c88c51262407c1a786bd129a31040cb80c0801f1334006844d0006003c5aa8aa5167625f4354819a801f000c22c844d001e2bd456c8af312fa19f433186b5222a084c40f896f12e200644628fc712620d3c35e822f129a211457480df0f2e002c195909f1e6e131c26e8593244616fc0f4939c801f000c22c844d01ce003c6508ce30b42084c35485cb0ba608bc66b8cc5002e2322007c00f0025005e47685dd0f1e0c1c1bc800b065d003e35a80e7089a058ca3e801912de25c41a786bd001d004e35a80e7000611642268c9f103e19f41468019118e23341a786bd1262407c4de8cc30106132c04e884502f61e5c00585bf1e6e4d842c9804101e9003e4628931203e497ca04822919221a1c0cb8f94801b116422680030a1e333c6218ccb15d606a4649400793ee30b2002c79b17c9000e0038001002e000c22a8ba68007005c0098003107621d4078814d0026005c001883b10ea1264419821f086a001c000800f160e106c002807908a62dc400d8aad02ba003200dc41b006e4e1200bc0070002003c583841b002e2e9c435817e802f001c0008b8d0026003c5838003107621d400b814d0ffa01cc24d81dd006a0634072819101c62e6a00bc0070002003c583841b0fe215141668ba08027001c000800f160e198c20d800500f22d7c0e181f3203e245c82b400f800e00040078ba708aa000c0038001001e2e9c4358ba9171a1fdc4e5891d138e250c23489fd13fe004c5af80050cda214412b86e90f7e00d4427845d16e24d9420c8b67015e00845ca8dad022a2e7a009c0070002003c5d3886b1752000c3148152801f004c00e8003107621d4003800116be18a401a9393001d004e41d866d000e00040018ba10caa1f6443a801304ae09fc5c68aab137626dc4a9896528f64ff40cb89f10299004e001883b10ea001c0008ba10fb21ab45af86290036003e02a8b8c800f000c0038cb702522e4a003c0031726000c0038013004a005c655883b10ea20cc5a086630d6a1b340788453001e053461f87b30fe201d40769089250600243e886650d6e505c15383c91b3d005e10f8003107621d424c8b4114be296c00286b900b600bc00486651e720d3c00b919d024d00960018013168220ec43a86b5000e001403c845f191a084c33e8009004a32ac0138ae3016a03a488985b90139009635b8665000a3ce40018b41107621d435a80790cf60d3c05980b500d2444c0158197029a173ca0b4013800620ec43a80070cda095c13f8c8d003a207c65981551c6626dc0cb8965011e27c420580d10299001e00380031725001e35a8003000a01e401c8bdb041a001c5a086630386419492b8009032e199435b9417138203143e880131956175c27d80990dd230fc1338453015a323460790ef083a46c2009c003000e2d040028079041a419400486630d6a070c92b8197282e1f44804814d0d9a) (ReplayFast.packedGroup 6 0x3b644b6896f1e66231411780df002e1b4441480cd0016472c52d814d075e00343408cae801b1b0404280a70a1a1e92005c0050012116c5ed4007800a0024001845b000e2f6a004c00508aa002422d8c8c80130024109800b000a1874354845b08ba30fc1128ed912de2314146800508b600d2004c00b04a6005c15180088017001422d8455191a1aa4002845b08ba30fc0058019117a25bc462828d0069002e109800b0d52001422d845d187e1b1400c88bd12da25bc48488c5056a08b400681970fc61afc141900f09ae18ec0088a5b197232ac45d84f5020e303c657800f0a060534077867f0585004610986a9000a116c22e8019117a25bc462822d032e30fc15a800d1e9e32a2007c63f0c7a001422d80030936108c7a393c5075a003a005c00508b61154646800508b611740864009800a1874004845b08ba30fc183845503a2036400580111952006c21783930eee480c60783751d39006e0e88fcf14be048c124821b14b6414485281ff0c76065c08391dd195500462fe86a9000a116c22e8c3f060e1874005801118d248bc4b6896f12e224247868965003600740a684770fe22e8c21b9049181e0f84217825d0152204c6b281970a46439a00ec00508b632ba00dc00b000a116c65440178006001422d887a800b001400b401982662d0200bc00310e5005633b86750d49004e76c803a80231944653400f935e00a408d826d1f1d003601d82130719002e83f83c902090016002800310f9001e11a822a800b1164003800518a62dc40058459089a000c0068459089a30ec40f86b5222a4804007801f00321a4c35e854d005900362168a29187228b45dd80150926153412a81d11f1e075c12780130d264b340c78c31003e19bc5fb841521b60242005c459085a003412f8011002e002c81c8a0517ee1ddc86d92dd1c81005e12f8459085a11340018c39186211e400a9039140a2fdc3bb90db082a12f47624015832e06e471980188023097c21684590922057c3fe81d5031a016483683c1077a2814265801917ee1ddc86d87d91d0e3a2c15f8ebe801b083435a8459089a0034008800b12fa25bc462822f1876480488a8fef00321f447f58b6a801b116422680111876480400c84cd20d90016002800d174d004e0ea849104aa3e3c0c7801a801b001c009809f000a00345478a910b022fc2006c015001a40fc0a64015800e004c12f8005085a124402c815f0ffa07540c683bd140a132c3bb92f3184d004e002844d1942001c2268005001a00540098bf103a2095422c80d915ea0c1c1bc801680271aa40098af5016e053200ac005000e10b422c844d0922057c3fe81eb03aa06341de801517e2153412a8f8f09d2443c127869d03fe07d4265878f00de04b40b78ee50b5a00ca00dc255028d0056003815f07360034002844d002625f44b6830708fa06c2009c20d0d522b6c073827a801b000c0028ce28017065c0dc86011f860062002c005089a2e3440f8005000e002c3538fad001e1f443ec879b003202ec5cd400b803a00160058007085a1134001800d013e097c00280130042124c0e8824f020a03ac0918019002a051488e801b226d0086226800b000a2f42009cbcf149629249584005800e003412f809f085a207c00980050926074412780eb0246006400a8fc1223a006e0cb827d17390016009865b103e001c006825f00161ad422680030036008400c81b90cd21be481c81890ef205343f890ed0b8a26843e88fc72022001442240218cb6097c22680030fb23f049f88197136e28144b28189222e053200dc00700460032009c007001a097c04f80030026124c0e8824f02460054542911c8027002c0018bee801b002c003844d001a00945e8854d04162b6435a859928f90036003801b002606e410986b512fa1664006401b8016001c216800300360084013801901d607445f74027903e1ad40a682c727e1008612a8bee8037207c10986b5000e057c1cd83c1077a133483684cb00321f649f889b112120aac21f400b841a08d435a8007089a000c005825f004200944be896f12e223147e389650c0208bc0cb9039140a006c030814d1746324200dc15f20da0e6c00c84cb00361362012c44d0006327a011c25f085a1164226815f03d641b41e083bf077a00642658a0503fe1f64981870f1f020c4473a4021903e001c005802101020532010c25f085a1164226815f03d641b41e083bf077a00642658a0503fe1f6438783110559002e10686b5000e1134005897d12de2314a048601032e2b64006c97d12de0b24900911500321f447f58aea801711340018c9f000e000c005815f07820ef4266906d0032132c3ec809d1c5a0c9c6fa400b95e60224461922b0299001e003800b08b22dc2005c007174e001c5838007001611345c6400b903e002c003801d0d4e51f47d6800f12e21f443ec879b1262407c00c8b9b13fa27fc5af834f0d7a0084006858080432e54556811f0ba605ea00ec0031749005e2658e0a8017001c226800300162c145848aff043251f44b6890908fa345a005c007174e001c2268b8d04320e1490b40078016001c22c8b28801b06ec75740078016003400b801d08b2113461d845918a600bc00c88bd12de231435a881f222a253492f800f0fa2065c06f8bbd0926131c0118007246a287a003c797000e1af48a0862109ea)) (q (ReplayFast.packedGroup 2 0x323410986a9000e001422d845d187e0024032822f118a25bc76c88bd109621441129091003100262b280070d52001422d845d187e00d41468527118a41e44b7834f0025001e002845b08aa32340048005000e187422d845d187e32ac6598fc30569002600280070c3a159401d86c104260024354845b08aa) (q (ReplayFast.packedGroup 1 0x116c0008003022d0006002845d000e000422a8b8d0cb6002400090ff1226246c48490030db200545b8400980022e2a003c00508b62e4c002845b08aa) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32033 : (runProg 6 (evenMask 217) (s32033,get4 s32033 0) p32033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  intro h16 h23 h56 h60 h64 h78 h87 h90 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32033 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3047 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z613,(R Z4188 u78 78),Z613,Z613⟩,⟨Z1408,(R (R Z5359 u56 56) u120 120),Z1408,Z1408⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7314 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩⟩,⟨⟨Z158,Z3318,Z158,Z158⟩,⟨(R Z904 u26 26),Z4688,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1588,(R (R Z5694 u56 56) u120 120),Z1588,Z1588⟩,⟨(R u45 Z2308 45),Z7445,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z289,Z3575,Z289,Z289⟩,⟨Z1039,(R Z4913 u78 78),Z1039,Z1039⟩,⟨Z1784,(R Z6242 u16 16),Z1784,Z1784⟩,(R u113 Z2509 113)⟩,⟨⟨Z403,Z3793,Z403,Z403⟩,⟨Z1212,(R Z5137 u78 78),Z1212,Z1212⟩,⟨Z1970,(R Z6927 u16 16),Z1970,Z1970⟩,(R u49 Z2688 49)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u45 Z3119 45),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u109 Z663 109),Z4326,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u90 Z1440 90),(R (R Z5404 u56 56) u120 120),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2206,(R Z7335 u16 16),Z2206,Z2206⟩⟩,⟨⟨Z179,Z3392,Z179,Z179⟩,⟨(R Z984 u87 87),Z4739,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1621,(R (R Z5748 u56 56) u120 120),Z1621,Z1621⟩,⟨(R u109 Z2328 109),Z7576,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z333,Z3632,Z333,Z333⟩,⟨Z1101,(R (R Z4948 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1852,Z6406,Z1852,Z1852⟩,(R u49 Z2527 49)⟩,⟨⟨Z472,Z3859,Z472,Z472⟩,⟨Z1270,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1270,Z1270⟩,⟨Z2020,Z7012,Z2020,Z2020⟩,(R Z2757 u56 56)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3180 u30 30) u64 64),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z752,(R (R Z4499 u56 56) u120 120),Z752,Z752⟩,⟨(R u94 Z1493 94),(R (R Z5477 u56 56) u120 120),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u107 Z2232 107),(R Z7357 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u1 Z199 1),Z3439,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1001,Z4791,Z1001,Z1001⟩,⟨(R u128 Z1660 128),(R (R Z5803 u56 56) u120 120),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 Z2363 109),Z7683,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z363,Z3683,Z363,Z363⟩,⟨(R u94 Z1139 94),(R (R Z5017 u56 56) u120 120),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1880,(R Z6764 u16 16),Z1880,Z1880⟩,Z2575⟩,⟨⟨(R u43 Z516 43),Z3881,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u94 (R u90 Z1340 90) 94),Z5221,(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨Z2050,(R Z7175 u16 16),Z2050,Z2050⟩,(R Z2834 u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u128 Z3241 128),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z821,Z4584,Z821,Z821⟩,⟨Z1572,Z5658,Z1572,Z1572⟩,⟨(R u43 Z2251 43),(R Z7390 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z249,Z3493,Z249,Z249⟩,⟨Z1022,Z4862,Z1022,Z1022⟩,⟨Z1749,Z5862,Z1749,Z1749⟩,(R u128 Z2477 128)⟩,⟨⟨Z387,Z3724,Z387,Z387⟩,⟨(R u23 Z1163 23),(R Z5071 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u109 Z1931 109),Z6794,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2617 113)⟩,⟨⟨Z565,Z4084,Z565,Z565⟩,⟨Z1363,(R (R Z5281 u56 56) u120 120),Z1363,Z1363⟩,⟨Z2079,(R Z7294 u16 16),Z2079,Z2079⟩,(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u60 Z3067 60),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z617,Z4216,Z617,Z617⟩,⟨Z1412,Z5372,Z1412,Z1412⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7318 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z162,Z3325,Z162,Z162⟩,⟨(R Z908 u26 26),Z4704,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u23 Z1592 23),(R (R Z5704 u56 56) u120 120),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 Z2312 45),Z7464,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3589,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1045 23),(R Z4919 u78 78),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨(R u107 Z1815 107),(R Z6250 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2514 113)⟩,⟨⟨(R u1 Z411 1),Z3810,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1238,(R Z5142 u78 78),Z1238,Z1238⟩,⟨Z1987,Z6933,Z1987,Z1987⟩,(R u113 Z2713 113)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 Z3134 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z692 u16 16) u30 30),Z4350,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1447,(R (R Z5414 u56 56) u120 120),Z1447,Z1447⟩,⟨(R u43 Z2216 43),(R Z7339 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z184,Z3399,Z184,Z184⟩,⟨Z989,(R Z4753 u78 78),Z989,Z989⟩,⟨Z1625,(R (R Z5757 u56 56) u120 120),Z1625,Z1625⟩,⟨(R u45 Z2333 45),Z7635,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z347 u87 87),Z3639,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1108,(R (R Z4962 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1859,Z6426,Z1859,Z1859⟩,(R u49 Z2531 49)⟩,⟨⟨(R Z483 u26 26),Z3863,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1279 u26 26),(R (R (R Z5189 u56 56) u78 78) u120 120),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2028,(R Z7055 u16 16),Z2028,Z2028⟩,Z2777⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u128 (R u94 Z3188 94) 128),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z772,Z4534,Z772,Z772⟩,⟨Z1507,Z5493,Z1507,Z1507⟩,⟨(R u107 Z2239 107),(R Z7371 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u1 Z207 1),Z3455,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1005,(R (R Z4809 u56 56) u120 120),Z1005,Z1005⟩,⟨(R u94 Z1665 94),(R (R Z5824 u56 56) u120 120),(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7748,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z372,Z3694,Z372,Z372⟩,⟨(R u23 Z1151 23),(R (R Z5032 u56 56) u120 120),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1885,(R Z6768 u16 16),Z1885,Z1885⟩,(R u49 Z2579 49)⟩,⟨⟨(R u43 Z525 43),Z3885,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u94 (R u90 Z1345 90) 94),Z5256,(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨Z2056,(R Z7180 u16 16),Z2056,Z2056⟩,(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3263,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z826 u78 78),Z4616,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1576,Z5663,Z1576,Z1576⟩,⟨(R u107 Z2272 107),Z7401,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z262,Z3500,Z262,Z262⟩,⟨Z1026,(R (R Z4872 u56 56) u120 120),Z1026,Z1026⟩,⟨Z1768,Z5903,Z1768,Z1768⟩,Z2483⟩,⟨⟨Z391,Z3739,Z391,Z391⟩,⟨(R u23 Z1167 23),(R Z5086 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1950,Z6843,Z1950,Z1950⟩,(R Z2651 u56 56)⟩,⟨⟨Z579,(R (R Z4106 u56 56) u120 120),Z579,Z579⟩,⟨Z1383,(R (R Z5294 u56 56) u120 120),Z1383,Z1383⟩,⟨Z2086,(R Z7299 u16 16),Z2086,Z2086⟩,Z2999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u60 Z3075 60) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u45 Z627 45),Z4293,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u60 Z1420 60),Z5380,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2176,(R Z7324 u16 16),Z2176,Z2176⟩⟩,⟨⟨Z166,Z3339,Z166,Z166⟩,⟨Z932,(R (R Z4716 u56 56) u120 120),Z932,Z932⟩,⟨Z1605,(R (R Z5721 u56 56) u120 120),Z1605,Z1605⟩,⟨(R u109 Z2316 109),Z7504,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u23 Z308 23),Z3613,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R Z1090 u87 87),(R (R Z4933 u56 56) u120 120),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1833,(R Z6265 u16 16),Z1833,Z1833⟩,(R u113 Z2518 113)⟩,⟨⟨(R u65 Z434 65),Z3823,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1248 u87 87),(R Z5147 u78 78),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z1992,Z6959,Z1992,Z1992⟩,(R u113 Z2725 113)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u109 Z3145 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z696 u30 30),(R (R Z4355 u56 56) u120 120),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1456,Z5449,Z1456,Z1456⟩,⟨(R u43 Z2223 43),(R Z7346 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z188,Z3417,Z188,Z188⟩,⟨Z993,Z4769,Z993,Z993⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5772,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2337 45),Z7647,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z351 u87 87),Z3654,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1124,Z4996,Z1124,Z1124⟩,⟨Z1866,Z6442,Z1866,Z1866⟩,(R u113 Z2551 113)⟩,⟨⟨Z489,Z3873,Z489,Z489⟩,⟨(R u90 Z1286 90),(R (R Z5204 u56 56) u120 120),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2038,(R Z7060 u16 16),Z2038,Z2038⟩,(R Z2782 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u128 (R u94 Z3200 94) 128),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z776,Z4552,Z776,Z776⟩,⟨(R u94 Z1549 94),Z5502,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u43 Z2243 43),(R Z7378 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u65 Z227 65),Z3462,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1009,(R (R Z4845 u56 56) u120 120),Z1009,Z1009⟩,⟨(R u128 Z1669 128),(R (R Z5834 u56 56) u120 120),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7818,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z378 u16 16),Z3712,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1155 23),(R (R Z5043 u56 56) u120 120),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1889,(R Z6774 u16 16),Z1889,Z1889⟩,(R u49 Z2591 49)⟩,⟨⟨(R u107 Z545 107),Z4012,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u94 (R u90 Z1350 90) 94),(R (R Z5264 u56 56) u120 120),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨Z2064,(R Z7184 u16 16),Z2064,Z2064⟩,Z2946⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u128 Z3306 128),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4636 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u23 Z1580 23),Z5670,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R Z2294 u124 124),Z7415,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z270,Z3540,Z270,Z270⟩,⟨Z1031,Z4892,Z1031,Z1031⟩,⟨Z1772,Z6118,Z1772,Z1772⟩,(R u49 Z2495 49)⟩,⟨⟨Z395,Z3760,Z395,Z395⟩,⟨(R u23 Z1173 23),(R (R (R Z5098 u56 56) u78 78) u120 120),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1959,(R Z6917 u16 16),Z1959,Z1959⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨(R Z588 u16 16),(R Z4142 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1391,(R (R Z5308 u56 56) u120 120),Z1391,Z1391⟩,⟨(R Z2096 u120 120),(R Z7303 u16 16),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u60 (R u43 Z3009 43) 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u45 Z3108 45),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u45 Z634 45),(R (R Z4298 u56 56) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u60 Z1431 60),Z5391,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2202,(R Z7328 u16 16),Z2202,Z2202⟩⟩,⟨⟨Z174,Z3359,Z174,Z174⟩,⟨Z960,Z4730,Z960,Z960⟩,⟨Z1614,(R (R Z5734 u56 56) u120 120),Z1614,Z1614⟩,⟨(R u109 Z2323 109),Z7568,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u23 Z320 23),Z3617,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1095,Z4943,Z1095,Z1095⟩,⟨Z1843,(R Z6288 u16 16),Z1843,Z1843⟩,(R u49 Z2523 49)⟩,⟨⟨Z460,Z3848,Z460,Z460⟩,⟨(R Z1253 u120 120),(R Z5166 u78 78),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1996,Z6978,Z1996,Z1996⟩,Z2742⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3153,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z747 u16 16),Z4492,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1488 u30 30),Z5459,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u107 Z2227 107),(R Z7350 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z192,Z3433,Z192,Z192⟩,⟨Z997,(R (R Z4780 u56 56) u120 120),Z997,Z997⟩,⟨(R u94 Z1653 94),(R (R Z5785 u56 56) u120 120),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u109 Z2357 109),Z7663,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z356,Z3675,Z356,Z356⟩,⟨(R u94 Z1135 94),Z5007,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1875,Z6725,Z1875,Z1875⟩,(R u113 Z2555 113)⟩,⟨⟨(R u90 Z501 90),Z3877,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1336 90),Z5216,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2046,Z7131,Z2046,Z2046⟩,(R u23 Z2805 23)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3234 u64 64),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z811,(R (R Z4573 u56 56) u120 120),Z811,Z811⟩,⟨(R u94 (R u90 Z1556 90) 94),Z5653,(R u94 (R u90 Z1556 90) 94),(R u94 (R u90 Z1556 90) 94)⟩,⟨(R u43 Z2247 43),(R Z7384 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u65 Z237 65),Z3467,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1018,(R (R Z4855 u56 56) u120 120),Z1018,Z1018⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5849 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R (R Z2458 u16 16) u64 64)⟩,⟨⟨Z383,Z3718,Z383,Z383⟩,⟨(R u23 Z1159 23),(R (R Z5052 u56 56) u120 120),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u109 Z1918 109),Z6779,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2605 113)⟩,⟨⟨(R u107 Z554 107),Z4044,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u90 Z1357 90),Z5271,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R Z2074 u56 56),Z7230,(R Z2074 u56 56),(R Z2074 u56 56)⟩,(R u60 Z2958 60)⟩⟩,⟨⟨⟨Z141,(R u128 (R Z3314 u120 120) 128),Z141,Z141⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4677 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1584,Z5682,Z1584,Z1584⟩,⟨(R u45 Z2304 45),Z7426,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z277,Z3560,Z277,Z277⟩,⟨Z1035,Z4903,Z1035,Z1035⟩,⟨Z1779,(R Z6234 u16 16),Z1779,Z1779⟩,(R u49 Z2505 49)⟩,⟨⟨Z399,Z3765,Z399,Z399⟩,⟨(R u23 Z1204 23),(R Z5132 u78 78),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1965,(R Z6921 u16 16),Z1965,Z1965⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨Z602,(R Z4172 u78 78),Z602,Z602⟩,⟨Z1398,Z5352,Z1398,Z1398⟩,⟨(R Z2101 u120 120),(R Z7308 u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u60 Z3054 60),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z614,Z4206,Z614,Z614⟩,⟨Z1409,Z5368,Z1409,Z1409⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7315 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z159,Z3321,Z159,Z159⟩,⟨(R Z905 u26 26),Z4692,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u23 Z1589 23),Z5696,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 Z2309 45),Z7448,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3578,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1041,(R Z4915 u78 78),Z1041,Z1041⟩,⟨(R u43 Z1789 43),(R Z6244 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2510 113)⟩,⟨⟨Z404,Z3794,Z404,Z404⟩,⟨Z1215,(R Z5139 u78 78),Z1215,Z1215⟩,⟨Z1981,(R Z6928 u16 16),Z1981,Z1981⟩,(R u49 Z2700 49)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u45 Z3121 45),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u109 Z664 109),Z4346,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u90 Z1441 90),Z5406,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2212 43),(R Z7336 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z180,Z3393,Z180,Z180⟩,⟨(R Z985 u87 87),Z4740,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1622 u87 87),(R (R Z5749 u56 56) u120 120),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 Z2330 45),Z7593,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z335,Z3633,Z335,Z335⟩,⟨Z1102,Z4954,Z1102,Z1102⟩,⟨Z1853,Z6410,Z1853,Z1853⟩,(R u49 Z2528 49)⟩,⟨⟨Z474,Z3860,Z474,Z474⟩,⟨(R Z1275 u26 26),(R Z5181 u78 78),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2021,Z7023,Z2021,Z2021⟩,(R Z2760 u56 56)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3181 u30 30) u64 64),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z753,(R (R Z4500 u56 56) u120 120),Z753,Z753⟩,⟨(R u94 Z1496 94),(R (R Z5484 u56 56) u120 120),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u107 Z2233 107),(R Z7358 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3451,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1002,Z4794,Z1002,Z1002⟩,⟨(R u94 Z1662 94),(R (R Z5807 u56 56) u120 120),(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R Z2381 u78 78),Z7742,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z365,Z3684,Z365,Z365⟩,⟨(R u94 Z1141 94),Z5019,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z1882,(R Z6765 u16 16),Z1882,Z1882⟩,(R u49 Z2576 49)⟩,⟨⟨(R u43 Z519 43),Z3882,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1341 90),Z5248,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2051,(R Z7176 u16 16),Z2051,Z2051⟩,(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u128 Z3242 128),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z822,Z4588,Z822,Z822⟩,⟨Z1573,(R (R Z5659 u56 56) u120 120),Z1573,Z1573⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7392 u16 16),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩⟩,⟨⟨Z256,Z3495,Z256,Z256⟩,⟨Z1023,(R (R Z4864 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1754,(R (R Z5864 u56 56) u120 120),Z1754,Z1754⟩,(R u128 Z2478 128)⟩,⟨⟨Z388,Z3733,Z388,Z388⟩,⟨(R u23 Z1164 23),(R Z5077 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1939,Z6801,Z1939,Z1939⟩,Z2628⟩,⟨⟨Z567,Z4088,Z567,Z567⟩,⟨Z1364,Z5285,Z1364,Z1364⟩,⟨Z2080,(R Z7295 u16 16),Z2080,Z2080⟩,(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u60 Z3068 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z618,(R (R Z4239 u56 56) u120 120),Z618,Z618⟩,⟨Z1413,Z5376,Z1413,Z1413⟩,⟨Z2155,(R Z7320 u16 16),Z2155,Z2155⟩⟩,⟨⟨Z163,Z3326,Z163,Z163⟩,⟨(R u90 Z920 90),Z4708,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1601,Z5707,Z1601,Z1601⟩,⟨(R u109 Z2313 109),Z7481,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3591,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1057 23),Z4922,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R u107 Z1819 107),(R Z6252 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2515 113)⟩,⟨⟨(R u1 Z414 1),Z3813,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1239,(R Z5143 u78 78),Z1239,Z1239⟩,⟨Z1988,Z6934,Z1988,Z1988⟩,(R u113 Z2718 113)⟩⟩,⟨⟨⟨Z35,(R u109 Z3137 109),Z35,Z35⟩,⟨(R Z693 u16 16),Z4351,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u90 Z1450 90),Z5417,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u43 Z2218 43),(R Z7340 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z185,Z3401,Z185,Z185⟩,⟨Z990,(R Z4757 u78 78),Z990,Z990⟩,⟨Z1630,(R (R Z5764 u56 56) u120 120),Z1630,Z1630⟩,⟨(R u45 Z2334 45),Z7644,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z348,Z3641,Z348,Z348⟩,⟨Z1111,Z4965,Z1111,Z1111⟩,⟨Z1861,Z6430,Z1861,Z1861⟩,(R u49 Z2532 49)⟩,⟨⟨(R Z484 u26 26),Z3864,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1281 90),(R Z5192 u78 78),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2029,(R Z7056 u16 16),Z2029,Z2029⟩,Z2779⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u128 (R u94 Z3197 94) 128),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z773,Z4536,Z773,Z773⟩,⟨Z1518,(R (R Z5495 u56 56) u120 120),Z1518,Z1518⟩,⟨(R u107 Z2240 107),(R Z7372 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3456,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1006,Z4812,Z1006,Z1006⟩,⟨(R u128 (R u94 Z1666 94) 128),(R (R Z5828 u56 56) u120 120),(R u128 (R u94 Z1666 94) 128),(R u128 (R u94 Z1666 94) 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7761,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z374 u16 16),Z3707,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u23 Z1152 23),(R (R Z5038 u56 56) u120 120),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1886,(R Z6769 u16 16),Z1886,Z1886⟩,(R u49 Z2587 49)⟩,⟨⟨(R u43 Z530 43),Z3886,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u94 (R u90 Z1346 90) 94),Z5258,(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨Z2058,(R Z7181 u16 16),Z2058,Z2058⟩,(R Z2839 u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u128 Z3293 128),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z827 u78 78),Z4618,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u23 Z1577 23),Z5664,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u107 Z2273 107),Z7406,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z263,Z3510,Z263,Z263⟩,⟨Z1027,(R (R Z4879 u56 56) u120 120),Z1027,Z1027⟩,⟨Z1769,Z5978,Z1769,Z1769⟩,(R u49 Z2490 49)⟩,⟨⟨Z392,Z3756,Z392,Z392⟩,⟨(R u23 Z1168 23),(R Z5090 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1953,Z6863,Z1953,Z1953⟩,Z2664⟩,⟨⟨Z581,(R (R Z4108 u56 56) u120 120),Z581,Z581⟩,⟨Z1384,(R (R Z5299 u56 56) u120 120),Z1384,Z1384⟩,⟨Z2088,(R Z7300 u16 16),Z2088,Z2088⟩,(R u60 (R u43 Z3002 43) 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u60 Z3077 60) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u45 Z628 45),Z4294,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1421,Z5382,Z1421,Z1421⟩,⟨Z2177,(R Z7325 u16 16),Z2177,Z2177⟩⟩,⟨⟨Z167,Z3351,Z167,Z167⟩,⟨Z936,(R (R Z4717 u56 56) u120 120),Z936,Z936⟩,⟨Z1608,(R (R Z5728 u56 56) u120 120),Z1608,Z1608⟩,⟨(R u109 Z2317 109),Z7507,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z309,Z3614,Z309,Z309⟩,⟨(R Z1091 u87 87),Z4935,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1837,(R Z6278 u16 16),Z1837,Z1837⟩,(R u113 Z2519 113)⟩,⟨⟨(R u65 Z437 65),Z3830,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R (R Z5153 u56 56) u78 78) u120 120),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z1993,Z6963,Z1993,Z1993⟩,(R u113 Z2726 113)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u109 Z3147 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z4356 u56 56) u120 120),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1464 u124 124),(R (R Z5450 u56 56) u120 120),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2224 43),(R Z7347 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z189,Z3418,Z189,Z189⟩,⟨Z994,Z4772,Z994,Z994⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5775 u56 56) u120 120),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2338 45),Z7648,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z352 u87 87),Z3656,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u94 Z1129 94),(R (R Z4998 u56 56) u120 120),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1867,Z6453,Z1867,Z1867⟩,(R u113 Z2552 113)⟩,⟨⟨(R u90 Z495 90),Z3874,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1287 90),Z5206,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2041,(R Z7063 u16 16),Z2041,Z2041⟩,(R Z2784 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u94 Z3202 94),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z808,Z4556,Z808,Z808⟩,⟨(R u94 (R u90 Z1550 90) 94),(R (R Z5504 u56 56) u120 120),(R u94 (R u90 Z1550 90) 94),(R u94 (R u90 Z1550 90) 94)⟩,⟨(R u43 Z2244 43),(R Z7379 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u65 Z231 65),Z3463,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1010,Z4847,Z1010,Z1010⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5839 u56 56) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7821,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z380,Z3713,Z380,Z380⟩,⟨(R u23 Z1156 23),Z5046,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1890,(R Z6775 u16 16),Z1890,Z1890⟩,(R u113 Z2602 113)⟩,⟨⟨(R u107 Z547 107),Z4020,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u94 (R u90 Z1351 90) 94),Z5266,(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨Z2067,(R Z7186 u16 16),Z2067,Z2067⟩,(R u60 Z2947 60)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4644,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u23 Z1581 23),Z5671,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2299 45),Z7419,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z272,Z3546,Z272,Z272⟩,⟨Z1032,(R (R Z4894 u56 56) u120 120),Z1032,Z1032⟩,⟨Z1774,(R Z6170 u16 16),Z1774,Z1774⟩,(R u49 Z2496 49)⟩,⟨⟨Z396,Z3762,Z396,Z396⟩,⟨Z1201,(R Z5101 u78 78),Z1201,Z1201⟩,⟨Z1961,(R Z6918 u16 16),Z1961,Z1961⟩,(R Z2677 u120 120)⟩,⟨⟨(R Z590 u16 16),(R Z4144 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1394,(R (R Z5309 u56 56) u120 120),Z1394,Z1394⟩,⟨(R Z2098 u120 120),(R Z7304 u16 16),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u45 Z3111 45),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u109 Z657 109),(R (R Z4299 u56 56) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u60 Z1432 60),(R (R Z5393 u56 56) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2203,(R Z7330 u16 16),Z2203,Z2203⟩⟩,⟨⟨Z175,Z3375,Z175,Z175⟩,⟨Z970,Z4732,Z970,Z970⟩,⟨Z1617,(R (R Z5739 u56 56) u120 120),Z1617,Z1617⟩,⟨(R u109 Z2324 109),Z7570,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z328,Z3618,Z328,Z328⟩,⟨Z1096,Z4944,Z1096,Z1096⟩,⟨Z1847,Z6298,Z1847,Z1847⟩,(R u49 Z2524 49)⟩,⟨⟨Z463,Z3849,Z463,Z463⟩,⟨Z1254,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1254,Z1254⟩,⟨Z2006,Z6993,Z2006,Z2006⟩,Z2754⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3158,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z748 u16 16),Z4496,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1489 u30 30),(R (R Z5460 u56 56) u120 120),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2228 107),(R Z7354 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z193,Z3434,Z193,Z193⟩,⟨Z998,Z4782,Z998,Z998⟩,⟨(R u94 Z1654 94),(R (R Z5792 u56 56) u120 120),(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R u109 Z2358 109),Z7665,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z357,Z3679,Z357,Z357⟩,⟨(R u94 Z1136 94),(R (R Z5008 u56 56) u120 120),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z1876,(R Z6732 u16 16),Z1876,Z1876⟩,(R u113 Z2556 113)⟩,⟨⟨(R u90 Z505 90),Z3878,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1337 90),Z5217,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2047,Z7160,Z2047,Z2047⟩,(R u23 Z2807 23)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3235 u64 64),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z812,(R (R Z4574 u56 56) u120 120),Z812,Z812⟩,⟨(R u94 (R u90 Z1558 90) 94),Z5654,(R u94 (R u90 Z1558 90) 94),(R u94 (R u90 Z1558 90) 94)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7385 u16 16),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩⟩,⟨⟨(R u65 Z239 65),Z3488,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1019,Z4857,Z1019,Z1019⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5853 u56 56) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R (R Z2459 u16 16) u64 64)⟩,⟨⟨Z384,Z3719,Z384,Z384⟩,⟨(R u23 Z1160 23),(R (R Z5053 u56 56) u120 120),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u109 Z1924 109),Z6781,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u107 Z556 107),Z4048,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1360,(R (R Z5273 u56 56) u120 120),Z1360,Z1360⟩,⟨(R Z2075 u56 56),Z7253,(R Z2075 u56 56),(R Z2075 u56 56)⟩,(R u60 Z2960 60)⟩⟩,⟨⟨⟨Z146,(R u128 (R (R Z3315 u120 120) u124 124) 128),Z146,Z146⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4678 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1585,(R (R Z5683 u56 56) u120 120),Z1585,Z1585⟩,⟨(R u45 Z2305 45),Z7429,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z283,Z3561,Z283,Z283⟩,⟨Z1036,(R Z4905 u78 78),Z1036,Z1036⟩,⟨Z1780,(R Z6236 u16 16),Z1780,Z1780⟩,(R u113 Z2506 113)⟩,⟨⟨Z400,Z3771,Z400,Z400⟩,⟨(R u23 Z1206 23),(R Z5133 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1967,(R Z6922 u16 16),Z1967,Z1967⟩,Z2681⟩,⟨⟨Z606,(R (R (R Z4173 u56 56) u78 78) u120 120),Z606,Z606⟩,⟨Z1403,Z5353,Z1403,Z1403⟩,⟨Z2102,(R Z7309 u16 16),Z2102,Z2102⟩,(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u60 Z3056 60),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z615,Z4208,Z615,Z615⟩,⟨Z1410,(R (R Z5369 u56 56) u120 120),Z1410,Z1410⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7316 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z160,Z3323,Z160,Z160⟩,⟨Z906,(R (R Z4694 u56 56) u120 120),Z906,Z906⟩,⟨(R u23 Z1590 23),(R (R Z5698 u56 56) u120 120),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u45 Z2310 45),Z7449,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3581,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1042,(R Z4916 u78 78),Z1042,Z1042⟩,⟨(R u43 Z1792 43),(R Z6246 u16 16),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2511 113)⟩,⟨⟨Z405,Z3799,Z405,Z405⟩,⟨Z1218,(R Z5140 u78 78),Z1218,Z1218⟩,⟨Z1982,(R Z6929 u16 16),Z1982,Z1982⟩,(R u113 Z2708 113)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u45 Z3124 45),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z665 u78 78),Z4348,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u90 Z1442 90),(R (R Z5408 u56 56) u120 120),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2213 43),(R Z7337 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z181,Z3394,Z181,Z181⟩,⟨Z986,(R (R Z4747 u56 56) u120 120),Z986,Z986⟩,⟨(R Z1623 u87 87),Z5752,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 Z2331 45),Z7608,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z341,Z3635,Z341,Z341⟩,⟨Z1105,Z4955,Z1105,Z1105⟩,⟨Z1856,Z6418,Z1856,Z1856⟩,(R u49 Z2529 49)⟩,⟨⟨Z477,Z3861,Z477,Z477⟩,⟨(R Z1276 u26 26),(R (R (R Z5183 u56 56) u78 78) u120 120),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2022,(R Z7053 u16 16),Z2022,Z2022⟩,Z2768⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3182 u30 30) u64 64),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z758,Z4508,Z758,Z758⟩,⟨(R u94 Z1498 94),Z5487,(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u107 Z2234 107),(R Z7359 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R u1 Z201 1),Z3452,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1003,(R (R Z4795 u56 56) u120 120),Z1003,Z1003⟩,⟨(R u94 Z1663 94),(R (R Z5812 u56 56) u120 120),(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7743,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z366,Z3688,Z366,Z366⟩,⟨Z1144,Z5023,Z1144,Z1144⟩,⟨Z1883,(R Z6766 u16 16),Z1883,Z1883⟩,(R u49 Z2577 49)⟩,⟨⟨(R u43 Z521 43),Z3883,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u90 Z1342 90),Z5252,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2053,(R Z7177 u16 16),Z2053,Z2053⟩,(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u128 Z3244 128),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z823,Z4604,Z823,Z823⟩,⟨(R u23 Z1574 23),Z5661,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u107 Z2269 107),(R Z7393 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z258,Z3496,Z258,Z258⟩,⟨Z1024,Z4866,Z1024,Z1024⟩,⟨Z1755,(R (R Z5865 u56 56) u120 120),Z1755,Z1755⟩,(R u128 Z2480 128)⟩,⟨⟨Z389,Z3735,Z389,Z389⟩,⟨(R u23 Z1165 23),(R Z5083 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1943,Z6808,Z1943,Z1943⟩,(R u60 Z2636 60)⟩,⟨⟨Z568,Z4092,Z568,Z568⟩,⟨Z1365,(R (R Z5288 u56 56) u120 120),Z1365,Z1365⟩,⟨Z2082,(R Z7296 u16 16),Z2082,Z2082⟩,(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u60 Z3073 60) u64 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u45 Z622 45),(R (R Z4240 u56 56) u120 120),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1418,Z5377,Z1418,Z1418⟩,⟨Z2172,(R Z7321 u16 16),Z2172,Z2172⟩⟩,⟨⟨Z164,Z3327,Z164,Z164⟩,⟨Z921,(R (R Z4713 u56 56) u120 120),Z921,Z921⟩,⟨Z1602,(R (R Z5713 u56 56) u120 120),Z1602,Z1602⟩,⟨(R u109 Z2314 109),Z7484,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3595,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1076,Z4926,Z1076,Z1076⟩,⟨(R u107 Z1827 107),(R Z6253 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2516 113)⟩,⟨⟨(R u1 Z420 1),Z3816,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1241,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1241,Z1241⟩,⟨Z1990,Z6938,Z1990,Z1990⟩,(R u113 Z2719 113)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u109 Z3141 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z694 u16 16) u30 30),Z4352,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u90 Z1451 90),Z5446,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2221 43),(R Z7341 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩⟩,⟨⟨Z186,Z3412,Z186,Z186⟩,⟨Z991,(R (R (R Z4764 u56 56) u78 78) u120 120),Z991,Z991⟩,⟨(R (R Z1646 u16 16) u30 30),Z5768,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 Z2335 45),Z7645,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z349 u87 87),Z3649,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1114,Z4991,Z1114,Z1114⟩,⟨Z1862,Z6434,Z1862,Z1862⟩,(R u113 Z2549 113)⟩,⟨⟨(R Z485 u26 26),Z3866,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1283 90),Z5198,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2032,(R Z7057 u16 16),Z2032,Z2032⟩,Z2780⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u128 Z3198 128),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z774,(R (R Z4540 u56 56) u120 120),Z774,Z774⟩,⟨(R u94 (R u90 Z1546 90) 94),Z5498,(R u94 (R u90 Z1546 90) 94),(R u94 (R u90 Z1546 90) 94)⟩,⟨(R u107 Z2241 107),(R Z7373 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3458,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1007,Z4841,Z1007,Z1007⟩,⟨(R u128 (R u94 Z1667 94) 128),Z5830,(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7799,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R Z375 u16 16),Z3708,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u23 Z1153 23),Z5041,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1887,(R Z6771 u16 16),Z1887,Z1887⟩,(R u49 Z2588 49)⟩,⟨⟨(R u43 Z531 43),Z3976,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u90 Z1347 90),Z5262,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2060,(R Z7182 u16 16),Z2060,Z2060⟩,(R u49 Z2902 49)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u128 Z3294 128),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z829 u78 78),Z4620,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1578,Z5666,Z1578,Z1578⟩,⟨(R u107 Z2275 107),Z7411,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z267,Z3531,Z267,Z267⟩,⟨Z1028,(R (R Z4885 u56 56) u120 120),Z1028,Z1028⟩,⟨Z1770,(R Z6037 u16 16),Z1770,Z1770⟩,(R u49 Z2492 49)⟩,⟨⟨Z393,Z3758,Z393,Z393⟩,⟨(R u23 Z1169 23),(R Z5096 u78 78),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z1955,(R Z6885 u16 16),Z1955,Z1955⟩,Z2670⟩,⟨⟨(R Z586 u16 16),Z4116,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1385,Z5301,Z1385,Z1385⟩,⟨Z2090,(R Z7301 u16 16),Z2090,Z2090⟩,(R u60 (R u43 Z3005 43) 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u60 Z3078 60) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u45 Z631 45),Z4295,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u60 Z1422 60),Z5383,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2178,(R Z7326 u16 16),Z2178,Z2178⟩⟩,⟨⟨Z172,Z3352,Z172,Z172⟩,⟨(R u23 Z941 23),(R (R Z4718 u56 56) u120 120),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1610,Z5730,Z1610,Z1610⟩,⟨(R u109 Z2319 109),Z7523,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u23 Z310 23),Z3615,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1093,Z4940,Z1093,Z1093⟩,⟨Z1840,(R Z6282 u16 16),Z1840,Z1840⟩,(R u113 Z2521 113)⟩,⟨⟨Z455,Z3842,Z455,Z455⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R (R Z5161 u56 56) u78 78) u120 120),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z1994,Z6967,Z1994,Z1994⟩,Z2731⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u109 Z3150 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z724,Z4366,Z724,Z724⟩,⟨Z1466,Z5453,Z1466,Z1466⟩,⟨(R u43 Z2225 43),(R Z7348 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z190,Z3420,Z190,Z190⟩,⟨Z995,Z4773,Z995,Z995⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5779 u56 56) u120 120),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2339 45),Z7650,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z353,Z3660,Z353,Z353⟩,⟨(R u94 Z1132 94),Z5001,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1869,Z6454,Z1869,Z1869⟩,(R u113 Z2553 113)⟩,⟨⟨(R u90 Z499 90),Z3875,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1306,Z5211,Z1306,Z1306⟩,⟨Z2043,(R Z7065 u16 16),Z2043,Z2043⟩,(R Z2786 u120 120)⟩⟩,⟨⟨⟨Z87,Z3211,Z87,Z87⟩,⟨Z809,Z4568,Z809,Z809⟩,⟨(R u94 (R u90 Z1552 90) 94),(R (R Z5505 u56 56) u120 120),(R u94 (R u90 Z1552 90) 94),(R u94 (R u90 Z1552 90) 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7381 u16 16),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3464,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1016,Z4849,Z1016,Z1016⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5843 u56 56) u120 120),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2435⟩,⟨⟨Z381,Z3715,Z381,Z381⟩,⟨(R u23 Z1157 23),(R (R Z5047 u56 56) u120 120),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u45 Z1892 45),(R Z6776 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u107 Z548 107),Z4032,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u94 (R u90 Z1352 90) 94),Z5267,(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨(R Z2070 u56 56),Z7217,(R Z2070 u56 56),(R Z2070 u56 56)⟩,(R u60 Z2949 60)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u128 (R (R Z3312 u120 120) u124 124) 128),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4660 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1582,(R (R Z5676 u56 56) u120 120),Z1582,Z1582⟩,⟨(R u45 Z2300 45),Z7421,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z273,Z3553,Z273,Z273⟩,⟨Z1033,(R (R Z4899 u56 56) u120 120),Z1033,Z1033⟩,⟨Z1775,(R Z6172 u16 16),Z1775,Z1775⟩,(R u49 Z2499 49)⟩,⟨⟨Z397,Z3763,Z397,Z397⟩,⟨(R u23 Z1202 23),(R Z5127 u78 78),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z1962,(R Z6919 u16 16),Z1962,Z1962⟩,(R Z2678 u124 124)⟩,⟨⟨(R Z591 u16 16),(R Z4152 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1395,Z5312,Z1395,Z1395⟩,⟨(R Z2099 u120 120),(R Z7305 u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u45 Z3113 45),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u109 Z659 109),(R (R Z4300 u56 56) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u60 Z1433 60),(R (R Z5399 u56 56) u120 120),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2204,(R Z7332 u16 16),Z2204,Z2204⟩⟩,⟨⟨Z176,Z3378,Z176,Z176⟩,⟨Z971,Z4734,Z971,Z971⟩,⟨(R Z1619 u87 87),Z5741,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2326 109),Z7573,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z330,Z3619,Z330,Z330⟩,⟨Z1098,Z4946,Z1098,Z1098⟩,⟨Z1849,Z6350,Z1849,Z1849⟩,(R u49 Z2525 49)⟩,⟨⟨Z466,Z3854,Z466,Z466⟩,⟨Z1266,(R Z5170 u78 78),Z1266,Z1266⟩,⟨Z2017,Z6995,Z2017,Z2017⟩,(R Z2755 u56 56)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3163,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z749 u16 16),(R (R Z4497 u56 56) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1490 u30 30),Z5463,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2229 107),(R Z7355 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z194,Z3436,Z194,Z194⟩,⟨Z999,Z4783,Z999,Z999⟩,⟨(R u128 (R u94 Z1655 94) 128),(R (R Z5798 u56 56) u120 120),(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,⟨(R u109 Z2360 109),Z7676,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z359,Z3680,Z359,Z359⟩,⟨Z1137,Z5010,Z1137,Z1137⟩,⟨Z1877,Z6738,Z1877,Z1877⟩,(R u113 Z2557 113)⟩,⟨⟨(R Z507 u78 78),Z3879,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R (R Z5218 u56 56) u120 120),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨Z2048,(R Z7173 u16 16),Z2048,Z2048⟩,Z2827⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3236 u64 64),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z813,(R (R Z4575 u56 56) u120 120),Z813,Z813⟩,⟨(R u94 (R u90 Z1563 90) 94),Z5655,(R u94 (R u90 Z1563 90) 94),(R u94 (R u90 Z1563 90) 94)⟩,⟨(R u43 Z2249 43),(R Z7386 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z244,Z3489,Z244,Z244⟩,⟨Z1020,Z4858,Z1020,Z1020⟩,⟨Z1731,(R (R Z5858 u56 56) u120 120),Z1731,Z1731⟩,(R (R Z2460 u16 16) u64 64)⟩,⟨⟨Z385,Z3721,Z385,Z385⟩,⟨(R u23 Z1161 23),Z5056,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u109 Z1925 109),Z6788,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u107 Z557 107),Z4062,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1361,Z5275,Z1361,Z1361⟩,⟨Z2076,Z7278,Z2076,Z2076⟩,(R Z2971 u26 26)⟩⟩,⟨⟨⟨Z150,(R u128 (R (R Z3316 u120 120) u124 124) 128),Z150,Z150⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4679 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u23 Z1586 23),(R (R Z5689 u56 56) u120 120),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u45 Z2306 45),Z7430,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z285,Z3572,Z285,Z285⟩,⟨Z1037,(R Z4906 u78 78),Z1037,Z1037⟩,⟨Z1781,(R Z6238 u16 16),Z1781,Z1781⟩,(R u113 Z2507 113)⟩,⟨⟨Z401,Z3773,Z401,Z401⟩,⟨(R u23 Z1207 23),(R (R (R Z5134 u56 56) u78 78) u120 120),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1968,(R Z6924 u16 16),Z1968,Z1968⟩,(R u49 Z2682 49)⟩,⟨⟨Z608,(R (R (R Z4174 u56 56) u78 78) u120 120),Z608,Z608⟩,⟨Z1404,Z5354,Z1404,Z1404⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7310 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u107 Z3044 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u60 Z3061 60),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z616,Z4214,Z616,Z616⟩,⟨Z1411,Z5371,Z1411,Z1411⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7317 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z161,Z3324,Z161,Z161⟩,⟨(R Z907 u26 26),(R (R Z4696 u56 56) u120 120),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1591,(R (R Z5703 u56 56) u120 120),Z1591,Z1591⟩,⟨(R u45 Z2311 45),Z7451,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z296,Z3585,Z296,Z296⟩,⟨(R u23 Z1044 23),(R (R (R Z4917 u56 56) u78 78) u120 120),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1807,(R Z6248 u16 16),Z1807,Z1807⟩,(R u113 Z2513 113)⟩,⟨⟨Z406,Z3800,Z406,Z406⟩,⟨(R Z1227 u56 56),(R Z5141 u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1985,(R Z6930 u16 16),Z1985,Z1985⟩,(R u113 Z2712 113)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u45 Z3125 45),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z676,Z4349,Z676,Z676⟩,⟨Z1445,(R (R Z5413 u56 56) u120 120),Z1445,Z1445⟩,⟨(R u43 Z2214 43),(R Z7338 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z182,Z3395,Z182,Z182⟩,⟨(R Z988 u87 87),Z4749,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1624 u87 87),Z5755,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u45 Z2332 45),Z7628,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z344,Z3637,Z344,Z344⟩,⟨Z1107,Z4961,Z1107,Z1107⟩,⟨Z1858,Z6422,Z1858,Z1858⟩,(R u49 Z2530 49)⟩,⟨⟨(R Z480 u26 26),Z3862,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1278 u26 26),(R (R (R Z5188 u56 56) u78 78) u120 120),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2026,(R Z7054 u16 16),Z2026,Z2026⟩,Z2770⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3184 u30 30) u64 64),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z764,Z4512,Z764,Z764⟩,⟨Z1506,(R (R Z5490 u56 56) u120 120),Z1506,Z1506⟩,⟨(R u107 Z2238 107),(R Z7360 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3454,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1004,Z4801,Z1004,Z1004⟩,⟨(R u128 (R u94 Z1664 94) 128),(R (R Z5813 u56 56) u120 120),(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7744,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z369,Z3691,Z369,Z369⟩,⟨(R u23 Z1150 23),(R (R Z5025 u56 56) u120 120),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1884,(R Z6767 u16 16),Z1884,Z1884⟩,(R u49 Z2578 49)⟩,⟨⟨(R u43 Z522 43),Z3884,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u94 (R u90 Z1344 90) 94),(R (R Z5254 u56 56) u120 120),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨Z2054,(R Z7178 u16 16),Z2054,Z2054⟩,(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u128 Z3246 128),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z824 u78 78),(R (R Z4608 u56 56) u120 120),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1575,Z5662,Z1575,Z1575⟩,⟨(R u107 Z2270 107),Z7399,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z261,Z3498,Z261,Z261⟩,⟨Z1025,Z4867,Z1025,Z1025⟩,⟨Z1756,(R (R Z5871 u56 56) u120 120),Z1756,Z1756⟩,(R u128 Z2481 128)⟩,⟨⟨Z390,Z3737,Z390,Z390⟩,⟨(R u23 Z1166 23),(R (R (R Z5084 u56 56) u78 78) u120 120),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1949,Z6824,Z1949,Z1949⟩,(R u60 Z2648 60)⟩,⟨⟨Z573,Z4100,Z573,Z573⟩,⟨Z1371,Z5290,Z1371,Z1371⟩,⟨Z2084,(R Z7297 u16 16),Z2084,Z2084⟩,(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R u60 Z3074 60) u64 64),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u45 Z625 45),Z4266,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1419,(R (R Z5378 u56 56) u120 120),Z1419,Z1419⟩,⟨Z2175,(R Z7322 u16 16),Z2175,Z2175⟩⟩,⟨⟨Z165,Z3328,Z165,Z165⟩,⟨(R u90 Z923 90),(R (R Z4714 u56 56) u120 120),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1604,Z5716,Z1604,Z1604⟩,⟨(R u109 Z2315 109),Z7502,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z300,Z3596,Z300,Z300⟩,⟨(R Z1089 u87 87),Z4927,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u107 Z1828 107),(R Z6261 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2517 113)⟩,⟨⟨Z429,Z3817,Z429,Z429⟩,⟨Z1244,(R Z5146 u78 78),Z1244,Z1244⟩,⟨Z1991,Z6942,Z1991,Z1991⟩,(R u113 Z2720 113)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u109 Z3143 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z4353 u56 56) u120 120),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u90 Z1453 90),Z5448,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u43 Z2222 43),(R Z7343 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z187,Z3415,Z187,Z187⟩,⟨Z992,(R Z4766 u78 78),Z992,Z992⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5770 u56 56) u120 120),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 Z2336 45),Z7646,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z350 u87 87),Z3653,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1119 u30 30),Z4992,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1863,Z6438,Z1863,Z1863⟩,(R u113 Z2550 113)⟩,⟨⟨(R u90 Z488 90),Z3868,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1284 90),Z5199,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2035,(R Z7058 u16 16),Z2035,Z2035⟩,(R Z2781 u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u128 (R u94 Z3199 94) 128),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z775,Z4550,Z775,Z775⟩,⟨(R u94 Z1547 94),(R (R Z5499 u56 56) u120 120),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2242,(R Z7374 u16 16),Z2242,Z2242⟩⟩,⟨⟨(R u65 Z226 65),Z3460,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1008,Z4844,Z1008,Z1008⟩,⟨Z1668,(R (R Z5833 u56 56) u120 120),Z1668,Z1668⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7805,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z377 u16 16),Z3710,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1154 23),Z5042,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1888,(R Z6773 u16 16),Z1888,Z1888⟩,(R u49 Z2590 49)⟩,⟨⟨(R u107 Z542 107),Z4004,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1349 90),Z5263,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2062,(R Z7183 u16 16),Z2062,Z2062⟩,Z2942⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u128 Z3300 128),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4632,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1579,(R (R Z5668 u56 56) u120 120),Z1579,Z1579⟩,⟨(R u107 Z2277 107),Z7413,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z268,Z3536,Z268,Z268⟩,⟨Z1030,(R (R Z4890 u56 56) u120 120),Z1030,Z1030⟩,⟨Z1771,Z6050,Z1771,Z1771⟩,(R u49 Z2493 49)⟩,⟨⟨Z394,Z3759,Z394,Z394⟩,⟨(R u23 Z1170 23),(R Z5097 u78 78),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z1956,(R Z6901 u16 16),Z1956,Z1956⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R Z587 u16 16),Z4120,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1388,(R (R Z5303 u56 56) u120 120),Z1388,Z1388⟩,⟨Z2093,(R Z7302 u16 16),Z2093,Z2093⟩,(R u60 (R u43 Z3007 43) 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3105,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u45 Z633 45),(R (R Z4297 u56 56) u120 120),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u60 Z1423 60),(R (R Z5386 u56 56) u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2201,(R Z7327 u16 16),Z2201,Z2201⟩⟩,⟨⟨Z173,Z3357,Z173,Z173⟩,⟨(R u23 Z954 23),(R (R Z4720 u56 56) u120 120),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1611,Z5731,Z1611,Z1611⟩,⟨(R u109 Z2322 109),Z7526,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u23 Z314 23),Z3616,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R Z1094 u87 87),Z4942,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1841,(R Z6286 u16 16),Z1841,Z1841⟩,Z2522⟩,⟨⟨Z459,Z3847,Z459,Z459⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z5163 u78 78),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z1995,Z6972,Z1995,Z1995⟩,Z2734⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u109 Z3151 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z746 u16 16),Z4476,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1487 u30 30),Z5456,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2226 107),(R Z7349 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z191,Z3432,Z191,Z191⟩,⟨Z996,Z4774,Z996,Z996⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5784 u56 56) u120 120),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2356 109),Z7661,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z354,Z3672,Z354,Z354⟩,⟨Z1133,Z5004,Z1133,Z1133⟩,⟨Z1873,(R Z6715 u16 16),Z1873,Z1873⟩,(R u113 Z2554 113)⟩,⟨⟨Z500,Z3876,Z500,Z500⟩,⟨(R u94 (R u90 Z1334 90) 94),Z5214,(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨Z2044,(R Z7066 u16 16),Z2044,Z2044⟩,Z2787⟩⟩,⟨⟨⟨Z88,(R Z3232 u64 64),Z88,Z88⟩,⟨Z810,Z4572,Z810,Z810⟩,⟨(R u94 Z1554 94),Z5508,(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u43 Z2246 43),(R Z7383 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u65 Z233 65),Z3465,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1017,Z4854,Z1017,Z1017⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5848 u56 56) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2457 u16 16)⟩,⟨⟨Z382,Z3716,Z382,Z382⟩,⟨(R u23 Z1158 23),Z5049,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u45 Z1905 45),(R Z6777 u16 16),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u113 Z2604 113)⟩,⟨⟨(R u107 Z551 107),(R (R Z4036 u56 56) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u90 Z1353 90),Z5269,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R Z2072 u56 56),Z7228,(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R u60 Z2957 60)⟩⟩,⟨⟨⟨Z139,(R u128 (R Z3313 u124 124) 128),Z139,Z139⟩,⟨(R u113 (R u65 Z866 65) 113),Z4676,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u23 Z1583 23),Z5679,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u45 Z2301 45),Z7424,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z276,Z3559,Z276,Z276⟩,⟨Z1034,(R (R Z4900 u56 56) u120 120),Z1034,Z1034⟩,⟨Z1778,Z6182,Z1778,Z1778⟩,(R u49 Z2502 49)⟩,⟨⟨Z398,Z3764,Z398,Z398⟩,⟨(R u23 Z1203 23),(R Z5128 u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1964,(R Z6920 u16 16),Z1964,Z1964⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z593,(R Z4154 u78 78),Z593,Z593⟩,⟨Z1397,(R (R Z5323 u56 56) u120 120),Z1397,Z1397⟩,⟨(R Z2100 u120 120),(R Z7307 u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u45 Z3115 45),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u109 Z660 109),Z4322,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1434 u26 26),Z5403,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2205,(R Z7333 u16 16),Z2205,Z2205⟩⟩,⟨⟨Z178,Z3380,Z178,Z178⟩,⟨(R Z983 u87 87),Z4736,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1620 u87 87),(R (R Z5743 u56 56) u120 120),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2327 109),Z7574,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z331,Z3620,Z331,Z331⟩,⟨Z1099,Z4947,Z1099,Z1099⟩,⟨Z1850,Z6402,Z1850,Z1850⟩,(R u49 Z2526 49)⟩,⟨⟨Z470,Z3858,Z470,Z470⟩,⟨Z1267,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1267,Z1267⟩,⟨Z2018,Z6997,Z2018,Z2018⟩,(R Z2756 u56 56)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3179 u64 64),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z750,(R (R Z4498 u56 56) u120 120),Z750,Z750⟩,⟨(R Z1491 u30 30),(R (R Z5469 u56 56) u120 120),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2230 107),(R Z7356 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3437,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1000,Z4790,Z1000,Z1000⟩,⟨Z1659,Z5802,Z1659,Z1659⟩,⟨(R u109 Z2361 109),Z7680,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z360,Z3682,Z360,Z360⟩,⟨(R u94 Z1138 94),Z5011,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1879,(R Z6748 u16 16),Z1879,Z1879⟩,(R u113 Z2558 113)⟩,⟨⟨Z512,Z3880,Z512,Z512⟩,⟨(R u94 (R u90 Z1339 90) 94),Z5220,(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨Z2049,(R Z7174 u16 16),Z2049,Z2049⟩,Z2830⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3237,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z820,(R (R Z4576 u56 56) u120 120),Z820,Z820⟩,⟨(R u94 (R Z1569 u78 78) 94),Z5657,(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7388 u16 16),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩⟩,⟨⟨Z247,Z3491,Z247,Z247⟩,⟨Z1021,Z4860,Z1021,Z1021⟩,⟨Z1742,(R (R Z5859 u56 56) u120 120),Z1742,Z1742⟩,(R u128 Z2475 128)⟩,⟨⟨Z386,Z3722,Z386,Z386⟩,⟨(R u23 Z1162 23),(R (R (R Z5069 u56 56) u78 78) u120 120),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u109 Z1930 109),Z6791,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u107 Z558 107),Z4076,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1362,Z5276,Z1362,Z1362⟩,⟨Z2077,(R Z7293 u16 16),Z2077,Z2077⟩,(R u90 Z2979 90)⟩⟩,⟨⟨⟨Z152,Z3317,Z152,Z152⟩,⟨Z883,(R (R Z4680 u56 56) u120 120),Z883,Z883⟩,⟨(R u23 Z1587 23),Z5693,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u45 Z2307 45),Z7432,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z286,Z3574,Z286,Z286⟩,⟨Z1038,(R Z4910 u78 78),Z1038,Z1038⟩,⟨Z1782,(R Z6240 u16 16),Z1782,Z1782⟩,(R u113 Z2508 113)⟩,⟨⟨Z402,Z3774,Z402,Z402⟩,⟨(R u23 Z1209 23),(R Z5136 u78 78),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1969,(R Z6925 u16 16),Z1969,Z1969⟩,(R u49 Z2687 49)⟩,⟨⟨Z612,(R (R (R Z4176 u56 56) u78 78) u120 120),Z612,Z612⟩,⟨Z1407,Z5358,Z1407,Z1407⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7313 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u107 Z3045 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32033 ok32033)
